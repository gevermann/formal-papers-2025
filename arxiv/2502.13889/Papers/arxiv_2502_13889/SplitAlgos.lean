module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2502_13889.Splitting

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Split-Finding Algorithms for CSS Codes (Section 6)

This module formalizes Section 6 (*Algorithms for finding splits in CSS codes*) of Jérôme Guyot
and Samuel Jaques, *On the Addressability Problem on CSS Codes* (`arXiv:2502.13889`):

## Main definitions

* `PreservesUnderDiag`, `splitTestSolutionSpace`: diagonal-matrix split test and Algorithm 1
  system-solving space (Section 6.1).
* `IsPivotedRREF`, `symplecticTannerGraph`, `qubitBlockOf`, `blocksFromConnectedComponents`:
  pivoted reduced row echelon form and Algorithms 2–4 (Section 6.2).

## Main results

* `isSplittingCSS_iff_exists_nonscalar_diag`: Proposition `prop:diag-split-test`
  (`main.tex:1098-1112`).
* `finrank_splitTestSolutionSpace_gt_one_iff`: correctness of Algorithm 1 (Section 6.1), paired
  with `counterexample_summed_split_equation_steane` refuting the literal summed block-row
  equation on the non-splitting Steane `⟦7, 1, 3⟧` code.
* `exists_pivotedRREF_generator`, `cssCodeSplitsOn_iff_union_tanner_blocks`,
  `isSplittingCSS_iff_one_lt_card_tanner_blocks`, `isNonSplittingCSS_restrict_tanner_block`,
  `exists_irreducible_css_decomposition`: correctness of Algorithms 2–4 (`Common Block
  Diagonalization`) and canonical decomposition of every CSS code into irreducible (non-splitting)
  CSS subcodes.
-/

public section

namespace Papers.arxiv_2502_13889

open scoped Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Diagonal split test and Algorithm 1 (Section 6.1) -/

section DiagonalSplitTest

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype mX] [Fintype mZ]

/-- A linear code `C` is preserved under right multiplication by `Matrix.diagonal d`. -/
@[expose] def PreservesUnderDiag (C : LinearCode F ι) (d : ι → F) : Prop :=
  ∀ a ∈ C, a ᵥ* Matrix.diagonal d ∈ C

private lemma preservesUnderDiag_prod_sub {C : LinearCode F ι} {d : ι → F}
    (hD : PreservesUnderDiag C d) (S : Finset F) :
    ∀ a ∈ C, (fun i ↦ (∏ c ∈ S, (d i - c)) * a i) ∈ C := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro a ha; simpa using ha
  | @insert c S hc ih =>
    intro a ha
    let v : ι → F := fun i ↦ (∏ s ∈ S, (d i - s)) * a i
    have hv : v ∈ C := ih a ha
    have hvD : v ᵥ* Matrix.diagonal d ∈ C := hD v hv
    have heq : (fun i ↦ (∏ s ∈ insert c S, (d i - s)) * a i) =
        v ᵥ* Matrix.diagonal d - c • v := by
      ext i
      simp only [Finset.prod_insert hc, Pi.sub_apply, Matrix.vecMul_diagonal, Pi.smul_apply,
        smul_eq_mul, v]
      ring
    rw [heq]
    exact C.sub_mem hvD (C.smul_mem c hv)

/-- **Proposition `prop:diag-split-test`** (`main.tex:1098-1112`):
A CSS code `Q` is splitting if and only if there exists a diagonal matrix `D = Matrix.diagonal d`
with entries not all equal preserving both `Q.xStabilizer` and `Q.zStabilizer`. -/
theorem isSplittingCSS_iff_exists_nonscalar_diag (Q : CSSCode F mX mZ ι) :
    IsSplittingCSS Q ↔
      ∃ d : ι → F, (∃ i j : ι, d i ≠ d j) ∧
        PreservesUnderDiag Q.xStabilizer d ∧ PreservesUnderDiag Q.zStabilizer d := by
  classical
  constructor
  · rintro ⟨h, ⟨i₀, hi₀⟩, hnu, hs⟩
    have hcompl : ∃ j₀ : ι, j₀ ∉ h := by
      by_contra hall; push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j₀, hj₀⟩ := hcompl
    refine ⟨fun i ↦ if i ∈ h then 1 else 0, ⟨i₀, j₀, by simp [hi₀, hj₀]⟩, ?_, ?_⟩
    · intro a ha
      rw [← restrictVec_eq_vecMul_diagonal]
      exact hs.1 a ha
    · intro b hb
      rw [← restrictVec_eq_vecMul_diagonal]
      exact hs.2 b hb
  · rintro ⟨d, ⟨i₀, j₀, hne⟩, hDX, hDZ⟩
    let U : Finset ι := Finset.univ.filter fun i ↦ d i = d i₀
    have hUne : U.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hUnu : U ≠ Finset.univ := by
      intro heq
      have hj : j₀ ∈ U := by rw [heq]; exact Finset.mem_univ _
      exact hne (Finset.mem_filter.mp hj).2.symm
    let S : Finset F := (Finset.univ.filter fun i ↦ d i ≠ d i₀).image d
    have hdenom_ne : (∏ c ∈ S, (d i₀ - c)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact sub_ne_zero.mpr (Finset.mem_filter.mp hj).2.symm
    have hproj : ∀ (C : LinearCode F ι), PreservesUnderDiag C d → LinearCodeSplitsOn C U := by
      intro C hDC a ha
      have hmem := C.smul_mem (∏ c ∈ S, (d i₀ - c))⁻¹ (preservesUnderDiag_prod_sub hDC S a ha)
      have heq : (∏ c ∈ S, (d i₀ - c))⁻¹ • (fun i ↦ (∏ c ∈ S, (d i - c)) * a i) =
          restrictVec U a := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, restrictVec_apply]
        by_cases hi : i ∈ U
        · have hdi : d i = d i₀ := (Finset.mem_filter.mp hi).2
          simp only [hi, ↓reduceIte, hdi, ← mul_assoc, inv_mul_cancel₀ hdenom_ne, one_mul]
        · have hdi : d i ≠ d i₀ := fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          have hmemS : d i ∈ S :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩, rfl⟩
          have hzero : ∏ c ∈ S, (d i - c) = 0 :=
            Finset.prod_eq_zero hmemS (sub_self (d i))
          simp [hi, hzero]
      rwa [heq] at hmem
    exact ⟨U, hUne, hUnu, hproj Q.xStabilizer hDX, hproj Q.zStabilizer hDZ⟩

/-- **Algorithm 1 (`Split testing`, `main.tex:1133-1153`) solution space**:
diagonal vectors `d : ι → F` solving the decoupled linear system
`G_A * diagonal d * H_Aᵀ = 0 ∧ G_B * diagonal d * H_Bᵀ = 0`. -/
@[expose] def splitTestSolutionSpace {rA cA rB cB : Type*}
    (G_A : Matrix rA ι F) (H_A : Matrix cA ι F)
    (G_B : Matrix rB ι F) (H_B : Matrix cB ι F) : Submodule F (ι → F) where
  carrier := {d | G_A * Matrix.diagonal d * H_Aᵀ = 0 ∧ G_B * Matrix.diagonal d * H_Bᵀ = 0}
  add_mem' := fun {d₁ d₂} h₁ h₂ ↦ by
    change G_A * Matrix.diagonal (d₁ + d₂) * H_Aᵀ = 0 ∧ G_B * Matrix.diagonal (d₁ + d₂) * H_Bᵀ = 0
    have hdiag : Matrix.diagonal (d₁ + d₂) = Matrix.diagonal d₁ + Matrix.diagonal d₂ := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      h₁.1, h₂.1, h₁.2, h₂.2]
    simp
  zero_mem' := by
    change G_A * Matrix.diagonal 0 * H_Aᵀ = 0 ∧ G_B * Matrix.diagonal 0 * H_Bᵀ = 0
    simp
  smul_mem' := fun c {d} hd ↦ by
    change G_A * Matrix.diagonal (c • d) * H_Aᵀ = 0 ∧ G_B * Matrix.diagonal (c • d) * H_Bᵀ = 0
    have hdiag : Matrix.diagonal (c • d) = c • Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hd.1, hd.2]
    simp

private lemma mem_splitTest_iff_preserves {r c : Type*} [Fintype r]
    {C : LinearCode F ι} {G : Matrix r ι F} {H : Matrix c ι F}
    (hG : C.IsGeneratorMatrix G) (hH : C.IsParityCheckMatrix H) (d : ι → F) :
    G * Matrix.diagonal d * Hᵀ = 0 ↔ PreservesUnderDiag C d := by
  have hiff : ∀ a : ι → F, a ∈ C ↔ H *ᵥ a = 0 := LinearCode.isParityCheckMatrix_iff_mem.mp hH
  constructor
  · intro hmat a ha
    obtain ⟨u, rfl⟩ := (LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 a ha
    rw [hiff]
    ext j
    have hcalc : (H *ᵥ (u ᵥ* G ᵥ* Matrix.diagonal d)) j =
        (u ᵥ* (G * Matrix.diagonal d * Hᵀ)) j := by
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply]
      calc
        ∑ i : ι, H j i * (∑ k : ι, (∑ r' : r, u r' * G r' k) * if k = i then d k else 0)
            = ∑ i : ι, H j i * ((∑ r' : r, u r' * G r' i) * d i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp
        _ = ∑ r' : r, u r' * ∑ i : ι, (∑ k : ι, G r' k * if k = i then d k else 0) * H j i := by
              have hinner : ∀ (r' : r) (i : ι),
                  (∑ k : ι, G r' k * if k = i then d k else 0) = G r' i * d i := fun r' i ↦ by
                simp
              simp_rw [hinner, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    rw [hcalc, hmat, Matrix.vecMul_zero, Pi.zero_apply]
  · intro hpres
    ext i j
    have hrow : G.row i ∈ C := by
      rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG]
      exact Matrix.row_mem_generatedBy G i
    have h0 := congrFun ((hiff _).mp (hpres _ hrow)) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.row_apply, Pi.zero_apply] at h0 ⊢
    have hsum : (∑ k : ι, (∑ x : ι, G i x * if x = k then d x else 0) * H j k) =
        ∑ k : ι, H j k * ∑ x : ι, G i x * if x = k then d x else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    exact h0

/-- **Algorithm 1 (`Split testing`) correctness** (`main.tex:1133-1153`):
For a CSS code `Q` on a nonempty set of physical qudits with generator/parity-check matrices
`(G_A, H_A)` of `Q.xStabilizer` and `(G_B, H_B)` of `Q.zStabilizer`, the dimension of
`splitTestSolutionSpace G_A H_A G_B H_B` exceeds `1` if and only if `Q` splits. -/
theorem finrank_splitTestSolutionSpace_gt_one_iff [Nonempty ι] {rA cA rB cB : Type*}
    [Fintype rA] [Fintype rB]
    (Q : CSSCode F mX mZ ι)
    {G_A : Matrix rA ι F} {H_A : Matrix cA ι F} {G_B : Matrix rB ι F} {H_B : Matrix cB ι F}
    (hGA : Q.xStabilizer.IsGeneratorMatrix G_A) (hHA : Q.xStabilizer.IsParityCheckMatrix H_A)
    (hGB : Q.zStabilizer.IsGeneratorMatrix G_B) (hHB : Q.zStabilizer.IsParityCheckMatrix H_B) :
    1 < Module.finrank F (splitTestSolutionSpace G_A H_A G_B H_B) ↔ IsSplittingCSS Q := by
  let S := splitTestSolutionSpace G_A H_A G_B H_B
  let constSub : Submodule F (ι → F) := F ∙ (fun _ : ι ↦ (1 : F))
  have hconst_le : constSub ≤ S := by
    rw [Submodule.span_singleton_le_iff_mem]
    change G_A * Matrix.diagonal (fun _ ↦ 1) * H_Aᵀ = 0 ∧
      G_B * Matrix.diagonal (fun _ ↦ 1) * H_Bᵀ = 0
    rw [mem_splitTest_iff_preserves hGA hHA, mem_splitTest_iff_preserves hGB hHB]
    exact ⟨fun a ha ↦ by simpa [Matrix.vecMul_diagonal] using ha,
      fun b hb ↦ by simpa [Matrix.vecMul_diagonal] using hb⟩
  have hne1 : (fun _ : ι ↦ (1 : F)) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro h; have := congrFun h i₀; exact one_ne_zero this
  have hconst_dim : Module.finrank F constSub = 1 := finrank_span_singleton hne1
  rw [isSplittingCSS_iff_exists_nonscalar_diag]
  constructor
  · intro hgt
    change 1 < Module.finrank F S at hgt
    have hlt : constSub < S := lt_of_le_of_ne hconst_le (fun heq ↦ by
      rw [← heq, hconst_dim] at hgt; omega)
    obtain ⟨d, hdS, hdNot⟩ := IsConcreteLE.exists_of_lt hlt
    have hnonconst : ∃ i j : ι, d i ≠ d j := by
      by_contra hall; push Not at hall
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      apply hdNot
      rw [Submodule.mem_span_singleton]
      exact ⟨d i₀, by ext j; simp [hall j i₀]⟩
    have hpres : PreservesUnderDiag Q.xStabilizer d ∧ PreservesUnderDiag Q.zStabilizer d :=
      ⟨(mem_splitTest_iff_preserves hGA hHA d).mp hdS.1,
       (mem_splitTest_iff_preserves hGB hHB d).mp hdS.2⟩
    exact ⟨d, hnonconst, hpres.1, hpres.2⟩
  · rintro ⟨d, ⟨i, j, hij⟩, hDX, hDZ⟩
    have hdS : d ∈ S :=
      ⟨(mem_splitTest_iff_preserves hGA hHA d).mpr hDX,
       (mem_splitTest_iff_preserves hGB hHB d).mpr hDZ⟩
    have hdNot : d ∉ constSub := by
      intro hmem
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, rfl⟩ := hmem
      exact hij rfl
    have hlt : constSub < S := lt_of_le_of_ne hconst_le (fun heq ↦ hdNot (heq ▸ hdS))
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    change 1 < Module.finrank F S
    omega

/-- **Counterexample to the literal summed equation of Section 6.1** (`main.tex:1120-1129`):
Over `ZMod 2`, for the self-dual non-splitting Steane `⟦7, 1, 3⟧` CSS code (`G_A = G_B`,
`H_A = H_B`), the literal block-row equation `G_A * D * H_Aᵀ + G_B * D * H_Bᵀ = 0` vanishes
identically for *every* diagonal matrix `D`, yielding solution-space dimension `7 > 1` even though
`steaneCSSCode` does not split. -/
theorem counterexample_summed_split_equation_steane :
    IsNonSplittingCSS steaneCSSCode ∧
    ∀ d : Fin 7 → ZMod 2,
      steaneParityCheck * Matrix.diagonal d * steaneParityCheckᵀ +
        steaneParityCheck * Matrix.diagonal d * steaneParityCheckᵀ = 0 := by
  refine ⟨?_, fun d ↦ by ext i j; simp [CharTwo.add_self_eq_zero]⟩
  rw [isNonSplittingCSS_iff]
  intro h ⟨hX, _⟩
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne.1
  have hcompl : ∃ j₀ : Fin 7, j₀ ∉ h := by
    by_contra hall; push Not at hall
    exact hne.2 (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hcompl
  have hmem : ∀ c : Fin 3 → ZMod 2, c ᵥ* steaneParityCheck ∈ steaneCSSCode.xStabilizer :=
    fun c ↦ steaneCSSCode.mem_xStabilizer_iff.mpr ⟨c, rfl⟩
  have hwt0 : ∀ c : Fin 3 → ZMod 2,
      c ᵥ* steaneParityCheck = 0 ∨ hammingNorm (c ᵥ* steaneParityCheck) = 4 := by
    decide
  have hwt : ∀ v ∈ steaneCSSCode.xStabilizer, v = 0 ∨ hammingNorm v = 4 := by
    intro v hv
    obtain ⟨c, rfl⟩ := steaneCSSCode.mem_xStabilizer_iff.mp hv
    exact hwt0 c
  have hexAll : ∀ a b : Fin 7, a ≠ b →
      ∃ c : Fin 3 → ZMod 2,
        (c ᵥ* steaneParityCheck) a = 1 ∧ (c ᵥ* steaneParityCheck) b = 0 := by
    decide
  have hneij : i₀ ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hi₀)
  obtain ⟨c, hc1, _⟩ := hexAll i₀ j₀ hneij
  have hres := hX _ (hmem c)
  rcases hwt _ hres with hzero | hwt4
  · have := congrFun hzero i₀
    simp [hi₀, hc1] at this
  · have hcard_ge4 : 4 ≤ h.card := by
      have hsubh : (Finset.univ.filter fun k ↦
          restrictVec h (c ᵥ* steaneParityCheck) k ≠ 0) ⊆ h := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictVec_apply] at hk
        by_contra hkh; simp [hkh] at hk
      have := Finset.card_le_card hsubh
      rw [← hammingNorm, hwt4] at this; exact this
    obtain ⟨c', hc'1, _⟩ := hexAll j₀ i₀ hneij.symm
    have hres' := hX.compl _ (hmem c')
    rcases hwt _ hres' with hzero' | hwt4'
    · have := congrFun hzero' j₀
      have hjc : j₀ ∈ hᶜ := by simpa using hj₀
      simp [hjc, hc'1] at this
    · have hcard_c_ge4 : 4 ≤ hᶜ.card := by
        have hsubhc : (Finset.univ.filter fun k ↦
            restrictVec hᶜ (c' ᵥ* steaneParityCheck) k ≠ 0) ⊆ hᶜ := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictVec_apply] at hk
          by_contra hkh; simp [hkh] at hk
        have := Finset.card_le_card hsubhc
        rw [← hammingNorm, hwt4'] at this; exact this
      have hsum := Finset.card_add_card_compl h
      simp only [Fintype.card_fin] at hsum
      omega

end DiagonalSplitTest

/-! ### 2. RREF, Tanner Graph, and Algorithms 2–4 (`Common Block Diagonalization`, Section 6.2) -/

section PivotedRREF

variable {F ι : Type*} [Field F]

/-- A matrix `M : Matrix r ι F` is in *pivoted reduced row form* (RREF up to column order) if there
exists an injection `p : r ↪ ι` of pivot columns such that `M i (p j) = δ_{i, j}`. -/
@[expose] def IsPivotedRREF {r : Type*} [DecidableEq r] (M : Matrix r ι F) : Prop :=
  ∃ p : r ↪ ι, ∀ i j : r, M i (p j) = if i = j then 1 else 0

/-- Every linear code `C : LinearCode F ι` admits a full-row-rank generator matrix in pivoted RREF
of size `finrank F C × ι`. -/
theorem exists_pivotedRREF_generator [Finite ι] (C : LinearCode F ι) :
    ∃ M : Matrix (Fin (Module.finrank F C)) ι F, C.IsGeneratorMatrix M ∧ IsPivotedRREF M := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨G, hG, _⟩ := C.exists_isGeneratorMatrix
  have hG_eq : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  let r := Module.finrank F C
  have hrank : G.rank = r := by
    rw [← Matrix.finrank_generatedBy, hG_eq]
  have hspan_cols : Submodule.span F (Set.range G.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrange : LinearMap.range G.mulVecLin = Submodule.span F (Set.range G.col) := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨w, rfl⟩
        have heq : G *ᵥ w = ∑ j : ι, w j • G.col j := by
          ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [heq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · intro hv
        refine Submodule.span_induction ?_ ⟨0, Matrix.mulVec_zero G⟩ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          refine ⟨Pi.single j 1, ?_⟩
          ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
          exact ⟨w₁ + w₂, Matrix.mulVec_add G w₁ w₂⟩
        · rintro c _ _ ⟨w, rfl⟩
          exact ⟨c • w, Matrix.mulVec_smul G c w⟩
    rw [← hrange]
    change G.rank = Module.finrank F (Fin r → F)
    rw [hrank, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range G.col)
  rw [hspan_cols] at hs_span
  have hfin_s : s.Finite := Set.Finite.subset (Set.finite_range G.col) hs_sub
  have : Fintype s := hfin_s.fintype
  have hs_card : Fintype.card s = r := by
    have hfin := finrank_span_set_eq_card (R := F) (s := s) hs_li
    rw [hs_span, finrank_top, Module.finrank_fin_fun] at hfin
    simpa [Set.toFinset_card] using hfin.symm
  let es : Fin r ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  have hcol_ex : ∀ i : Fin r, ∃ j : ι, G.col j = (es i).1 := fun i ↦ hs_sub (es i).2
  choose p hp using hcol_ex
  have hp_inj : Function.Injective p := fun i₁ i₂ hpeq ↦ by
    apply es.injective
    exact Subtype.ext (by rw [← hp i₁, ← hp i₂, hpeq])
  let pemb : Fin r ↪ ι := ⟨p, hp_inj⟩
  let B : Matrix (Fin r) (Fin r) F := G.submatrix id pemb
  have hB_li : LinearIndependent F B.col := by
    have hBcol : B.col = (fun x : s ↦ (x : Fin r → F)) ∘ es := by
      ext i k; exact congrFun (hp i) k
    rw [hBcol]
    exact hs_li.comp es es.injective
  have hB_unit : IsUnit B.det := by
    obtain ⟨u, hu⟩ := Matrix.linearIndependent_col_iff_isUnit.mp hB_li
    refine isUnit_iff_exists_inv.mpr ⟨(↑(u⁻¹) : Matrix (Fin r) (Fin r) F).det, ?_⟩
    rw [← Matrix.det_mul, ← hu, Units.mul_inv, Matrix.det_one]
  let M : Matrix (Fin r) ι F := B⁻¹ * G
  refine ⟨M, ?_, ⟨pemb, fun i j ↦ ?_⟩⟩
  · rw [LinearCode.isGeneratorMatrix_def]
    have hgen : M.generatedBy = G.generatedBy := by
      apply le_antisymm
      · intro v hv
        obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
        exact Matrix.mem_generatedBy_iff.mpr ⟨a ᵥ* B⁻¹, by rw [Matrix.vecMul_vecMul]⟩
      · intro v hv
        obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
        refine Matrix.mem_generatedBy_iff.mpr ⟨a ᵥ* B, ?_⟩
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_unit,
          Matrix.one_mul]
    exact hgen.trans hG_eq
  · have hsub : M.submatrix id pemb = 1 := by
      have hmul : (B⁻¹ * G).submatrix id pemb = B⁻¹ * G.submatrix id pemb := by
        ext a b; simp [Matrix.mul_apply]
      rw [hmul, Matrix.nonsing_inv_mul B hB_unit]
    have := congrFun (congrFun hsub i) j
    simpa [Matrix.one_apply] using this

/-- **Algorithm 3 (`Tanner_Graph`, `main.tex:1196-1212`)**:
Bipartite Tanner graph between physical qudits `ι` (left vertices) and stabilizer rows `rX ⊕ rZ`
(right vertices) of a symplectic block matrix `diag(S_X, S_Z)`. -/
@[expose] def symplecticTannerGraph {rX rZ : Type*} (SX : Matrix rX ι F) (SZ : Matrix rZ ι F) :
    SimpleGraph (ι ⊕ (rX ⊕ rZ)) where
  Adj u v :=
    match u, v with
    | .inl j, .inr (.inl i) => SX i j ≠ 0
    | .inl j, .inr (.inr i) => SZ i j ≠ 0
    | .inr (.inl i), .inl j => SX i j ≠ 0
    | .inr (.inr i), .inl j => SZ i j ≠ 0
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl j => cases v with
      | inl _ => exact h
      | inr r => cases r <;> exact h
    | inr r => cases r with
      | inl i => cases v with
        | inl j => exact h
        | inr r' => cases r' <;> exact h
      | inr i => cases v with
        | inl j => exact h
        | inr r' => cases r' <;> exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl _ => exact h
    | inr r => cases r <;> exact h⟩

/-- Column (qubit) vertices belonging to a connected component `c` of a bipartite Tanner graph. -/
noncomputable def qubitBlockOf [Fintype ι] {ρ : Type*} (G : SimpleGraph (ι ⊕ ρ))
    (c : G.ConnectedComponent) : Finset ι := by
  classical
  exact Finset.univ.filter fun j : ι ↦ G.connectedComponentMk (.inl j) = c

/-- **Algorithm 4 (`Blocks_From_Connected_Components`, `main.tex:1214-1232`)**:
The set of nonempty qubit blocks induced by the connected components of the Tanner graph `G`. -/
noncomputable def blocksFromConnectedComponents [Fintype ι] [DecidableEq ι] {ρ : Type*}
    (G : SimpleGraph (ι ⊕ ρ)) : Finset (Finset ι) :=
  Finset.univ.image fun j : ι ↦ qubitBlockOf G (G.connectedComponentMk (.inl j))

theorem mem_qubitBlockOf_iff [Fintype ι] {ρ : Type*} (G : SimpleGraph (ι ⊕ ρ))
    (c : G.ConnectedComponent) (j : ι) :
    j ∈ qubitBlockOf G c ↔ G.connectedComponentMk (.inl j) = c := by
  classical
  simp [qubitBlockOf]

private lemma pivoted_row_supported_on_split [DecidableEq ι] {r : Type*} [Fintype r] [DecidableEq r]
    {C : LinearCode F ι} {M : Matrix r ι F}
    (hgen : C.IsGeneratorMatrix M) (hrref : IsPivotedRREF M)
    {h : Finset ι} (hs : LinearCodeSplitsOn C h) (i : r) :
    (∀ j : ι, M i j ≠ 0 → j ∈ h) ∨ (∀ j : ι, M i j ≠ 0 → j ∉ h) := by
  have hgen_eq : M.generatedBy = C := (LinearCode.isGeneratorMatrix_def C M).mp hgen
  obtain ⟨p, hp⟩ := hrref
  have hrow_mem : M.row i ∈ C := by
    rw [← hgen_eq]; exact Matrix.row_mem_generatedBy M i
  have hres_mem : restrictVec h (M.row i) ∈ C := hs _ hrow_mem
  rw [← hgen_eq, Matrix.mem_generatedBy_iff] at hres_mem
  obtain ⟨c, hc⟩ := hres_mem
  have hc_eval : ∀ k : r, c k = if k = i ∧ p i ∈ h then 1 else 0 := by
    intro k
    have hpk := congrFun hc (p k)
    have hL : (c ᵥ* M) (p k) = c k := by
      simp [Matrix.vecMul, dotProduct, hp]
    rw [hL, restrictVec_apply, Matrix.row_apply, hp i k] at hpk
    by_cases hki : k = i
    · subst hki
      by_cases hpih : p k ∈ h <;> simpa [hpih] using hpk
    · have hik : i ≠ k := Ne.symm hki
      simpa [hki, hik] using hpk
  by_cases hpi : p i ∈ h
  · left
    have heq : restrictVec h (M.row i) = M.row i := by
      rw [← hc]
      ext j
      simp [Matrix.vecMul, dotProduct, hc_eval, hpi]
    intro j hj
    by_contra hnj
    have h0 := congrFun heq j
    simp only [restrictVec_apply, hnj, ↓reduceIte, Matrix.row_apply] at h0
    exact hj h0.symm
  · right
    have heq : restrictVec h (M.row i) = 0 := by
      rw [← hc]
      ext j
      simp [Matrix.vecMul, dotProduct, hc_eval, hpi]
    intro j hj hmem
    have h0 := congrFun heq j
    simp only [restrictVec_apply, hmem, ↓reduceIte, Matrix.row_apply, Pi.zero_apply] at h0
    exact hj h0

private lemma rank_submatrix_equiv_cols {m α β : Type*} [Finite m] [Fintype α] [Fintype β]
    (M : Matrix m β F) (e : α ≃ β) : (M.submatrix id e).rank = M.rank := by
  have := Fintype.ofFinite m
  rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy,
    Matrix.generatedBy_submatrix_equiv]
  exact (Submodule.equivMapOfInjective _
    (LinearEquiv.funCongrLeft F F e).injective _).symm.finrank_eq

end PivotedRREF

section CommonBlockDiagonalization

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype mX] [Fintype mZ]

/-- **Algorithm 2 (`Common Block Diagonalization`) exact characterization** (`main.tex:1177-1232`):
Given pivoted RREF generators `SX, SZ` of `Q.xStabilizer` and `Q.zStabilizer`, a subset
`h : Finset ι` splits `Q` if and only if `h` is a union of qubit blocks of the connected
components of `symplecticTannerGraph SX SZ`. -/
theorem cssCodeSplitsOn_iff_union_tanner_blocks {rX rZ : Type*} [Fintype rX] [Fintype rZ]
    [DecidableEq rX] [DecidableEq rZ] (Q : CSSCode F mX mZ ι)
    {SX : Matrix rX ι F} {SZ : Matrix rZ ι F}
    (hGX : Q.xStabilizer.IsGeneratorMatrix SX) (hRX : IsPivotedRREF SX)
    (hGZ : Q.zStabilizer.IsGeneratorMatrix SZ) (hRZ : IsPivotedRREF SZ)
    (h : Finset ι) :
    CSSCodeSplitsOn Q h ↔
      ∀ b ∈ blocksFromConnectedComponents (symplecticTannerGraph SX SZ),
        b ⊆ h ∨ Disjoint b h := by
  classical
  have hGX_eq : SX.generatedBy = Q.xStabilizer := (LinearCode.isGeneratorMatrix_def _ _).mp hGX
  have hGZ_eq : SZ.generatedBy = Q.zStabilizer := (LinearCode.isGeneratorMatrix_def _ _).mp hGZ
  let G := symplecticTannerGraph SX SZ
  constructor
  · intro ⟨hsX, hsZ⟩ b hb
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hreach_same : ∀ j₁ j₂ : ι, G.Reachable (.inl j₁) (.inl j₂) → (j₁ ∈ h ↔ j₂ ∈ h) := by
      intro j₁ j₂ hr
      obtain ⟨w⟩ := hr
      let side : (ι ⊕ (rX ⊕ rZ)) → Prop := fun u ↦
        match u with
        | .inl j => j ∈ h
        | .inr (.inl i) => ∀ j : ι, SX i j ≠ 0 → j ∈ h
        | .inr (.inr i) => ∀ j : ι, SZ i j ≠ 0 → j ∈ h
      have hedge : ∀ u v, G.Adj u v → (side u ↔ side v) := by
        intro u v huv
        cases u with
        | inl j =>
          cases v with
          | inl _ => exact False.elim huv
          | inr r =>
            cases r with
            | inl i =>
              change SX i j ≠ 0 at huv
              rcases pivoted_row_supported_on_split hGX hRX hsX i with hall | hnone
              · exact ⟨fun _ ↦ hall, fun _ ↦ hall j huv⟩
              · exact ⟨fun hj ↦ absurd hj (hnone j huv), fun hall ↦ hall j huv⟩
            | inr i =>
              change SZ i j ≠ 0 at huv
              rcases pivoted_row_supported_on_split hGZ hRZ hsZ i with hall | hnone
              · exact ⟨fun _ ↦ hall, fun _ ↦ hall j huv⟩
              · exact ⟨fun hj ↦ absurd hj (hnone j huv), fun hall ↦ hall j huv⟩
        | inr r =>
          cases r with
          | inl i =>
            cases v with
            | inl j =>
              change SX i j ≠ 0 at huv
              rcases pivoted_row_supported_on_split hGX hRX hsX i with hall | hnone
              · exact ⟨fun _ ↦ hall j huv, fun _ ↦ hall⟩
              · exact ⟨fun hall ↦ hall j huv, fun hj ↦ absurd hj (hnone j huv)⟩
            | inr _ => exact False.elim huv
          | inr i =>
            cases v with
            | inl j =>
              change SZ i j ≠ 0 at huv
              rcases pivoted_row_supported_on_split hGZ hRZ hsZ i with hall | hnone
              · exact ⟨fun _ ↦ hall j huv, fun _ ↦ hall⟩
              · exact ⟨fun hall ↦ hall j huv, fun hj ↦ absurd hj (hnone j huv)⟩
            | inr _ => exact False.elim huv
      have hwalk : ∀ {u v}, G.Walk u v → (side u ↔ side v) := by
        intro u v p
        induction p with
        | nil => rfl
        | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
      exact hwalk w
    by_cases hj₀ : j₀ ∈ h
    · left
      intro j hj
      have hcc : G.connectedComponentMk (.inl j) = G.connectedComponentMk (.inl j₀) :=
        (mem_qubitBlockOf_iff G _ j).mp hj
      have hr : G.Reachable (.inl j) (.inl j₀) :=
        SimpleGraph.ConnectedComponent.exact hcc
      exact (hreach_same j j₀ hr).mpr hj₀
    · right
      rw [Finset.disjoint_left]
      intro j hj hmem
      have hcc : G.connectedComponentMk (.inl j) = G.connectedComponentMk (.inl j₀) :=
        (mem_qubitBlockOf_iff G _ j).mp hj
      have hr : G.Reachable (.inl j) (.inl j₀) :=
        SimpleGraph.ConnectedComponent.exact hcc
      exact hj₀ ((hreach_same j j₀ hr).mp hmem)
  · intro hall
    have hsame_comp : ∀ j₁ j₂ : ι,
        G.connectedComponentMk (.inl j₁) = G.connectedComponentMk (.inl j₂) →
        (j₁ ∈ h ↔ j₂ ∈ h) := by
      intro j₁ j₂ hcc
      let b := qubitBlockOf G (G.connectedComponentMk (.inl j₁))
      have hb : b ∈ blocksFromConnectedComponents G :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
      have hj₁ : j₁ ∈ b := (mem_qubitBlockOf_iff G _ j₁).mpr rfl
      have hj₂ : j₂ ∈ b := (mem_qubitBlockOf_iff G _ j₂).mpr hcc.symm
      rcases hall b hb with hsub | hdisj
      · exact ⟨fun _ ↦ hsub hj₂, fun _ ↦ hsub hj₁⟩
      · exact ⟨fun h1 ↦ absurd h1 (Finset.disjoint_left.mp hdisj hj₁),
          fun h2 ↦ absurd h2 (Finset.disjoint_left.mp hdisj hj₂)⟩
    refine ⟨?_, ?_⟩
    · rw [← hGX_eq]
      refine generatedBy_splits_of_rows SX h fun i ↦ ?_
      by_cases hex : ∃ j₀ : ι, SX i j₀ ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hex
        by_cases hj₀h : j₀ ∈ h
        · left; ext j
          by_cases hj : SX i j ≠ 0
          · have hr : G.Reachable (.inl j) (.inl j₀) :=
              (SimpleGraph.Adj.reachable (show G.Adj (.inl j) (.inr (.inl i)) from hj)).trans
                (SimpleGraph.Adj.reachable (show G.Adj (.inr (.inl i)) (.inl j₀) from hj₀))
            have hjh : j ∈ h := (hsame_comp j j₀ (SimpleGraph.ConnectedComponent.sound hr)).mpr hj₀h
            simp [hjh]
          · push Not at hj; simp [hj]
        · right; ext j
          by_cases hj : SX i j ≠ 0
          · have hr : G.Reachable (.inl j) (.inl j₀) :=
              (SimpleGraph.Adj.reachable (show G.Adj (.inl j) (.inr (.inl i)) from hj)).trans
                (SimpleGraph.Adj.reachable (show G.Adj (.inr (.inl i)) (.inl j₀) from hj₀))
            have hjnh : j ∉ h := fun hm ↦
              hj₀h ((hsame_comp j j₀ (SimpleGraph.ConnectedComponent.sound hr)).mp hm)
            simp [hjnh]
          · push Not at hj; simp [hj]
      · push Not at hex; right; ext j; simp [hex j]
    · rw [← hGZ_eq]
      refine generatedBy_splits_of_rows SZ h fun i ↦ ?_
      by_cases hex : ∃ j₀ : ι, SZ i j₀ ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hex
        by_cases hj₀h : j₀ ∈ h
        · left; ext j
          by_cases hj : SZ i j ≠ 0
          · have hr : G.Reachable (.inl j) (.inl j₀) :=
              (SimpleGraph.Adj.reachable (show G.Adj (.inl j) (.inr (.inr i)) from hj)).trans
                (SimpleGraph.Adj.reachable (show G.Adj (.inr (.inr i)) (.inl j₀) from hj₀))
            have hjh : j ∈ h := (hsame_comp j j₀ (SimpleGraph.ConnectedComponent.sound hr)).mpr hj₀h
            simp [hjh]
          · push Not at hj; simp [hj]
        · right; ext j
          by_cases hj : SZ i j ≠ 0
          · have hr : G.Reachable (.inl j) (.inl j₀) :=
              (SimpleGraph.Adj.reachable (show G.Adj (.inl j) (.inr (.inr i)) from hj)).trans
                (SimpleGraph.Adj.reachable (show G.Adj (.inr (.inr i)) (.inl j₀) from hj₀))
            have hjnh : j ∉ h := fun hm ↦
              hj₀h ((hsame_comp j j₀ (SimpleGraph.ConnectedComponent.sound hr)).mp hm)
            simp [hjnh]
          · push Not at hj; simp [hj]
      · push Not at hex; right; ext j; simp [hex j]

/-- **Algorithm 2 split-detection corollary**: `Q` splits iff `blocksFromConnectedComponents`
returns more than `1` qubit block. -/
theorem isSplittingCSS_iff_one_lt_card_tanner_blocks {rX rZ : Type*} [Fintype rX] [Fintype rZ]
    [DecidableEq rX] [DecidableEq rZ] (Q : CSSCode F mX mZ ι)
    {SX : Matrix rX ι F} {SZ : Matrix rZ ι F}
    (hGX : Q.xStabilizer.IsGeneratorMatrix SX) (hRX : IsPivotedRREF SX)
    (hGZ : Q.zStabilizer.IsGeneratorMatrix SZ) (hRZ : IsPivotedRREF SZ) :
    IsSplittingCSS Q ↔
      1 < (blocksFromConnectedComponents (symplecticTannerGraph SX SZ)).card := by
  classical
  let G := symplecticTannerGraph SX SZ
  let blocks := blocksFromConnectedComponents G
  have hmem_ne : ∀ b ∈ blocks, b.Nonempty := by
    intro b hb; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨j, (mem_qubitBlockOf_iff G _ j).mpr rfl⟩
  have hdisj_b : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hb₂
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have h1 := (mem_qubitBlockOf_iff G _ j).mp hj₁
    have h2 := (mem_qubitBlockOf_iff G _ j).mp hj₂
    exact hne (by rw [← h1, h2])
  constructor
  · rintro ⟨h, ⟨j₁, hj₁⟩, hnu, hs⟩
    have hcompl : ∃ j₂ : ι, j₂ ∉ h := by
      by_contra hall; push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j₂, hj₂⟩ := hcompl
    let b₁ := qubitBlockOf G (G.connectedComponentMk (.inl j₁))
    let b₂ := qubitBlockOf G (G.connectedComponentMk (.inl j₂))
    have hb₁ : b₁ ∈ blocks := Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
    have hb₂ : b₂ ∈ blocks := Finset.mem_image_of_mem _ (Finset.mem_univ j₂)
    have hne : b₁ ≠ b₂ := by
      intro heq
      have hcond := (cssCodeSplitsOn_iff_union_tanner_blocks Q hGX hRX hGZ hRZ h).mp hs b₁ hb₁
      have hj₁b : j₁ ∈ b₁ := (mem_qubitBlockOf_iff G _ j₁).mpr rfl
      have hj₂b : j₂ ∈ b₁ := by rw [heq]; exact (mem_qubitBlockOf_iff G _ j₂).mpr rfl
      rcases hcond with hsub | hdisj
      · exact hj₂ (hsub hj₂b)
      · exact Finset.disjoint_left.mp hdisj hj₁b hj₁
    exact Finset.one_lt_card.mpr ⟨b₁, hb₁, b₂, hb₂, hne⟩
  · intro hgt
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hgt
    have hsplit : CSSCodeSplitsOn Q b₁ := by
      rw [cssCodeSplitsOn_iff_union_tanner_blocks Q hGX hRX hGZ hRZ b₁]
      intro b hb
      by_cases hbb : b = b₁
      · left; rw [hbb]
      · right; exact hdisj_b b hb b₁ hb₁ hbb
    have hnu : b₁ ≠ Finset.univ := by
      intro heq
      obtain ⟨j₂, hj₂⟩ := hmem_ne b₂ hb₂
      have hmem : j₂ ∈ b₁ := by rw [heq]; exact Finset.mem_univ _
      exact Finset.disjoint_left.mp (hdisj_b b₁ hb₁ b₂ hb₂ hne) hmem hj₂
    exact ⟨b₁, hmem_ne b₁ hb₁, hnu, hsplit⟩

/-- Every qubit block returned by Algorithm 2 is a CSS split whose restricted subcode is
**non-splitting** (irreducible). -/
theorem isNonSplittingCSS_restrict_tanner_block {rX rZ : Type*} [Fintype rX] [Fintype rZ]
    [DecidableEq rX] [DecidableEq rZ] (Q : CSSCode F mX mZ ι)
    {SX : Matrix rX ι F} {SZ : Matrix rZ ι F}
    (hGX : Q.xStabilizer.IsGeneratorMatrix SX) (hRX : IsPivotedRREF SX)
    (hGZ : Q.zStabilizer.IsGeneratorMatrix SZ) (hRZ : IsPivotedRREF SZ)
    {b : Finset ι} (hb : b ∈ blocksFromConnectedComponents (symplecticTannerGraph SX SZ)) :
    ∃ hs : CSSCodeSplitsOn Q b, IsNonSplittingCSS (restrictCSSCode Q b hs) := by
  classical
  let G := symplecticTannerGraph SX SZ
  have hs : CSSCodeSplitsOn Q b := by
    rw [cssCodeSplitsOn_iff_union_tanner_blocks Q hGX hRX hGZ hRZ b]
    intro b' hb'
    by_cases heq : b' = b
    · left; rw [heq]
    · right
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact heq (by rw [← (mem_qubitBlockOf_iff G _ j).mp hj₁, (mem_qubitBlockOf_iff G _ j).mp hj₂])
  refine ⟨hs, ?_⟩
  rw [isNonSplittingCSS_iff]
  intro h₁ hs₁
  let h : Finset ι := h₁.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : h ⊆ b := by
    intro i hi; obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hi; exact x.2
  have hmem_h_iff : ∀ (i : ι) (hi : i ∈ b), (⟨i, hi⟩ : {i : ι // i ∈ b}) ∈ h₁ ↔ i ∈ h := by
    intro i hi
    refine ⟨fun hm ↦ Finset.mem_map.mpr ⟨⟨i, hi⟩, hm, rfl⟩, fun hm ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, hxm, hxe⟩ := Finset.mem_map.mp hm
    subst hxe
    exact hxm
  have hsplit_Q : CSSCodeSplitsOn Q h := by
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' : (fun j : {i : ι // i ∈ b} ↦ a j.1) ∈ (restrictCSSCode Q b hs).xStabilizer := by
        rw [mem_restrictCSSCode_xStabilizer_iff]
        have heq : extendByZero b (fun j : {i : ι // i ∈ b} ↦ a j.1) = restrictVec b a := by
          ext i; by_cases hi : i ∈ b <;> simp [hi]
        rw [heq]; exact hs.1 a ha
      have hres := hs₁.1 _ ha'
      rw [mem_restrictCSSCode_xStabilizer_iff] at hres
      have heq : extendByZero b (restrictVec h₁ fun j : {i : ι // i ∈ b} ↦ a j.1) =
          restrictVec h a := by
        ext i
        by_cases hi : i ∈ b
        · simp only [extendByZero_apply_mem b _ hi, restrictVec_apply]
          by_cases hmem : i ∈ h
          · simp [hmem, (hmem_h_iff i hi).mpr hmem]
          · simp [hmem, mt (hmem_h_iff i hi).mp hmem]
        · have hnh : i ∉ h := fun hm ↦ hi (hsub hm)
          simp [hi, hnh]
      rwa [heq] at hres
    · have ha' : (fun j : {i : ι // i ∈ b} ↦ a j.1) ∈ (restrictCSSCode Q b hs).zStabilizer := by
        rw [mem_restrictCSSCode_zStabilizer_iff]
        have heq : extendByZero b (fun j : {i : ι // i ∈ b} ↦ a j.1) = restrictVec b a := by
          ext i; by_cases hi : i ∈ b <;> simp [hi]
        rw [heq]; exact hs.2 a ha
      have hres := hs₁.2 _ ha'
      rw [mem_restrictCSSCode_zStabilizer_iff] at hres
      have heq : extendByZero b (restrictVec h₁ fun j : {i : ι // i ∈ b} ↦ a j.1) =
          restrictVec h a := by
        ext i
        by_cases hi : i ∈ b
        · simp only [extendByZero_apply_mem b _ hi, restrictVec_apply]
          by_cases hmem : i ∈ h
          · simp [hmem, (hmem_h_iff i hi).mpr hmem]
          · simp [hmem, mt (hmem_h_iff i hi).mp hmem]
        · have hnh : i ∉ h := fun hm ↦ hi (hsub hm)
          simp [hi, hnh]
      rwa [heq] at hres
  have hcond := (cssCodeSplitsOn_iff_union_tanner_blocks Q hGX hRX hGZ hRZ h).mp hsplit_Q b hb
  rcases hcond with hbsub | hbdisj
  · right
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x.1 ∈ h := hbsub x.2
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hx
    have : y = x := Subtype.ext hxy
    rwa [← this]
  · left
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact Finset.disjoint_left.mp hbdisj x.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Canonical decomposition of every CSS code `Q` into pairwise-disjoint nonempty non-splitting
CSS subcodes whose physical sizes and logical dimensions sum to those of `Q`. -/
theorem exists_irreducible_css_decomposition (Q : CSSCode F mX mZ ι) :
    ∃ (blocks : Finset (Finset ι)) (hs : ∀ b ∈ blocks, CSSCodeSplitsOn Q b),
      (∀ b ∈ blocks, b.Nonempty) ∧
      (∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint b₁ b₂) ∧
      (∀ i : ι, ∃ b ∈ blocks, i ∈ b) ∧
      (∀ (b : Finset ι) (hb : b ∈ blocks), IsNonSplittingCSS (restrictCSSCode Q b (hs b hb))) ∧
      (∑ b ∈ blocks, b.card = Fintype.card ι) ∧
      (∑ b ∈ blocks, (if hb : b ∈ blocks then (restrictCSSCode Q b (hs b hb)).logicalDim else 0) =
        Q.logicalDim) := by
  classical
  obtain ⟨SX, hGX, hRX⟩ := exists_pivotedRREF_generator Q.xStabilizer
  obtain ⟨SZ, hGZ, hRZ⟩ := exists_pivotedRREF_generator Q.zStabilizer
  let G := symplecticTannerGraph SX SZ
  let blocks := blocksFromConnectedComponents G
  have hmem_ne : ∀ b ∈ blocks, b.Nonempty := by
    intro b hb; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨j, (mem_qubitBlockOf_iff G _ j).mpr rfl⟩
  have hdisj : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁ ≠ b₂ → Disjoint b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hb₂
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne (by rw [← (mem_qubitBlockOf_iff G _ j).mp hj₁, (mem_qubitBlockOf_iff G _ j).mp hj₂])
  have hcov : ∀ i : ι, ∃ b ∈ blocks, i ∈ b := fun i ↦
    ⟨qubitBlockOf G (G.connectedComponentMk (.inl i)),
      Finset.mem_image_of_mem _ (Finset.mem_univ i),
      (mem_qubitBlockOf_iff G _ i).mpr rfl⟩
  have hs_all : ∀ b ∈ blocks, CSSCodeSplitsOn Q b := fun b hb ↦
    (isNonSplittingCSS_restrict_tanner_block Q hGX hRX hGZ hRZ hb).choose
  have hns_all : ∀ (b : Finset ι) (hb : b ∈ blocks),
      IsNonSplittingCSS (restrictCSSCode Q b (hs_all b hb)) := fun b hb ↦
    (isNonSplittingCSS_restrict_tanner_block Q hGX hRX hGZ hRZ hb).choose_spec
  have hcard_sum : ∑ b ∈ blocks, b.card = Fintype.card ι := by
    rw [← Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne ↦ hdisj b₁ hb₁ b₂ hb₂ hne)]
    have huniv : blocks.biUnion id = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact hcov i
    change (blocks.biUnion id).card = Fintype.card ι
    rw [huniv, Finset.card_univ]
  have hdim_union : ∀ T : Finset (Finset ι), T ⊆ blocks →
      ∀ hT : CSSCodeSplitsOn Q (T.biUnion id),
      (restrictCSSCode Q (T.biUnion id) hT).logicalDim =
        ∑ b ∈ T, if hb : b ∈ blocks then (restrictCSSCode Q b (hs_all b hb)).logicalDim else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ hT
      simp only [Finset.sum_empty]
      have hcard0 : ((∅ : Finset (Finset ι)).biUnion id).card = 0 := by simp
      rw [CSSCode.logicalDim_eq_card_sub_rank, Fintype.card_coe, hcard0]
      simp
    | @insert b T hbT ih =>
      intro hsub hU
      have hb_mem : b ∈ blocks := hsub (Finset.mem_insert_self b T)
      have hT_sub : T ⊆ blocks := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
      have hT_split : CSSCodeSplitsOn Q (T.biUnion id) := by
        rw [cssCodeSplitsOn_iff_union_tanner_blocks Q hGX hRX hGZ hRZ]
        intro b' hb'
        by_cases hmem : b' ∈ T
        · left; intro x hx; exact Finset.mem_biUnion.mpr ⟨b', hmem, hx⟩
        · right
          rw [Finset.disjoint_right]
          intro x hx hxb'
          obtain ⟨b'', hb'', hxb''⟩ := Finset.mem_biUnion.mp hx
          have hne : b' ≠ b'' := fun heq ↦ hmem (heq ▸ hb'')
          exact Finset.disjoint_left.mp (hdisj b' hb' b'' (hT_sub hb'') hne) hxb' hxb''
      have hdisj_bT : Disjoint b (T.biUnion id) := by
        rw [Finset.disjoint_right]
        intro x hx hxb
        obtain ⟨b', hb', hxb'⟩ := Finset.mem_biUnion.mp hx
        have hne : b ≠ b' := fun heq ↦ hbT (heq ▸ hb')
        exact Finset.disjoint_left.mp (hdisj b hb_mem b' (hT_sub hb') hne) hxb hxb'
      let U := (insert b T).biUnion id
      have hU_eq : U = b ∪ T.biUnion id := by simp [U]
      let h₁ : Finset {i : ι // i ∈ U} := Finset.univ.filter fun x ↦ x.1 ∈ b
      have hs₁ : CSSCodeSplitsOn (restrictCSSCode Q U hU) h₁ := by
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · rw [mem_restrictCSSCode_xStabilizer_iff] at ha ⊢
          have heq : extendByZero U (restrictVec h₁ a) = restrictVec b (extendByZero U a) := by
            ext i; by_cases hi : i ∈ U
            · by_cases hib : i ∈ b <;> simp [h₁, hi, hib]
            · have hib : i ∉ b := fun hm ↦ hi (by rw [hU_eq]; exact Finset.mem_union_left _ hm)
              simp [hi, hib]
          rw [heq]; exact (hs_all b hb_mem).1 _ ha
        · rw [mem_restrictCSSCode_zStabilizer_iff] at ha ⊢
          have heq : extendByZero U (restrictVec h₁ a) = restrictVec b (extendByZero U a) := by
            ext i; by_cases hi : i ∈ U
            · by_cases hib : i ∈ b <;> simp [h₁, hi, hib]
            · have hib : i ∉ b := fun hm ↦ hi (by rw [hU_eq]; exact Finset.mem_union_left _ hm)
              simp [hi, hib]
          rw [heq]; exact (hs_all b hb_mem).2 _ ha
      have hdim_add := logicalDim_split (restrictCSSCode Q U hU) h₁ hs₁
      have hdim_left : (restrictCSSCode (restrictCSSCode Q U hU) h₁ hs₁).logicalDim =
          (restrictCSSCode Q b (hs_all b hb_mem)).logicalDim := by
        let e₁ : {x : {i : ι // i ∈ U} // x ∈ h₁} ≃ {i : ι // i ∈ b} :=
          { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun y ↦ ⟨⟨y.1, by rw [hU_eq]; exact Finset.mem_union_left _ y.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hXeq : (restrictCSSCode (restrictCSSCode Q U hU) h₁ hs₁).hX =
            (restrictCSSCode Q b (hs_all b hb_mem)).hX.submatrix id e₁ := rfl
        have hZeq : (restrictCSSCode (restrictCSSCode Q U hU) h₁ hs₁).hZ =
            (restrictCSSCode Q b (hs_all b hb_mem)).hZ.submatrix id e₁ := rfl
        rw [CSSCode.logicalDim_eq_card_sub_rank, CSSCode.logicalDim_eq_card_sub_rank,
          Fintype.card_congr e₁, hXeq, hZeq,
          rank_submatrix_equiv_cols _ e₁, rank_submatrix_equiv_cols _ e₁]
      have hdim_right : (restrictCSSCode (restrictCSSCode Q U hU) h₁ᶜ hs₁.compl).logicalDim =
          (restrictCSSCode Q (T.biUnion id) hT_split).logicalDim := by
        let e₂ : {x : {i : ι // i ∈ U} // x ∈ h₁ᶜ} ≃ {i : ι // i ∈ T.biUnion id} :=
          { toFun := fun x ↦ ⟨x.1.1, by
              have hmemU : x.1.1 ∈ b ∪ T.biUnion id := hU_eq ▸ x.1.2
              have hnotb : x.1.1 ∉ b := by simpa [h₁] using x.2
              exact (Finset.mem_union.mp hmemU).resolve_left hnotb⟩
            invFun := fun y ↦ ⟨⟨y.1, by rw [hU_eq]; exact Finset.mem_union_right _ y.2⟩, by
              simp only [Finset.mem_compl, h₁, Finset.mem_filter, Finset.mem_univ, true_and]
              exact Finset.disjoint_right.mp hdisj_bT y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hXeq : (restrictCSSCode (restrictCSSCode Q U hU) h₁ᶜ hs₁.compl).hX =
            (restrictCSSCode Q (T.biUnion id) hT_split).hX.submatrix id e₂ := rfl
        have hZeq : (restrictCSSCode (restrictCSSCode Q U hU) h₁ᶜ hs₁.compl).hZ =
            (restrictCSSCode Q (T.biUnion id) hT_split).hZ.submatrix id e₂ := rfl
        rw [CSSCode.logicalDim_eq_card_sub_rank, CSSCode.logicalDim_eq_card_sub_rank,
          Fintype.card_congr e₂, hXeq, hZeq,
          rank_submatrix_equiv_cols _ e₂, rank_submatrix_equiv_cols _ e₂]
      rw [Finset.sum_insert hbT]
      simp only [hb_mem, ↓reduceDIte]
      rw [← ih hT_sub hT_split, ← hdim_left, ← hdim_right]
      exact hdim_add
  have huniv_eq : blocks.biUnion id = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]; exact hcov i
  have hU_split : CSSCodeSplitsOn Q (blocks.biUnion id) := by
    rw [huniv_eq]; exact ⟨fun a ha ↦ by simpa using ha, fun b hb ↦ by simpa using hb⟩
  have hdim_tot := hdim_union blocks Finset.Subset.rfl hU_split
  have hdim_full : (restrictCSSCode Q (blocks.biUnion id) hU_split).logicalDim = Q.logicalDim := by
    let eU : {i : ι // i ∈ blocks.biUnion id} ≃ ι :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, by rw [huniv_eq]; exact Finset.mem_univ _⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hXeq : (restrictCSSCode Q (blocks.biUnion id) hU_split).hX = Q.hX.submatrix id eU := rfl
    have hZeq : (restrictCSSCode Q (blocks.biUnion id) hU_split).hZ = Q.hZ.submatrix id eU := rfl
    rw [CSSCode.logicalDim_eq_card_sub_rank, CSSCode.logicalDim_eq_card_sub_rank,
      Fintype.card_congr eU, hXeq, hZeq,
      rank_submatrix_equiv_cols _ eU, rank_submatrix_equiv_cols _ eU]
  rw [hdim_full] at hdim_tot
  exact ⟨blocks, hs_all, hmem_ne, hdisj, hcov, hns_all, hcard_sum, hdim_tot.symm⟩

end CommonBlockDiagonalization

end Papers.arxiv_2502_13889
