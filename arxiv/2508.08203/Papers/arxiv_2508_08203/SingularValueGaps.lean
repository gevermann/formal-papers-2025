module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08203.HermitianBlockPerturbation
public import Papers.arxiv_2508_08203.JordanWielandt

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Singular Value Spectra and Block Spectral Gaps (`arXiv:2508.08203v1`)

Singular value spectrum, singular value distance, and block spectral gap API for rectangular
matrices over an `RCLike` scalar field (`ℝ` or `ℂ`), supporting Section 3 ("Application to
Singular Value Problem", lines 491–624) of Chi-Kwong Li and Ren-Cang Li, *A Note on Eigenvalues
of Perturbed Hermitian Matrices* (`lili4arXiv.tex`,
`arXiv:2508.08203v1`).

## Main declarations

* `svdSpectrum`, `svdSpectrum_def`, `mem_svdSpectrum_iff`, `nonneg_of_mem_svdSpectrum`,
  `mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum`,
  `nonzero_eigenvalues_mul_conjTranspose_eq_conjTranspose_mul`: singular value spectrum $\sigma(X)$
  of length $\max\{p, q\}$ and nonzero Gram eigenvalue equality (`lili4arXiv.tex` lines 498–505).
* `svdIndex_nonempty`, `svdActiveIndex_nonempty`, `svdDist`, `svdDist_def`, `svdDist_nonneg`,
  `svdDist_le`, `le_svdDist`, `spectralDist_jordanWielandt_eq_svdDist`, `svdDist_eq_zero_iff`:
  singular value distance $\mathrm{dist}(x, \sigma(X))$ and Jordan–Wielandt equivalence.
* `svdBlockGap`, `svdBlockGap_def`, `svdBlockGap_nonneg`, `svdBlockGap_eq_of_mem_left`,
  `svdBlockGap_eq_of_mem_right`, `svdMinEigenGap`, `svdMinEigenGap_def`, `svdMinEigenGap_nonneg`,
  `svdMinEigenGap_le_svdBlockGap`, `svdSpectralMinGap`, `svdSpectralMinGap_def`,
  `svdSpectralMinGap_nonneg`, `svdSpectralMinGap_le`, `spectralMinGap_jordanWielandt_eq`:
  per-index gap $\eta_i$, index-minimum gap, and pairwise spectral gap.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Singular Value Spectrum and Nonzero Gram Eigenvalues -/

section SvdSpectrumAPI

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The singular value set $\sigma(X) = \{\sigma_j(X) \mid j < \max(\mathrm{card}\,\iota,
\mathrm{card}\,\kappa)\}$ of length $\max\{p, q\}$ of a rectangular matrix $X$. -/
@[expose] noncomputable def svdSpectrum (X : Matrix ι κ 𝕜) : Set ℝ :=
  Set.range fun j : Fin (max (Fintype.card ι) (Fintype.card κ)) ↦
    X.toEuclideanLin.singularValues j

/-- Definitional expansion of `svdSpectrum`. -/
theorem svdSpectrum_def (X : Matrix ι κ 𝕜) :
    svdSpectrum X =
      Set.range fun j : Fin (max (Fintype.card ι) (Fintype.card κ)) ↦
        X.toEuclideanLin.singularValues j := by
  rfl

@[simp, grind =]
theorem mem_svdSpectrum_iff (X : Matrix ι κ 𝕜) (μ : ℝ) :
    μ ∈ svdSpectrum X ↔
      ∃ j : Fin (max (Fintype.card ι) (Fintype.card κ)),
        X.toEuclideanLin.singularValues j = μ :=
  Iff.rfl

/-- Every element of `svdSpectrum X` is nonnegative. -/
theorem nonneg_of_mem_svdSpectrum {X : Matrix ι κ 𝕜} {μ : ℝ} (hμ : μ ∈ svdSpectrum X) :
    0 ≤ μ := by
  obtain ⟨j, rfl⟩ := hμ
  exact X.toEuclideanLin.singularValues_nonneg j

/-- A nonnegative real number lies in the spectrum of `Matrix.blockDilation X` if and only if it
belongs to `svdSpectrum X`. -/
theorem mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum [DecidableEq ι]
    (X : Matrix ι κ 𝕜) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ∈ Set.range (Matrix.isHermitian_blockDilation X).eigenvalues ↔ μ ∈ svdSpectrum X :=
  nonneg_mem_range_eigenvalues_jordanWielandt_iff X hμ

private lemma filter_ne_zero_ofFn_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (List.ofFn f).filter (· ≠ 0) =
      (List.ofFn (fun i : Fin n ↦ f i.castSucc)).filter (· ≠ 0) ++
        if f (Fin.last n) ≠ 0 then [f (Fin.last n)] else [] := by
  have hsnoc : List.ofFn f =
      List.ofFn (fun i : Fin n ↦ f i.castSucc) ++ [f (Fin.last n)] := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_ofFn] at hk₁
    by_cases hk : k < n
    · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hk), List.getElem_ofFn]
      rfl
    · have hkn : k = n := by omega
      subst hkn
      rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
      simp [Fin.last]
  rw [hsnoc, List.filter_append]
  by_cases h0 : f (Fin.last n) = 0 <;> simp [h0]

private lemma filter_ne_zero_ofFn_eq_take {N r : ℕ} (hr : r ≤ N) (f : Fin N → ℝ)
    (hzero : ∀ k : Fin N, r ≤ (k : ℕ) → f k = 0) :
    (List.ofFn f).filter (· ≠ 0) =
      (List.ofFn fun i : Fin r ↦ f (Fin.castLE hr i)).filter (· ≠ 0) := by
  induction N with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rfl
    · have hr' : r ≤ n := Nat.lt_succ_iff.mp hlt
      rw [filter_ne_zero_ofFn_succ, hzero (Fin.last n) hr']
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
      exact ih hr' (fun i ↦ f i.castSucc) fun k hk ↦ hzero k.castSucc hk

/-- The multisets of nonzero eigenvalues of $X X^*$ and $X^* X$ coincide, and both equal the
multiset of squares of the nonzero singular values of $X$. -/
theorem nonzero_eigenvalues_mul_conjTranspose_eq_conjTranspose_mul [DecidableEq ι]
    (X : Matrix ι κ 𝕜) :
    (Finset.univ.val.map (isHermitian_mul_conjTranspose_self X).eigenvalues).filter (· ≠ 0) =
      (Finset.univ.val.map (isHermitian_conjTranspose_mul_self X).eigenvalues).filter (· ≠ 0) ∧
    (Finset.univ.val.map (isHermitian_conjTranspose_mul_self X).eigenvalues).filter (· ≠ 0) =
      ((List.ofFn fun i : Fin (min (Fintype.card ι) (Fintype.card κ)) ↦
        X.toEuclideanLin.singularValues i ^ 2).filter (· ≠ 0) : Multiset ℝ) := by
  set p := Fintype.card ι
  set q := Fintype.card κ
  set r := min p q
  have hrp : r ≤ p := min_le_left p q
  have hrq : r ≤ q := min_le_right p q
  have hL :
      (Finset.univ.val.map (isHermitian_mul_conjTranspose_self X).eigenvalues).filter (· ≠ 0) =
        ((List.ofFn fun i : Fin r ↦ X.toEuclideanLin.singularValues i ^ 2).filter (· ≠ 0) :
          Multiset ℝ) := by
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, Multiset.filter_coe,
      filter_ne_zero_ofFn_eq_take hrp]
    · congr 3
      funext i
      exact (matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self X
        (i.isLt.trans_le hrp)).symm
    · intro k hk
      rw [← matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self X k.isLt,
        matrix_singularValues_of_min_le X hk, sq, mul_zero]
  have hR :
      (Finset.univ.val.map (isHermitian_conjTranspose_mul_self X).eigenvalues).filter (· ≠ 0) =
        ((List.ofFn fun i : Fin r ↦ X.toEuclideanLin.singularValues i ^ 2).filter (· ≠ 0) :
          Multiset ℝ) := by
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, Multiset.filter_coe,
      filter_ne_zero_ofFn_eq_take hrq]
    · congr 3
      funext i
      exact (matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self X
        (i.isLt.trans_le hrq)).symm
    · intro k hk
      rw [← matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self X k.isLt,
        matrix_singularValues_of_min_le X hk, sq, mul_zero]
  exact ⟨hL.trans hR.symm, hR⟩

end SvdSpectrumAPI

/-! ### 2. Singular Value Distances and Block Spectral Gaps -/

section SvdGaps

variable {𝕜 ι₁ ι₂ κ₁ κ₂ : Type*} [RCLike 𝕜]

/-- When `ι ⊕ κ` is nonempty, `Fin (max (card ι) (card κ))` is nonempty. -/
theorem svdIndex_nonempty (ι κ : Type*) [Fintype ι] [Fintype κ] [Nonempty (ι ⊕ κ)] :
    Nonempty (Fin (max (Fintype.card ι) (Fintype.card κ))) :=
  ⟨⟨0, by
    rcases (inferInstance : Nonempty (ι ⊕ κ)) with ⟨a | b⟩
    · exact lt_max_of_lt_left (@Fintype.card_pos ι _ ⟨a⟩)
    · exact lt_max_of_lt_right (@Fintype.card_pos κ _ ⟨b⟩)⟩⟩

/-- When `ι₁ ⊕ ι₂` and `κ₁ ⊕ κ₂` are nonempty, `Fin (min (card (ι₁ ⊕ ι₂)) (card (κ₁ ⊕ κ₂)))`
is nonempty. -/
theorem svdActiveIndex_nonempty (ι₁ ι₂ κ₁ κ₂ : Type*)
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] :
    Nonempty (Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂)))) :=
  ⟨⟨0, lt_min (@Fintype.card_pos (ι₁ ⊕ ι₂) _ ‹_›) (@Fintype.card_pos (κ₁ ⊕ κ₂) _ ‹_›)⟩⟩

/-- Minimum distance from a real scalar $x$ to the singular value set $\sigma(X)$ of length
$\max\{\mathrm{card}\,\iota, \mathrm{card}\,\kappa\}$. -/
@[expose] noncomputable def svdDist {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] (x : ℝ) (X : Matrix ι κ 𝕜) : ℝ :=
  (Finset.univ.image fun j : Fin (max (Fintype.card ι) (Fintype.card κ)) ↦
      |x - X.toEuclideanLin.singularValues j|).min'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ _ (svdIndex_nonempty ι κ)))

/-- Definitional expansion of `svdDist`. -/
theorem svdDist_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] (x : ℝ) (X : Matrix ι κ 𝕜) :
    svdDist x X =
      (Finset.univ.image fun j : Fin (max (Fintype.card ι) (Fintype.card κ)) ↦
          |x - X.toEuclideanLin.singularValues j|).min'
        (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ _ (svdIndex_nonempty ι κ))) := rfl

/-- `svdDist x X` is always nonnegative. -/
theorem svdDist_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] (x : ℝ) (X : Matrix ι κ 𝕜) : 0 ≤ svdDist x X := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact abs_nonneg _

/-- `svdDist x X ≤ |x - σ_j(X)|` for every index $j < \max(\mathrm{card}\,\iota,
\mathrm{card}\,\kappa)$. -/
theorem svdDist_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] (x : ℝ) (X : Matrix ι κ 𝕜)
    (j : Fin (max (Fintype.card ι) (Fintype.card κ))) :
    svdDist x X ≤ |x - X.toEuclideanLin.singularValues j| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- A uniform lower bound on `|x - σ_j(X)|` bounds `svdDist x X` from below. -/
theorem le_svdDist {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] {x c : ℝ} (X : Matrix ι κ 𝕜)
    (hc : ∀ j : Fin (max (Fintype.card ι) (Fintype.card κ)),
      c ≤ |x - X.toEuclideanLin.singularValues j|) :
    c ≤ svdDist x X := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact hc j

/-- For $x \ge 0$, the Hermitian spectral distance from $x$ to `Matrix.blockDilation X` agrees
with `svdDist x X`. -/
theorem spectralDist_jordanWielandt_eq_svdDist {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty (ι ⊕ κ)] (X : Matrix ι κ 𝕜) {x : ℝ} (hx : 0 ≤ x) :
    spectralDist x (Matrix.isHermitian_blockDilation X) = svdDist x X := by
  let hJ := Matrix.isHermitian_blockDilation X
  refine le_antisymm ?_ ?_
  · refine le_svdDist X fun j ↦ ?_
    obtain ⟨a, ha⟩ := (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum X
      (X.toEuclideanLin.singularValues_nonneg j)).mpr ⟨j, rfl⟩
    simpa only [ha] using spectralDist_le x hJ a
  · refine le_spectralDist hJ fun a ↦ ?_
    obtain ⟨j, ha | ha⟩ := (mem_range_eigenvalues_jordanWielandt_iff X (hJ.eigenvalues a)).mp
      ⟨a, rfl⟩
    · rw [ha]; exact svdDist_le x X j
    · have hσ := X.toEuclideanLin.singularValues_nonneg j
      refine (svdDist_le x X j).trans ?_
      rw [ha, sub_neg_eq_add, abs_of_nonneg (add_nonneg hx hσ)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

@[simp, grind =]
theorem svdDist_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] (x : ℝ) (X : Matrix ι κ 𝕜) :
    svdDist x X = 0 ↔ x ∈ svdSpectrum X := by
  classical
  by_cases hx : 0 ≤ x
  · rw [← spectralDist_jordanWielandt_eq_svdDist X hx, spectralDist_eq_zero_iff,
      mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum X hx]
  · refine ⟨fun h0 ↦ ?_, fun hmem ↦ absurd (nonneg_of_mem_svdSpectrum hmem) hx⟩
    have hmem := Finset.min'_mem
      (Finset.univ.image fun j : Fin (max (Fintype.card ι) (Fintype.card κ)) ↦
        |x - X.toEuclideanLin.singularValues j|)
      (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ _ (svdIndex_nonempty ι κ)))
    rw [← svdDist_def, h0] at hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, (sub_eq_zero.mp (abs_eq_zero.mp hj)).symm⟩

section BlockSvdGaps

variable [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The per-singular-value gap $\eta_i$: distance from the $i$-th singular value
$\widetilde{\sigma}_i$ of $\mathrm{fromBlocks}\,G_1\,0\,0\,G_2$ to the singular value set of the
opposite diagonal block. -/
@[expose] noncomputable def svdBlockGap [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) (i : ℕ) : ℝ :=
  let sig :=
    (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂).toEuclideanLin.singularValues i
  if ∃ j : Fin (max (Fintype.card ι₁) (Fintype.card κ₁)),
      G₁.toEuclideanLin.singularValues j = sig
  then svdDist sig G₂
  else svdDist sig G₁

/-- Definitional expansion of `svdBlockGap`. -/
theorem svdBlockGap_def [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) (i : ℕ) :
    svdBlockGap G₁ G₂ i =
      let sig :=
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂).toEuclideanLin.singularValues i
      if ∃ j : Fin (max (Fintype.card ι₁) (Fintype.card κ₁)),
          G₁.toEuclideanLin.singularValues j = sig
      then svdDist sig G₂
      else svdDist sig G₁ := rfl

/-- `svdBlockGap G₁ G₂ i` is always nonnegative. -/
theorem svdBlockGap_nonneg [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) (i : ℕ) :
    0 ≤ svdBlockGap G₁ G₂ i := by
  rw [svdBlockGap_def]; dsimp only; split_ifs <;> exact svdDist_nonneg _ _

/-- When $\widetilde{\sigma}_i \in \sigma(G_1)$, `svdBlockGap G₁ G₂ i` equals the distance from
$\widetilde{\sigma}_i$ to $\sigma(G_2)$. -/
theorem svdBlockGap_eq_of_mem_left [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {i : ℕ}
    (hmem : (toEuclideanLin
      (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i ∈
        svdSpectrum G₁) :
    svdBlockGap G₁ G₂ i =
      svdDist ((toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i) G₂ := by
  rw [svdBlockGap_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h

/-- When $\widetilde{\sigma}_i \in \sigma(G_2)$, `svdBlockGap G₁ G₂ i` equals the distance from
$\widetilde{\sigma}_i$ to $\sigma(G_1)$. -/
theorem svdBlockGap_eq_of_mem_right [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {i : ℕ}
    (hmem : (toEuclideanLin
      (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i ∈
        svdSpectrum G₂) :
    svdBlockGap G₁ G₂ i =
      svdDist ((toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i) G₁ := by
  rw [svdBlockGap_def]; dsimp only; split_ifs with h1
  · rw [(svdDist_eq_zero_iff _ G₂).mpr hmem, (svdDist_eq_zero_iff _ G₁).mpr h1]
  · rfl

/-- The index-minimum singular value gap $\min_{0 \le i < \min(m+n, k+\ell)} \eta_i$ across all
active singular value indices. -/
@[expose] noncomputable def svdMinEigenGap
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) : ℝ :=
  (Finset.univ.image fun i : Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) ↦
      svdBlockGap G₁ G₂ i).min'
    (Finset.image_nonempty.mpr
      (@Finset.univ_nonempty _ _ (svdActiveIndex_nonempty ι₁ ι₂ κ₁ κ₂)))

/-- Definitional expansion of `svdMinEigenGap`. -/
theorem svdMinEigenGap_def
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    svdMinEigenGap G₁ G₂ =
      (Finset.univ.image fun i : Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) ↦
          svdBlockGap G₁ G₂ i).min'
        (Finset.image_nonempty.mpr
          (@Finset.univ_nonempty _ _ (svdActiveIndex_nonempty ι₁ ι₂ κ₁ κ₂))) := rfl

/-- `svdMinEigenGap G₁ G₂` is nonnegative. -/
theorem svdMinEigenGap_nonneg
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) : 0 ≤ svdMinEigenGap G₁ G₂ := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
  exact svdBlockGap_nonneg G₁ G₂ i

/-- `svdMinEigenGap G₁ G₂ ≤ svdBlockGap G₁ G₂ i` for every $i < \min(m+n, k+\ell)$. -/
theorem svdMinEigenGap_le_svdBlockGap
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    svdMinEigenGap G₁ G₂ ≤ svdBlockGap G₁ G₂ i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _
    (Finset.mem_univ (⟨i, hi⟩ : Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))))))

/-- The pairwise singular value minimum gap
$\min_{\mu_1 \in \sigma(G_1), \, \mu_2 \in \sigma(G_2)} |\mu_1 - \mu_2|$ between $\sigma(G_1)$
and $\sigma(G_2)$. -/
@[expose] noncomputable def svdSpectralMinGap [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) : ℝ :=
  (Finset.univ.image fun p :
        Fin (max (Fintype.card ι₁) (Fintype.card κ₁)) ×
          Fin (max (Fintype.card ι₂) (Fintype.card κ₂)) ↦
      |G₁.toEuclideanLin.singularValues p.1 - G₂.toEuclideanLin.singularValues p.2|).min'
    (Finset.image_nonempty.mpr
      (@Finset.univ_nonempty _ _
        ⟨(Classical.choice (svdIndex_nonempty ι₁ κ₁),
          Classical.choice (svdIndex_nonempty ι₂ κ₂))⟩))

/-- Definitional expansion of `svdSpectralMinGap`. -/
theorem svdSpectralMinGap_def [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    svdSpectralMinGap G₁ G₂ =
      (Finset.univ.image fun p :
            Fin (max (Fintype.card ι₁) (Fintype.card κ₁)) ×
              Fin (max (Fintype.card ι₂) (Fintype.card κ₂)) ↦
          |G₁.toEuclideanLin.singularValues p.1 - G₂.toEuclideanLin.singularValues p.2|).min'
        (Finset.image_nonempty.mpr
          (@Finset.univ_nonempty _ _
            ⟨(Classical.choice (svdIndex_nonempty ι₁ κ₁),
              Classical.choice (svdIndex_nonempty ι₂ κ₂))⟩)) := rfl

/-- `svdSpectralMinGap G₁ G₂` is nonnegative. -/
theorem svdSpectralMinGap_nonneg [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) : 0 ≤ svdSpectralMinGap G₁ G₂ := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
  exact abs_nonneg _

/-- `svdSpectralMinGap G₁ G₂ ≤ |σ_{j₁}(G₁) - σ_{j₂}(G₂)|` for all indices `j₁`, `j₂`. -/
theorem svdSpectralMinGap_le [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (j₁ : Fin (max (Fintype.card ι₁) (Fintype.card κ₁)))
    (j₂ : Fin (max (Fintype.card ι₂) (Fintype.card κ₂))) :
    svdSpectralMinGap G₁ G₂ ≤
      |G₁.toEuclideanLin.singularValues j₁ - G₂.toEuclideanLin.singularValues j₂| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j₁, j₂)))

/-- The Hermitian `spectralMinGap` between the Jordan–Wielandt dilations of `G₁` and `G₂` equals
`svdSpectralMinGap G₁ G₂`. -/
theorem spectralMinGap_jordanWielandt_eq [DecidableEq ι₁] [DecidableEq ι₂]
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    spectralMinGap (Matrix.isHermitian_blockDilation G₁) (Matrix.isHermitian_blockDilation G₂) =
      svdSpectralMinGap G₁ G₂ := by
  let hJ₁ := Matrix.isHermitian_blockDilation G₁
  let hJ₂ := Matrix.isHermitian_blockDilation G₂
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨⟨j₁, j₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha⟩ := (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₁
      (G₁.toEuclideanLin.singularValues_nonneg j₁)).mpr ⟨j₁, rfl⟩
    obtain ⟨b, hb⟩ := (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₂
      (G₂.toEuclideanLin.singularValues_nonneg j₂)).mpr ⟨j₂, rfl⟩
    simpa only [ha, hb] using spectralMinGap_le hJ₁ hJ₂ a b
  · refine le_spectralMinGap hJ₁ hJ₂ fun a b ↦ ?_
    obtain ⟨j₁, ha | ha⟩ := (mem_range_eigenvalues_jordanWielandt_iff G₁ (hJ₁.eigenvalues a)).mp
      ⟨a, rfl⟩ <;>
    obtain ⟨j₂, hb | hb⟩ := (mem_range_eigenvalues_jordanWielandt_iff G₂ (hJ₂.eigenvalues b)).mp
      ⟨b, rfl⟩
    · rw [ha, hb]; exact svdSpectralMinGap_le G₁ G₂ j₁ j₂
    · have h1 := G₁.toEuclideanLin.singularValues_nonneg j₁
      have h2 := G₂.toEuclideanLin.singularValues_nonneg j₂
      refine (svdSpectralMinGap_le G₁ G₂ j₁ j₂).trans ?_
      rw [ha, hb, sub_neg_eq_add, abs_of_nonneg (add_nonneg h1 h2)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 := G₁.toEuclideanLin.singularValues_nonneg j₁
      have h2 := G₂.toEuclideanLin.singularValues_nonneg j₂
      refine (svdSpectralMinGap_le G₁ G₂ j₁ j₂).trans ?_
      rw [ha, hb, show -G₁.toEuclideanLin.singularValues j₁ - G₂.toEuclideanLin.singularValues j₂ =
          -(G₁.toEuclideanLin.singularValues j₁ + G₂.toEuclideanLin.singularValues j₂) by ring,
        abs_neg, abs_of_nonneg (add_nonneg h1 h2)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [ha, hb, show -G₁.toEuclideanLin.singularValues j₁ - -G₂.toEuclideanLin.singularValues j₂ =
          -(G₁.toEuclideanLin.singularValues j₁ - G₂.toEuclideanLin.singularValues j₂) by ring,
        abs_neg]
      exact svdSpectralMinGap_le G₁ G₂ j₁ j₂

end BlockSvdGaps

end SvdGaps

end Papers.arxiv_2508_08203
