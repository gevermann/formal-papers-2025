module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import Papers.arxiv_2506_07952.Applications
public import Papers.arxiv_2506_07952.ContinuousExtensionProps
public import Papers.arxiv_2506_07952.ModularExtension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set-Function Reduction and Lipschitz Bounds (`arXiv:2506.07952`)

Formalization under standard Lean axioms of the `k = 2` (`m = 1`) Lovász extension equivalence
(`preliminaries.tex:159-160`), the integer-lattice to set-function reduction `π` and `F̃`
(`appendix-setReduction.tex:7-34`), the direct and reduced-extension Frobenius-norm Lipschitz
bounds with a counterexample at `k = 3` (`m = 2`) for the printed bound
(`appendix-setReduction.tex:35`), and the discretized quadratic reduction example
(`appendix-setReduction.tex:45-76`) from George Orfanides, Tim Hoheisel, and Marwa El Halabi,
*Discrete and Continuous Difference of Submodular Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **`k = 2` equivalence**: `setFunOfFinOne`, `finsetOrderIsoFinTwo`,
  `isSubmodularOn_fin_two_iff_tauCeti`, `thetaMap_fin_one_coe`, `thetaInv_fin_one_apply`,
  `bachExtReal_fin_one_eq_lovaszExtension`, `bachExt_fin_one_eq_lovaszExtension`.
- **Set reduction `π` and `F̃`**: `binMat`, `binMatOfFinset`, `finsetOfBinMat`, `piSetRed`,
  `thetaMap_piSetRed_union`, `thetaMap_piSetRed_inter`, `reducedSetFun`, `reducedSetFunFinset`,
  `reducedSetFun_min_eq`, `isSubmodular_reducedSetFun`, `ds_setReduction`.
- **Lipschitz bounds & Erratum**: `setReduction_direct_lipschitz`,
  `lovaszExtension_reducedSetFun_lipschitz_sharp`,
  `lovaszExtension_reducedSetFun_lipschitz_of_ne_two`, `lovaszExtension_reducedSetFun_lipschitz`,
  `erratum_setReduction_lip_k3_counterexample`.
- **Quadratic reduction**: `quadSetRedFun`, `isSubmodularOn_quadSetRedFun`,
  `quadSetRed_lipschitz_l1`, `quadSetRedMap`, `quadSetRedDiscretized`,
  `isSubmodularOn_quadSetRedDiscretized`, `quadSetRedDiscretized_reduction_condition`,
  `isSubmodular_reducedSetFun_quadSetRedDiscretized`.

## Formalization Notes

- `appendix-setReduction.tex:35`: claims `L_{\tilde{f}_\downarrow} ≤ (k - 1)√((k - 1)n) max_i B_i`
  for all `k ≥ 2` (`m = k - 1 ≥ 1`). While true for `m ≠ 2`
  (`lovaszExtension_reducedSetFun_lipschitz_of_ne_two`), at `k = 3` (`m = 2`) the sharp bound is
  `√(n(4m² - 3m)) max_i B_i` (`√(10n) max_i B_i` at `m = 2`), bounded by `(2m - 1)√(nm) max_i B_i`;
  `erratum_setReduction_lip_k3_counterexample` gives a counterexample for every `n ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section BinaryLovaszEquivalence

/-- Set function `Finset (Fin n) → ℝ` induced by `F : (Fin n → Fin 2) → ℝ` via indicators. -/
def setFunOfFinOne {n : ℕ} (F : (Fin n → Fin 2) → ℝ) (S : Finset (Fin n)) : ℝ :=
  F (fun i ↦ if i ∈ S then 1 else 0)

theorem setFunOfFinOne_def {n : ℕ} (F : (Fin n → Fin 2) → ℝ) :
    setFunOfFinOne F = fun S ↦ F (fun i ↦ if i ∈ S then 1 else 0) := rfl

@[simp, grind =]
theorem setFunOfFinOne_apply {n : ℕ} (F : (Fin n → Fin 2) → ℝ) (S : Finset (Fin n)) :
    setFunOfFinOne F S = F (fun i ↦ if i ∈ S then 1 else 0) := rfl

theorem setFunOfFinOne_empty {n : ℕ} (F : (Fin n → Fin 2) → ℝ) : setFunOfFinOne F ∅ = F 0 := by
  simp only [setFunOfFinOne_apply, Finset.notMem_empty, ↓reduceIte]; rfl

/-- Order isomorphism between `Finset (Fin n)` and `(Fin n → Fin 2)`. -/
def finsetOrderIsoFinTwo (n : ℕ) : Finset (Fin n) ≃o (Fin n → Fin 2) where
  toFun S i := if i ∈ S then 1 else 0
  invFun x := Finset.univ.filter fun i ↦ x i = 1
  left_inv S := by ext i; simp
  right_inv x := by
    ext i; by_cases hx : x i = 1
    · simp [hx]
    · have h0 : x i = 0 := Fin.ext (by omega)
      simp [h0]
  map_rel_iff' {S T} := by
    change (∀ i : Fin n, (if i ∈ S then (1 : Fin 2) else 0) ≤
      if i ∈ T then (1 : Fin 2) else 0) ↔ S ⊆ T
    refine ⟨fun h i hi ↦ by_contra fun hiT ↦ ?_, fun h i ↦ ?_⟩
    · have hle := h i; simp only [hi, ↓reduceIte, hiT] at hle; exact absurd hle (by decide)
    · by_cases hiS : i ∈ S
      · simp [hiS, h hiS]
      · simp [hiS]

@[simp]
theorem finsetOrderIsoFinTwo_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    finsetOrderIsoFinTwo n S i = if i ∈ S then 1 else 0 := rfl

@[simp]
theorem mem_finsetOrderIsoFinTwo_symm_iff {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) :
    i ∈ (finsetOrderIsoFinTwo n).symm x ↔ x i = 1 := by
  simp [finsetOrderIsoFinTwo]

/-- Submodularity of `F` on `Fin n → Fin 2` equals `TauCeti.IsSubmodular (setFunOfFinOne F)`. -/
theorem isSubmodularOn_fin_two_iff_tauCeti {n : ℕ} (F : (Fin n → Fin 2) → ℝ) :
    IsSubmodularOn Set.univ F ↔ TauCeti.IsSubmodular (setFunOfFinOne F) := by
  let e := finsetOrderIsoFinTwo n
  rw [isSubmodularOn_iff, TauCeti.isSubmodular_def]
  refine ⟨fun hF S T ↦ ?_, fun hf x _ y _ ↦ ?_⟩
  · have h : F (e (S ⊔ T)) + F (e (S ⊓ T)) ≤ F (e S) + F (e T) := by
      rw [e.map_sup, e.map_inf]; exact hF (e S) (Set.mem_univ _) (e T) (Set.mem_univ _)
    exact h
  · have h : F (e (e.symm x ⊔ e.symm y)) + F (e (e.symm x ⊓ e.symm y)) ≤
        F (e (e.symm x)) + F (e (e.symm y)) := hf (e.symm x) (e.symm y)
    rwa [e.map_sup, e.map_inf, e.apply_symm_apply, e.apply_symm_apply] at h

/-- At `k = 2` (`m = 1`), `thetaMap X` coerces to `fun i ↦ X i 0` on binary `n × 1` matrices. -/
theorem thetaMap_fin_one_coe {n : ℕ} {X : Matrix (Fin n) (Fin 1) ℝ}
    (hX : ∀ i j, X i j ∈ ({0, 1} : Set ℝ)) (i : Fin n) : (thetaMap X i : ℝ) = X i 0 := by
  simpa [Matrix.mulVec, dotProduct] using thetaMap_coe_eq_mulVec_one ⟨isRowAntitone_fin_one X, hX⟩ i

/-- At `k = 2` (`m = 1`), `thetaInv x` coerces `x : Fin n → Fin 2` to an `n × 1` binary matrix. -/
theorem thetaInv_fin_one_apply {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) (j : Fin 1) :
    thetaInv x i j = (x i : ℝ) := by
  fin_cases j; rw [thetaInv_apply]
  rcases (by omega : (x i : ℕ) = 0 ∨ (x i : ℕ) = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- At `k = 2` (`m = 1`), `bachExtReal F X` coincides with `lovaszExtension (setFunOfFinOne F)`. -/
theorem bachExtReal_fin_one_eq_lovaszExtension {n : ℕ} (F : (Fin n → Fin 2) → ℝ)
    (X : Matrix (Fin n) (Fin 1) ℝ) :
    bachExtReal F X = lovaszExtension (setFunOfFinOne F) (fun i ↦ X i 0) := by
  let σ := canonicalPerm X
  let e : Fin n ≃ Fin (n * 1) := finCongr (Nat.mul_one n).symm
  let w : Fin n → ℝ := fun i ↦ X i 0
  let τ : Fin n ≃ Fin n :=
    { toFun := fun r ↦ (matIdx (σ (e r))).1
      invFun := fun i ↦ e.symm (σ.symm (finProdFinEquiv (i, 0)))
      left_inv := fun r ↦ by
        have hp : finProdFinEquiv ((matIdx (σ (e r))).1, (0 : Fin 1)) = σ (e r) := by
          rw [Subsingleton.elim (0 : Fin 1) (matIdx (σ (e r))).2,
            Prod.mk.eta, finProdFinEquiv_matIdx]
        simp [hp]
      right_inv := fun i ↦ by simp }
  have hw_tau : ∀ r : Fin n, w (τ r) = matFlat X (σ (e r)) := fun r ↦ by
    dsimp only [w, τ, matFlat_def]; congr 1; exact Subsingleton.elim _ _
  have hanti : Antitone (w ∘ τ) := fun r₁ r₂ hle ↦ by
    simpa only [Function.comp_apply, hw_tau] using
      isNonIncreasingPerm_canonicalPerm X (show e r₁ ≤ e r₂ from Fin.le_def.2 hle)
  have hchain : ∀ k : Fin (n + 1),
      chainVec σ ⟨k.1, by omega⟩ = fun i ↦ if i ∈ chainPrefix τ k then (1 : Fin 2) else 0 :=
    fun k ↦ by
      ext i; rw [chainVec_val_eq_sum_lt]
      let u₀ : Fin (n * 1) := e (τ.symm i)
      have huniq : ∀ s : Fin (n * 1), (matIdx (σ s)).1 = i ↔ s = u₀ := fun s ↦ by
        refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ τ.apply_symm_apply i⟩
        exact e.symm_apply_eq.1 (τ.eq_symm_apply.2 (by simpa [τ] using hs))
      have hu₀ : (matIdx (σ u₀)).1 = i := (huniq u₀).2 rfl
      have hsum : (∑ s : Fin (n * 1),
          if (s : ℕ) < k.1 ∧ (matIdx (σ s)).1 = i then (1 : ℕ) else 0) =
          if i ∈ chainPrefix τ k then 1 else 0 := by
        rw [Finset.sum_eq_single u₀ (fun s _ hs ↦ by simp [mt (huniq s).1 hs])
          (fun h ↦ absurd (Finset.mem_univ u₀) h)]
        simp only [hu₀, and_true, mem_chainPrefix_iff, u₀, e]; rfl
      rw [hsum]; split_ifs <;> simp
  rw [lovaszExtension_eq_sum_greedyVec (setFunOfFinOne F) hanti,
    ← Equiv.sum_comp τ, bachExtReal_def, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [greedyVec_sigma, hw_tau r, show (e r).succ = ⟨r.succ.1, by omega⟩ from Fin.ext rfl,
    show (e r).castSucc = ⟨r.castSucc.1, by omega⟩ from Fin.ext rfl,
    hchain r.succ, hchain r.castSucc]
  dsimp only [σ]; simp only [setFunOfFinOne_apply]

/-- At `k = 2` (`m = 1`), `bachExt F X` equals `(lovaszExtension (setFunOfFinOne F) (X · 0))`. -/
theorem bachExt_fin_one_eq_lovaszExtension {n : ℕ} (F : (Fin n → Fin 2) → ℝ)
    (X : Matrix (Fin n) (Fin 1) ℝ) :
    bachExt F X = ((lovaszExtension (setFunOfFinOne F) (fun i ↦ X i 0) : ℝ) : EReal) := by
  rw [bachExt_of_mem F (isRowAntitone_fin_one X), bachExtReal_fin_one_eq_lovaszExtension]

end BinaryLovaszEquivalence

section SetReduction

/-- The set `{0, 1}^{n × m}` of binary real matrices. -/
def binMat (n m : ℕ) : Set (Matrix (Fin n) (Fin m) ℝ) := {X | ∀ i j, X i j ∈ ({0, 1} : Set ℝ)}

theorem binMat_def (n m : ℕ) : binMat n m = {X | ∀ i j, X i j ∈ ({0, 1} : Set ℝ)} := rfl

@[simp, grind =]
theorem mem_binMat_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    X ∈ binMat n m ↔ ∀ i j, X i j ∈ ({0, 1} : Set ℝ) := Iff.rfl

theorem rowAntitoneBinMat_subset_binMat (n m : ℕ) : rowAntitoneBinMat n m ⊆ binMat n m :=
  fun _ h ↦ h.2

/-- Binary matrix indicator of a subset `S : Finset (Fin n × Fin m)`. -/
def binMatOfFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then 1 else 0

theorem binMatOfFinset_def {n m : ℕ} :
    (binMatOfFinset : Finset (Fin n × Fin m) → Matrix (Fin n) (Fin m) ℝ) =
      fun S ↦ Matrix.of fun i j ↦ if (i, j) ∈ S then 1 else 0 := rfl

@[simp, grind =]
theorem binMatOfFinset_apply {n m : ℕ} (S : Finset (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    binMatOfFinset S i j = if (i, j) ∈ S then 1 else 0 := rfl

theorem binMatOfFinset_mem_binMat {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    binMatOfFinset S ∈ binMat n m := fun _ _ ↦ by
  simp only [binMatOfFinset_apply]; split_ifs <;> simp

@[simp]
theorem binMatOfFinset_empty (n m : ℕ) : binMatOfFinset (∅ : Finset (Fin n × Fin m)) = 0 := by
  ext i j; simp

/-- Support finset `{(i, j) | X i j = 1}` of a binary matrix. -/
noncomputable def finsetOfBinMat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Finset (Fin n × Fin m) := by
  classical exact Finset.univ.filter fun p ↦ X p.1 p.2 = 1

@[simp, grind =]
theorem mem_finsetOfBinMat_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (p : Fin n × Fin m) :
    p ∈ finsetOfBinMat X ↔ X p.1 p.2 = 1 := by
  classical simp [finsetOfBinMat]

@[simp]
theorem finsetOfBinMat_binMatOfFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    finsetOfBinMat (binMatOfFinset S) = S := by ext ⟨i, j⟩; simp

theorem binMatOfFinset_finsetOfBinMat {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ binMat n m) : binMatOfFinset (finsetOfBinMat X) = X := by
  ext i j; rcases (by simpa using hX i j : X i j = 0 ∨ X i j = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem binMatOfFinset_le_iff {n m : ℕ} {S T : Finset (Fin n × Fin m)} :
    (∀ i j, binMatOfFinset S i j ≤ binMatOfFinset T i j) ↔ S ⊆ T := by
  refine ⟨fun h ⟨i, j⟩ hiS ↦ by_contra fun hiT ↦ ?_, fun h i j ↦ ?_⟩
  · have hle := h i j; simp [hiS, hiT] at hle; norm_num at hle
  · by_cases hiS : (i, j) ∈ S
    · simp [hiS, h hiS]
    · simp [hiS]; split_ifs <;> norm_num

/-- Projection map `π : {0, 1}^{n × m} → {0, 1}_↓^{n × m}` filling each row leftward from its
rightmost `1`. -/
noncomputable def piSetRed {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ := by
  classical exact Matrix.of fun i j ↦ if ∃ j' : Fin m, j ≤ j' ∧ X i j' = 1 then 1 else 0

theorem piSetRed_eq_one_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    piSetRed X i j = 1 ↔ ∃ j' : Fin m, j ≤ j' ∧ X i j' = 1 := by
  classical simp only [piSetRed, Matrix.of_apply]; split_ifs with h <;> simp [h]

theorem piSetRed_eq_zero_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    piSetRed X i j = 0 ↔ ¬ ∃ j' : Fin m, j ≤ j' ∧ X i j' = 1 := by
  classical simp only [piSetRed, Matrix.of_apply]; split_ifs with h <;> simp [h]

theorem piSetRed_mem_rowAntitoneBinMat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    piSetRed X ∈ rowAntitoneBinMat n m := by
  classical
  refine ⟨fun i j₁ j₂ hj ↦ ?_, fun i j ↦ ?_⟩
  · simp only [piSetRed, Matrix.of_apply]
    split_ifs with h2 h1 h1
    · exact le_rfl
    · obtain ⟨j', hj2, hX1⟩ := h2; exact absurd ⟨j', hj.trans hj2, hX1⟩ h1
    · norm_num
    · exact le_rfl
  · simp only [piSetRed, Matrix.of_apply]; split_ifs <;> simp

theorem le_piSetRed {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ binMat n m)
    (i : Fin n) (j : Fin m) : X i j ≤ piSetRed X i j := by
  rcases (by simpa using hX i j : X i j = 0 ∨ X i j = 1) with h0 | h1
  · rw [h0]; rcases (by simpa using (piSetRed_mem_rowAntitoneBinMat X).2 i j :
      piSetRed X i j = 0 ∨ piSetRed X i j = 1) with hp0 | hp1 <;> linarith
  · rw [h1, (piSetRed_eq_one_iff X i j).2 ⟨j, le_rfl, h1⟩]

theorem piSetRed_minimal {n m : ℕ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hY : Y ∈ rowAntitoneBinMat n m) (hXY : ∀ i j, X i j ≤ Y i j)
    (i : Fin n) (j : Fin m) : piSetRed X i j ≤ Y i j := by
  have hyb : ∀ j', Y i j' = 0 ∨ Y i j' = 1 := fun j' ↦ by simpa using hY.2 i j'
  by_cases hp : piSetRed X i j = 1
  · obtain ⟨j', hj, _⟩ := (piSetRed_eq_one_iff X i j).1 hp
    have hY1 : Y i j' = 1 := by have := hXY i j'; rcases hyb j' with h | h <;> linarith
    have hYj : Y i j = 1 := by have := hY.1 i hj; rcases hyb j with h | h <;> linarith
    rw [hp, hYj]
  · have hpx : piSetRed X i j = 0 ∨ piSetRed X i j = 1 := by
      simpa using (piSetRed_mem_rowAntitoneBinMat X).2 i j
    have hp0 : piSetRed X i j = 0 := hpx.resolve_right hp
    rw [hp0]; rcases hyb j with h | h <;> linarith

theorem piSetRed_eq_self {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X ∈ rowAntitoneBinMat n m) : piSetRed X = X := by
  ext i j; exact le_antisymm (piSetRed_minimal hX (fun _ _ ↦ le_rfl) i j) (le_piSetRed hX.2 i j)

theorem piSetRed_mono {n m : ℕ} {X Y : Matrix (Fin n) (Fin m) ℝ}
    (hY : Y ∈ binMat n m) (hXY : ∀ i j, X i j ≤ Y i j) (i : Fin n) (j : Fin m) :
    piSetRed X i j ≤ piSetRed Y i j :=
  piSetRed_minimal (piSetRed_mem_rowAntitoneBinMat Y)
    (fun i' j' ↦ (hXY i' j').trans (le_piSetRed hY i' j')) i j

/-- `Θ(π(X_{S ∪ T})) = Θ(π(X_S)) ⊔ Θ(π(X_T))`. -/
theorem thetaMap_piSetRed_union {n m : ℕ} (S T : Finset (Fin n × Fin m)) :
    thetaMap (piSetRed (binMatOfFinset (S ∪ T))) =
      thetaMap (piSetRed (binMatOfFinset S)) ⊔ thetaMap (piSetRed (binMatOfFinset T)) := by
  have hU := piSetRed_mem_rowAntitoneBinMat (binMatOfFinset (S ∪ T))
  have hS := piSetRed_mem_rowAntitoneBinMat (binMatOfFinset S)
  have hT := piSetRed_mem_rowAntitoneBinMat (binMatOfFinset T)
  ext i
  have hiff : ∀ j : Fin m, (j : ℕ) < (thetaMap (piSetRed (binMatOfFinset (S ∪ T))) i : ℕ) ↔
      (j : ℕ) < ((thetaMap (piSetRed (binMatOfFinset S)) ⊔
        thetaMap (piSetRed (binMatOfFinset T))) i : ℕ) := fun j ↦ by
    rw [← thetaInv_apply_eq_one_iff hU, piSetRed_eq_one_iff]
    simp only [Pi.sup_apply, Fin.val_max, lt_sup_iff, ← thetaInv_apply_eq_one_iff hS,
      ← thetaInv_apply_eq_one_iff hT, piSetRed_eq_one_iff, binMatOfFinset_apply]
    constructor
    · rintro ⟨j', hj, hmem⟩
      have hm' : (i, j') ∈ S ∪ T := by_contra fun hn ↦ by simp [hn] at hmem
      rcases Finset.mem_union.1 hm' with h1 | h2
      · exact Or.inl ⟨j', hj, by simp [h1]⟩
      · exact Or.inr ⟨j', hj, by simp [h2]⟩
    · rintro (⟨j', hj, h1⟩ | ⟨j', hj, h2⟩)
      · have hS' : (i, j') ∈ S := by by_contra hn; simp [hn] at h1
        exact ⟨j', hj, by simp [hS']⟩
      · have hT' : (i, j') ∈ T := by by_contra hn; simp [hn] at h2
        exact ⟨j', hj, by simp [hT']⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · let j : Fin m := ⟨_, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ((_ : Fin _).isLt))⟩
    exact (lt_irrefl _) ((hiff j).2 h)
  · let j : Fin m := ⟨_, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ((_ : Fin _).isLt))⟩
    exact (lt_irrefl _) ((hiff j).1 h)

/-- `Θ(π(X_{S ∩ T})) ≤ Θ(π(X_S)) ⊓ Θ(π(X_T))`. -/
theorem thetaMap_piSetRed_inter {n m : ℕ} (S T : Finset (Fin n × Fin m)) :
    thetaMap (piSetRed (binMatOfFinset (S ∩ T))) ≤
      thetaMap (piSetRed (binMatOfFinset S)) ⊓ thetaMap (piSetRed (binMatOfFinset T)) := by
  have hle : ∀ {A B : Finset (Fin n × Fin m)}, A ⊆ B →
      thetaMap (piSetRed (binMatOfFinset A)) ≤ thetaMap (piSetRed (binMatOfFinset B)) := by
    intro A B hAB
    rw [← thetaInv_le_iff, thetaInv_thetaMap (piSetRed_mem_rowAntitoneBinMat _),
      thetaInv_thetaMap (piSetRed_mem_rowAntitoneBinMat _)]
    exact piSetRed_mono (binMatOfFinset_mem_binMat B) (binMatOfFinset_le_iff.2 hAB)
  exact le_inf (hle Finset.inter_subset_left) (hle Finset.inter_subset_right)

/-- Reduced set function `F̃(X) = F(Θ(π(X))) + ∑ i, B_i ‖π(X)_i - X_i‖₁` on matrices. -/
noncomputable def reducedSetFun {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (B : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  F (thetaMap (piSetRed X)) + ∑ i : Fin n, B i * ∑ j : Fin m, |piSetRed X i j - X i j|

theorem reducedSetFun_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (B : Fin n → ℝ) :
    reducedSetFun F B = fun X ↦
      F (thetaMap (piSetRed X)) + ∑ i : Fin n, B i * ∑ j : Fin m, |piSetRed X i j - X i j| :=
  rfl

@[simp, grind =]
theorem reducedSetFun_apply {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (B : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) :
    reducedSetFun F B X =
      F (thetaMap (piSetRed X)) + ∑ i : Fin n, B i * ∑ j : Fin m, |piSetRed X i j - X i j| :=
  rfl

/-- Finset form `Finset (Fin n × Fin m) → ℝ` of `reducedSetFun`. -/
noncomputable def reducedSetFunFinset {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (B : Fin n → ℝ) (S : Finset (Fin n × Fin m)) : ℝ :=
  reducedSetFun F B (binMatOfFinset S)

theorem reducedSetFunFinset_def {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (B : Fin n → ℝ) :
    reducedSetFunFinset F B = fun S ↦ reducedSetFun F B (binMatOfFinset S) := rfl

@[simp, grind =]
theorem reducedSetFunFinset_apply {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (B : Fin n → ℝ) (S : Finset (Fin n × Fin m)) :
    reducedSetFunFinset F B S = reducedSetFun F B (binMatOfFinset S) := rfl

theorem reducedSetFun_of_mem_rowAntitoneBinMat {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (B : Fin n → ℝ) {X : Matrix (Fin n) (Fin m) ℝ} (hX : X ∈ rowAntitoneBinMat n m) :
    reducedSetFun F B X = F (thetaMap X) := by simp [reducedSetFun_apply, piSetRed_eq_self hX]

theorem reducedSetFun_thetaInv {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ)
    (B : Fin n → ℝ) (x : Fin n → Fin (m + 1)) : reducedSetFun F B (thetaInv x) = F x := by
  rw [reducedSetFun_of_mem_rowAntitoneBinMat F B (thetaInv_mem_rowAntitoneBinMat x),
    thetaMap_thetaInv]

theorem reducedSetFunFinset_empty {n m : ℕ} (F : (Fin n → Fin (m + 1)) → ℝ) (B : Fin n → ℝ) :
    reducedSetFunFinset F B ∅ = F 0 := by
  rw [reducedSetFunFinset_apply, binMatOfFinset_empty,
    show (0 : Matrix (Fin n) (Fin m) ℝ) = thetaInv 0 from by ext i j; simp [thetaInv_apply],
    reducedSetFun_thetaInv]

/-- For `B_i ≥ 0`, minimizing `F̃` over `{0, 1}^{n × m}` is equivalent to minimizing `F` over
`[0 : m]^n`; when `B_i > 0` for all `i`, every minimizer of `F̃` is row non-increasing. -/
theorem reducedSetFun_min_eq {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ}
    (hB : ∀ i, 0 ≤ B i) :
    sInf (reducedSetFun F B '' binMat n m) = sInf (Set.range F) ∧
      sInf (Set.range (reducedSetFunFinset F B)) = sInf (Set.range F) ∧
      (∀ xstar : Fin n → Fin (m + 1), IsMinOn F Set.univ xstar →
        IsMinOn (reducedSetFun F B) (binMat n m) (thetaInv xstar)) ∧
      (∀ xstar : Fin n → Fin (m + 1), IsMinOn F Set.univ xstar →
        IsMinOn (reducedSetFunFinset F B) Set.univ (finsetOfBinMat (thetaInv xstar))) ∧
      (∀ Xstar ∈ binMat n m, IsMinOn (reducedSetFun F B) (binMat n m) Xstar →
        IsMinOn F Set.univ (thetaMap (piSetRed Xstar))) ∧
      (∀ Sstar : Finset (Fin n × Fin m), IsMinOn (reducedSetFunFinset F B) Set.univ Sstar →
        IsMinOn F Set.univ (thetaMap (piSetRed (binMatOfFinset Sstar)))) ∧
      ((∀ i, 0 < B i) → ∀ Xstar ∈ binMat n m, IsMinOn (reducedSetFun F B) (binMat n m) Xstar →
        Xstar ∈ rowAntitoneBinMat n m) := by
  have hF_le : ∀ X, F (thetaMap (piSetRed X)) ≤ reducedSetFun F B X := fun X ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hB i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have him_eq : reducedSetFun F B '' binMat n m = Set.range (reducedSetFunFinset F B) := by
    ext r; refine ⟨?_, fun ⟨S, h⟩ ↦ ⟨binMatOfFinset S, binMatOfFinset_mem_binMat S, h⟩⟩
    rintro ⟨X, hX, rfl⟩; refine ⟨finsetOfBinMat X, ?_⟩
    rw [reducedSetFunFinset_apply, binMatOfFinset_finsetOfBinMat hX]
  have hbdd : BddBelow (reducedSetFun F B '' binMat n m) := ⟨sInf (Set.range F), fun _ h ↦ by
    rcases h with ⟨X, _, rfl⟩
    exact (csInf_le (Set.finite_range F).bddBelow ⟨_, rfl⟩).trans (hF_le X)⟩
  have h0_mem : (0 : Matrix (Fin n) (Fin m) ℝ) ∈ binMat n m := fun _ _ ↦ by simp
  have hinf_eq : sInf (reducedSetFun F B '' binMat n m) = sInf (Set.range F) := by
    refine le_antisymm (le_csInf (Set.range_nonempty F) fun _ ⟨x, hx⟩ ↦ ?_)
      (le_csInf ⟨reducedSetFun F B 0, 0, h0_mem, rfl⟩ fun _ ⟨X, _, hX⟩ ↦
        hX ▸ (csInf_le (Set.finite_range F).bddBelow ⟨_, rfl⟩).trans (hF_le X))
    rw [← hx, ← reducedSetFun_thetaInv F B x]
    exact csInf_le hbdd ⟨thetaInv x,
      rowAntitoneBinMat_subset_binMat n m (thetaInv_mem_rowAntitoneBinMat x), rfl⟩
  refine ⟨hinf_eq, by rw [← him_eq, hinf_eq], fun xstar hx ↦ ?_, fun xstar hx ↦ ?_,
      fun Xstar _ hm ↦ ?_, fun Sstar hm ↦ ?_, fun hBpos Xstar _ hm ↦ ?_⟩
  · rw [isMinOn_iff] at hx ⊢; intro X _
    rw [reducedSetFun_thetaInv]; exact (hx _ (Set.mem_univ _)).trans (hF_le X)
  · rw [isMinOn_iff] at hx ⊢; intro S _
    rw [reducedSetFunFinset_apply, binMatOfFinset_finsetOfBinMat
        (rowAntitoneBinMat_subset_binMat n m (thetaInv_mem_rowAntitoneBinMat xstar)),
      reducedSetFun_thetaInv]
    exact (hx _ (Set.mem_univ _)).trans (hF_le _)
  · rw [isMinOn_iff] at hm ⊢; intro x _
    have h2 := hm (thetaInv x)
      (rowAntitoneBinMat_subset_binMat n m (thetaInv_mem_rowAntitoneBinMat x))
    rw [reducedSetFun_thetaInv] at h2; linarith [hF_le Xstar]
  · rw [isMinOn_iff] at hm ⊢; intro x _
    have h2 := hm (finsetOfBinMat (thetaInv x)) (Set.mem_univ _)
    simp only [reducedSetFunFinset_apply] at h2
    rw [binMatOfFinset_finsetOfBinMat
        (rowAntitoneBinMat_subset_binMat n m (thetaInv_mem_rowAntitoneBinMat x)),
      reducedSetFun_thetaInv] at h2
    linarith [hF_le (binMatOfFinset Sstar)]
  · rw [isMinOn_iff] at hm
    let Y := piSetRed Xstar
    have hpi := piSetRed_mem_rowAntitoneBinMat Xstar
    have hle := hm Y (rowAntitoneBinMat_subset_binMat n m hpi)
    rw [reducedSetFun_of_mem_rowAntitoneBinMat F B hpi, reducedSetFun_apply] at hle
    have hsum0 : ∑ i : Fin n, B i * ∑ j : Fin m, |Y i j - Xstar i j| = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hB i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hX_eq : Xstar = Y := by
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ mul_nonneg (hB i')
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsum0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1
        ((mul_eq_zero.1 hi).resolve_left (hBpos i).ne') j (Finset.mem_univ j)
      exact (sub_eq_zero.1 (abs_eq_zero.1 hj)).symm
    rw [hX_eq]; exact hpi

private lemma rowSum_piSetRed_sub {n m : ℕ} (S : Finset (Fin n × Fin m)) (i : Fin n) :
    ∑ j : Fin m, |piSetRed (binMatOfFinset S) i j - binMatOfFinset S i j| =
      (thetaMap (piSetRed (binMatOfFinset S)) i : ℝ) - ∑ j : Fin m, binMatOfFinset S i j := by
  have hpi := piSetRed_mem_rowAntitoneBinMat (binMatOfFinset S)
  have hcongr : ∑ j : Fin m, |piSetRed (binMatOfFinset S) i j - binMatOfFinset S i j| =
      ∑ j : Fin m, (piSetRed (binMatOfFinset S) i j - binMatOfFinset S i j) :=
    Finset.sum_congr rfl fun j _ ↦
      abs_of_nonneg (sub_nonneg.2 (le_piSetRed (binMatOfFinset_mem_binMat S) i j))
  have htheta : (thetaMap (piSetRed (binMatOfFinset S)) i : ℝ) =
      ∑ j : Fin m, piSetRed (binMatOfFinset S) i j := by
    simpa [Matrix.mulVec, dotProduct] using thetaMap_coe_eq_mulVec_one hpi i
  rw [hcongr, Finset.sum_sub_distrib, htheta]

private lemma rowSum_binMatOfFinset_modular {n m : ℕ} (S T : Finset (Fin n × Fin m))
    (i : Fin n) :
    ∑ j : Fin m, binMatOfFinset (S ∪ T) i j + ∑ j : Fin m, binMatOfFinset (S ∩ T) i j =
      ∑ j : Fin m, binMatOfFinset S i j + ∑ j : Fin m, binMatOfFinset T i j := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hS : (i, j) ∈ S <;> by_cases hT : (i, j) ∈ T <;>
    simp [binMatOfFinset_apply, hS, hT, add_comm]

/-- Submodularity of `F̃`: if `F` is submodular on `[0 : m]^n` and
`|F(y) - F(x)| ≤ ∑ i, B_i (y_i - x_i)` for `x ≤ y`, then `reducedSetFunFinset F B` is
submodular. -/
theorem isSubmodular_reducedSetFun {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ}
    (hFsub : IsSubmodularOn Set.univ F)
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ))) :
    TauCeti.IsSubmodular (reducedSetFunFinset F B) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  let x := thetaMap (piSetRed (binMatOfFinset S))
  let y := thetaMap (piSetRed (binMatOfFinset T))
  let xU := thetaMap (piSetRed (binMatOfFinset (S ∪ T)))
  let xI := thetaMap (piSetRed (binMatOfFinset (S ∩ T)))
  have hxU : xU = x ⊔ y := thetaMap_piSetRed_union S T
  have hxI : xI ≤ x ⊓ y := thetaMap_piSetRed_inter S T
  have hF_ineq : F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y :=
    hFsub x (Set.mem_univ x) y (Set.mem_univ y)
  have hB_ineq : F xI - F (x ⊓ y) ≤ ∑ i : Fin n, B i * (((x ⊓ y) i : ℝ) - (xI i : ℝ)) := by
    rw [← neg_sub]; exact (neg_le_abs _).trans (hBcond xI (x ⊓ y) hxI)
  have hsup_inf_real : ∀ i : Fin n, (xU i : ℝ) + ((x ⊓ y) i : ℝ) = (x i : ℝ) + (y i : ℝ) :=
    fun i ↦ by
      rw [hxU]; simp only [Pi.sup_apply, Pi.inf_apply]
      rcases le_total (x i) (y i) with h | h
      · rw [max_eq_right h, min_eq_left h, add_comm]
      · rw [max_eq_left h, min_eq_right h]
  have hpen :
      (∑ i : Fin n, B i * ∑ j : Fin m,
          |piSetRed (binMatOfFinset (S ∪ T)) i j - binMatOfFinset (S ∪ T) i j|) +
        (∑ i : Fin n, B i * ∑ j : Fin m,
          |piSetRed (binMatOfFinset (S ∩ T)) i j - binMatOfFinset (S ∩ T) i j|) -
        ((∑ i : Fin n, B i * ∑ j : Fin m,
          |piSetRed (binMatOfFinset S) i j - binMatOfFinset S i j|) +
        (∑ i : Fin n, B i * ∑ j : Fin m,
          |piSetRed (binMatOfFinset T) i j - binMatOfFinset T i j|)) =
        -∑ i : Fin n, B i * (((x ⊓ y) i : ℝ) - (xI i : ℝ)) := by
    simp_rw [rowSum_piSetRed_sub]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change B i * ((xU i : ℝ) - _) + B i * ((xI i : ℝ) - _) -
      (B i * ((x i : ℝ) - _) + B i * ((y i : ℝ) - _)) = -_
    linear_combination B i * (hsup_inf_real i - rowSum_binMatOfFinset_modular S T i)
  simp only [reducedSetFunFinset_apply, reducedSetFun_apply]
  change F xU + _ + (F xI + _) ≤ F x + _ + (F y + _)
  rw [hxU]; linarith

/-- DS set-function reduction: for `F = G - H` with `G, H` normalized submodular and
`B_H ≤ B_G`, `G̃` and `H̃` are normalized submodular set functions whose difference has the same
minimum as `F`. -/
theorem ds_setReduction {n m : ℕ} {F G H : (Fin n → Fin (m + 1)) → ℝ} {B_G B_H : Fin n → ℝ}
    (hG0 : G 0 = 0) (hH0 : H 0 = 0) (hGsub : IsSubmodularOn Set.univ G)
    (hHsub : IsSubmodularOn Set.univ H) (hEq : ∀ x, F x = G x - H x)
    (hBG : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |G y - G x| ≤ ∑ i : Fin n, B_G i * ((y i : ℝ) - (x i : ℝ)))
    (hBH : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |H y - H x| ≤ ∑ i : Fin n, B_H i * ((y i : ℝ) - (x i : ℝ)))
    (hBle : ∀ i, B_H i ≤ B_G i) :
    let Gtilde := reducedSetFunFinset G B_G
    let Htilde := reducedSetFunFinset H B_H
    Gtilde ∅ = 0 ∧ Htilde ∅ = 0 ∧
      TauCeti.IsSubmodular Gtilde ∧ TauCeti.IsSubmodular Htilde ∧
      (∀ S, Gtilde S - Htilde S = reducedSetFunFinset F (fun i ↦ B_G i - B_H i) S) ∧
      sInf (Set.range (fun S ↦ Gtilde S - Htilde S)) = sInf (Set.range F) ∧
      (∀ xstar : Fin n → Fin (m + 1), IsMinOn F Set.univ xstar →
        IsMinOn (fun S ↦ Gtilde S - Htilde S) Set.univ (finsetOfBinMat (thetaInv xstar))) ∧
      (∀ Sstar : Finset (Fin n × Fin m), IsMinOn (fun S ↦ Gtilde S - Htilde S) Set.univ Sstar →
        IsMinOn F Set.univ (thetaMap (piSetRed (binMatOfFinset Sstar)))) ∧
      ((∀ i, B_H i < B_G i) → ∀ Sstar : Finset (Fin n × Fin m),
        IsMinOn (fun S ↦ Gtilde S - Htilde S) Set.univ Sstar →
        binMatOfFinset Sstar ∈ rowAntitoneBinMat n m) := by
  intro Gtilde Htilde
  have hdiff : ∀ S, Gtilde S - Htilde S = reducedSetFunFinset F (fun i ↦ B_G i - B_H i) S := by
    intro S; simp only [Gtilde, Htilde, reducedSetFunFinset_apply, reducedSetFun_apply, hEq,
      sub_mul, Finset.sum_sub_distrib]; ring
  have hfun : (fun S ↦ Gtilde S - Htilde S) = reducedSetFunFinset F (fun i ↦ B_G i - B_H i) :=
    funext hdiff
  obtain ⟨_, hmin_range, _, hfwd, _, hbwd, hstrict⟩ :=
    reducedSetFun_min_eq (F := F) (B := fun i ↦ B_G i - B_H i) fun i ↦ sub_nonneg.2 (hBle i)
  refine ⟨by dsimp only [Gtilde]; rw [reducedSetFunFinset_empty, hG0],
    by dsimp only [Htilde]; rw [reducedSetFunFinset_empty, hH0],
    isSubmodular_reducedSetFun hGsub hBG, isSubmodular_reducedSetFun hHsub hBH,
    hdiff, hfun ▸ hmin_range, fun xstar hx ↦ hfun ▸ hfwd xstar hx,
    fun Sstar hS ↦ hbwd Sstar (hfun ▸ hS), fun hlt Sstar hS ↦ ?_⟩
  refine hstrict (fun i ↦ sub_pos.2 (hlt i)) (binMatOfFinset Sstar)
    (binMatOfFinset_mem_binMat Sstar) ?_
  rw [isMinOn_iff]; intro X hX
  have h1 := isMinOn_iff.1 hS (finsetOfBinMat X) (Set.mem_univ _)
  rwa [hdiff Sstar, hdiff (finsetOfBinMat X), reducedSetFunFinset_apply,
    reducedSetFunFinset_apply, binMatOfFinset_finsetOfBinMat hX] at h1

end SetReduction

section LipschitzBoundsAndErratum

open scoped InnerProductSpace Matrix.Norms.Frobenius

private lemma unit_step_bound {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ}
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (x : Fin n → Fin (m + 1)) (i : Fin n) (hx : (x i : ℕ) + 1 < m + 1) :
    |F (Function.update x i ⟨(x i : ℕ) + 1, hx⟩) - F x| ≤ B i := by
  let y := Function.update x i ⟨(x i : ℕ) + 1, hx⟩
  have hxy : x ≤ y := fun k ↦ by
    by_cases hki : k = i
    · subst hki; exact Fin.le_def.2 (by simp [y])
    · simp [y, hki]
  have hsum : ∑ k : Fin n, B k * ((y k : ℝ) - (x k : ℝ)) = B i := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [y, hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [y]
  exact (hBcond x y hxy).trans_eq hsum

/-- Direct continuous-extension Lipschitz bound: `f_↓` is `(√(nm) * Bmax)`-Lipschitz on
`rowAntitoneMat n m` in Frobenius norm. -/
theorem setReduction_direct_lipschitz {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ}
    {Bmax : ℝ} (hF0 : F 0 = 0) (hFsub : IsSubmodularOn Set.univ F)
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (hBmax_nn : 0 ≤ Bmax) (hBmax : ∀ i, B i ≤ Bmax) :
    ∀ X₁ ∈ rowAntitoneMat n m, ∀ X₂ ∈ rowAntitoneMat n m,
      |bachExtReal F X₁ - bachExtReal F X₂| ≤ √((n * m : ℕ) : ℝ) * Bmax * ‖X₁ - X₂‖ :=
  lem_SubgradBd hF0 hFsub ⟨hBmax_nn, fun x i hx ↦
    (unit_step_bound hBcond x i hx).trans (hBmax i)⟩

private lemma marginalReturn_reducedSetFunFinset_le {n m : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    {B : Fin n → ℝ} {Bmax : ℝ}
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (hBmax : ∀ i, B i ≤ Bmax) (S : Finset (Fin n × Fin m)) {i : Fin n} {j : Fin m}
    (hij : (i, j) ∉ S) :
    let x := thetaMap (piSetRed (binMatOfFinset S))
    let x' := thetaMap (piSetRed (binMatOfFinset (insert (i, j) S)))
    let d : ℕ := (x' i : ℕ) - (x i : ℕ)
    (∀ i' ≠ i, x' i' = x i') ∧ x ≤ x' ∧
      (reducedSetFunFinset F B (insert (i, j) S) - reducedSetFunFinset F B S) ^ 2 ≤
        ((1 + 4 * d * (d - 1) : ℕ) : ℝ) * Bmax ^ 2 := by
  intro x x' d
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hBnn : ∀ i', 0 ≤ B i' := fun i' ↦
    (abs_nonneg _).trans (unit_step_bound hBcond 0 i' (by simpa using Nat.lt_succ_of_le hm))
  have hx_other : ∀ i' ≠ i, x' i' = x i' := fun i' hi' ↦ by
    classical
    have hrow_eq : piSetRed (binMatOfFinset (insert (i, j) S)) i' =
        piSetRed (binMatOfFinset S) i' := by
      ext j'
      have hiff : (∃ j'' : Fin m, j' ≤ j'' ∧ binMatOfFinset (insert (i, j) S) i' j'' = 1) ↔
          (∃ j'' : Fin m, j' ≤ j'' ∧ binMatOfFinset S i' j'' = 1) :=
        exists_congr fun _ ↦ and_congr_right fun _ ↦ by
          simp [binMatOfFinset_apply, Prod.ext_iff, hi']
      by_cases h1 : piSetRed (binMatOfFinset S) i' j' = 1
      · rw [h1, (piSetRed_eq_one_iff _ _ _).2 (hiff.2 ((piSetRed_eq_one_iff _ _ _).1 h1))]
      · have h01 : piSetRed (binMatOfFinset S) i' j' = 0 ∨
            piSetRed (binMatOfFinset S) i' j' = 1 := by
          simpa using (piSetRed_mem_rowAntitoneBinMat _).2 i' j'
        have h0 : piSetRed (binMatOfFinset S) i' j' = 0 := h01.resolve_right h1
        rw [h0, (piSetRed_eq_zero_iff _ _ _).2 (mt hiff.1 ((piSetRed_eq_zero_iff _ _ _).1 h0))]
    ext; change (Finset.univ.filter fun j' : Fin m ↦
      piSetRed (binMatOfFinset (insert (i, j) S)) i' j' = 1).card =
      (Finset.univ.filter fun j' : Fin m ↦ piSetRed (binMatOfFinset S) i' j' = 1).card
    rw [hrow_eq]
  have hxx' : x ≤ x' := by
    rw [← thetaInv_le_iff, thetaInv_thetaMap (piSetRed_mem_rowAntitoneBinMat _),
      thetaInv_thetaMap (piSetRed_mem_rowAntitoneBinMat _)]
    exact piSetRed_mono (binMatOfFinset_mem_binMat _)
      (binMatOfFinset_le_iff.2 (Finset.subset_insert (i, j) S))
  have hrow_diff : ∑ j' : Fin m, binMatOfFinset (insert (i, j) S) i j' =
      (∑ j' : Fin m, binMatOfFinset S i j') + 1 := by
    have hsplit : ∀ j' : Fin m, binMatOfFinset (insert (i, j) S) i j' =
        binMatOfFinset S i j' + if j' = j then 1 else 0 := fun j' ↦ by
      by_cases hj' : j' = j
      · subst hj'; simp [binMatOfFinset_apply, hij]
      · simp [binMatOfFinset_apply, Prod.ext_iff, hj']
    simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp
  have hdiff_eq : reducedSetFunFinset F B (insert (i, j) S) - reducedSetFunFinset F B S =
      (F x' - F x) + B i * (((x' i : ℝ) - (x i : ℝ)) - 1) := by
    have hpen :
        (∑ i' : Fin n, B i' * ∑ j' : Fin m,
            |piSetRed (binMatOfFinset (insert (i, j) S)) i' j' -
              binMatOfFinset (insert (i, j) S) i' j'|) -
          (∑ i' : Fin n, B i' * ∑ j' : Fin m,
            |piSetRed (binMatOfFinset S) i' j' - binMatOfFinset S i' j'|) =
          B i * (((x' i : ℝ) - (x i : ℝ)) - 1) := by
      simp_rw [rowSum_piSetRed_sub]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [hrow_diff]
        change B i * ((x' i : ℝ) - _) - B i * ((x i : ℝ) - _) = _; ring
      · intro i' _ hi'
        have hs : ∑ j' : Fin m, binMatOfFinset (insert (i, j) S) i' j' =
            ∑ j' : Fin m, binMatOfFinset S i' j' :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [binMatOfFinset_apply, Prod.ext_iff, hi']
        change B i' * ((x' i' : ℝ) - _) - B i' * ((x i' : ℝ) - _) = 0
        rw [hx_other i' hi', hs, sub_self]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [reducedSetFunFinset_apply, reducedSetFun_apply]
    change (F x' + _) - (F x + _) = _; linarith [hpen]
  have hd_cast : ((x' i : ℝ) - (x i : ℝ)) = (d : ℝ) := by
    dsimp only [d]; rw [Nat.cast_sub (hxx' i)]
  have hF_bd : |F x' - F x| ≤ B i * (d : ℝ) := by
    have hsum : ∑ i' : Fin n, B i' * ((x' i' : ℝ) - (x i' : ℝ)) = B i * (d : ℝ) := by
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hx_other i' hi'])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), hd_cast]
    simpa [hsum] using hBcond x x' hxx'
  have habs_le : |reducedSetFunFinset F B (insert (i, j) S) - reducedSetFunFinset F B S| ≤
      ((if d = 0 then 1 else 2 * d - 1 : ℕ) : ℝ) * Bmax := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hle_i : (x i : ℕ) ≤ (x' i : ℕ) := hxx' i
      have hx_eq : x' = x := funext fun i' ↦ by
        by_cases hi' : i' = i
        · subst hi'; exact Fin.ext (by dsimp only [d] at hd0; omega)
        · exact hx_other i' hi'
      rw [hdiff_eq, hx_eq, sub_self, zero_add, sub_self, zero_sub, mul_neg, mul_one, abs_neg,
        abs_of_nonneg (hBnn i)]
      simpa [hd0] using hBmax i
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      have hpen_abs : |B i * (((x' i : ℝ) - (x i : ℝ)) - 1)| = B i * ((d : ℝ) - 1) := by
        rw [hd_cast, abs_mul, abs_of_nonneg (hBnn i), abs_of_nonneg (by linarith)]
      have htri : |reducedSetFunFinset F B (insert (i, j) S) - reducedSetFunFinset F B S| ≤
          B i * (2 * (d : ℝ) - 1) := by
        rw [hdiff_eq]
        calc |(F x' - F x) + B i * (((x' i : ℝ) - (x i : ℝ)) - 1)|
            ≤ |F x' - F x| + |B i * (((x' i : ℝ) - (x i : ℝ)) - 1)| := abs_add_le _ _
          _ ≤ B i * (d : ℝ) + B i * ((d : ℝ) - 1) := add_le_add hF_bd hpen_abs.le
          _ = B i * (2 * (d : ℝ) - 1) := by ring
      have hcast : ((if d = 0 then 1 else 2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
        simp only [hdpos.ne', ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ 2 * d),
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      exact htri.trans (calc B i * (2 * (d : ℝ) - 1)
          ≤ Bmax * (2 * (d : ℝ) - 1) := mul_le_mul_of_nonneg_right (hBmax i) (by linarith)
        _ = (2 * (d : ℝ) - 1) * Bmax := mul_comm _ _)
  have hsq : (reducedSetFunFinset F B (insert (i, j) S) - reducedSetFunFinset F B S) ^ 2 ≤
      (((if d = 0 then 1 else 2 * d - 1 : ℕ) : ℝ) * Bmax) ^ 2 := by
    rw [← sq_abs (reducedSetFunFinset F B (insert (i, j) S) - reducedSetFunFinset F B S)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hnat_id : (if d = 0 then 1 else 2 * d - 1) ^ 2 = 1 + 4 * d * (d - 1) := by
    cases d with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
        Nat.add_sub_cancel]; ring
  refine ⟨hx_other, hxx', hsq.trans_eq ?_⟩
  rw [mul_pow, ← Nat.cast_pow, hnat_id]

private lemma sum_sub_nat_monotone {N : ℕ} (g : Fin (N + 1) → ℕ) (hg : Monotone g) :
    ∑ r : Fin N, (g r.succ - g r.castSucc) = g (Fin.last N) - g 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, show ∑ r : Fin N, (g r.castSucc.succ - g r.castSucc.castSucc) =
      ∑ r : Fin N, (g r.succ.castSucc - g r.castSucc.castSucc) from
        Finset.sum_congr rfl fun r _ ↦ by rw [Fin.castSucc_succ],
      ih (fun k ↦ g k.castSucc) (fun _ _ h ↦ hg h)]
    have h1 : g (0 : Fin (N + 1)).castSucc ≤ g (Fin.last N).castSucc :=
      hg (show (0 : Fin (N + 1)).castSucc ≤ (Fin.last N).castSucc from Fin.zero_le _)
    have h2 : g (Fin.last N).castSucc ≤ g (Fin.last N).succ :=
      hg (Fin.castSucc_le_succ (Fin.last N))
    change (g (Fin.last N).castSucc - g (0 : Fin (N + 1)).castSucc) +
      (g (Fin.last N).succ - g (Fin.last N).castSucc) = g (Fin.last (N + 1)) - g 0
    have hlast : g (Fin.last (N + 1)) = g (Fin.last N).succ := rfl
    have hzero : g (0 : Fin (N + 2)) = g (0 : Fin (N + 1)).castSucc := rfl
    rw [hlast, hzero]; omega

/-- Sharp universal Lipschitz bound: `|f̃_↓(W₁) - f̃_↓(W₂)| ≤ √(n(4m² - 3m)) Bmax ‖W₁ - W₂‖`. -/
theorem lovaszExtension_reducedSetFun_lipschitz_sharp {n m : ℕ}
    {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ} {Bmax : ℝ}
    (hFsub : IsSubmodularOn Set.univ F)
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (hBmax_nn : 0 ≤ Bmax) (hBmax : ∀ i, B i ≤ Bmax)
    (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ) :
    |lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2) -
        lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2)| ≤
      √((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) * Bmax * ‖W₁ - W₂‖ := by
  let f := reducedSetFunFinset F B
  let f₀ : Finset (Fin n × Fin m) → ℝ := fun S ↦ f S - f ∅
  have hf₀_empty : f₀ ∅ = 0 := sub_self _
  have hf₀_sub : TauCeti.IsSubmodular f₀ := by
    have h := isSubmodular_reducedSetFun hFsub hBcond
    rw [TauCeti.isSubmodular_def] at h ⊢; intro S T; simp only [f₀]; linarith [h S T]
  have hlov_eq : ∀ w : Fin n × Fin m → ℝ, lovaszExtension f w = lovaszExtension f₀ w := fun w ↦ by
    rw [show f₀ = fun S ↦ f S + (-f ∅) from funext fun _ ↦ sub_eq_add_neg _ _,
      lovaszExtension_add_left, lovaszExtension_const_left, add_zero]
  have hbound_dir : ∀ A₁ A₂ : Matrix (Fin n) (Fin m) ℝ,
      lovaszExtension f (fun p ↦ A₁ p.1 p.2) - lovaszExtension f (fun p ↦ A₂ p.1 p.2) ≤
        √((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) * Bmax * ‖A₁ - A₂‖ := fun A₁ A₂ ↦ by
    let w₁ : Fin n × Fin m → ℝ := fun p ↦ A₁ p.1 p.2
    let w₂ : Fin n × Fin m → ℝ := fun p ↦ A₂ p.1 p.2
    obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w₁
    have hl1 := lovaszExtension_eq_sum_greedyVec f₀ hwσ
    have hl2 := sum_mul_le_lovaszExtension_of_mem_basePolyhedron hf₀_empty w₂
      (greedyVec_mem_basePolyhedron hf₀_empty hf₀_sub σ)
    rw [hlov_eq w₁, hlov_eq w₂]
    let G : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ greedyVec f₀ σ (i, j)
    have hinner : ∑ p : Fin n × Fin m, w₁ p * greedyVec f₀ σ p -
        ∑ p : Fin n × Fin m, w₂ p * greedyVec f₀ σ p = ⟪A₁ - A₂, G⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w₁, w₂, G]; ring
    have hdiff_le : lovaszExtension f₀ w₁ - lovaszExtension f₀ w₂ ≤ ⟪A₁ - A₂, G⟫_ℝ := by
      rw [← hinner]; linarith
    have hcs : lovaszExtension f₀ w₁ - lovaszExtension f₀ w₂ ≤ ‖A₁ - A₂‖ * ‖G‖ :=
      hdiff_le.trans ((le_abs_self _).trans (abs_real_inner_le_norm (A₁ - A₂) G))
    let c : Fin n → Fin (Fintype.card (Fin n × Fin m) + 1) → ℕ := fun i k ↦
      (thetaMap (piSetRed (binMatOfFinset (chainPrefix σ k))) i : ℕ)
    let d : Fin (Fintype.card (Fin n × Fin m)) → ℕ := fun r ↦
      c (σ r).1 r.succ - c (σ r).1 r.castSucc
    have hc_mono : ∀ i : Fin n, Monotone (c i) := fun i k₁ k₂ hk ↦ by
      have hle : thetaMap (piSetRed (binMatOfFinset (chainPrefix σ k₁))) ≤
          thetaMap (piSetRed (binMatOfFinset (chainPrefix σ k₂))) := by
        rw [← thetaInv_le_iff, thetaInv_thetaMap (piSetRed_mem_rowAntitoneBinMat _),
          thetaInv_thetaMap (piSetRed_mem_rowAntitoneBinMat _)]
        exact piSetRed_mono (binMatOfFinset_mem_binMat _)
          (binMatOfFinset_le_iff.2 (chainPrefix_mono σ hk))
      exact hle i
    have hc_other : ∀ i r, (σ r).1 ≠ i → c i r.succ = c i r.castSucc := fun i r hne ↦ by
      obtain ⟨hoth, _, _⟩ := marginalReturn_reducedSetFunFinset_le hBcond hBmax
        (chainPrefix σ r.castSucc) (i := (σ r).1) (j := (σ r).2) (notMem_chainPrefix_castSucc σ r)
      dsimp only [c]; rw [chainPrefix_succ]; exact congrArg Fin.val (hoth i hne.symm)
    have hsum_d : ∀ i : Fin n,
        ∑ r ∈ Finset.univ.filter (fun r ↦ (σ r).1 = i), d r ≤ m := fun i ↦ by
      have hsplit : ∑ r ∈ Finset.univ.filter (fun r ↦ (σ r).1 = i), d r =
          ∑ r : Fin (Fintype.card (Fin n × Fin m)), (c i r.succ - c i r.castSucc) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : (σ r).1 = i
        · simp [hr, d]
        · simp [hr, hc_other i r hr]
      rw [hsplit, sum_sub_nat_monotone (c i) (hc_mono i)]
      exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ
        (thetaMap (piSetRed (binMatOfFinset (chainPrefix σ (Fin.last _)))) i).isLt)
    have hcard_row : ∀ i : Fin n,
        (Finset.univ.filter (fun r : Fin (Fintype.card (Fin n × Fin m)) ↦ (σ r).1 = i)).card =
          m := fun i ↦ by
      have hbij : Finset.univ.filter (fun r ↦ (σ r).1 = i) = (Finset.univ : Finset (Fin m)).map
          ⟨fun j ↦ σ.symm (i, j), fun _ _ h ↦ congrArg Prod.snd (σ.symm.injective h)⟩ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hr ↦ ⟨(σ r).2, by
            change σ.symm (i, (σ r).2) = r; rw [← hr, Prod.mk.eta, σ.symm_apply_apply]⟩,
          fun ⟨j, hj⟩ ↦ by
            have hj' : σ.symm (i, j) = r := hj
            rw [← hj', σ.apply_symm_apply]⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hrow_bd : ∀ i : Fin n,
        (∑ r ∈ Finset.univ.filter (fun r ↦ (σ r).1 = i), (1 + 4 * d r * (d r - 1))) ≤
          4 * m ^ 2 - 3 * m := fun i ↦ by
      let S_i := Finset.univ.filter (fun r ↦ (σ r).1 = i)
      have h1 : ∑ r ∈ S_i, (1 + 4 * d r * (d r - 1)) ≤ ∑ r ∈ S_i, (1 + 4 * d r * (m - 1)) :=
        Finset.sum_le_sum fun r hr ↦ Nat.add_le_add_left (Nat.mul_le_mul_left (4 * d r)
          (Nat.sub_le_sub_right ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr).trans
            (hsum_d i)) 1)) 1
      have h2 : ∑ r ∈ S_i, (1 + 4 * d r * (m - 1)) =
          S_i.card + 4 * (∑ r ∈ S_i, d r) * (m - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_mul,
          ← Finset.mul_sum, mul_assoc]
      have h3 : S_i.card + 4 * (∑ r ∈ S_i, d r) * (m - 1) ≤ m + 4 * m * (m - 1) := by
        rw [hcard_row i]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right (m - 1)
          (Nat.mul_le_mul_left 4 (hsum_d i))) m
      have h4 : m + 4 * m * (m - 1) = 4 * m ^ 2 - 3 * m := by
        cases m with
        | zero => simp
        | succ k => rw [Nat.add_sub_cancel]; exact (Nat.sub_eq_of_eq_add (by ring)).symm
      exact h1.trans (h2.symm ▸ h3.trans_eq h4)
    have hGsq : ‖G‖ ^ 2 ≤ ((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) * Bmax ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp_rw [fun i j ↦ show ‖G i j‖ ^ (2 : ℝ) = (G i j) ^ 2 by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]]
      rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m ↦ (G p.1 p.2) ^ 2), ← Equiv.sum_comp σ]
      have hterm : ∀ r, (G (σ r).1 (σ r).2) ^ 2 ≤ ((1 + 4 * d r * (d r - 1) : ℕ) : ℝ) * Bmax ^ 2 :=
        fun r ↦ by
          have hg : G (σ r).1 (σ r).2 =
              f (chainPrefix σ r.succ) - f (chainPrefix σ r.castSucc) := by
            have hf₀_g : greedyVec f₀ σ = greedyVec f σ := greedyVec_sub_const f (f ∅) σ
            change greedyVec f₀ σ ((σ r).1, (σ r).2) = _
            rw [hf₀_g, greedyVec_sigma]
          have hm := (marginalReturn_reducedSetFunFinset_le hBcond hBmax (chainPrefix σ r.castSucc)
            (i := (σ r).1) (j := (σ r).2) (notMem_chainPrefix_castSucc σ r)).2.2
          rw [Prod.mk.eta, ← chainPrefix_succ] at hm
          change (f (chainPrefix σ r.succ) - f (chainPrefix σ r.castSucc)) ^ 2 ≤
            ((1 + 4 * d r * (d r - 1) : ℕ) : ℝ) * Bmax ^ 2 at hm
          rwa [hg]
      calc ∑ r, (G (σ r).1 (σ r).2) ^ 2
          ≤ ∑ r, ((1 + 4 * d r * (d r - 1) : ℕ) : ℝ) * Bmax ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (∑ r, ((1 + 4 * d r * (d r - 1) : ℕ) : ℝ)) * Bmax ^ 2 := by rw [← Finset.sum_mul]
        _ = ((∑ i : Fin n, ∑ r ∈ Finset.univ.filter (fun r ↦ (σ r).1 = i),
              (1 + 4 * d r * (d r - 1)) : ℕ) : ℝ) * Bmax ^ 2 := by
            push_cast; congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
              (g := fun r ↦ (σ r).1) (fun _ _ ↦ Finset.mem_univ _)]
        _ ≤ ((∑ _i : Fin n, (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) * Bmax ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.sum_le_sum fun i _ ↦ hrow_bd i))
              (sq_nonneg _)
        _ = ((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) * Bmax ^ 2 := by simp [Nat.cast_mul]
    have hnormG : ‖G‖ ≤ √((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) * Bmax := by
      have hs := Real.sqrt_le_sqrt hGsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq hBmax_nn] at hs
    exact hcs.trans ((mul_le_mul_of_nonneg_left hnormG (norm_nonneg _)).trans_eq (mul_comm _ _))
  refine abs_le.2 ⟨?_, hbound_dir W₁ W₂⟩
  have hrev := hbound_dir W₂ W₁; rw [norm_sub_rev] at hrev; linarith

private lemma lipschitz_of_nat_sq {n m C : ℕ} {F : (Fin n → Fin (m + 1)) → ℝ}
    {B : Fin n → ℝ} {Bmax : ℝ} (hFsub : IsSubmodularOn Set.univ F)
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (hBmax_nn : 0 ≤ Bmax) (hBmax : ∀ i, B i ≤ Bmax)
    (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ) (hnat : 4 * m ^ 2 - 3 * m ≤ C ^ 2 * m) :
    |lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2) -
        lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2)| ≤
      (C : ℝ) * √((n * m : ℕ) : ℝ) * Bmax * ‖W₁ - W₂‖ := by
  have hnat' : n * (4 * m ^ 2 - 3 * m) ≤ C ^ 2 * (n * m) :=
    (Nat.mul_le_mul_left n hnat).trans_eq (by ring)
  have hmul : ((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) ≤ (C : ℝ) ^ 2 * ((n * m : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using Nat.cast_le (α := ℝ).2 hnat'
  have hsqrt : √((n * (4 * m ^ 2 - 3 * m) : ℕ) : ℝ) ≤ (C : ℝ) * √((n * m : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt hmul).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)])
  exact (lovaszExtension_reducedSetFun_lipschitz_sharp hFsub hBcond hBmax_nn hBmax W₁ W₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hBmax_nn) (norm_nonneg _))

/-- Whenever `m ≠ 2` (`k ≠ 3`), the paper's stated bound `m √(nm) Bmax` holds. -/
theorem lovaszExtension_reducedSetFun_lipschitz_of_ne_two {n m : ℕ} (hm : m ≠ 2)
    {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ} {Bmax : ℝ}
    (hFsub : IsSubmodularOn Set.univ F)
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (hBmax_nn : 0 ≤ Bmax) (hBmax : ∀ i, B i ≤ Bmax)
    (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ) :
    |lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2) -
        lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2)| ≤
      (m : ℝ) * √((n * m : ℕ) : ℝ) * Bmax * ‖W₁ - W₂‖ := by
  refine lipschitz_of_nat_sq hFsub hBcond hBmax_nn hBmax W₁ W₂ ?_
  rcases Nat.lt_trichotomy m 2 with hlt | rfl | hgt
  · interval_cases m <;> norm_num
  · exact absurd rfl hm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    have h1 : 4 * m ≤ m ^ 2 + 3 := by nlinarith
    have h2 : 4 * m * m ≤ (m ^ 2 + 3) * m := Nat.mul_le_mul_right m h1
    exact Nat.sub_le_of_le_add (by linarith [show 4 * m * m = 4 * m ^ 2 by ring,
      show (m ^ 2 + 3) * m = m ^ 2 * m + 3 * m by ring])

/-- General repaired Lipschitz bound: `|f̃_↓(W₁) - f̃_↓(W₂)| ≤ (2m - 1)√(nm) Bmax ‖W₁ - W₂‖`. -/
theorem lovaszExtension_reducedSetFun_lipschitz {n m : ℕ}
    {F : (Fin n → Fin (m + 1)) → ℝ} {B : Fin n → ℝ} {Bmax : ℝ}
    (hFsub : IsSubmodularOn Set.univ F)
    (hBcond : ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)))
    (hBmax_nn : 0 ≤ Bmax) (hBmax : ∀ i, B i ≤ Bmax)
    (W₁ W₂ : Matrix (Fin n) (Fin m) ℝ) :
    |lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2) -
        lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2)| ≤
      ((2 * m - 1 : ℕ) : ℝ) * √((n * m : ℕ) : ℝ) * Bmax * ‖W₁ - W₂‖ := by
  refine lipschitz_of_nat_sq hFsub hBcond hBmax_nn hBmax W₁ W₂ ?_
  cases m with
  | zero => simp
  | succ r =>
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    have h1 : 4 * (r + 1) ≤ (2 * r + 1) ^ 2 + 3 := by nlinarith
    have h2 := Nat.mul_le_mul_right (r + 1) h1
    exact Nat.sub_le_of_le_add (by linarith [show 4 * (r + 1) * (r + 1) = 4 * (r + 1) ^ 2 by ring,
      show ((2 * r + 1) ^ 2 + 3) * (r + 1) = (2 * r + 1) ^ 2 * (r + 1) + 3 * (r + 1) by ring])

/-- Counterexample at `k = 3` (`m = 2`) for every `n ≥ 1`: `F(x) = ∑ i, x_i` with
`B_i = Bmax = 1` satisfies normalization, submodularity, `0 < B_i`, and the reduction condition,
yet `(2 : ℝ) * √(2n) * ‖W₂ - W₁‖ < |f̃_↓(W₂) - f̃_↓(W₁)|` at `W₁ = 0`, `W₂ = [0, 1; ...; 0, 1]`. -/
theorem erratum_setReduction_lip_k3_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let F : (Fin n → Fin 3) → ℝ := fun x ↦ ∑ i : Fin n, (x i : ℝ)
    let B : Fin n → ℝ := fun _ ↦ 1
    let W₁ : Matrix (Fin n) (Fin 2) ℝ := 0
    let W₂ : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 1 then 1 else 0
    F 0 = 0 ∧ IsSubmodularOn Set.univ F ∧ TauCeti.IsSubmodular (reducedSetFunFinset F B) ∧
      (∀ i, 0 < B i) ∧
      (∀ x y : Fin n → Fin 3, x ≤ y →
        |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ))) ∧
      (2 : ℝ) * √((n * 2 : ℕ) : ℝ) * 1 * ‖W₂ - W₁‖ <
        |lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2) -
          lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2)| := by
  intro F B W₁ W₂
  have hF0 : F 0 = 0 := by simp [F]
  have hFsub : IsSubmodularOn Set.univ F := by
    rw [isSubmodularOn_iff]; intro x _ y _; simp only [F, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases le_total (x i) (y i) with h | h
    · simp [max_eq_right h, min_eq_left h, add_comm]
    · simp [max_eq_left h, min_eq_right h]
  have hBcond : ∀ x y : Fin n → Fin 3, x ≤ y →
      |F y - F x| ≤ ∑ i : Fin n, B i * ((y i : ℝ) - (x i : ℝ)) := fun x y hxy ↦ by
    have hdiff : F y - F x = ∑ i : Fin n, ((y i : ℝ) - (x i : ℝ)) := by
      simp [F, Finset.sum_sub_distrib]
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (Nat.cast_le.2 (hxy i)))]
    simp [B]
  have hnorm : ‖W₂ - W₁‖ = √(n : ℝ) := by
    have hrow : ∀ i : Fin n, ∑ j : Fin 2, ‖W₂ i j‖ ^ (2 : ℝ) = 1 := fun i ↦ by
      rw [Fin.sum_univ_two]; simp [W₂]
    rw [show W₂ - W₁ = W₂ from sub_zero W₂, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1; rw [Finset.sum_congr rfl fun i _ ↦ hrow i]; simp
  have hf0 : reducedSetFunFinset F B ∅ = 0 := by rw [reducedSetFunFinset_empty, hF0]
  have hlov1 : lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2) = 0 := by
    rw [show (fun p : Fin n × Fin 2 ↦ W₁ p.1 p.2) = 0 from rfl, lovaszExtension_zero]
  let S₀ : Finset (Fin n × Fin 2) := Finset.univ.filter fun p : Fin n × Fin 2 ↦ (p.2 : ℕ) = 1
  have hlov2 : lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2) = 3 * (n : ℝ) := by
    have hind : (fun p : Fin n × Fin 2 ↦ W₂ p.1 p.2) = fun p ↦ if p ∈ S₀ then 1 else 0 := by
      ext p; simp [W₂, S₀]
    rw [hind, lovaszExtension_indicator_of_map_empty hf0 S₀, reducedSetFunFinset_apply]
    have hbin : binMatOfFinset S₀ = W₂ := by ext i j; simp [W₂, S₀]
    have hpi : piSetRed W₂ = Matrix.of fun (_ : Fin n) (_ : Fin 2) ↦ (1 : ℝ) := by
      ext i j; rw [Matrix.of_apply, piSetRed_eq_one_iff]; exact ⟨1, Fin.le_last j, by simp [W₂]⟩
    have htheta : thetaMap (piSetRed W₂) = fun _ ↦ Fin.last 2 := by
      ext i
      have h1 : (thetaMap (piSetRed W₂) i : ℝ) = 2 := by
        rw [thetaMap_coe_eq_mulVec_one (piSetRed_mem_rowAntitoneBinMat W₂) i]
        simp [Matrix.mulVec, dotProduct, hpi]
      have h2 : ((thetaMap (piSetRed W₂) i : ℕ) : ℝ) = ((Fin.last 2 : ℕ) : ℝ) := by
        simpa using h1
      exact Nat.cast_injective h2
    have hpen : ∑ i : Fin n, B i * ∑ j : Fin 2, |piSetRed W₂ i j - W₂ i j| = (n : ℝ) := by
      calc ∑ i : Fin n, B i * ∑ j : Fin 2, |piSetRed W₂ i j - W₂ i j|
          = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Fin.sum_univ_two]; simp [B, hpi, W₂]
        _ = (n : ℝ) := by simp
    rw [hbin, reducedSetFun_apply, hpen, htheta]; simp [F]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsq : ((2 : ℝ) * √((n * 2 : ℕ) : ℝ) * 1 * √(n : ℝ)) ^ 2 < (3 * (n : ℝ)) ^ 2 := by
    rw [mul_one, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; nlinarith
  have hlt : (2 : ℝ) * √((n * 2 : ℕ) : ℝ) * 1 * ‖W₂ - W₁‖ < 3 * (n : ℝ) := by
    rw [hnorm]; exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hval : |lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₂ p.1 p.2) -
      lovaszExtension (reducedSetFunFinset F B) (fun p ↦ W₁ p.1 p.2)| = 3 * (n : ℝ) := by
    rw [hlov2, hlov1, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))]
  exact ⟨hF0, hFsub, isSubmodular_reducedSetFun hFsub hBcond, fun _ ↦ zero_lt_one, hBcond,
    hval ▸ hlt⟩

end LipschitzBoundsAndErratum

section QuadraticExample

open scoped Matrix

/-- Quadratic form `F(x) = (1/2) xᵀ Q x`. -/
noncomputable def quadSetRedFun {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x)

theorem quadSetRedFun_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadSetRedFun Q = fun x ↦ (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) := rfl

@[simp, grind =]
theorem quadSetRedFun_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadSetRedFun Q x = (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) := rfl

/-- When `Q` has nonpositive off-diagonal entries, `quadSetRedFun Q` is submodular on
`[-1, 1]^n`. -/
theorem isSubmodularOn_quadSetRedFun {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i j : Fin n, i ≠ j → Q i j ≤ 0) :
    IsSubmodularOn (boxIcc (-1) 1) (quadSetRedFun Q) := by
  have hsmul := (isSubmodularOn_quad_add_linear (boxIcc (-1 : Fin n → ℝ) 1) Q 0 fun i j hij ↦
    add_nonpos (hQ i j hij) (hQ j i hij.symm)).smul_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  convert hsmul using 1; ext x; simp [quadSetRedFun_apply]

/-- `ℓ₁`-Lipschitz bound on `[-1, 1]^n`: if `Qᵀ = Q` and `∑ j, |Q i j| ≤ L` for all `i`, then
`|F(x) - F(y)| ≤ L ‖x - y‖₁` on `boxIcc (-1) 1`. -/
theorem quadSetRed_lipschitz_l1 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hSymm : Qᵀ = Q)
    {L : ℝ} (hL : ∀ i : Fin n, ∑ j : Fin n, |Q i j| ≤ L)
    {x y : Fin n → ℝ} (hx : x ∈ boxIcc (-1) 1) (hy : y ∈ boxIcc (-1) 1) :
    |quadSetRedFun Q x - quadSetRedFun Q y| ≤ L * ∑ i : Fin n, |x i - y i| := by
  have hcross : dotProduct y (Q *ᵥ x) = dotProduct x (Q *ᵥ y) := by
    calc dotProduct y (Q *ᵥ x)
        = ∑ j : Fin n, x j * ∑ i : Fin n, Qᵀ j i * y i := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Matrix.transpose_apply]; ring
      _ = dotProduct x (Q *ᵥ y) := by rw [hSymm]; rfl
  have hdiff : quadSetRedFun Q x - quadSetRedFun Q y =
      (1 / 2 : ℝ) * dotProduct (x - y) (Q *ᵥ (x + y)) := by
    simp only [quadSetRedFun_apply, Matrix.mulVec_add, dotProduct_add, sub_dotProduct, hcross]
    ring
  have hrow_bd : ∀ i : Fin n, |(Q *ᵥ (x + y)) i| ≤ 2 * L := fun i ↦ by
    have hxy : ∀ j : Fin n, |x j + y j| ≤ 2 := fun j ↦ by
      have hxj := (mem_boxIcc_iff (-1) 1 x).1 hx j
      have hyj := (mem_boxIcc_iff (-1) 1 y).1 hy j
      simp only [Pi.neg_apply, Pi.one_apply] at hxj hyj
      exact (abs_add_le _ _).trans (by linarith [abs_le.2 hxj, abs_le.2 hyj])
    calc |(Q *ᵥ (x + y)) i|
        = |∑ j : Fin n, Q i j * (x j + y j)| := rfl
      _ ≤ ∑ j : Fin n, |Q i j * (x j + y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, |Q i j| * 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxy j) (abs_nonneg _)
      _ ≤ 2 * L := by
          rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hL i) (by norm_num)
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |dotProduct (x - y) (Q *ᵥ (x + y))|
      ≤ (1 / 2 : ℝ) * ∑ i : Fin n, |(x i - y i) * (Q *ᵥ (x + y)) i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, |x i - y i| * (2 * L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrow_bd i) (abs_nonneg _)) (by norm_num)
    _ = L * ∑ i : Fin n, |x i - y i| := by rw [← Finset.sum_mul]; ring

/-- Uniform grid map `[0 : m]^n → [-1, 1]^n` given by `m_i(x) = (2 / m) x_i - 1`. -/
noncomputable def quadSetRedMap {n : ℕ} (m : ℕ) (x : Fin n → Fin (m + 1)) : Fin n → ℝ :=
  fun i ↦ 2 / (m : ℝ) * (x i : ℝ) - 1

theorem quadSetRedMap_mem_boxIcc {n : ℕ} (m : ℕ) (x : Fin n → Fin (m + 1)) :
    quadSetRedMap m x ∈ boxIcc (-1) 1 := by
  rw [mem_boxIcc_iff]; intro i
  by_cases hm : m = 0
  · subst hm; simp [quadSetRedMap]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    have hx_le : ((x i : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (x i).isLt
    have hdiv_nn : 0 ≤ 2 / (m : ℝ) * (x i : ℝ) := by positivity
    have hdiv_le : 2 / (m : ℝ) * (x i : ℝ) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans_eq (div_mul_cancel₀ 2 hm_pos.ne')
    simp only [quadSetRedMap, Pi.neg_apply, Pi.one_apply]; exact ⟨by linarith, by linarith⟩

/-- Discretized quadratic objective `F'(x) = quadSetRedFun Q (quadSetRedMap m x)` on
`[0 : m]^n`. -/
noncomputable def quadSetRedDiscretized {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (x : Fin n → Fin (m + 1)) : ℝ :=
  quadSetRedFun Q (quadSetRedMap m x)

theorem quadSetRedDiscretized_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    quadSetRedDiscretized Q m = fun x ↦ quadSetRedFun Q (quadSetRedMap m x) := rfl

@[simp, grind =]
theorem quadSetRedDiscretized_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (x : Fin n → Fin (m + 1)) :
    quadSetRedDiscretized Q m x = quadSetRedFun Q (quadSetRedMap m x) := rfl

/-- Submodularity of `quadSetRedDiscretized Q m`. -/
theorem isSubmodularOn_quadSetRedDiscretized {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ i j : Fin n, i ≠ j → Q i j ≤ 0) (m : ℕ) :
    IsSubmodularOn Set.univ (quadSetRedDiscretized Q m) := by
  have hsub := isSubmodularOn_quadSetRedFun hQ
  have hmono : Monotone (fun t : Fin (m + 1) ↦ 2 / (m : ℝ) * (t : ℝ) - 1) := fun _ _ hab ↦
    sub_le_sub_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hab) (by positivity)) 1
  have hsup : ∀ x y : Fin n → Fin (m + 1),
      quadSetRedMap m (x ⊔ y) = quadSetRedMap m x ⊔ quadSetRedMap m y :=
    fun _ _ ↦ funext fun _ ↦ hmono.map_max
  have hinf : ∀ x y : Fin n → Fin (m + 1),
      quadSetRedMap m (x ⊓ y) = quadSetRedMap m x ⊓ quadSetRedMap m y :=
    fun _ _ ↦ funext fun _ ↦ hmono.map_min
  rw [isSubmodularOn_iff] at hsub ⊢; intro x _ y _
  simp only [quadSetRedDiscretized_apply, hsup, hinf]
  exact hsub _ (quadSetRedMap_mem_boxIcc m x) _ (quadSetRedMap_mem_boxIcc m y)

/-- Discretized quadratic reduction condition: for `1 ≤ m`, `Qᵀ = Q`, and `∑ j, |Q i j| ≤ L`,
`quadSetRedDiscretized Q m` satisfies `|F'(y) - F'(x)| ≤ ∑ i, (2L / m)(y_i - x_i)` for `x ≤ y`. -/
theorem quadSetRedDiscretized_reduction_condition {n m : ℕ} (hm : 1 ≤ m)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hSymm : Qᵀ = Q)
    {L : ℝ} (hL : ∀ i : Fin n, ∑ j : Fin n, |Q i j| ≤ L) :
    ∀ x y : Fin n → Fin (m + 1), x ≤ y →
      |quadSetRedDiscretized Q m y - quadSetRedDiscretized Q m x| ≤
        ∑ i : Fin n, (2 * L / (m : ℝ)) * ((y i : ℝ) - (x i : ℝ)) := by
  intro x y hxy
  have hsum_eq : L * ∑ i : Fin n, |quadSetRedMap m y i - quadSetRedMap m x i| =
      ∑ i : Fin n, (2 * L / (m : ℝ)) * ((y i : ℝ) - (x i : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : quadSetRedMap m y i - quadSetRedMap m x i =
        2 / (m : ℝ) * ((y i : ℝ) - (x i : ℝ)) := by simp only [quadSetRedMap]; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.2 (Nat.cast_le.2 (hxy i))))]; ring
  simpa only [quadSetRedDiscretized_apply, ← hsum_eq] using
    quadSetRed_lipschitz_l1 hSymm hL (quadSetRedMap_mem_boxIcc m y) (quadSetRedMap_mem_boxIcc m x)

/-- Submodular set reduction of the discretized quadratic problem: `F̃` is submodular on
`Finset (Fin n × Fin m)`, has the same minimum as `F'` when `0 ≤ L`, and recovers minimizers of
`F'` via `Θ(π(X*))` (and `Θ(X*)` when `0 < L`). -/
theorem isSubmodular_reducedSetFun_quadSetRedDiscretized {n m : ℕ} (hm : 1 ≤ m)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hSymm : Qᵀ = Q)
    (hQ : ∀ i j : Fin n, i ≠ j → Q i j ≤ 0)
    {L : ℝ} (hL : ∀ i : Fin n, ∑ j : Fin n, |Q i j| ≤ L) :
    let F' := quadSetRedDiscretized Q m
    let B : Fin n → ℝ := fun _ ↦ 2 * L / (m : ℝ)
    TauCeti.IsSubmodular (reducedSetFunFinset F' B) ∧
      (0 ≤ L → sInf (Set.range (reducedSetFunFinset F' B)) = sInf (Set.range F') ∧
        ∀ Sstar : Finset (Fin n × Fin m),
          IsMinOn (reducedSetFunFinset F' B) Set.univ Sstar →
          IsMinOn F' Set.univ (thetaMap (piSetRed (binMatOfFinset Sstar)))) ∧
      (0 < L → ∀ Sstar : Finset (Fin n × Fin m),
        IsMinOn (reducedSetFunFinset F' B) Set.univ Sstar →
        binMatOfFinset Sstar ∈ rowAntitoneBinMat n m ∧
          IsMinOn F' Set.univ (thetaMap (binMatOfFinset Sstar))) := by
  intro F' B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  refine ⟨isSubmodular_reducedSetFun (isSubmodularOn_quadSetRedDiscretized hQ m)
      (quadSetRedDiscretized_reduction_condition hm hSymm hL),
    fun hL0 ↦ ?_, fun hLpos Sstar hmin ↦ ?_⟩
  · have heq := reducedSetFun_min_eq (F := F') (B := B)
      fun _ ↦ div_nonneg (by linarith) hm_pos.le
    exact ⟨heq.2.1, heq.2.2.2.2.2.1⟩
  · have hBpos : ∀ i, 0 < B i := fun _ ↦ div_pos (by linarith) hm_pos
    have heq := reducedSetFun_min_eq (F := F') (B := B) (fun i ↦ (hBpos i).le)
    have hXmin : IsMinOn (reducedSetFun F' B) (binMat n m) (binMatOfFinset Sstar) := by
      rw [isMinOn_iff] at hmin ⊢; intro X hX
      rw [← binMatOfFinset_finsetOfBinMat hX, ← reducedSetFunFinset_apply]
      exact hmin (finsetOfBinMat X) (Set.mem_univ _)
    have hrow := heq.2.2.2.2.2.2 hBpos _ (binMatOfFinset_mem_binMat Sstar) hXmin
    have hfmin := heq.2.2.2.2.2.1 Sstar hmin
    rw [piSetRed_eq_self hrow] at hfmin; exact ⟨hrow, hfmin⟩

end QuadraticExample

end Papers.arxiv_2506_07952
