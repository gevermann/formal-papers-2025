module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Marionnet, "Minimizing numerical
   radius of weighted cyclic matrices under permutation of the weights", arXiv:2512.17399,
   https://arxiv.org/abs/2512.17399, DOI: https://doi.org/10.1016/j.laa.2026.02.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2512_17399.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral and Dihedral Foundations for Weighted Cyclic Matrices

Spectral, Perron–Frobenius, and dihedral-symmetry foundations for Simon Marionnet, *Minimizing
numerical radius of weighted cyclic matrices under permutation of the weights*
(`arXiv:2512.17399`, DOI `10.1016/j.laa.2026.02.007`).

## Main results

* `numericalRange_weightedCyclic_mul_mem_dihedral`,
  `numericalRadius_weightedCyclic_mul_mem_dihedral`: invariance of the numerical range and radius
  of $A_\sigma$ under right multiplication by $H_n$.
* `exists_isCanonicalRep_mul_mem_dihedral`, `eq_of_isCanonicalRep_mul_mem_dihedral`,
  `card_dihedralSubgroup_six`, `card_canonicalReps_six`,
  `mem_minimizingQuot_iff_exists_canonicalRep`: canonical coset representatives of $S_n / H_n$.
* `numericalRadius_map_ofReal_eq_perronRoot_realPart`, `two_mul_numericalRadius_weightedCyclic`:
  Li–Tam–Wu identification $w(A) = \rho(\mathrm{Re}(A))$ for entrywise nonnegative real matrices
  and $2 w(A_\sigma) = \rho(2\mathrm{Re}(A_\sigma))$.
* `isIrreducible_twoReWeightedCyclic`: irreducibility of $2\mathrm{Re}(A_\sigma)$ for valid
  weights.
* `charpoly_twoReWeightedCyclic`, `charpoly_twoReWeightedCyclic_ne_paper_plus_sign`: exact
  characteristic polynomial of $2\mathrm{Re}(A_\sigma)$ for $n = 6$ and counterexample to the
  sign typo in the constant term.
* `reducedPoly_monic`, `reducedPoly_natDegree`, `two_mul_numericalRadius_pos`,
  `reducedPoly_splits_and_simple_top_root`, `reducedPoly_eval_four_mul_sq_eq_zero`,
  `le_four_mul_sq_of_reducedPoly_eval_eq_zero`: real-rootedness and simplicity of the largest root
  $(2 w(A_\sigma))^2$ of the reduced cubic $P_{\sigma,a}$.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_17399

/-! ### 1. Dihedral invariance and canonical representatives of $S_n / H_n$ -/

private lemma fin_neg_add_one_eq_rev {n : ℕ} [NeZero n] (i : Fin n) : -(i + 1) = i.rev := by
  apply neg_eq_of_add_eq_zero_right
  ext
  have hi : i.val < n := i.isLt
  have hn : 0 < n := NeZero.pos n
  simp only [Fin.val_add, Fin.val_one', Fin.val_rev, Fin.val_zero]
  have hsum : i.val + 1 + (n - (i.val + 1)) = n := by omega
  rw [Nat.add_mod_mod, Nat.mod_add_mod, hsum, Nat.mod_self]

private lemma fin_ofNat_add {n : ℕ} [NeZero n] (a b : ℕ) :
    Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  ext
  simp [Fin.val_add]

private def permMatC {n : ℕ} (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = τ j then 1 else 0

private lemma permMatC_mem_unitaryGroup {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permMatC τ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [permMatC, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (τ⁻¹ i)]
  · simp [eq_comm]
  · intro k _ hk
    have hne : i ≠ τ k := fun h ↦ hk (by simp [h])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMatC_conjTranspose_mul_mul {n : ℕ} (τ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ((permMatC τ)ᴴ * A * permMatC τ) i j = A (τ i) (τ j) := by
  simp only [Matrix.mul_apply, permMatC, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (τ i)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma numericalRange_map_ofReal_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal)ᴴ.numericalRange = (A.map Complex.ofReal).numericalRange := by
  rw [Matrix.numericalRange_conjTranspose]
  have hstar : ∀ z ∈ (A.map Complex.ofReal).numericalRange,
      star z ∈ (A.map Complex.ofReal).numericalRange := by
    intro z hz
    rw [Matrix.mem_numericalRange_iff_exists_dotProduct] at hz ⊢
    rcases hz with ⟨x, hx, rfl⟩
    refine ⟨WithLp.toLp 2 (star x.ofLp), ?_, ?_⟩
    · have hnorm : ‖WithLp.toLp 2 (star x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq]
      nlinarith [norm_nonneg (WithLp.toLp 2 (star x.ofLp)), norm_nonneg x, hx]
    · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
        star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hstar w hw,
    fun hz ↦ ⟨star z, hstar z hz, star_star z⟩⟩

/-- Right multiplication by the cyclic shift `cyclePerm n` preserves the numerical range of
$A_\mu$. -/
theorem numericalRange_weightedCyclic_mul_cyclePerm {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (μ : Equiv.Perm (Fin n)) :
    (weightedCyclicMatrixC a (μ * cyclePerm n)).numericalRange =
      (weightedCyclicMatrixC a μ).numericalRange := by
  have hmat :
      (permMatC (cyclePerm n))ᴴ * weightedCyclicMatrixC a μ * permMatC (cyclePerm n) =
        weightedCyclicMatrixC a (μ * cyclePerm n) := by
    ext i j
    rw [permMatC_conjTranspose_mul_mul]
    simp only [weightedCyclicMatrixC_apply, weightedCyclicMatrix_apply, Equiv.Perm.mul_apply,
      cyclePerm_apply, sub_add_cancel]
    simp [sub_eq_iff_eq_add]
  rw [← hmat]
  exact Matrix.numericalRange_conjTranspose_mul_mul_unitary
    (permMatC_mem_unitaryGroup (cyclePerm n)) (weightedCyclicMatrixC a μ)

/-- Right multiplication by the reflection `reflectPerm n` preserves the numerical range of
$A_\mu$. -/
theorem numericalRange_weightedCyclic_mul_reflectPerm {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (μ : Equiv.Perm (Fin n)) :
    (weightedCyclicMatrixC a (μ * reflectPerm n)).numericalRange =
      (weightedCyclicMatrixC a μ).numericalRange := by
  let τ : Equiv.Perm (Fin n) := Equiv.neg (Fin n)
  have hmat :
      (permMatC τ)ᴴ * (weightedCyclicMatrixC a μ)ᴴ * permMatC τ =
        weightedCyclicMatrixC a (μ * reflectPerm n) := by
    ext i j
    rw [permMatC_conjTranspose_mul_mul]
    simp only [Matrix.conjTranspose_apply, weightedCyclicMatrixC_apply, weightedCyclicMatrix_apply,
      Equiv.Perm.mul_apply, reflectPerm_apply, τ, Equiv.neg_apply]
    have hiff : -i = -j + 1 ↔ j = i + 1 := by
      constructor <;> intro h
      · have h1 := congrArg (fun x ↦ x + j + i) h
        abel_nf at h1
        simpa [add_comm] using h1
      · rw [h]
        abel
    by_cases h : j = i + 1
    · have h' : -i = -j + 1 := hiff.mpr h
      have hj : -j = i.rev := by rw [h, fin_neg_add_one_eq_rev]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        hj, Complex.star_def, Complex.conj_ofReal]
    · have h' : ¬(-i = -j + 1) := mt hiff.mp h
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
      simp
  rw [← hmat, Matrix.numericalRange_conjTranspose_mul_mul_unitary (permMatC_mem_unitaryGroup τ),
    weightedCyclicMatrixC_def, numericalRange_map_ofReal_conjTranspose]

/-- Right multiplication by any element of the dihedral subgroup $H_n$ preserves the numerical
range of $A_\mu$. -/
theorem numericalRange_weightedCyclic_mul_mem_dihedral {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (μ : Equiv.Perm (Fin n)) {h : Equiv.Perm (Fin n)} (hh : h ∈ dihedralSubgroup n) :
    (weightedCyclicMatrixC a (μ * h)).numericalRange =
      (weightedCyclicMatrixC a μ).numericalRange := by
  rw [dihedralSubgroup_def] at hh
  induction hh using Subgroup.closure_induction generalizing μ with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact numericalRange_weightedCyclic_mul_cyclePerm a μ
    · exact numericalRange_weightedCyclic_mul_reflectPerm a μ
  | one => simp
  | mul x y _ _ hx hy =>
    rw [← mul_assoc, hy (μ * x), hx μ]
  | inv x _ hx =>
    have hinv := hx (μ * x⁻¹)
    rw [inv_mul_cancel_right] at hinv
    exact hinv.symm

/-- Right multiplication by any element of the dihedral subgroup $H_n$ preserves the numerical
radius of $A_\mu$. -/
theorem numericalRadius_weightedCyclic_mul_mem_dihedral {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (μ : Equiv.Perm (Fin n)) {h : Equiv.Perm (Fin n)} (hh : h ∈ dihedralSubgroup n) :
    (weightedCyclicMatrixC a (μ * h)).numericalRadius =
      (weightedCyclicMatrixC a μ).numericalRadius := by
  rw [Matrix.numericalRadius_def, numericalRange_weightedCyclic_mul_mem_dihedral a μ hh,
    ← Matrix.numericalRadius_def]

private lemma inv_cyclePerm_pow_apply {n : ℕ} [NeZero n] (m : ℕ) (i : Fin n) :
    (((cyclePerm n)⁻¹) ^ m) i = i + Fin.ofNat n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have hinv : (cyclePerm n)⁻¹ (i + Fin.ofNat n m) = i + Fin.ofNat n m + 1 := by
      apply (cyclePerm n).injective
      simp [cyclePerm_apply]
    rw [hinv, fin_ofNat_add, add_assoc]
    rfl

private lemma reflect_mul_cycle_apply {n : ℕ} [NeZero n] (i : Fin n) :
    (reflectPerm n * cyclePerm n) i = -i := by
  rw [Equiv.Perm.mul_apply, reflectPerm_apply, cyclePerm_apply, ← fin_neg_add_one_eq_rev,
    sub_add_cancel]

private lemma fin_one_ne_neg_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    (1 : Fin n) ≠ -(1 : Fin n) := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = -(1 : Fin n) + 1 := by rw [← h]
      _ = 0 := neg_add_cancel 1
  have hv := congrArg Fin.val h2
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
  omega

/-- Every permutation $\sigma \in S_n$ ($n \ge 3$) has a canonical coset representative in
$\sigma H_n$. -/
theorem exists_isCanonicalRep_mul_mem_dihedral {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (σ : Equiv.Perm (Fin n)) :
    ∃ h ∈ dihedralSubgroup n, IsCanonicalRep (σ * h) := by
  let h₁ : Equiv.Perm (Fin n) := ((cyclePerm n)⁻¹) ^ (σ⁻¹ 0).val
  have hh₁ : h₁ ∈ dihedralSubgroup n :=
    Subgroup.pow_mem _ (Subgroup.inv_mem _ (cyclePerm_mem_dihedralSubgroup n)) _
  let τ : Equiv.Perm (Fin n) := σ * h₁
  have hτ0 : τ 0 = 0 := by
    simp only [τ, h₁, Equiv.Perm.mul_apply, inv_cyclePerm_pow_apply, zero_add,
      Fin.ofNat_val_eq_self]
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hne : τ (1 : Fin n) ≠ τ (-(1 : Fin n)) :=
    fun h ↦ fin_one_ne_neg_one hn (τ.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨h₁, hh₁, isCanonicalRep_iff.mpr ⟨hτ0, hlt⟩⟩
  · let r : Equiv.Perm (Fin n) := reflectPerm n * cyclePerm n
    have hr : r ∈ dihedralSubgroup n :=
      Subgroup.mul_mem _ (reflectPerm_mem_dihedralSubgroup n) (cyclePerm_mem_dihedralSubgroup n)
    refine ⟨h₁ * r, Subgroup.mul_mem _ hh₁ hr, isCanonicalRep_iff.mpr ⟨?_, ?_⟩⟩
    · rw [← mul_assoc, Equiv.Perm.mul_apply, reflect_mul_cycle_apply, neg_zero]
      exact hτ0
    · change τ (r (1 : Fin n)) < τ (r (-(1 : Fin n)))
      simp only [r, reflect_mul_cycle_apply, neg_neg]
      exact hgt

private lemma mem_dihedralSubgroup_iff_affine {n : ℕ} [NeZero n] (h : Equiv.Perm (Fin n)) :
    h ∈ dihedralSubgroup n ↔ ∃ c : Fin n, (∀ i, h i = i + c) ∨ (∀ i, h i = -i + c) := by
  constructor
  · intro hh
    rw [dihedralSubgroup_def] at hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨-1, Or.inl fun i ↦ by simp [cyclePerm_apply, sub_eq_add_neg]⟩
      · refine ⟨-1, Or.inr fun i ↦ ?_⟩
        rw [reflectPerm_apply, ← fin_neg_add_one_eq_rev, neg_add]
    | one => exact ⟨0, Or.inl fun i ↦ by simp⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨cx, hx | hx⟩ <;> rcases hy with ⟨cy, hy | hy⟩
      · exact ⟨cy + cx, Or.inl fun i ↦ by simp [Equiv.Perm.mul_apply, hx, hy, add_assoc]⟩
      · exact ⟨cy + cx, Or.inr fun i ↦ by simp [Equiv.Perm.mul_apply, hx, hy, add_assoc]⟩
      · refine ⟨-cy + cx, Or.inr fun i ↦ ?_⟩
        rw [Equiv.Perm.mul_apply, hy, hx]
        abel
      · refine ⟨-cy + cx, Or.inl fun i ↦ ?_⟩
        rw [Equiv.Perm.mul_apply, hy, hx]
        abel
    | inv x _ hx =>
      rcases hx with ⟨c, hx | hx⟩
      · refine ⟨-c, Or.inl fun i ↦ ?_⟩
        apply x.injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hx]
        abel
      · refine ⟨c, Or.inr fun i ↦ ?_⟩
        apply x.injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hx]
        abel
  · rintro ⟨c, hc | hc⟩
    · have heq : h = ((cyclePerm n)⁻¹) ^ c.val := by
        ext i; rw [hc i, inv_cyclePerm_pow_apply, Fin.ofNat_val_eq_self]
      rw [heq]
      exact Subgroup.pow_mem _ (Subgroup.inv_mem _ (cyclePerm_mem_dihedralSubgroup n)) _
    · have heq : h = (((cyclePerm n)⁻¹) ^ c.val) * (reflectPerm n * cyclePerm n) := by
        ext i
        rw [hc i, Equiv.Perm.mul_apply, reflect_mul_cycle_apply, inv_cyclePerm_pow_apply,
          Fin.ofNat_val_eq_self]
      rw [heq]
      exact Subgroup.mul_mem _
        (Subgroup.pow_mem _ (Subgroup.inv_mem _ (cyclePerm_mem_dihedralSubgroup n)) _)
        (Subgroup.mul_mem _ (reflectPerm_mem_dihedralSubgroup n) (cyclePerm_mem_dihedralSubgroup n))

/-- Uniqueness of the canonical representative in each coset of $S_n / H_n$. -/
theorem eq_of_isCanonicalRep_mul_mem_dihedral {n : ℕ} [NeZero n]
    {σ μ h : Equiv.Perm (Fin n)} (hσ : IsCanonicalRep σ) (hμ : IsCanonicalRep μ)
    (hh : h ∈ dihedralSubgroup n) (heq : σ = μ * h) : σ = μ := by
  rw [isCanonicalRep_iff] at hσ hμ
  rcases (mem_dihedralSubgroup_iff_affine h).mp hh with ⟨c, hc | hc⟩
  · have h0 : h 0 = 0 := by
      apply μ.injective
      rw [← Equiv.Perm.mul_apply, ← heq, hσ.1, hμ.1]
    have hc0 : c = 0 := by simpa [hc 0] using h0
    have h1 : h = 1 := by ext i; simp [hc i, hc0]
    rw [heq, h1, mul_one]
  · have h0 : h 0 = 0 := by
      apply μ.injective
      rw [← Equiv.Perm.mul_apply, ← heq, hσ.1, hμ.1]
    have hc0 : c = 0 := by simpa [hc 0] using h0
    have hσ1 : σ (1 : Fin n) = μ (-(1 : Fin n)) := by
      rw [heq, Equiv.Perm.mul_apply, hc 1, hc0, add_zero]
    have hσm1 : σ (-(1 : Fin n)) = μ (1 : Fin n) := by
      rw [heq, Equiv.Perm.mul_apply, hc (-1), hc0, add_zero, neg_neg]
    exact absurd hσ.2 (by rw [hσ1, hσm1]; exact lt_asymm hμ.2)

/-- The dihedral subgroup $H_n$ has order $2n$ for $n \ge 3$. -/
theorem card_dihedralSubgroup {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    Nat.card (dihedralSubgroup n) = 2 * n := by
  let f : Bool × Fin n → dihedralSubgroup n := fun p ↦
    if p.1 then
      ⟨(((cyclePerm n)⁻¹) ^ p.2.val) * (reflectPerm n * cyclePerm n),
        Subgroup.mul_mem _
          (Subgroup.pow_mem _ (Subgroup.inv_mem _ (cyclePerm_mem_dihedralSubgroup n)) _)
          (Subgroup.mul_mem _ (reflectPerm_mem_dihedralSubgroup n)
            (cyclePerm_mem_dihedralSubgroup n))⟩
    else
      ⟨((cyclePerm n)⁻¹) ^ p.2.val,
        Subgroup.pow_mem _ (Subgroup.inv_mem _ (cyclePerm_mem_dihedralSubgroup n)) _⟩
  have hf_apply : ∀ b : Bool, ∀ c i : Fin n,
      (f (b, c)).1 i = if b then -i + c else i + c := by
    intro b c i
    cases b
    · simp only [f, Bool.false_eq_true, ↓reduceIte, inv_cyclePerm_pow_apply, Fin.ofNat_val_eq_self]
    · change ((((cyclePerm n)⁻¹) ^ c.val) * (reflectPerm n * cyclePerm n)) i = -i + c
      rw [Equiv.Perm.mul_apply, reflect_mul_cycle_apply, inv_cyclePerm_pow_apply,
        Fin.ofNat_val_eq_self]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ hEq
      have hval := congrArg Subtype.val hEq
      have h0 := congrArg (fun g : Equiv.Perm (Fin n) ↦ g 0) hval
      simp only [hf_apply, neg_zero, zero_add, ite_self] at h0
      subst h0
      have h1 := congrArg (fun g : Equiv.Perm (Fin n) ↦ g (1 : Fin n)) hval
      simp only [hf_apply] at h1
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd (by simpa using h1) (fin_one_ne_neg_one hn)
      · exact absurd (by simpa using h1.symm) (fin_one_ne_neg_one hn)
      · rfl
    · intro ⟨h, hh⟩
      rcases (mem_dihedralSubgroup_iff_affine h).mp hh with ⟨c, hc | hc⟩
      · refine ⟨(false, c), Subtype.ext ?_⟩
        ext i; simp [hf_apply, hc i]
      · refine ⟨(true, c), Subtype.ext ?_⟩
        ext i; simp [hf_apply, hc i]
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- The dihedral subgroup $H_6 \le S_6$ has order 12. -/
theorem card_dihedralSubgroup_six : Nat.card (dihedralSubgroup 6) = 12 := by
  simpa using card_dihedralSubgroup (n := 6) (by decide)

/-- There are exactly 60 canonical representatives of $S_6 / H_6$. -/
theorem card_canonicalReps_six :
    (Finset.univ.filter (IsCanonicalRep (n := 6))).card = 60 := by
  let e : {σ : Equiv.Perm (Fin 6) // IsCanonicalRep σ} →
      Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6 :=
    fun σ ↦ (σ.1 : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6)
  have he_bij : Function.Bijective e := by
    constructor
    · intro ⟨σ, hσ⟩ ⟨μ, hμ⟩ hq
      have hmem : μ⁻¹ * σ ∈ dihedralSubgroup 6 := by
        have h' : (μ : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6) = σ := hq.symm
        rwa [QuotientGroup.eq] at h'
      exact Subtype.ext (eq_of_isCanonicalRep_mul_mem_dihedral hσ hμ hmem (by simp))
    · intro q
      induction q using QuotientGroup.induction_on with
      | H σ =>
        obtain ⟨h, hh, hcan⟩ := exists_isCanonicalRep_mul_mem_dihedral (n := 6) (by decide) σ
        refine ⟨⟨σ * h, hcan⟩, ?_⟩
        change ((σ * h : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6) = σ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using Subgroup.inv_mem _ hh
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (dihedralSubgroup 6)
  have hcardS6 : Nat.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardQ : Nat.card (Equiv.Perm (Fin 6) ⧸ dihedralSubgroup 6) = 60 := by
    rw [hcardS6, card_dihedralSubgroup_six] at hlag
    omega
  have hcardSub :
      Nat.card {σ : Equiv.Perm (Fin 6) // IsCanonicalRep σ} =
        (Finset.univ.filter (IsCanonicalRep (n := 6))).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcardSub, Nat.card_congr (Equiv.ofBijective e he_bij), hcardQ]

/-- A coset lies in $\mathcal{M}_n \subseteq S_n / H_n$ ($n \ge 3$) iff it is represented by a
canonical minimizing permutation in `minimizingReps n`. -/
theorem mem_minimizingQuot_iff_exists_canonicalRep {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {q : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n} :
    q ∈ minimizingQuot n ↔
      ∃ σ ∈ minimizingReps n, (σ : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) = q := by
  constructor
  · intro hq
    rw [mem_minimizingQuot_iff] at hq
    rcases hq with ⟨μ, rfl, a, ha, hmin⟩
    obtain ⟨h, hh, hcan⟩ := exists_isCanonicalRep_mul_mem_dihedral hn μ
    refine ⟨μ * h, ?_, ?_⟩
    · rw [mem_minimizingReps_iff]
      refine ⟨hcan, a, ha, fun ν ↦ ?_⟩
      rw [numericalRadius_weightedCyclic_mul_mem_dihedral a μ hh]
      exact hmin ν
    · rw [QuotientGroup.eq]
      simpa [mul_assoc] using Subgroup.inv_mem _ hh
  · rintro ⟨σ, hσ, rfl⟩
    rw [mem_minimizingReps_iff] at hσ
    rw [mem_minimizingQuot_iff]
    exact ⟨σ, rfl, hσ.2⟩

/-- For a canonical representative $\sigma$, its coset lies in $\mathcal{M}_n$ iff
$\sigma \in \mathrm{minimizingReps}\, n$. -/
theorem coe_mem_minimizingQuot_iff_mem_minimizingReps {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {σ : Equiv.Perm (Fin n)} (hσ : IsCanonicalRep σ) :
    (σ : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) ∈ minimizingQuot n ↔ σ ∈ minimizingReps n := by
  rw [mem_minimizingQuot_iff_exists_canonicalRep hn]
  constructor
  · rintro ⟨μ, hμ, hq⟩
    have hmem : σ⁻¹ * μ ∈ dihedralSubgroup n := by
      have h' : (σ : Equiv.Perm (Fin n) ⧸ dihedralSubgroup n) = μ := hq.symm
      rwa [QuotientGroup.eq] at h'
    have heq : μ = σ :=
      eq_of_isCanonicalRep_mul_mem_dihedral (mem_minimizingReps_iff.mp hμ).1 hσ hmem (by simp)
    rwa [← heq]
  · intro hmem
    exact ⟨σ, hmem, rfl⟩

/-! ### 2. Li–Tam–Wu Proposition 3.3: numerical radius of nonnegative real matrices -/

private lemma dotProduct_mulVec_transpose {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (y : n → ℝ) : y ⬝ᵥ Aᵀ *ᵥ y = y ⬝ᵥ A *ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_mulVec_realPart {n : Type*} [Fintype n] (A : Matrix n n ℝ) (y : n → ℝ) :
    y ⬝ᵥ ((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ y = y ⬝ᵥ A *ᵥ y := by
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_mulVec_transpose, smul_eq_mul]
  ring

/-- Li–Tam–Wu (2002, Proposition 3.3): for an entrywise nonnegative real square matrix $A$, the
numerical radius $w(A)$ equals the Perron root $\rho(\frac{1}{2}(A + A^{\mathsf{T}}))$ of its
symmetric part. -/
theorem numericalRadius_map_ofReal_eq_perronRoot_realPart
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    (A.map Complex.ofReal).numericalRadius =
      Matrix.perronRoot ((1 / 2 : ℝ) • (A + Aᵀ)) := by
  let H : Matrix n n ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hH_herm : H.IsHermitian := by
    ext i j
    simp [H, add_comm]
  have hH_nn : ∀ i j, 0 ≤ H i j := fun i j ↦ by
    simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    linarith [hA i j, hA j i]
  apply le_antisymm
  · rw [Matrix.numericalRadius_le_iff (Matrix.perronRoot_nonneg H)]
    intro z hz
    rw [Matrix.mem_numericalRange_iff_exists_dotProduct] at hz
    rcases hz with ⟨x, hx, rfl⟩
    let y : n → ℝ := fun i ↦ ‖x.ofLp i‖
    have hyy : y ⬝ᵥ y = 1 := by
      have hsq : ∑ i, ‖x.ofLp i‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq x
        rw [hx, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      simpa [dotProduct, y, sq] using hsq
    have hle1 : ‖star x.ofLp ⬝ᵥ (A.map Complex.ofReal) *ᵥ x.ofLp‖ ≤ y ⬝ᵥ A *ᵥ y := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, y]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]
    calc
      ‖star x.ofLp ⬝ᵥ (A.map Complex.ofReal) *ᵥ x.ofLp‖
        ≤ y ⬝ᵥ A *ᵥ y := hle1
      _ = y ⬝ᵥ H *ᵥ y := (dotProduct_mulVec_realPart A y).symm
      _ ≤ Matrix.perronRoot H * (y ⬝ᵥ y) :=
          hH_herm.dotProduct_mulVec_le_perronRoot_mul_dotProduct y
      _ = Matrix.perronRoot H := by rw [hyy, mul_one]
  · obtain ⟨i₀, hi₀⟩ := hH_herm.exists_eigenvalues_eq_perronRoot hH_nn
    let v : EuclideanSpace ℝ n := hH_herm.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hH_herm.eigenvectorBasis.orthonormal.1 i₀
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq.symm
    have hHv : H *ᵥ v.ofLp = Matrix.perronRoot H • v.ofLp := by
      simpa [v, hi₀] using hH_herm.mulVec_eigenvectorBasis i₀
    let vC : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ (v.ofLp i : ℂ))
    have hvC_norm : ‖vC‖ = 1 := by
      have hsq : ‖vC‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [vC, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, dotProduct] using hvv
      nlinarith [norm_nonneg vC]
    have hquad :
        star vC.ofLp ⬝ᵥ (A.map Complex.ofReal) *ᵥ vC.ofLp = (Matrix.perronRoot H : ℂ) := by
      have h1 : star vC.ofLp ⬝ᵥ (A.map Complex.ofReal) *ᵥ vC.ofLp =
          ((v.ofLp ⬝ᵥ A *ᵥ v.ofLp : ℝ) : ℂ) := by
        simp only [vC, dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
          Complex.star_def, Complex.conj_ofReal]
        push_cast
        rfl
      rw [h1, ← dotProduct_mulVec_realPart A v.ofLp, hHv, dotProduct_smul, hvv, smul_eq_mul,
        mul_one]
    have hmem : (Matrix.perronRoot H : ℂ) ∈ (A.map Complex.ofReal).numericalRange := by
      rw [Matrix.mem_numericalRange_iff_exists_dotProduct]
      exact ⟨vC, hvC_norm, hquad⟩
    have hle := Matrix.norm_le_numericalRadius_of_mem hmem
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Matrix.perronRoot_nonneg H)] at hle

/-- For valid weights $a \in \mathcal{A}_n$ and any permutation $\sigma \in S_n$,
$2 w(A_\sigma) = \rho(2\mathrm{Re}(A_\sigma))$. -/
theorem two_mul_numericalRadius_weightedCyclic {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : IsValidWeights a) (σ : Equiv.Perm (Fin n)) :
    2 * (weightedCyclicMatrixC a σ).numericalRadius =
      Matrix.perronRoot (twoReWeightedCyclic a σ) := by
  have h2nn : ∀ i j : Fin n, 0 ≤ ((2 : ℝ) • weightedCyclicMatrix a σ) i j := fun i j ↦
    mul_nonneg (by norm_num) (weightedCyclicMatrix_nonneg ha σ i j)
  have h := numericalRadius_map_ofReal_eq_perronRoot_realPart ((2 : ℝ) • weightedCyclicMatrix a σ)
    h2nn
  have hmap : ((2 : ℝ) • weightedCyclicMatrix a σ).map Complex.ofReal =
      (2 : ℂ) • weightedCyclicMatrixC a σ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, weightedCyclicMatrixC_apply,
      weightedCyclicMatrix_apply, smul_eq_mul]
    split_ifs <;> simp
  have hreal : (1 / 2 : ℝ) • ((2 : ℝ) • weightedCyclicMatrix a σ +
      ((2 : ℝ) • weightedCyclicMatrix a σ)ᵀ) = twoReWeightedCyclic a σ := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      twoReWeightedCyclic_def]
    ring
  rw [hmap, hreal, Matrix.numericalRadius_smul] at h
  simpa using h

/-! ### 3. Irreducibility of $2\mathrm{Re}(A_\sigma)$ -/

private lemma pow_nonneg_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (i j : n), 0 ≤ (M ^ k) i j
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg_of_nonneg hM k i l) (hM l j)

private lemma pow_add_pos_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {r s : ℕ} {i k j : n}
    (h1 : 0 < (M ^ r) i k) (h2 : 0 < (M ^ s) k j) : 0 < (M ^ (r + s)) i j := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  exact Finset.single_le_sum
    (f := fun l ↦ (M ^ r) i l * (M ^ s) l j)
    (fun l _ ↦ mul_nonneg (pow_nonneg_of_nonneg hM r i l) (pow_nonneg_of_nonneg hM s l j))
    (Finset.mem_univ k)

/-- For $n \ge 2$ and valid weights $a \in \mathcal{A}_n$, the symmetric matrix
$2\mathrm{Re}(A_\sigma)$ is irreducible (the cycle with the possibly zero edge $a_0$ removed
remains a connected spanning path). -/
theorem isIrreducible_twoReWeightedCyclic {n : ℕ} (hn : 2 ≤ n) [NeZero n] {a : Fin n → ℝ}
    (ha : IsValidWeights a) (σ : Equiv.Perm (Fin n)) :
    (twoReWeightedCyclic a σ).IsIrreducible := by
  let M := twoReWeightedCyclic a σ
  have hM : ∀ i j, 0 ≤ M i j := twoReWeightedCyclic_nonneg ha σ
  rw [Matrix.isIrreducible_iff_exists_pow_pos hM]
  let i₀ : Fin n := σ⁻¹ 0
  let pos : ℕ → Fin n := fun k ↦ (i₀ + 1) + Fin.ofNat n k
  have ha_nn : ∀ i : Fin n, 0 ≤ a i := (isValidWeights_iff.mp ha).1
  have hstep : ∀ k : ℕ, k + 1 < n →
      0 < M (pos k) (pos (k + 1)) ∧ 0 < M (pos (k + 1)) (pos k) := by
    intro k hk
    have hne : pos k ≠ i₀ := by
      intro heq
      have h0 : Fin.ofNat n (k + 1) = 0 := by
        have h1 : i₀ + Fin.ofNat n (k + 1) = i₀ + 0 := by
          rw [add_zero, fin_ofNat_add, add_comm (Fin.ofNat n k), ← add_assoc]
          exact heq
        exact add_left_cancel h1
      have hv := congrArg Fin.val h0
      simp only [Fin.val_ofNat, Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt hk] at hv
      omega
    have hpos_a : 0 < a (σ (pos k)) :=
      ha.pos_of_ne_zero fun h0 ↦ hne (σ.injective (by simpa [i₀] using h0))
    have hnext : pos (k + 1) = pos k + 1 := by
      simp only [pos, fin_ofNat_add, add_assoc]
      rfl
    constructor
    · simp only [M, twoReWeightedCyclic_apply, hnext, ↓reduceIte]
      have hnn : 0 ≤ if pos k = pos k + 1 + 1 then a (σ (pos k + 1)) else 0 := by
        split_ifs
        · exact ha_nn _
        · exact le_rfl
      linarith
    · simp only [M, twoReWeightedCyclic_apply, hnext, ↓reduceIte]
      have hnn : 0 ≤ if pos k = pos k + 1 + 1 then a (σ (pos k + 1)) else 0 := by
        split_ifs
        · exact ha_nn _
        · exact le_rfl
      linarith
  have hwalk : ∀ d : ℕ, 0 < d → ∀ p : ℕ, p + d < n →
      0 < (M ^ d) (pos p) (pos (p + d)) ∧ 0 < (M ^ d) (pos (p + d)) (pos p) := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ p hp
      rcases eq_or_ne d 0 with rfl | hd
      · simpa [pow_one] using hstep p hp
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
        have ⟨hf1, hb1⟩ := ih hd_pos p (by omega)
        have ⟨hf2, hb2⟩ := hstep (p + d) (by omega)
        have hf2' : 0 < (M ^ 1) (pos (p + d)) (pos (p + (d + 1))) := by
          simpa [pow_one, add_assoc] using hf2
        have hb2' : 0 < (M ^ 1) (pos (p + (d + 1))) (pos (p + d)) := by
          simpa [pow_one, add_assoc] using hb2
        refine ⟨pow_add_pos_of_pos hM hf1 hf2', ?_⟩
        simpa [add_comm] using pow_add_pos_of_pos hM hb2' hb1
  intro i j
  let p : ℕ := (i - (i₀ + 1)).val
  let q : ℕ := (j - (i₀ + 1)).val
  have hp_lt : p < n := (i - (i₀ + 1)).isLt
  have hq_lt : q < n := (j - (i₀ + 1)).isLt
  have hpi : pos p = i := by simp [pos, p]
  have hqj : pos q = j := by simp [pos, q]
  rcases lt_trichotomy p q with hlt | heq | hgt
  · refine ⟨q - p, by omega, ?_⟩
    rw [← hpi, ← hqj]
    have := (hwalk (q - p) (by omega) p (by omega)).1
    rwa [Nat.add_sub_of_le (le_of_lt hlt)] at this
  · rw [← hpi, ← hqj, ← heq]
    by_cases hp0 : p + 1 < n
    · refine ⟨2, by decide, ?_⟩
      have ⟨hf, hb⟩ := hstep p hp0
      have hf1 : 0 < (M ^ 1) (pos p) (pos (p + 1)) := by simpa [pow_one] using hf
      have hb1 : 0 < (M ^ 1) (pos (p + 1)) (pos p) := by simpa [pow_one] using hb
      exact pow_add_pos_of_pos hM hf1 hb1
    · refine ⟨2, by decide, ?_⟩
      have hp_pos : 0 < p := by omega
      have ⟨hf, hb⟩ := hstep (p - 1) (by omega)
      have hsub : p - 1 + 1 = p := by omega
      rw [hsub] at hf hb
      have hb1 : 0 < (M ^ 1) (pos p) (pos (p - 1)) := by simpa [pow_one] using hb
      have hf1 : 0 < (M ^ 1) (pos (p - 1)) (pos p) := by simpa [pow_one] using hf
      exact pow_add_pos_of_pos hM hb1 hf1
  · refine ⟨p - q, by omega, ?_⟩
    rw [← hpi, ← hqj]
    have := (hwalk (p - q) (by omega) q (by omega)).2
    rwa [Nat.add_sub_of_le (le_of_lt hgt)] at this

/-! ### 4. Exact characteristic polynomial for $n = 6$ and sign-error counterexample -/

private def evenOddEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inl 2 => 4
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
    | Sum.inr 2 => 5
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
    | 4 => Sum.inl 2
    | 5 => Sum.inr 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def bipartiteBlock (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![a (σ 0), 0, a (σ 5)], ![a (σ 1), a (σ 2), 0], ![0, a (σ 3), a (σ 4)]]

private lemma twoReWeightedCyclic_submatrix_evenOddEquiv (a : Fin 6 → ℝ)
    (σ : Equiv.Perm (Fin 6)) :
    (twoReWeightedCyclic a σ).submatrix evenOddEquiv evenOddEquiv =
      Matrix.fromBlocks 0 (bipartiteBlock a σ) (bipartiteBlock a σ)ᵀ 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [evenOddEquiv, bipartiteBlock, twoReWeightedCyclic_apply]

private lemma charpoly_bipartiteBlock_mul_transpose (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    (bipartiteBlock a σ * (bipartiteBlock a σ)ᵀ).charpoly = reducedPoly a σ := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly]
  have hsum : ∑ i : Fin 6, a i ^ 2 = ∑ i : Fin 6, a (σ i) ^ 2 :=
    (Equiv.sum_comp σ (fun i : Fin 6 ↦ a i ^ 2)).symm
  have hprod : ∏ i : Fin 6, a i = ∏ i : Fin 6, a (σ i) :=
    (Equiv.prod_comp σ a).symm
  rw [reducedPoly_eval, hsum, hprod, nonAdjSqSum_def, evenOddProdSqSum_def,
    Fin.sum_univ_six, Fin.prod_univ_six, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mul_apply,
    Matrix.transpose_apply, bipartiteBlock, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ↓reduceIte, Fin.reduceEq]
  ring

/-- For $n = 6$, the characteristic polynomial of $2\mathrm{Re}(A_\sigma)$ equals
$\mathcal{P}_{\sigma,a}(x) = P_{\sigma,a}(x^2)$ with constant term
$-(a_{\sigma(0)}^2 a_{\sigma(2)}^2 a_{\sigma(4)}^2 +
a_{\sigma(1)}^2 a_{\sigma(3)}^2 a_{\sigma(5)}^2) - 2 \prod_i a_i$. -/
theorem charpoly_twoReWeightedCyclic (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    (twoReWeightedCyclic a σ).charpoly = charPolyTwoRe a σ := by
  let B := bipartiteBlock a σ
  have heval : ∀ x : ℝ, x ≠ 0 →
      (twoReWeightedCyclic a σ).charpoly.eval x = (charPolyTwoRe a σ).eval x := by
    intro x hx
    rw [Matrix.eval_charpoly, charPolyTwoRe_eval, ← charpoly_bipartiteBlock_mul_transpose a σ,
      Matrix.eval_charpoly]
    have hsub :
        (Matrix.scalar (Fin 6) x - twoReWeightedCyclic a σ).submatrix evenOddEquiv evenOddEquiv =
          Matrix.fromBlocks (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (-B) (-Bᵀ)
            (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      have h1 : (Matrix.scalar (Fin 6) x).submatrix evenOddEquiv evenOddEquiv =
          Matrix.fromBlocks (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
            (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
            evenOddEquiv.injective.eq_iff]
      have hsplit :
          (Matrix.scalar (Fin 6) x - twoReWeightedCyclic a σ).submatrix
              evenOddEquiv evenOddEquiv =
            (Matrix.scalar (Fin 6) x).submatrix evenOddEquiv evenOddEquiv -
              (twoReWeightedCyclic a σ).submatrix evenOddEquiv evenOddEquiv := by
        ext i j; rfl
      rw [hsplit, h1, twoReWeightedCyclic_submatrix_evenOddEquiv a σ]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [B]
    have hdet_eq :
        (Matrix.scalar (Fin 6) x - twoReWeightedCyclic a σ).det =
          (Matrix.fromBlocks (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (-B) (-Bᵀ)
            (x • (1 : Matrix (Fin 3) (Fin 3) ℝ))).det := by
      rw [← hsub, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    let invD : Invertible (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
      { invOf := x⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        invOf_mul_self := by simp [smul_smul, mul_inv_cancel₀ hx]
        mul_invOf_self := by simp [smul_smul, inv_mul_cancel₀ hx] }
    rw [Matrix.det_fromBlocks₂₂ (D := x • (1 : Matrix (Fin 3) (Fin 3) ℝ))]
    have hdetD : (x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = x ^ 3 := by
      rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have hmul :
        x ^ 3 * (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            (-B) * ⅟(x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (-Bᵀ)).det =
          (x • (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            (-B) * ⅟(x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (-Bᵀ))).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hdetD, hmul]
    congr 1
    change x • (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (-B) * (x⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * (-Bᵀ)) =
      Matrix.scalar (Fin 3) (x ^ 2) - B * Bᵀ
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_mul_neg, smul_sub, smul_smul,
      smul_smul, mul_inv_cancel₀ hx, one_smul, ← sq]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ ?_
  exact heval x (ne_of_gt hx)

/-- Counterexample to the `+2 ∏ a_i` sign error in the constant term of $\mathcal{P}_{\sigma,a}$
(`README.md#formalization-notes`): for $a = (1, 2, 3, 4, 5, 6)$ and $\sigma = \mathrm{id}$,
$\mathcal{P}_{\mathrm{id}, a}(0) = -3969 \ne -1089$. -/
theorem charpoly_twoReWeightedCyclic_ne_paper_plus_sign :
    let a : Fin 6 → ℝ := fun i ↦ (i.val : ℝ) + 1
    IsValidWeights a ∧
      (twoReWeightedCyclic a 1).charpoly.eval 0 ≠
        -evenOddProdSqSum a 1 + 2 * ∏ i : Fin 6, a i := by
  intro a
  refine ⟨isValidWeights_iff.mpr ⟨fun i ↦ by positivity, fun i j hij ↦ by
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith⟩, ?_⟩
  rw [charpoly_twoReWeightedCyclic, charPolyTwoRe_eval, reducedPoly_eval]
  simp only [a, evenOddProdSqSum_def, Fin.prod_univ_six, Equiv.Perm.one_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-! ### 5. Spectral properties of `reducedPoly a σ` -/

/-- `reducedPoly a σ` is monic. -/
theorem reducedPoly_monic (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    (reducedPoly a σ).Monic := by
  rw [← charpoly_bipartiteBlock_mul_transpose a σ]
  exact Matrix.charpoly_monic _

/-- `reducedPoly a σ` has degree 3. -/
theorem reducedPoly_natDegree (a : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    (reducedPoly a σ).natDegree = 3 := by
  rw [← charpoly_bipartiteBlock_mul_transpose a σ, Matrix.charpoly_natDegree_eq_dim]
  simp

/-- For valid weights $a \in \mathcal{A}_6$, $2 w(A_\sigma) > 0$. -/
theorem two_mul_numericalRadius_pos {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) :
    0 < 2 * (weightedCyclicMatrixC a σ).numericalRadius := by
  rw [two_mul_numericalRadius_weightedCyclic ha σ]
  exact Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_twoReWeightedCyclic (by decide) ha σ)

private lemma charpoly_eq_prod_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.charpoly = ∏ k : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (hA.eigenvalues₀ k)) := by
  rw [hA.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun i ↦ by
    simp [Matrix.IsHermitian.eigenvalues]

private lemma charpoly_eq_prod_eigenvalues₀_fin {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    A.charpoly = ∏ k : Fin m,
      (Polynomial.X - Polynomial.C (hA.eigenvalues₀ (finCongr (Fintype.card_fin m).symm k))) := by
  rw [charpoly_eq_prod_eigenvalues₀ hA]
  exact (Fintype.prod_equiv (finCongr (Fintype.card_fin m).symm) _ _ fun _ ↦ rfl).symm

private lemma linear_mul_neg_eq_sub_sq (r : ℝ) (hr : 0 ≤ r) :
    (Polynomial.X - Polynomial.C (Real.sqrt r)) *
      (Polynomial.X - Polynomial.C (-Real.sqrt r)) =
      Polynomial.X ^ 2 - Polynomial.C r := by
  rw [mul_sub, sub_mul, sub_mul, ← Polynomial.C_mul, ← sq, mul_neg,
    Real.mul_self_sqrt hr]
  simp only [map_neg]
  ring

private lemma roots_prod_linear {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hprod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (f i)
    rw [Finset.prod_insert has, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero (f a)) hprod_ne),
      Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem has, Multiset.map_cons,
      Multiset.singleton_add]

/-- Bipartite spectral factorization of the reduced cubic $P_{\sigma,a}$: its three roots
$0 \le r_3 \le r_2 < r_1$ are real and nonnegative, with simple top root
$r_1 = (2 w(A_\sigma))^2$. -/
theorem reducedPoly_splits_and_simple_top_root {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ = (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 ∧
      0 ≤ r₃ ∧ r₃ ≤ r₂ ∧ r₂ < r₁ ∧
      reducedPoly a σ =
        (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃) := by
  let B := bipartiteBlock a σ
  let S : Matrix (Fin 3) (Fin 3) ℝ := B * Bᵀ
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [S, Matrix.mul_apply, mul_comm], fun x ↦ ?_⟩
    have hq : star x ⬝ᵥ S *ᵥ x = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by
      dsimp only [S]
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [hq]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hS : S.IsHermitian := hS_psd.isHermitian
  let e3 : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  let r₁ : ℝ := hS.eigenvalues₀ (e3 0)
  let r₂ : ℝ := hS.eigenvalues₀ (e3 1)
  let r₃ : ℝ := hS.eigenvalues₀ (e3 2)
  have hr₃_nn : 0 ≤ r₃ := hS_psd.eigenvalues₀_nonneg (e3 2)
  have hr₃₂ : r₃ ≤ r₂ := hS.eigenvalues₀_antitone (by change (1 : ℕ) ≤ 2; decide)
  have hr₂₁ : r₂ ≤ r₁ := hS.eigenvalues₀_antitone (by change (0 : ℕ) ≤ 1; decide)
  have hr₂_nn : 0 ≤ r₂ := hr₃_nn.trans hr₃₂
  have hr₁_nn : 0 ≤ r₁ := hr₂_nn.trans hr₂₁
  have hfac : reducedPoly a σ =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
    rw [← charpoly_bipartiteBlock_mul_transpose a σ, charpoly_eq_prod_eigenvalues₀_fin hS,
      Fin.prod_univ_three]
  let M := twoReWeightedCyclic a σ
  have hM : M.IsHermitian := isHermitian_twoReWeightedCyclic a σ
  have hM_nn : ∀ i j, 0 ≤ M i j := twoReWeightedCyclic_nonneg ha σ
  have hM_irr : M.IsIrreducible := isIrreducible_twoReWeightedCyclic (by decide) ha σ
  let ρ : ℝ := Matrix.perronRoot M
  have hρ_eq : 2 * (weightedCyclicMatrixC a σ).numericalRadius = ρ :=
    two_mul_numericalRadius_weightedCyclic ha σ
  let e6 : Fin 6 ≃ Fin (Fintype.card (Fin 6)) := finCongr (Fintype.card_fin 6).symm
  let eig6 : Fin 6 → ℝ := fun k ↦ hM.eigenvalues₀ (e6 k)
  have hρ_eig0 : eig6 0 = ρ := hM.eigenvalues₀_zero_eq_perronRoot hM_nn
  let rootVec : Fin 6 → ℝ := fun
    | 0 => Real.sqrt r₁
    | 1 => -Real.sqrt r₁
    | 2 => Real.sqrt r₂
    | 3 => -Real.sqrt r₂
    | 4 => Real.sqrt r₃
    | 5 => -Real.sqrt r₃
  have hM_prod : M.charpoly = ∏ k : Fin 6, (Polynomial.X - Polynomial.C (rootVec k)) := by
    rw [charpoly_twoReWeightedCyclic a σ, charPolyTwoRe_def, hfac, Fin.prod_univ_six]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      rootVec]
    rw [← linear_mul_neg_eq_sub_sq r₁ hr₁_nn, ← linear_mul_neg_eq_sub_sq r₂ hr₂_nn,
      ← linear_mul_neg_eq_sub_sq r₃ hr₃_nn]
    ring
  have hroots_M : M.charpoly.roots = Finset.univ.val.map eig6 := by
    rw [charpoly_eq_prod_eigenvalues₀_fin hM]
    exact roots_prod_linear Finset.univ eig6
  have hroots_L : M.charpoly.roots = Finset.univ.val.map rootVec := by
    rw [hM_prod]
    exact roots_prod_linear Finset.univ rootVec
  have hmult : Finset.univ.val.map eig6 = Finset.univ.val.map rootVec :=
    hroots_M.symm.trans hroots_L
  have hρ_mem : ρ ∈ Finset.univ.val.map rootVec := by
    rw [← hmult]
    exact Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_univ _), hρ_eig0⟩
  have hsqrt_le : ∀ x ∈ Finset.univ.val.map rootVec, x ≤ Real.sqrt r₁ := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
    have h12 : Real.sqrt r₂ ≤ Real.sqrt r₁ := Real.sqrt_le_sqrt hr₂₁
    have h13 : Real.sqrt r₃ ≤ Real.sqrt r₁ := Real.sqrt_le_sqrt (hr₃₂.trans hr₂₁)
    fin_cases k <;>
      simp only [rootVec] <;>
      linarith [Real.sqrt_nonneg r₁, Real.sqrt_nonneg r₂, Real.sqrt_nonneg r₃]
  have hρ_le : ρ ≤ Real.sqrt r₁ := hsqrt_le ρ hρ_mem
  have hsqrt_mem : Real.sqrt r₁ ∈ Finset.univ.val.map eig6 := by
    rw [hmult]
    exact Multiset.mem_map.mpr ⟨0, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hsqrt_mem
  have hle_ρ : Real.sqrt r₁ ≤ ρ := by
    rw [← hk, ← hρ_eig0]
    exact hM.eigenvalues₀_antitone (Fin.zero_le (e6 k))
  have hsqrt_eq : Real.sqrt r₁ = ρ := le_antisymm hle_ρ hρ_le
  have hr₁_eq : r₁ = (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
    rw [hρ_eq, ← hsqrt_eq, Real.sq_sqrt hr₁_nn]
  have hr₂_lt : r₂ < r₁ := by
    refine lt_of_le_of_ne hr₂₁ fun heq ↦ ?_
    have hcount_L : 2 ≤ Multiset.count ρ (Finset.univ.val.map rootVec) := by
      rw [Multiset.count_map]
      have hsub : ({(0 : Fin 6), (2 : Fin 6)} : Finset (Fin 6)) ⊆
          Finset.univ.filter fun k : Fin 6 ↦ ρ = rootVec k := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl
        · exact hsqrt_eq.symm
        · exact (by rw [heq, hsqrt_eq] : Real.sqrt r₂ = ρ).symm
      have hcard : ({(0 : Fin 6), (2 : Fin 6)} : Finset (Fin 6)).card = 2 := by decide
      exact hcard.symm.le.trans (Finset.card_le_card hsub)
    have hcount_M : Multiset.count ρ (Finset.univ.val.map eig6) ≤ 1 := by
      rw [Multiset.count_map]
      have hsub : (Finset.univ.filter fun k : Fin 6 ↦ ρ = eig6 k) ⊆
          ({(0 : Fin 6)} : Finset (Fin 6)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
        by_contra hne0
        have hkpos : 0 < (e6 k).val := Nat.pos_of_ne_zero fun hv ↦ hne0 (Fin.ext hv)
        exact absurd hk.symm
          (ne_of_lt (hM.eigenvalues₀_lt_perronRoot_of_isIrreducible hM_irr hkpos))
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [hmult] at hcount_M
    omega
  exact ⟨r₁, r₂, r₃, hr₁_eq, hr₃_nn, hr₃₂, hr₂_lt, hfac⟩

/-- $(2 w(A_\sigma))^2$ is a root of the reduced cubic $P_{\sigma,a}$. -/
theorem reducedPoly_eval_four_mul_sq_eq_zero {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) :
    (reducedPoly a σ).eval ((2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2) = 0 := by
  obtain ⟨r₁, r₂, r₃, hr₁, _, _, _, hfac⟩ := reducedPoly_splits_and_simple_top_root ha σ
  rw [hfac, ← hr₁]
  simp

/-- Every real root $t$ of the reduced cubic $P_{\sigma,a}$ satisfies $t \le (2 w(A_\sigma))^2$. -/
theorem le_four_mul_sq_of_reducedPoly_eval_eq_zero {a : Fin 6 → ℝ} (ha : IsValidWeights a)
    (σ : Equiv.Perm (Fin 6)) {t : ℝ} (ht : (reducedPoly a σ).eval t = 0) :
    t ≤ (2 * (weightedCyclicMatrixC a σ).numericalRadius) ^ 2 := by
  obtain ⟨r₁, r₂, r₃, hr₁, _, hr₃₂, hr₂₁, hfac⟩ := reducedPoly_splits_and_simple_top_root ha σ
  rw [hfac] at ht
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero] at ht
  rw [← hr₁]
  rcases ht with (rfl | rfl) | rfl
  · exact le_rfl
  · exact hr₂₁.le
  · exact (hr₃₂.trans hr₂₁.le)

end Papers.arxiv_2512_17399
