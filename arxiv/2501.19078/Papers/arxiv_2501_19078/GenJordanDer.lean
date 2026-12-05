module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Generalized Jordan Derivations and Pair-Derivations (Section 2)

Formalization of Section 2 ("Preliminary results") of Dominik Benkovič and Mateja Grašič,
*Generalized Jordan derivations of unital algebras* (`arXiv:2501.19078`), establishing the
decomposition `GJDer(A) = QJCent(A) ⊔ QJDer(A)`, the intersection `QJCent(A) ⊓ QJDer(A) = JCent(A)`,
the separation on upper triangular matrix algebras `T_n(A)` (`n ≥ 2`), Brešar's characterization
of Jordan `{f, g}`-derivations on unital semiprime algebras, and `GJDer(A) = Cent(A) ⊔ Der(A)`
for unital semiprime algebras.

## Main declarations

- `Papers.arxiv_2501_19078.genJordanDerSubmodule_eq_sup`: Theorem 2.1(a).
- `Papers.arxiv_2501_19078.quasiJordanCent_inf_quasiJordanDer_eq_jordanCent`:
  Theorem 2.1(b).
- `Papers.arxiv_2501_19078.forall_jordanPairDer_map_eq`: identity
  `h x = f x + ((2 : F)⁻¹ • g 1) ∘ⱼ x` for Jordan `{f, g}`-derivations (Section 2, lines 161–166).
- `Papers.arxiv_2501_19078.exampleOneMap`,
  `Papers.arxiv_2501_19078.exampleOneMap_mem_quasiJordanCentSubmodule`,
  `Papers.arxiv_2501_19078.exampleOneMap_not_mem_jordanCentSubmodule`,
  `Papers.arxiv_2501_19078.exampleOneMap_not_jordanPairDer`: Example 1 on `T_2(A)`.
- `Papers.arxiv_2501_19078.remarkUpperTriangularMap`,
  `Papers.arxiv_2501_19078.remarkUpperTriangularMap_mem_quasiJordanCentSubmodule`,
  `Papers.arxiv_2501_19078.remarkUpperTriangularMap_not_mem_jordanCentSubmodule`,
  `Papers.arxiv_2501_19078.jordanCentSubmodule_upperTriangular_ne_quasiJordanCentSubmodule`:
  Remark 2.2 on `T_n(A)` for `n ≥ 2`.

## Source correspondence

- `main.tex` lines 108–208 (`\label{Theor1}`, Example 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

/-! ### 1. Characteristic-not-2 Cancellation Helpers -/

section CharTwoHelpers

private lemma two_smul_eq_nsmul {F M : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    (x : M) : (2 : F) • x = (2 : ℕ) • x := by
  rw [← Nat.cast_ofNat, Nat.cast_smul_eq_nsmul]

private lemma half_two_smul {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] (x : M) : (2 : F)⁻¹ • ((2 : F) • x) = x := by
  rw [smul_smul, inv_mul_cancel₀ hchar, one_smul]

private lemma smul_two_cancel {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : F) • x = (2 : F) • y) : x = y := by
  have h' := congr_arg (fun z : M ↦ (2 : F)⁻¹ • z) h
  simpa only [half_two_smul hchar] using h'

private lemma nsmul_two_cancel {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  apply smul_two_cancel hchar
  simpa only [two_smul_eq_nsmul] using h

end CharTwoHelpers

/-! ### 2. Decomposition Theorem 2.1 and Jordan `{f, g}`-Derivation Identity -/

section TheoremOne

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private lemma symm_part_mem_quasiJordanDer (hchar : (2 : F) ≠ 0) {f g h : A →ₗ[F] A}
    (hfg : ∀ x y : A, f x ∘ⱼ y + x ∘ⱼ g y = h (x ∘ⱼ y)) :
    (2 : F)⁻¹ • (f + g) ∈ quasiJordanDerSubmodule F A := by
  rw [mem_quasiJordanDerSubmodule]
  refine ⟨h, fun x y ↦ ?_⟩
  have h1 : f x ∘ⱼ y + x ∘ⱼ g y = h (x ∘ⱼ y) := hfg x y
  have h2 : g x ∘ⱼ y + x ∘ⱼ f y = h (x ∘ⱼ y) := by
    calc g x ∘ⱼ y + x ∘ⱼ f y = f y ∘ⱼ x + y ∘ⱼ g x := by
          rw [jordanMul_comm (g x) y, jordanMul_comm x (f y), add_comm]
      _ = h (y ∘ⱼ x) := hfg y x
      _ = h (x ∘ⱼ y) := by rw [jordanMul_comm]
  have hsum : (f x + g x) ∘ⱼ y + x ∘ⱼ (f y + g y) = (2 : F) • h (x ∘ⱼ y) := by
    calc (f x + g x) ∘ⱼ y + x ∘ⱼ (f y + g y)
        = (f x ∘ⱼ y + x ∘ⱼ g y) + (g x ∘ⱼ y + x ∘ⱼ f y) := by
          simp only [add_jordanMul, jordanMul_add]; abel
      _ = h (x ∘ⱼ y) + h (x ∘ⱼ y) := by rw [h1, h2]
      _ = (2 : F) • h (x ∘ⱼ y) := by rw [two_smul_eq_nsmul, two_nsmul]
  calc ((2 : F)⁻¹ • (f + g)) x ∘ⱼ y + x ∘ⱼ ((2 : F)⁻¹ • (f + g)) y
      = ((2 : F)⁻¹ • (f x + g x)) ∘ⱼ y + x ∘ⱼ ((2 : F)⁻¹ • (f y + g y)) := by
        simp only [LinearMap.smul_apply, LinearMap.add_apply]
    _ = (2 : F)⁻¹ • ((f x + g x) ∘ⱼ y + x ∘ⱼ (f y + g y)) := by
        rw [smul_jordanMul, jordanMul_smul, smul_add]
    _ = (2 : F)⁻¹ • ((2 : F) • h (x ∘ⱼ y)) := by rw [hsum]
    _ = h (x ∘ⱼ y) := half_two_smul hchar _

private lemma skew_part_mem_quasiJordanCent {f g h : A →ₗ[F] A}
    (hfg : ∀ x y : A, f x ∘ⱼ y + x ∘ⱼ g y = h (x ∘ⱼ y)) :
    (2 : F)⁻¹ • (f - g) ∈ quasiJordanCentSubmodule F A := by
  rw [mem_quasiJordanCentSubmodule]
  intro x y
  have h1 : f x ∘ⱼ y + x ∘ⱼ g y = h (x ∘ⱼ y) := hfg x y
  have h2 : g x ∘ⱼ y + x ∘ⱼ f y = h (x ∘ⱼ y) := by
    calc g x ∘ⱼ y + x ∘ⱼ f y = f y ∘ⱼ x + y ∘ⱼ g x := by
          rw [jordanMul_comm (g x) y, jordanMul_comm x (f y), add_comm]
      _ = h (y ∘ⱼ x) := hfg y x
      _ = h (x ∘ⱼ y) := by rw [jordanMul_comm]
  have hdiff : f x ∘ⱼ y - g x ∘ⱼ y = x ∘ⱼ f y - x ∘ⱼ g y := by
    have heq : f x ∘ⱼ y + x ∘ⱼ g y = g x ∘ⱼ y + x ∘ⱼ f y := h1.trans h2.symm
    calc f x ∘ⱼ y - g x ∘ⱼ y
        = (f x ∘ⱼ y + x ∘ⱼ g y) - g x ∘ⱼ y - x ∘ⱼ g y := by abel
      _ = (g x ∘ⱼ y + x ∘ⱼ f y) - g x ∘ⱼ y - x ∘ⱼ g y := by rw [heq]
      _ = x ∘ⱼ f y - x ∘ⱼ g y := by abel
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_jordanMul, jordanMul_smul]
  congr 1
  simp only [sub_eq_add_neg, add_jordanMul, neg_jordanMul, jordanMul_add, jordanMul_neg] at hdiff ⊢
  exact hdiff

private lemma eq_skew_add_symm (hchar : (2 : F) ≠ 0) (f g : A →ₗ[F] A) :
    f = (2 : F)⁻¹ • (f - g) + (2 : F)⁻¹ • (f + g) := by
  ext x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
  have h : (f x - g x) + (f x + g x) = (2 : F) • f x := by
    rw [two_smul_eq_nsmul, two_nsmul]
    abel
  rw [← smul_add, h, half_two_smul hchar]

/-- Over a field `F` with `2 ≠ 0`, every generalized Jordan derivation of a unital `F`-algebra `A`
decomposes as the sum of a quasi Jordan centralizer and a quasi Jordan derivation:
`GJDer(A) = QJCent(A) ⊔ QJDer(A)`. -/
theorem genJordanDerSubmodule_eq_sup (hchar : (2 : F) ≠ 0) :
    genJordanDerSubmodule F A = quasiJordanCentSubmodule F A ⊔ quasiJordanDerSubmodule F A := by
  refine le_antisymm ?_ (sup_le quasiJordanCentSubmodule_le_genJordanDerSubmodule
    quasiJordanDerSubmodule_le_genJordanDerSubmodule)
  intro f hf
  obtain ⟨g, h, hfg⟩ := mem_genJordanDerSubmodule.mp hf
  rw [eq_skew_add_symm hchar f g]
  exact Submodule.add_mem_sup
    (skew_part_mem_quasiJordanCent hfg)
    (symm_part_mem_quasiJordanDer hchar hfg)

/-- Over a field `F` with `2 ≠ 0`, the intersection of quasi Jordan centralizers and quasi Jordan
derivations of a unital `F`-algebra `A` equals the submodule of Jordan centralizers:
`QJCent(A) ⊓ QJDer(A) = JCent(A)`. -/
theorem quasiJordanCent_inf_quasiJordanDer_eq_jordanCent (hchar : (2 : F) ≠ 0) :
    quasiJordanCentSubmodule F A ⊓ quasiJordanDerSubmodule F A = jordanCentSubmodule F A := by
  refine le_antisymm ?_ (le_inf jordanCentSubmodule_le_quasiJordanCentSubmodule
    (le_sup_left.trans sup_jordanCent_jordanDer_le_quasiJordanDer))
  rintro f ⟨hfq, hfd⟩
  change f ∈ quasiJordanCentSubmodule F A at hfq
  change f ∈ quasiJordanDerSubmodule F A at hfd
  rw [mem_quasiJordanCentSubmodule] at hfq
  obtain ⟨h, hh⟩ := mem_quasiJordanDerSubmodule.mp hfd
  have h2 : ∀ x y : A, (2 : F) • (f x ∘ⱼ y) = h (x ∘ⱼ y) := by
    intro x y
    rw [two_smul_eq_nsmul, two_nsmul]
    calc f x ∘ⱼ y + f x ∘ⱼ y = f x ∘ⱼ y + x ∘ⱼ f y := by rw [hfq x y]
      _ = h (x ∘ⱼ y) := hh x y
  have hh_eq : ∀ x : A, h x = (2 : F) • f x := by
    intro x
    have hy1 := h2 x 1
    simp only [jordanMul_one] at hy1
    rw [← two_smul_eq_nsmul (F := F), ← two_smul_eq_nsmul (F := F), map_smul] at hy1
    exact (smul_two_cancel hchar hy1).symm
  rw [mem_jordanCentSubmodule]
  intro x y
  apply smul_two_cancel hchar
  calc (2 : F) • f (x ∘ⱼ y) = h (x ∘ⱼ y) := (hh_eq (x ∘ⱼ y)).symm
    _ = (2 : F) • (f x ∘ⱼ y) := (h2 x y).symm

/-- If `h` is a Jordan `{f, g}`-derivation of a unital `F`-algebra `A` over a field `F` with
`2 ≠ 0`, then `h x = f x + ((2 : F)⁻¹ • g 1) ∘ⱼ x` for all `x : A`. -/
theorem forall_jordanPairDer_map_eq (hchar : (2 : F) ≠ 0) {f g h : A →ₗ[F] A}
    (hfg : ∀ x y : A, f x ∘ⱼ y + x ∘ⱼ g y = h (x ∘ⱼ y)) (x : A) :
    h x = f x + ((2 : F)⁻¹ • g 1) ∘ⱼ x := by
  apply smul_two_cancel hchar
  have h1 : f x ∘ⱼ 1 + x ∘ⱼ g 1 = h (x ∘ⱼ 1) := hfg x 1
  simp only [jordanMul_one] at h1
  rw [← two_smul_eq_nsmul (F := F), ← two_smul_eq_nsmul (F := F), map_smul] at h1
  rw [smul_add, smul_jordanMul, smul_smul, mul_inv_cancel₀ hchar, one_smul,
    jordanMul_comm (g 1) x]
  exact h1.symm

end TheoremOne

/-! ### 3. Upper Triangular Matrix Counterexamples (Example 1 and Remark 2.2) -/

section UpperTriangularExamples

private def diagUnit {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (n : ℕ) (i : Fin n) : upperTriangularSubalgebra F A n :=
  ⟨Matrix.single i i 1,
    mem_upperTriangularSubalgebra_iff.mpr (Matrix.blockTriangular_single (le_refl i) 1)⟩

/-- The linear endomorphism `x ↦ e_{0, n-1} ∘ⱼ x` on the upper triangular matrix algebra `T_n(A)`
(defined as `0` when `n < 2`). -/
def remarkUpperTriangularMap (F A : Type*) [CommRing F] [Ring A] [Algebra F A] (n : ℕ) :
    upperTriangularSubalgebra F A n →ₗ[F] upperTriangularSubalgebra F A n where
  toFun x :=
    if hn : 2 ≤ n then
      (⟨Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ 1,
        mem_upperTriangularSubalgebra_iff.mpr (Matrix.blockTriangular_single (by simp) 1)⟩ :
        upperTriangularSubalgebra F A n) ∘ⱼ x
    else 0
  map_add' x y := by
    split_ifs with hn
    · exact jordanMul_add _ x y
    · simp
  map_smul' c x := by
    split_ifs with hn
    · exact jordanMul_smul c _ x
    · simp

@[simp]
lemma remarkUpperTriangularMap_apply {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) (x : upperTriangularSubalgebra F A n) :
    remarkUpperTriangularMap F A n x =
      (⟨Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ 1,
        mem_upperTriangularSubalgebra_iff.mpr (Matrix.blockTriangular_single (by simp) 1)⟩ :
        upperTriangularSubalgebra F A n) ∘ⱼ x := by
  simp [remarkUpperTriangularMap, hn]

/-- The linear endomorphism `x ↦ e_{0, 1} ∘ⱼ x` on the `2 × 2` upper triangular matrix algebra
`T_2(A)`. -/
def exampleOneMap (F A : Type*) [CommRing F] [Ring A] [Algebra F A] :
    upperTriangularSubalgebra F A 2 →ₗ[F] upperTriangularSubalgebra F A 2 :=
  remarkUpperTriangularMap F A 2

@[simp]
lemma exampleOneMap_apply {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (x : upperTriangularSubalgebra F A 2) :
    exampleOneMap F A x =
      (⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1,
        mem_upperTriangularSubalgebra_iff.mpr (Matrix.blockTriangular_single (by simp) 1)⟩ :
        upperTriangularSubalgebra F A 2) ∘ⱼ x :=
  remarkUpperTriangularMap_apply (le_refl 2) x

private lemma corner_mul_val {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) (x : upperTriangularSubalgebra F A n) :
    Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : A) * x.1 =
      Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (x.1 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  ext a b
  by_cases ha : a = i₀
  · subst ha
    rw [Matrix.single_mul_apply_same]
    by_cases hb : b = j₀
    · subst hb
      simp [i₀, j₀]
    · rw [Matrix.single_apply_of_col_ne i₀ i₀ (Ne.symm hb)]
      have hlt : b < j₀ := lt_of_le_of_ne
        (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt b.2)) hb
      have hup : x.1.IsUpperTriangular := mem_upperTriangularSubalgebra_iff.mp x.2
      simpa [i₀, j₀] using hup hlt
  · rw [Matrix.single_mul_apply_of_ne (1 : A) i₀ j₀ a b ha,
      Matrix.single_apply_of_row_ne (Ne.symm ha)]

private lemma mul_corner_val {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) (x : upperTriangularSubalgebra F A n) :
    x.1 * Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : A) =
      Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (x.1 ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  ext a b
  by_cases hb : b = j₀
  · subst hb
    rw [Matrix.mul_single_apply_same]
    by_cases ha : a = i₀
    · subst ha
      simp [i₀, j₀]
    · rw [Matrix.single_apply_of_row_ne (Ne.symm ha)]
      have hlt : i₀ < a := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) (Ne.symm ha)
      have hup : x.1.IsUpperTriangular := mem_upperTriangularSubalgebra_iff.mp x.2
      simpa [i₀, j₀] using hup hlt
  · rw [Matrix.mul_single_apply_of_ne (1 : A) i₀ j₀ a b hb,
      Matrix.single_apply_of_col_ne i₀ a (Ne.symm hb)]

private lemma remarkUpperTriangularMap_val {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 2 ≤ n) (x : upperTriangularSubalgebra F A n) :
    (remarkUpperTriangularMap F A n x).1 =
      Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩
        (x.1 ⟨0, by omega⟩ ⟨0, by omega⟩ + x.1 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) := by
  rw [remarkUpperTriangularMap_apply hn]
  simp only [jordanMul_def, AddMemClass.coe_add, MulMemClass.coe_mul, corner_mul_val hn x,
    mul_corner_val hn x, ← Matrix.single_add, add_comm]

/-- For `n ≥ 2` and a commutative unital `F`-algebra `A` over a commutative ring `F`, the map
`x ↦ e_{0, n-1} ∘ⱼ x` is a quasi Jordan centralizer of `T_n(A)`. -/
theorem remarkUpperTriangularMap_mem_quasiJordanCentSubmodule {F A : Type*} [CommRing F]
    [CommRing A] [Algebra F A] {n : ℕ} (hn : 2 ≤ n) :
    remarkUpperTriangularMap F A n ∈
      quasiJordanCentSubmodule F (upperTriangularSubalgebra F A n) := by
  rw [mem_quasiJordanCentSubmodule]
  intro x y
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hmul_xy : (remarkUpperTriangularMap F A n x * y).1 =
      Matrix.single i₀ j₀ ((x.1 i₀ i₀ + x.1 j₀ j₀) * y.1 j₀ j₀) := by
    ext r s
    change ((remarkUpperTriangularMap F A n x).1 * y.1) r s = _
    rw [remarkUpperTriangularMap_val hn x]
    by_cases hr : r = i₀
    · subst hr
      rw [Matrix.single_mul_apply_same]
      by_cases hs : s = j₀
      · subst hs; simp [i₀, j₀]
      · rw [Matrix.single_apply_of_col_ne i₀ i₀ (Ne.symm hs)]
        have hlt : s < j₀ := lt_of_le_of_ne
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt s.2)) hs
        have hup : y.1.IsUpperTriangular := mem_upperTriangularSubalgebra_iff.mp y.2
        simp [hup hlt]
    · rw [Matrix.single_mul_apply_of_ne _ i₀ j₀ r s hr,
        Matrix.single_apply_of_row_ne (Ne.symm hr)]
  have hmul_yx : (y * remarkUpperTriangularMap F A n x).1 =
      Matrix.single i₀ j₀ (y.1 i₀ i₀ * (x.1 i₀ i₀ + x.1 j₀ j₀)) := by
    ext r s
    change (y.1 * (remarkUpperTriangularMap F A n x).1) r s = _
    rw [remarkUpperTriangularMap_val hn x]
    by_cases hs : s = j₀
    · subst hs
      rw [Matrix.mul_single_apply_same]
      by_cases hr : r = i₀
      · subst hr; simp [i₀, j₀]
      · rw [Matrix.single_apply_of_row_ne (Ne.symm hr)]
        have hlt : i₀ < r := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) (Ne.symm hr)
        have hup : y.1.IsUpperTriangular := mem_upperTriangularSubalgebra_iff.mp y.2
        simp [hup hlt]
    · rw [Matrix.mul_single_apply_of_ne _ i₀ j₀ r s hs,
        Matrix.single_apply_of_col_ne i₀ r (Ne.symm hs)]
  have hmul_x_fy : (x * remarkUpperTriangularMap F A n y).1 =
      Matrix.single i₀ j₀ (x.1 i₀ i₀ * (y.1 i₀ i₀ + y.1 j₀ j₀)) := by
    ext r s
    change (x.1 * (remarkUpperTriangularMap F A n y).1) r s = _
    rw [remarkUpperTriangularMap_val hn y]
    by_cases hs : s = j₀
    · subst hs
      rw [Matrix.mul_single_apply_same]
      by_cases hr : r = i₀
      · subst hr; simp [i₀, j₀]
      · rw [Matrix.single_apply_of_row_ne (Ne.symm hr)]
        have hlt : i₀ < r := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) (Ne.symm hr)
        have hup : x.1.IsUpperTriangular := mem_upperTriangularSubalgebra_iff.mp x.2
        simp [hup hlt]
    · rw [Matrix.mul_single_apply_of_ne _ i₀ j₀ r s hs,
        Matrix.single_apply_of_col_ne i₀ r (Ne.symm hs)]
  have hmul_fy_x : (remarkUpperTriangularMap F A n y * x).1 =
      Matrix.single i₀ j₀ ((y.1 i₀ i₀ + y.1 j₀ j₀) * x.1 j₀ j₀) := by
    ext r s
    change ((remarkUpperTriangularMap F A n y).1 * x.1) r s = _
    rw [remarkUpperTriangularMap_val hn y]
    by_cases hr : r = i₀
    · subst hr
      rw [Matrix.single_mul_apply_same]
      by_cases hs : s = j₀
      · subst hs; simp [i₀, j₀]
      · rw [Matrix.single_apply_of_col_ne i₀ i₀ (Ne.symm hs)]
        have hlt : s < j₀ := lt_of_le_of_ne
          (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt s.2)) hs
        have hup : x.1.IsUpperTriangular := mem_upperTriangularSubalgebra_iff.mp x.2
        simp [hup hlt]
    · rw [Matrix.single_mul_apply_of_ne _ i₀ j₀ r s hr,
        Matrix.single_apply_of_row_ne (Ne.symm hr)]
  have hlhs : (remarkUpperTriangularMap F A n x ∘ⱼ y).1 =
      Matrix.single i₀ j₀ ((x.1 i₀ i₀ + x.1 j₀ j₀) * (y.1 i₀ i₀ + y.1 j₀ j₀)) := by
    simp only [jordanMul_def, AddMemClass.coe_add, hmul_xy, hmul_yx, ← Matrix.single_add]
    congr 1; ring
  have hrhs : (x ∘ⱼ remarkUpperTriangularMap F A n y).1 =
      Matrix.single i₀ j₀ ((x.1 i₀ i₀ + x.1 j₀ j₀) * (y.1 i₀ i₀ + y.1 j₀ j₀)) := by
    simp only [jordanMul_def, AddMemClass.coe_add, hmul_x_fy, hmul_fy_x, ← Matrix.single_add]
    congr 1; ring
  ext a b
  exact congr_fun (congr_fun (hlhs.trans hrhs.symm) a) b

/-- For `n ≥ 2` and a nontrivial unital `F`-algebra `A` over a commutative ring `F`, the map
`x ↦ e_{0, n-1} ∘ⱼ x` is not a Jordan centralizer of `T_n(A)`. -/
theorem remarkUpperTriangularMap_not_mem_jordanCentSubmodule {F A : Type*} [CommRing F]
    [Ring A] [Nontrivial A] [Algebra F A] {n : ℕ} (hn : 2 ≤ n) :
    remarkUpperTriangularMap F A n ∉ jordanCentSubmodule F (upperTriangularSubalgebra F A n) := by
  intro hmem
  rw [mem_jordanCentSubmodule] at hmem
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨n - 1, by omega⟩
  have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]; omega
  let e₁ : upperTriangularSubalgebra F A n := diagUnit n i₀
  let e₂ : upperTriangularSubalgebra F A n := diagUnit n j₀
  have horth : e₁ ∘ⱼ e₂ = 0 := by
    ext a b
    simp only [jordanMul_def, AddMemClass.coe_add, MulMemClass.coe_mul, ZeroMemClass.coe_zero,
      Matrix.add_apply, Matrix.zero_apply]
    have h1 : e₁.1 * e₂.1 = 0 := Matrix.single_mul_single_of_ne (1 : A) i₀ i₀ j₀ hij 1
    have h2 : e₂.1 * e₁.1 = 0 := Matrix.single_mul_single_of_ne (1 : A) j₀ j₀ i₀ hij.symm 1
    rw [h1, h2]
    simp
  have hlhs : remarkUpperTriangularMap F A n (e₁ ∘ⱼ e₂) = 0 := by
    rw [horth, map_zero]
  have hrhs : (remarkUpperTriangularMap F A n e₁ ∘ⱼ e₂).1 i₀ j₀ = (1 : A) := by
    have hfe₁ : (remarkUpperTriangularMap F A n e₁).1 = Matrix.single i₀ j₀ (1 : A) := by
      rw [remarkUpperTriangularMap_val hn]
      simp [e₁, diagUnit, i₀, j₀, hij]
    simp only [jordanMul_def, AddMemClass.coe_add, MulMemClass.coe_mul, Matrix.add_apply]
    have h1 : (remarkUpperTriangularMap F A n e₁).1 * e₂.1 = Matrix.single i₀ j₀ (1 : A) := by
      rw [hfe₁]
      simp [e₂, diagUnit]
    have h2 : e₂.1 * (remarkUpperTriangularMap F A n e₁).1 = 0 := by
      rw [hfe₁]
      simpa [e₂, diagUnit] using Matrix.single_mul_single_of_ne (1 : A) j₀ j₀ i₀ hij.symm 1
    rw [h1, h2]
    simp
  have heq := congr_arg (fun z : upperTriangularSubalgebra F A n ↦ z.1 i₀ j₀) (hmem e₁ e₂)
  rw [hlhs, ZeroMemClass.coe_zero, Matrix.zero_apply, hrhs] at heq
  exact zero_ne_one heq

/-- For `n ≥ 2` and a nontrivial commutative unital `F`-algebra `A` over a commutative ring `F`,
`JCent(T_n(A)) ≠ QJCent(T_n(A))`. -/
theorem jordanCentSubmodule_upperTriangular_ne_quasiJordanCentSubmodule {F A : Type*} [CommRing F]
    [CommRing A] [Nontrivial A] [Algebra F A] {n : ℕ} (hn : 2 ≤ n) :
    jordanCentSubmodule F (upperTriangularSubalgebra F A n) ≠
      quasiJordanCentSubmodule F (upperTriangularSubalgebra F A n) := by
  intro heq
  apply remarkUpperTriangularMap_not_mem_jordanCentSubmodule (F := F) (A := A) hn
  rw [heq]
  exact remarkUpperTriangularMap_mem_quasiJordanCentSubmodule hn

/-- For a commutative unital `F`-algebra `A` over a commutative ring `F`, `exampleOneMap F A`
is a quasi Jordan centralizer of `T_2(A)`. -/
theorem exampleOneMap_mem_quasiJordanCentSubmodule {F A : Type*} [CommRing F]
    [CommRing A] [Algebra F A] :
    exampleOneMap F A ∈ quasiJordanCentSubmodule F (upperTriangularSubalgebra F A 2) :=
  remarkUpperTriangularMap_mem_quasiJordanCentSubmodule (le_refl 2)

/-- For a nontrivial unital `F`-algebra `A` over a commutative ring `F`, `exampleOneMap F A` is
not a Jordan centralizer of `T_2(A)`. -/
theorem exampleOneMap_not_mem_jordanCentSubmodule {F A : Type*} [CommRing F]
    [Ring A] [Nontrivial A] [Algebra F A] :
    exampleOneMap F A ∉ jordanCentSubmodule F (upperTriangularSubalgebra F A 2) :=
  remarkUpperTriangularMap_not_mem_jordanCentSubmodule (le_refl 2)

/-- Over a field `F` with `2 ≠ 0` and a nontrivial unital `F`-algebra `A`, `exampleOneMap F A` is
not a Jordan `{g, h}`-derivation for any `F`-linear endomorphisms `g, h` of `T_2(A)`. -/
theorem exampleOneMap_not_jordanPairDer {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Nontrivial A] [Algebra F A] :
    ¬ ∃ g h : upperTriangularSubalgebra F A 2 →ₗ[F] upperTriangularSubalgebra F A 2,
      IsJordanPairDer F (upperTriangularSubalgebra F A 2) g h (exampleOneMap F A) := by
  rintro ⟨g, h, hgh⟩
  have hgh' : ∀ x y, g x ∘ⱼ y + x ∘ⱼ h y = exampleOneMap F A (x ∘ⱼ y) :=
    isJordanPairDer_iff.mp hgh
  let T := upperTriangularSubalgebra F A 2
  let f₁ : T →ₗ[F] T := (2 : F)⁻¹ • (g + h)
  have hf₁ : ∀ x y : T, f₁ x ∘ⱼ y + x ∘ⱼ f₁ y = exampleOneMap F A (x ∘ⱼ y) := by
    intro x y
    have h1 : g x ∘ⱼ y + x ∘ⱼ h y = exampleOneMap F A (x ∘ⱼ y) := hgh' x y
    have h2 : h x ∘ⱼ y + x ∘ⱼ g y = exampleOneMap F A (x ∘ⱼ y) := by
      calc h x ∘ⱼ y + x ∘ⱼ g y = g y ∘ⱼ x + y ∘ⱼ h x := by
            rw [jordanMul_comm (h x) y, jordanMul_comm x (g y), add_comm]
        _ = exampleOneMap F A (y ∘ⱼ x) := hgh' y x
        _ = exampleOneMap F A (x ∘ⱼ y) := by rw [jordanMul_comm]
    have hsum : (g x + h x) ∘ⱼ y + x ∘ⱼ (g y + h y) =
        (2 : F) • exampleOneMap F A (x ∘ⱼ y) := by
      calc (g x + h x) ∘ⱼ y + x ∘ⱼ (g y + h y)
          = (g x ∘ⱼ y + x ∘ⱼ h y) + (h x ∘ⱼ y + x ∘ⱼ g y) := by
            simp only [add_jordanMul, jordanMul_add]; abel
        _ = exampleOneMap F A (x ∘ⱼ y) + exampleOneMap F A (x ∘ⱼ y) := by rw [h1, h2]
        _ = (2 : F) • exampleOneMap F A (x ∘ⱼ y) := by rw [two_smul_eq_nsmul, two_nsmul]
    calc f₁ x ∘ⱼ y + x ∘ⱼ f₁ y
        = ((2 : F)⁻¹ • (g x + h x)) ∘ⱼ y + x ∘ⱼ ((2 : F)⁻¹ • (g y + h y)) := by
          simp only [f₁, LinearMap.smul_apply, LinearMap.add_apply]
      _ = (2 : F)⁻¹ • ((g x + h x) ∘ⱼ y + x ∘ⱼ (g y + h y)) := by
          rw [smul_jordanMul, jordanMul_smul, smul_add]
      _ = (2 : F)⁻¹ • ((2 : F) • exampleOneMap F A (x ∘ⱼ y)) := by rw [hsum]
      _ = exampleOneMap F A (x ∘ⱼ y) := half_two_smul hchar _
  let e₁₂ : T :=
    ⟨Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1,
      mem_upperTriangularSubalgebra_iff.mpr (Matrix.blockTriangular_single (by simp) 1)⟩
  have hf₁_one : f₁ 1 = e₁₂ := by
    have h11 := hf₁ 1 1
    simp only [jordanMul_one, one_jordanMul] at h11
    rw [← two_smul_eq_nsmul (F := F), ← two_smul_eq_nsmul (F := F), map_smul] at h11
    have h4 : (2 : F) • ((2 : F) • f₁ 1) = (2 : F) • exampleOneMap F A 1 := by
      calc (2 : F) • ((2 : F) • f₁ 1) = (2 : F) • f₁ 1 + (2 : F) • f₁ 1 := by
            rw [two_smul_eq_nsmul, two_nsmul]
        _ = (2 : F) • exampleOneMap F A 1 := h11
    have h2 : (2 : F) • f₁ 1 = exampleOneMap F A 1 := smul_two_cancel hchar h4
    have hf1 : exampleOneMap F A 1 = (2 : F) • e₁₂ := by
      ext a b
      rw [exampleOneMap, remarkUpperTriangularMap_val (le_refl 2), two_smul_eq_nsmul, two_nsmul]
      simp [e₁₂, Matrix.single_add]
    rw [hf1] at h2
    exact smul_two_cancel hchar h2
  let e₁ : T := diagUnit 2 0
  let e₂ : T := diagUnit 2 1
  have horth : e₁ ∘ⱼ e₂ = 0 := by
    ext a b
    simp only [jordanMul_def, AddMemClass.coe_add, MulMemClass.coe_mul, ZeroMemClass.coe_zero,
      Matrix.add_apply, Matrix.zero_apply]
    have h1 : e₁.1 * e₂.1 = 0 :=
      Matrix.single_mul_single_of_ne (1 : A) (0 : Fin 2) 0 1 (by decide) 1
    have h2 : e₂.1 * e₁.1 = 0 :=
      Matrix.single_mul_single_of_ne (1 : A) (1 : Fin 2) 1 0 (by decide) 1
    rw [h1, h2]
    simp
  have hsum_id : e₁ + e₂ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [e₁, e₂, diagUnit]
  have hzero := hf₁ e₁ e₂
  rw [horth, map_zero] at hzero
  have hsand : e₁ * (f₁ e₁ * e₂ + e₂ * f₁ e₁ + e₁ * f₁ e₂ + f₁ e₂ * e₁) * e₂ = e₁ * f₁ 1 * e₂ := by
    have he₁₁ : e₁ * e₁ = e₁ := by
      ext a b
      change (e₁.1 * e₁.1) a b = e₁.1 a b
      have h : e₁.1 * e₁.1 = e₁.1 := by simp [e₁, diagUnit]
      rw [h]
    have he₂₂ : e₂ * e₂ = e₂ := by
      ext a b
      change (e₂.1 * e₂.1) a b = e₂.1 a b
      have h : e₂.1 * e₂.1 = e₂.1 := by simp [e₂, diagUnit]
      rw [h]
    have he₁₂ : e₁ * e₂ = 0 := by
      ext a b
      change (e₁.1 * e₂.1) a b = 0
      have h : e₁.1 * e₂.1 = 0 :=
        Matrix.single_mul_single_of_ne (1 : A) (0 : Fin 2) 0 1 (by decide) 1
      rw [h]; simp
    calc e₁ * (f₁ e₁ * e₂ + e₂ * f₁ e₁ + e₁ * f₁ e₂ + f₁ e₂ * e₁) * e₂
        = e₁ * f₁ e₁ * (e₂ * e₂) + (e₁ * e₂) * f₁ e₁ * e₂ +
            (e₁ * e₁) * f₁ e₂ * e₂ + e₁ * f₁ e₂ * (e₁ * e₂) := by noncomm_ring
      _ = e₁ * f₁ e₁ * e₂ + 0 * f₁ e₁ * e₂ + e₁ * f₁ e₂ * e₂ + e₁ * f₁ e₂ * 0 := by
          rw [he₂₂, he₁₂, he₁₁]
      _ = e₁ * (f₁ e₁ + f₁ e₂) * e₂ := by noncomm_ring
      _ = e₁ * f₁ (e₁ + e₂) * e₂ := by rw [← map_add]
      _ = e₁ * f₁ 1 * e₂ := by rw [hsum_id]
  have hzero' : f₁ e₁ * e₂ + e₂ * f₁ e₁ + e₁ * f₁ e₂ + f₁ e₂ * e₁ = 0 := by
    simpa only [jordanMul_def, ← add_assoc] using hzero
  rw [hzero', mul_zero, zero_mul, hf₁_one] at hsand
  have h01 := congr_arg (fun z : T ↦ z.1 0 1) hsand
  have hrhs01 : (e₁ * e₁₂ * e₂).1 0 1 = (1 : A) := by
    change (e₁.1 * e₁₂.1 * e₂.1) 0 1 = 1
    have h1 : e₁.1 * e₁₂.1 = e₁₂.1 := by simp [e₁, e₁₂, diagUnit]
    have h2 : e₁₂.1 * e₂.1 = e₁₂.1 := by simp [e₂, e₁₂, diagUnit]
    rw [h1, h2]
    simp [e₁₂]
  rw [ZeroMemClass.coe_zero, Matrix.zero_apply, hrhs01] at h01
  exact zero_ne_one h01

end UpperTriangularExamples

end Papers.arxiv_2501_19078
