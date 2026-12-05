module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghaura Mahabaduge, "Equilateral n-gons in
   planar integer lattices", arXiv:2512.07839v1, https://arxiv.org/abs/2512.07839v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07839.Background

import PaperLib.Geometry.Polygon.VectorReconstruction
import Papers.arxiv_2512_07839.Existence
import Papers.arxiv_2512_07839.Similarity

/-!
# Classification of Equilateral n-gons in Planar Integer Lattices

Formalization of Maehara's (2019) classification theorems cited in Sections 1 and 2 of Ghaura
Mahabaduge, "Equilateral n-gons in planar integer lattices" (`arXiv:2512.07839v1`, submitted
2025-11-20), under standard Lean axioms:

* Existence of strictly positively convex equilateral `n`-gons in every `rectLattice m` (`0 < m`)
  and every planar integral full lattice for all even `n ≥ 4`.
* Maehara's `(n + 2)`-gon extension lemmas (`+2` extensions) and vector-sum characterizations for
  equilateral, weakly convex simple equilateral, and strictly convex equilateral lattice `n`-gons.
* Odd-polygon parity obstruction and full characterization: a planar integral full lattice `L`
  contains an odd equilateral `n`-gon (`3 ≤ n`) iff `latticeSqFreeInvariant L ≡ 3 [ZMOD 4]`.

## Main declarations

* `rectLattice_even_exists_convex_equilateral`, `integralLattice_even_exists_convex_equilateral`.
* `lattice_exists_equilateral_add_two`, `lattice_exists_weaklyConvex_add_two`,
  `rectLattice_exists_convex_add_two`, `integralLattice_exists_convex_add_two`.
* `lattice_equilateral_iff_exists_vectors`, `lattice_convex_equilateral_iff_exists_vectors`,
  `lattice_weaklyConvex_equilateral_iff_exists_vectors`.
* `rectLattice_odd_equilateral_imp_modEq_three`, `integralLattice_odd_equilateral_imp_modEq_three`,
  `integralLattice_exists_odd_equilateral_iff_modEq_three`.

## Source correspondence

Sections 1–2 (`Background`) of `Equilateral_n-gons.tex`
(`arXiv:2512.07839v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_07839

open Module Set
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Even n ≥ 4 Convex Polygons, (+2) Extensions, and Vector Equivalence -/

section EvenAndExtensions

private def latMul (m : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - m * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def latConj (a : ℤ × ℤ) : ℤ × ℤ := (a.1, -a.2)

private def latNorm (m : ℤ) (a : ℤ × ℤ) : ℤ := a.1 ^ 2 + m * a.2 ^ 2

private def latPow (A m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | d + 1 => latMul m (latPow A m d) (A, 1)

private lemma latMul_assoc (m : ℤ) (a b c : ℤ × ℤ) :
    latMul m (latMul m a b) c = latMul m a (latMul m b c) := by
  ext <;> simp [latMul] <;> ring

private lemma latConj_mul (m : ℤ) (a b : ℤ × ℤ) :
    latConj (latMul m a b) = latMul m (latConj a) (latConj b) := by
  ext <;> simp [latMul, latConj]
  ring

private lemma latMul_conj_self (m : ℤ) (a : ℤ × ℤ) :
    latMul m a (latConj a) = (latNorm m a, 0) := by
  ext <;> simp [latMul, latConj, latNorm] <;> ring

private lemma latNorm_mul (m : ℤ) (a b : ℤ × ℤ) :
    latNorm m (latMul m a b) = latNorm m a * latNorm m b := by
  simp [latNorm, latMul]; ring

private lemma latNorm_conj (m : ℤ) (a : ℤ × ℤ) : latNorm m (latConj a) = latNorm m a := by
  simp [latNorm, latConj]

private lemma latNorm_pow (A m : ℤ) (d : ℕ) :
    latNorm m (latPow A m d) = (A ^ 2 + m) ^ d := by
  induction d with
  | zero => simp [latPow, latNorm]
  | succ d ih =>
    rw [latPow, latNorm_mul, ih, pow_succ]
    simp [latNorm]; ring

private lemma latConj_conj (a : ℤ × ℤ) : latConj (latConj a) = a := by
  ext <;> simp [latConj]

private lemma latMul_pow_add (A m : ℤ) (a b : ℕ) :
    latMul m (latPow A m a) (latPow A m b) = latPow A m (a + b) := by
  induction b with
  | zero => ext <;> simp [latPow, latMul]
  | succ b ih => simp only [latPow, ← latMul_assoc, ih]; rfl

private lemma latPow_bound {m : ℤ} (hm : 0 < m) {k : ℕ} (hk : 2 ≤ k) :
    ∀ d ≤ 2 * k, 0 < (latPow (4 * (k : ℤ) * (m + 1)) m d).1 ∧
      0 ≤ (latPow (4 * (k : ℤ) * (m + 1)) m d).2 ∧
      (1 ≤ d → 0 < (latPow (4 * (k : ℤ) * (m + 1)) m d).2) ∧
      4 * (k : ℤ) * m * (latPow (4 * (k : ℤ) * (m + 1)) m d).2 ≤
        (d : ℤ) * (latPow (4 * (k : ℤ) * (m + 1)) m d).1 := by
  set A := 4 * (k : ℤ) * (m + 1)
  intro d hd
  induction d with
  | zero => simp [latPow]
  | succ d ih =>
    obtain ⟨hx, hy0, hy1, hbd⟩ := ih (by omega)
    have hX_eq : (latPow A m (d + 1)).1 = A * (latPow A m d).1 - m * (latPow A m d).2 := by
      simp [latPow, latMul]; ring
    have hY_eq : (latPow A m (d + 1)).2 = (latPow A m d).1 + A * (latPow A m d).2 := by
      simp [latPow, latMul]; ring
    have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
    have h2my : 2 * (m * (latPow A m d).2) ≤ (latPow A m d).1 := by
      have : 4 * (k : ℤ) * m * (latPow A m d).2 ≤ 2 * (k : ℤ) * (latPow A m d).1 := by
        nlinarith [show (d : ℤ) ≤ 2 * (k : ℤ) by exact_mod_cast (by omega : d ≤ 2 * k)]
      nlinarith
    have hX1 : 0 < (latPow A m (d + 1)).1 := by
      rw [hX_eq]
      have hA : 2 ≤ A := by dsimp [A]; nlinarith
      nlinarith
    have hY1 : 0 < (latPow A m (d + 1)).2 := by
      rw [hY_eq]
      have hA : 0 ≤ A := by dsimp [A]; nlinarith
      nlinarith
    have hbd1 : 4 * (k : ℤ) * m * (latPow A m (d + 1)).2 ≤
        ((d + 1 : ℕ) : ℤ) * (latPow A m (d + 1)).1 := by
      have hd1_le : ((d : ℤ) + 1) ≤ 2 * (k : ℤ) := by exact_mod_cast hd
      have hA_pos : 0 ≤ A := by dsimp [A]; nlinarith
      have hA_eq : A = 4 * (k : ℤ) * m + 4 * (k : ℤ) := by dsimp [A]; ring
      have h1 : A * (4 * (k : ℤ) * m * (latPow A m d).2) ≤
          A * ((d : ℤ) * (latPow A m d).1) := mul_le_mul_of_nonneg_left hbd hA_pos
      have h2 : ((d : ℤ) + 1) * (m * (latPow A m d).2) ≤
          (4 * (k : ℤ)) * (latPow A m d).1 := by nlinarith
      rw [hX_eq, hY_eq, Nat.cast_add, Nat.cast_one]
      have hlin : 4 * (k : ℤ) * m * ((latPow A m d).1 + A * (latPow A m d).2) ≤
          ((d : ℤ) + 1) * (A * (latPow A m d).1 - m * (latPow A m d).2) := by
        have hdiff : ((d : ℤ) + 1) * (A * (latPow A m d).1 - m * (latPow A m d).2) -
            4 * (k : ℤ) * m * ((latPow A m d).1 + A * (latPow A m d).2) =
            (A * ((d : ℤ) * (latPow A m d).1) - A * (4 * (k : ℤ) * m * (latPow A m d).2)) +
            ((A - 4 * (k : ℤ) * m) * (latPow A m d).1 -
              ((d : ℤ) + 1) * (m * (latPow A m d).2)) := by ring
        linarith
      exact hlin
    exact ⟨hX1, hY1.le, fun _ ↦ hY1, hbd1⟩

/-- **Maehara (2019)**: for every `0 < m` and every even `n ≥ 4`, `rectLattice m` contains a
strictly positively convex equilateral `n`-gon. -/
theorem rectLattice_even_exists_convex_equilateral {m : ℤ} (hm : 0 < m) {n : ℕ}
    (heven : Even n) (hn4 : 4 ≤ n) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  obtain ⟨k, rfl⟩ := heven
  have hk2 : 2 ≤ k := by omega
  let A : ℤ := 4 * (k : ℤ) * (m + 1)
  let w : Fin k → ℤ × ℤ := fun j ↦ latMul m (latPow A m j.val) (latConj (latPow A m (k - j.val)))
  let vec : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ !₂[(p.1 : ℝ), (p.2 : ℝ) * Real.sqrt (m : ℝ)]
  let e : Fin (k + k) → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if h : i.val < k then vec (w ⟨i.val, h⟩) else -vec (w ⟨i.val - k, by omega⟩)
  have hw_pos : ∀ j : Fin k, 0 < (w j).1 := fun j ↦ by
    obtain ⟨hx1, hy1, _, _⟩ := latPow_bound hm hk2 j.val (by omega)
    obtain ⟨hx2, hy2, _, _⟩ := latPow_bound hm hk2 (k - j.val) (by omega)
    simp only [w, latMul, latConj, mul_neg, sub_neg_eq_add]
    have hprod1 : 0 < (latPow A m j.val).1 * (latPow A m (k - j.val)).1 := mul_pos hx1 hx2
    have hprod2 : 0 ≤ m * (latPow A m j.val).2 * (latPow A m (k - j.val)).2 :=
      mul_nonneg (mul_nonneg hm.le hy1) hy2
    linarith
  have hw_inj : Function.Injective w := by
    intro j₁ j₂ heq
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let d := j₂.val - j₁.val
    have hd1 : 1 ≤ d := by omega
    have hd2 : 2 * d ≤ 2 * k := by omega
    have hprod_eq : latMul m (w j₂) (latConj (w j₁)) = (latNorm m (w j₁), 0) := by
      rw [← heq, latMul_conj_self]
    have hprod_val : latMul m (w j₂) (latConj (w j₁)) =
        latMul m ((A ^ 2 + m) ^ (j₁.val + (k - j₂.val)), 0) (latPow A m (2 * d)) := by
      have hj2 : j₂.val = j₁.val + d := by omega
      have hkj1 : k - j₁.val = (k - j₂.val) + d := by omega
      have hw2 : w j₂ = latMul m (latMul m (latPow A m j₁.val) (latPow A m d))
          (latConj (latPow A m (k - j₂.val))) := by
        dsimp [w]; rw [hj2, ← latMul_pow_add]
      have hw1 : latConj (w j₁) = latMul m (latConj (latPow A m j₁.val))
          (latMul m (latPow A m (k - j₂.val)) (latPow A m d)) := by
        dsimp [w]; rw [hkj1, ← latMul_pow_add, latConj_mul, latConj_conj]
      have h2d : latPow A m (2 * d) = latMul m (latPow A m d) (latPow A m d) := by
        rw [show 2 * d = d + d by ring, ← latMul_pow_add]
      calc latMul m (w j₂) (latConj (w j₁))
          = latMul m (latMul m (latPow A m j₁.val) (latConj (latPow A m j₁.val)))
              (latMul m (latMul m (latPow A m (k - j₂.val)) (latConj (latPow A m (k - j₂.val))))
                (latMul m (latPow A m d) (latPow A m d))) := by
            rw [hw2, hw1]
            simp only [latMul, latConj]; ext <;> ring
        _ = _ := by
            rw [latMul_conj_self, latMul_conj_self, latNorm_pow, latNorm_pow, ← h2d]
            ext <;> simp [latMul, pow_add] <;> ring
    have hy_eq : ((A ^ 2 + m) ^ (j₁.val + (k - j₂.val))) * (latPow A m (2 * d)).2 = 0 := by
      have h2 := congrArg Prod.snd (hprod_eq.symm.trans hprod_val)
      simpa [latMul] using h2.symm
    have hA2_pos : 0 < A ^ 2 + m := by
      have : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
      dsimp [A]; nlinarith
    have hy_pos : 0 < (latPow A m (2 * d)).2 :=
      (latPow_bound hm hk2 (2 * d) hd2).2.2.1 (by omega)
    exact (mul_pos (pow_pos hA2_pos _) hy_pos).ne' hy_eq
  have he_mem : ∀ i, e i ∈ rectLattice m := fun i ↦ by
    dsimp [e]; split_ifs with h
    · exact pair_mem_rectLattice m _ _
    · exact (rectLattice m).neg_mem (pair_mem_rectLattice m _ _)
  have he_ne : ∀ i, e i ≠ 0 := fun i heq ↦ by
    have h0 : e i 0 = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    dsimp [e] at h0; split_ifs at h0 with h
    · simp only [vec, Matrix.cons_val_zero] at h0
      exact (hw_pos ⟨i.val, h⟩).ne' (by exact_mod_cast h0)
    · simp only [vec, PiLp.neg_apply, Matrix.cons_val_zero] at h0
      exact (hw_pos ⟨i.val - k, by omega⟩).ne' (by exact_mod_cast neg_eq_zero.mp h0)
  have he_sum : ∑ i : Fin (k + k), e i = 0 := by
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin k, e (Fin.castAdd k i)) = ∑ j : Fin k, vec (w j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [e, j.isLt]
    have h2 : (∑ i : Fin k, e (Fin.natAdd k i)) = ∑ j : Fin k, -vec (w j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [e]
    rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel]
  have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm)
  have hvec_inj : Function.Injective vec := fun a b heq ↦ by
    have h0 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    have h1 : (a.2 : ℝ) * Real.sqrt (m : ℝ) = (b.2 : ℝ) * Real.sqrt (m : ℝ) :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast mul_right_cancel₀ hsq_ne h1)
  have he_inj : Function.Injective e := fun i₁ i₂ heq ↦ by
    dsimp [e] at heq
    split_ifs at heq with h₁ h₂
    · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hw_inj (hvec_inj heq)))
    · exfalso
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp only [vec, PiLp.neg_apply, Matrix.cons_val_zero] at h0
      have hi : (0 : ℝ) < ((w ⟨i₁.val, h₁⟩).1 : ℝ) := by exact_mod_cast hw_pos _
      have hj : (0 : ℝ) < ((w ⟨i₂.val - k, by omega⟩).1 : ℝ) := by exact_mod_cast hw_pos _
      linarith
    · exfalso
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
      simp only [vec, PiLp.neg_apply, Matrix.cons_val_zero] at h0
      have hi : (0 : ℝ) < ((w ⟨i₁.val - k, by omega⟩).1 : ℝ) := by exact_mod_cast hw_pos _
      have hj : (0 : ℝ) < ((w ⟨i₂.val, by omega⟩).1 : ℝ) := by exact_mod_cast hw_pos _
      linarith
    · have hweq := hw_inj (hvec_inj (neg_injective heq))
      have hval := congrArg (Fin.val : Fin k → ℕ) hweq
      simp only at hval
      exact Fin.ext (by omega)
  have hnorm_vec : ∀ j : Fin k, ‖vec (w j)‖ ^ 2 = (((A ^ 2 + m) ^ k : ℤ) : ℝ) := fun j ↦ by
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by exact_mod_cast hm.le)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [vec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, hsq]
    have hlat : latNorm m (w j) = (A ^ 2 + m) ^ k := by
      rw [show w j = latMul m (latPow A m j.val) (latConj (latPow A m (k - j.val))) from rfl,
        latNorm_mul, latNorm_conj, latNorm_pow, latNorm_pow, ← pow_add,
        Nat.add_sub_cancel' j.isLt.le]
    have hcast : ((w j).1 : ℝ) ^ 2 + (w j).2 ^ 2 * (m : ℝ) = ((latNorm m (w j) : ℤ) : ℝ) := by
      simp [latNorm]; ring
    rw [hcast, hlat]
  have he_norm : ∀ i₁ i₂ : Fin (k + k), ‖e i₁‖ = ‖e i₂‖ := fun i₁ i₂ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hn1 : ‖e i₁‖ ^ 2 = (((A ^ 2 + m) ^ k : ℤ) : ℝ) := by
      dsimp [e]; split_ifs with h
      · exact hnorm_vec _
      · rw [norm_neg]; exact hnorm_vec _
    have hn2 : ‖e i₂‖ ^ 2 = (((A ^ 2 + m) ^ k : ℤ) : ℝ) := by
      dsimp [e]; split_ifs with h
      · exact hnorm_vec _
      · rw [norm_neg]; exact hnorm_vec _
    exact hn1.trans hn2.symm
  obtain ⟨poly, hmem, heq, hconv⟩ :=
    (Polygon.maehara_convex_equilateral_iff_exists_vectors (rectLattice m).toAddSubgroup
      (by omega : 3 ≤ k + k)).mpr ⟨e, he_mem, he_ne, he_sum, he_inj, he_norm⟩
  exact ⟨poly, ⟨by omega, hmem, heq, hconv.isWeaklyPosConvex.hasNondegenerateEdges⟩, hconv⟩

/-- **Maehara (2019)**: every planar integral full lattice `L` contains a strictly positively
convex equilateral `n`-gon for every even `n ≥ 4`. -/
theorem integralLattice_even_exists_convex_equilateral
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ} (heven : Even n) (hn4 : 4 ≤ n) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsConvexLatticeEquilateralPolygon L poly := by
  obtain ⟨L', hle, _, _, hsim⟩ := rectLattice_similar_sublattice_integralLattice hL
  obtain ⟨poly', hpoly'⟩ := exists_isConvexLatticeEquilateralPolygon_of_areSimilar hsim
    (rectLattice_even_exists_convex_equilateral (latticeSqFreeInvariant_pos hL) heven hn4)
  exact ⟨poly', isConvexLatticeEquilateralPolygon_mono hle hpoly'⟩

/-- **Maehara `+ 2` extension (arbitrary equilateral lattice polygons)**: any lattice equilateral
`n`-gon (`3 ≤ n`) in `L` extends to a lattice equilateral `(n + 2)`-gon in `L`. -/
theorem lattice_exists_equilateral_add_two (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsLatticeEquilateralPolygon L poly) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 2), IsLatticeEquilateralPolygon L poly' := by
  obtain ⟨hn3, hmem, heq, hnd⟩ := hpoly
  let i₀ : Fin n := ⟨0, by omega⟩
  let v₀ := poly.edgeVec i₀
  let e : Fin (n + 2) → EuclideanSpace ℝ (Fin 2) := Fin.snoc (Fin.snoc poly.edgeVec v₀) (-v₀)
  have hedge_mem : ∀ i : Fin n, poly.edgeVec i ∈ L := fun i ↦ by
    rw [Polygon.edgeVec_def, vsub_eq_sub]
    exact L.sub_mem (containsPolygon_iff.mp hmem _) (containsPolygon_iff.mp hmem _)
  have he_mem : ∀ i : Fin (n + 2), e i ∈ L :=
    Fin.lastCases (by simpa [e] using L.neg_mem (hedge_mem i₀))
      (Fin.lastCases (by simpa [e] using hedge_mem i₀) (fun j ↦ by simpa [e] using hedge_mem j))
  have he_sum : ∑ i : Fin (n + 2), e i = 0 := by
    dsimp [e]; rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc, poly.sum_edgeVec, zero_add, add_neg_cancel]
  have he_norm : ∀ i j : Fin (n + 2), ‖e i‖ = ‖e j‖ := by
    have hv : ∀ k : Fin (n + 2), ‖e k‖ = ‖v₀‖ := Fin.lastCases (by simp [e])
      (Fin.lastCases (by simp [e]) fun j ↦ by
        simp only [e, Fin.snoc_castSucc, ← Polygon.edgeLength_eq_norm_edgeVec, v₀]
        exact heq j i₀)
    intro i j; rw [hv i, hv j]
  have he_ne : ∀ i : Fin (n + 2), e i ≠ 0 := by
    have hne : ∀ k : Fin n, poly.edgeVec k ≠ 0 := fun k hk ↦ by
      rw [Polygon.edgeVec_def, vsub_eq_zero_iff_eq] at hk; exact hnd k hk.symm
    exact Fin.lastCases (by simpa [e] using neg_ne_zero.mpr (hne i₀))
      (Fin.lastCases (by simpa [e] using hne i₀) (fun j ↦ by simpa [e] using hne j))
  exact ⟨Polygon.ofEdgeVectors e, by omega,
    containsPolygon_iff.mpr (Polygon.ofEdgeVectors_mem_submodule L he_mem),
    Polygon.ofEdgeVectors_isEquilateral he_sum he_norm,
    Polygon.ofEdgeVectors_hasNondegenerateEdges he_sum he_ne⟩

/-- **Maehara `+ 2` extension (weakly convex simple case)**: any simple lattice equilateral `n`-gon
(`3 ≤ n`) in `L` yields a weakly convex, simple, lattice equilateral `(n + 2)`-gon in `L`. -/
theorem lattice_exists_weaklyConvex_add_two (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsSimpleLatticeEquilateralPolygon L poly) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 2),
      IsWeaklyConvexLatticeEquilateralPolygon L poly' := by
  obtain ⟨⟨h3, hmem, heq, _⟩, hs⟩ := hpoly
  obtain ⟨poly', hmem', heq', hnd', hwp', hs', _⟩ :=
    Polygon.exists_equilateral_add_two_of_mem_addSubgroup L.toAddSubgroup h3 hmem heq hs
  exact ⟨poly', ⟨⟨by omega, hmem', heq', hnd'⟩, hs'⟩, hwp'⟩

private lemma injective_snoc {α : Type*} {n : ℕ} {f : Fin n → α} {a : α}
    (hf : Function.Injective f) (ha : ∀ i : Fin n, f i ≠ a) :
    Function.Injective (Fin.snoc f a) := by
  refine Fin.lastCases (fun j ↦ Fin.lastCases (fun _ ↦ rfl) (fun k h ↦ ?_) j)
    (fun i j ↦ Fin.lastCases (fun h ↦ ?_) (fun k h ↦ ?_) j)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (ha k)
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact absurd h (ha i)
  · simp only [Fin.snoc_castSucc] at h; rw [hf h]

/-- **Maehara `+ 2` extension (strictly convex case in `rectLattice m`)**: any strictly positively
convex equilateral `n`-gon in `rectLattice m` (`0 < m`) gives a strictly positively convex
equilateral `(n + 2)`-gon in `rectLattice m` (by scaling and Brahmagupta–Fibonacci rotation). -/
theorem rectLattice_exists_convex_add_two {m : ℤ} (hm : 0 < m)
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsConvexLatticeEquilateralPolygon (rectLattice m) poly) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 2),
      IsConvexLatticeEquilateralPolygon (rectLattice m) poly' := by
  obtain ⟨⟨h3, hmem, heq, _⟩, hconv⟩ := hpoly
  obtain ⟨e, he_mem, he_ne, he_sum, he_inj, he_norm⟩ :=
    (Polygon.maehara_convex_equilateral_iff_exists_vectors (rectLattice m).toAddSubgroup h3).mp
      ⟨poly, hmem, heq, hconv⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ := e i₀
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := mem_rectLattice_iff.mp (he_mem i₀)
  let M : ℕ → ℤ := fun t ↦ (t : ℤ) ^ 2 + m
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    !₂[((((t : ℤ) ^ 2 - m) * x₀ - 2 * m * (t : ℤ) * y₀ : ℤ) : ℝ),
       ((2 * (t : ℤ) * x₀ + ((t : ℤ) ^ 2 - m) * y₀ : ℤ) : ℝ) * Real.sqrt (m : ℝ)]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((M t : ℝ))⁻¹ • v t
  have hM_pos : ∀ t : ℕ, 0 < M t := fun t ↦ by dsimp [M]; nlinarith
  have hv_norm_sq : ∀ t : ℕ, ‖v t‖ ^ 2 = ((M t : ℝ) * ‖e₀‖) ^ 2 := fun t ↦ by
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by exact_mod_cast hm.le)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [e₀]
    simp only [v, M, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hx₀, hy₀, mul_pow, hsq]
    push_cast; ring
  have hinner_u : ∀ t : ℕ, ⟪e₀, u t⟫ = (((t : ℝ) ^ 2 - (m : ℝ)) / ((t : ℝ) ^ 2 + (m : ℝ))) *
      ‖e₀‖ ^ 2 := fun t ↦ by
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by exact_mod_cast hm.le)
    have hmsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (by exact_mod_cast hm.le)
    have hM_ne : (M t : ℝ) ≠ 0 := by exact_mod_cast (hM_pos t).ne'
    have hve : ⟪e₀, v t⟫ = ((t : ℝ) ^ 2 - (m : ℝ)) * ‖e₀‖ ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      dsimp [e₀]
      simp only [conj_trivial, v, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, hx₀, hy₀]
      push_cast
      linear_combination (2 * (t : ℝ) * (x₀ : ℝ) + ((t : ℝ) ^ 2 - (m : ℝ)) * (y₀ : ℝ)) *
        (y₀ : ℝ) * hmsq - ((t : ℝ) ^ 2 - (m : ℝ)) * (y₀ : ℝ) ^ 2 * hsq
    rw [show u t = ((M t : ℝ))⁻¹ • v t from rfl, real_inner_smul_right, hve]
    simp only [M, Int.cast_add, Int.cast_pow, Int.cast_natCast]
    ring
  have hu_inj : Set.InjOn u (Finset.Icc 1 (2 * n + 1) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq_u
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this ht₂ ht₁ heq_u.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have h1 := hinner_u t₁; have h2 := hinner_u t₂
    rw [heq_u] at h1
    have he0_pos : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (he_ne i₀))
    have hfrac : ((t₁ : ℝ) ^ 2 - (m : ℝ)) / ((t₁ : ℝ) ^ 2 + (m : ℝ)) =
        ((t₂ : ℝ) ^ 2 - (m : ℝ)) / ((t₂ : ℝ) ^ 2 + (m : ℝ)) :=
      mul_right_cancel₀ he0_pos.ne' (h1.symm.trans h2)
    have hd1 : 0 < (t₁ : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hM_pos t₁
    have hd2 : 0 < (t₂ : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hM_pos t₂
    rw [div_eq_div_iff hd1.ne' hd2.ne'] at hfrac
    have ht_lt : ((t₁ : ℝ) ^ 2) < ((t₂ : ℝ) ^ 2) := by
      have : (t₁ : ℝ) < (t₂ : ℝ) := by exact_mod_cast hlt
      have h1_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht₁).1
      nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    nlinarith
  let S : Finset ℕ := Finset.Icc 1 (2 * n + 1)
  let bad : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.image e Finset.univ ∪ Finset.image (fun i ↦ -e i) Finset.univ
  have hbad_lt : bad.card < (S.image u).card := by
    rw [Finset.card_image_of_injOn hu_inj]
    have hScard : S.card = 2 * n + 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
    have hbc : bad.card ≤ 2 * n := by
      calc bad.card ≤ (Finset.image e Finset.univ).card +
            (Finset.image (fun i ↦ -e i) Finset.univ).card := Finset.card_union_le _ _
        _ ≤ n + n := add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp))
        _ = 2 * n := by ring
    change bad.card < S.card
    omega
  obtain ⟨w, hwS, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwS
  have hMt_pos : (0 : ℝ) < (M t : ℝ) := by exact_mod_cast hM_pos t
  let eBase : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ (M t : ℝ) • e i
  let e' : Fin (n + 2) → EuclideanSpace ℝ (Fin 2) := Fin.snoc (Fin.snoc eBase (v t)) (-v t)
  have hv_mem : v t ∈ rectLattice m := pair_mem_rectLattice m _ _
  have heBase_inj : Function.Injective eBase := (smul_right_injective _ hMt_pos.ne').comp he_inj
  have hnot_v : ∀ i : Fin n, eBase i ≠ v t := fun i heq ↦ hw_not <| Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by
      dsimp [u]; rw [← heq]; dsimp [eBase]
      rw [smul_smul, inv_mul_cancel₀ hMt_pos.ne', one_smul]⟩
  have hnot_nv : ∀ i : Fin n, eBase i ≠ -v t := fun i heq ↦ hw_not <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by
      dsimp [u]; rw [← neg_eq_iff_eq_neg.mpr heq]; dsimp [eBase]
      rw [smul_neg, smul_smul, inv_mul_cancel₀ hMt_pos.ne', one_smul]⟩
  have hv_ne : v t ≠ 0 := fun h0 ↦ by
    have := hv_norm_sq t; rw [h0, norm_zero, zero_pow two_ne_zero] at this
    exact (mul_pos hMt_pos (norm_pos_iff.mpr (he_ne i₀))).ne' (sq_eq_zero_iff.mp this.symm)
  have he'_inj : Function.Injective e' := by
    refine injective_snoc (injective_snoc heBase_inj hnot_v) ?_
    refine Fin.lastCases (fun h ↦ ?_) (fun i h ↦ ?_)
    · rw [Fin.snoc_last] at h
      have : (2 : ℝ) • v t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
      exact hv_ne ((smul_eq_zero.mp this).resolve_left (by norm_num))
    · rw [Fin.snoc_castSucc] at h
      exact hnot_nv i h
  have hsmul_cast : ∀ (z : ℤ) (x : EuclideanSpace ℝ (Fin 2)), (z : ℝ) • x = z • x :=
    fun z x ↦ by ext c; simp [zsmul_eq_mul]
  have he'_mem : ∀ i : Fin (n + 2), e' i ∈ rectLattice m :=
    Fin.lastCases (by simpa [e'] using (rectLattice m).neg_mem hv_mem)
      (Fin.lastCases (by simpa [e'] using hv_mem) (fun j ↦ by
        simp only [e', Fin.snoc_castSucc, eBase, hsmul_cast]
        exact (rectLattice m).smul_mem (M t) (he_mem j)))
  have he'_ne : ∀ i : Fin (n + 2), e' i ≠ 0 :=
    Fin.lastCases (by simpa [e'] using neg_ne_zero.mpr hv_ne)
      (Fin.lastCases (by simpa [e'] using hv_ne)
        (fun j ↦ by simpa [e', eBase] using smul_ne_zero hMt_pos.ne' (he_ne j)))
  have he'_sum : ∑ i : Fin (n + 2), e' i = 0 := by
    dsimp [e']; rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc, eBase, ← Finset.smul_sum, he_sum, smul_zero, zero_add,
      add_neg_cancel]
  have he'_norm_sq : ∀ i : Fin (n + 2), ‖e' i‖ ^ 2 = ((M t : ℝ) * ‖e₀‖) ^ 2 :=
    Fin.lastCases (by simpa [e'] using hv_norm_sq t)
      (Fin.lastCases (by simpa [e'] using hv_norm_sq t) fun j ↦ by
        simp only [e', Fin.snoc_castSucc, eBase, norm_smul, Real.norm_of_nonneg hMt_pos.le,
          he_norm j i₀]; rfl)
  have he'_norm : ∀ i j : Fin (n + 2), ‖e' i‖ = ‖e' j‖ := fun i j ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((he'_norm_sq i).trans (he'_norm_sq j).symm)
  obtain ⟨poly', hmem', heq', hconv'⟩ :=
    (Polygon.maehara_convex_equilateral_iff_exists_vectors (rectLattice m).toAddSubgroup
      (by omega : 3 ≤ n + 2)).mpr ⟨e', he'_mem, he'_ne, he'_sum, he'_inj, he'_norm⟩
  exact ⟨poly', ⟨by omega, hmem', heq', hconv'.isWeaklyPosConvex.hasNondegenerateEdges⟩, hconv'⟩

/-- **Maehara `+ 2` extension (strictly convex case for integral planar lattices)**: any strictly
positively convex equilateral `n`-gon in an integral full planar lattice `L` yields a strictly
positively convex equilateral `(n + 2)`-gon in `L`. -/
theorem integralLattice_exists_convex_add_two {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hL : ZLattice.IsIntegral L) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsConvexLatticeEquilateralPolygon L poly) :
    ∃ poly' : Polygon (EuclideanSpace ℝ (Fin 2)) (n + 2),
      IsConvexLatticeEquilateralPolygon L poly' := by
  obtain ⟨L₁, hle₁, _, _, hsim₁⟩ := integralLattice_similar_sublattice_rectLattice hL
  obtain ⟨L₂, hle₂, _, _, hsim₂⟩ := rectLattice_similar_sublattice_integralLattice hL
  have hrect_n : ∃ q : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsConvexLatticeEquilateralPolygon (rectLattice (latticeSqFreeInvariant L)) q := by
    obtain ⟨q₁, hq₁⟩ :=
      exists_isConvexLatticeEquilateralPolygon_of_areSimilar hsim₁ ⟨poly, hpoly⟩
    exact ⟨q₁, isConvexLatticeEquilateralPolygon_mono hle₁ hq₁⟩
  obtain ⟨q₀, hq₀⟩ := hrect_n
  obtain ⟨q₂, hq₂⟩ := rectLattice_exists_convex_add_two (latticeSqFreeInvariant_pos hL) hq₀
  obtain ⟨poly', hpoly'⟩ :=
    exists_isConvexLatticeEquilateralPolygon_of_areSimilar hsim₂ ⟨q₂, hq₂⟩
  exact ⟨poly', isConvexLatticeEquilateralPolygon_mono hle₂ hpoly'⟩

/-- **Maehara (2019)**: a lattice `L` contains an equilateral `n`-gon (`3 ≤ n`) iff `L` contains
`n` nonzero equal-norm vectors summing to `0`. -/
theorem lattice_equilateral_iff_exists_vectors (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} (hn : 3 ≤ n) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsLatticeEquilateralPolygon L poly) ↔
      ∃ e : Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin n, e i ∈ L) ∧ (∀ i : Fin n, e i ≠ 0) ∧ (∑ i : Fin n, e i = 0) ∧
          (∀ i j : Fin n, ‖e i‖ = ‖e j‖) := by
  refine ⟨fun ⟨poly, _, hmem, heq, hnd⟩ ↦ ⟨poly.edgeVec, fun i ↦ by
      rw [Polygon.edgeVec_def, vsub_eq_sub]
      exact L.sub_mem (containsPolygon_iff.mp hmem _) (containsPolygon_iff.mp hmem _),
    fun i hi ↦ hnd i (by rw [Polygon.edgeVec_def, vsub_eq_zero_iff_eq] at hi; exact hi.symm),
    poly.sum_edgeVec,
    fun i j ↦ by simp [← Polygon.edgeLength_eq_norm_edgeVec, heq i j]⟩,
    fun ⟨e, hmem, hne, hsum, hnorm⟩ ↦ ⟨Polygon.ofEdgeVectors e, hn,
      containsPolygon_iff.mpr (Polygon.ofEdgeVectors_mem_submodule L hmem),
      Polygon.ofEdgeVectors_isEquilateral hsum hnorm,
      Polygon.ofEdgeVectors_hasNondegenerateEdges hsum hne⟩⟩

/-- **Maehara (2019)**: a lattice `L` contains a strictly convex equilateral `n`-gon (`3 ≤ n`) iff
`L` contains `n` pairwise distinct nonzero equal-norm vectors summing to `0`. -/
theorem lattice_convex_equilateral_iff_exists_vectors (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} (hn : 3 ≤ n) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsConvexLatticeEquilateralPolygon L poly) ↔
      ∃ e : Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin n, e i ∈ L) ∧ (∀ i : Fin n, e i ≠ 0) ∧ (∑ i : Fin n, e i = 0) ∧
          Function.Injective e ∧ (∀ i j : Fin n, ‖e i‖ = ‖e j‖) := by
  have h := Polygon.maehara_convex_equilateral_iff_exists_vectors L.toAddSubgroup hn
  refine ⟨fun ⟨poly, ⟨_, hmem, heq, _⟩, hconv⟩ ↦ h.mp ⟨poly, hmem, heq, hconv⟩,
    fun hex ↦ ?_⟩
  obtain ⟨poly, hmem, heq, hconv⟩ := h.mpr hex
  exact ⟨poly, ⟨hn, hmem, heq, hconv.isWeaklyPosConvex.hasNondegenerateEdges⟩, hconv⟩

/-- **Maehara (2019)**: a lattice `L` contains a weakly convex simple equilateral `n`-gon (`3 ≤ n`)
iff `L` contains `n` nonzero noncollinear equal-norm vectors summing to `0`. -/
theorem lattice_weaklyConvex_equilateral_iff_exists_vectors
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) {n : ℕ} (hn : 3 ≤ n) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsWeaklyConvexLatticeEquilateralPolygon L poly) ↔
      ∃ e : Fin n → EuclideanSpace ℝ (Fin 2),
        (∀ i : Fin n, e i ∈ L) ∧ (∀ i : Fin n, e i ≠ 0) ∧ (∑ i : Fin n, e i = 0) ∧
          (∀ i j : Fin n, ‖e i‖ = ‖e j‖) ∧
          (∃ i j : Fin n, EuclideanGeometry.stdPlaneOrientation.areaForm (e i) (e j) ≠ 0) := by
  have h := Polygon.maehara_weaklyPosConvex_equilateral_iff_exists_vectors L.toAddSubgroup hn
  refine ⟨fun ⟨poly, ⟨⟨_, hmem, heq, _⟩, hsimp⟩, hwp⟩ ↦ h.mp ⟨poly, hmem, heq, hwp, hsimp⟩,
    fun hex ↦ ?_⟩
  obtain ⟨poly, hmem, heq, hwp, hsimp⟩ := h.mpr hex
  exact ⟨poly, ⟨⟨hn, hmem, heq, hwp.hasNondegenerateEdges⟩, hsimp⟩, hwp⟩

end EvenAndExtensions

/-! ### Section 2: Odd Equilateral n-gons Imply ν(L) ≡ 3 [ZMOD 4] -/

section OddModFour

private lemma euclideanSpace_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_emod_two_of_all_odd {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hodd : ∀ i ∈ s, f i % 2 = 1) : (∑ i ∈ s, f i) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih fun i hi ↦ hodd i (Finset.mem_insert_of_mem hi)
    have h2 := hodd a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      Int.add_emod, h1, h2]
    omega

private lemma sum_eq_zero_not_all_odd {n : ℕ} (hn : Odd n) (f : Fin n → ℤ)
    (hsum : ∑ i : Fin n, f i = 0) : ¬ (∀ i : Fin n, f i % 2 = 1) := by
  intro hall
  have hs := sum_emod_two_of_all_odd Finset.univ f (fun i _ ↦ hall i)
  rw [Finset.card_univ, Fintype.card_fin, hsum, Int.zero_emod] at hs
  obtain ⟨q, rfl⟩ := hn
  omega

private lemma sq_emod_four (z : ℤ) :
    (z % 2 = 0 ∧ z ^ 2 % 4 = 0) ∨ (z % 2 = 1 ∧ z ^ 2 % 4 = 1) := by
  have hz : z = 4 * (z / 4) + z % 4 := (Int.mul_ediv_add_emod z 4).symm
  have h0 : 0 ≤ z % 4 := Int.emod_nonneg z (by decide)
  have h4 : z % 4 < 4 := Int.emod_lt_of_pos z (by decide)
  have hcases : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · left; exact ⟨by omega, by rw [hz, h]; ring_nf; omega⟩
  · right; exact ⟨by omega, by rw [hz, h]; ring_nf; omega⟩
  · left; exact ⟨by omega, by rw [hz, h]; ring_nf; omega⟩
  · right; exact ⟨by omega, by rw [hz, h]; ring_nf; omega⟩

private lemma halve_zero_sum_quad {m : ℤ} {n k : ℕ} (hkpos : 0 < k) (hk0 : (k : ℤ) % 4 = 0)
    {x y : Fin n → ℤ} (h2dvd : ∀ i : Fin n, 2 ∣ x i ∧ 2 ∣ y i)
    (hnorm : ∀ i : Fin n, (x i) ^ 2 + m * (y i) ^ 2 = (k : ℤ))
    (hxsum : ∑ i : Fin n, x i = 0) (hysum : ∑ i : Fin n, y i = 0) :
    0 < k / 4 ∧ k / 4 < k ∧
      (∀ i : Fin n, (x i / 2) ^ 2 + m * (y i / 2) ^ 2 = ((k / 4 : ℕ) : ℤ)) ∧
      ∑ i : Fin n, (x i / 2) = 0 ∧ ∑ i : Fin n, (y i / 2) = 0 := by
  have hsum_div {z : Fin n → ℤ} (hd : ∀ i, 2 ∣ z i) (hz : ∑ i, z i = 0) :
      ∑ i : Fin n, (z i / 2) = 0 := by
    have h2 : (2 : ℤ) * ∑ i : Fin n, (z i / 2) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ Int.mul_ediv_cancel' (hd i), hz]
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  refine ⟨by omega, Nat.div_lt_self hkpos (by decide), fun i ↦ ?_,
    hsum_div (fun i ↦ (h2dvd i).1) hxsum, hsum_div (fun i ↦ (h2dvd i).2) hysum⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h2dvd i
  have hi := hnorm i; rw [ha, hb] at hi
  rw [show x i / 2 = a by omega, show y i / 2 = b by omega]
  linarith [show (k : ℤ) = 4 * ((k / 4 : ℕ) : ℤ) by omega]

private lemma no_odd_equal_norm_zero_sum_of_mod_one_or_two {m : ℤ} {n : ℕ} (hn : Odd n)
    (hm : m % 4 = 1 ∨ m % 4 = 2) :
    ∀ k : ℕ, 0 < k → ∀ (x y : Fin n → ℤ), (∀ i : Fin n, (x i) ^ 2 + m * (y i) ^ 2 = (k : ℤ)) →
      ∑ i : Fin n, x i = 0 → ∑ i : Fin n, y i = 0 → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkpos x y hnorm hxsum hysum
    have hi₀ : 0 < n := hn.pos
    have h4 : (k : ℤ) % 4 = 0 ∨ (k : ℤ) % 4 = 1 ∨ (k : ℤ) % 4 = 2 ∨ (k : ℤ) % 4 = 3 := by omega
    rcases hm with hm1 | hm2
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, m = 4 * q + 1 := ⟨m / 4, by omega⟩
      have hlin : ∀ i : Fin n, (x i) ^ 2 + (y i) ^ 2 + 4 * (q * (y i) ^ 2) = (k : ℤ) := fun i ↦ by
        linarith [hnorm i, show (x i) ^ 2 + (4 * q + 1) * (y i) ^ 2 =
          (x i) ^ 2 + (y i) ^ 2 + 4 * (q * (y i) ^ 2) by ring]
      rcases h4 with hk0 | hk1 | hk2 | hk3
      · have h2dvd : ∀ i : Fin n, 2 ∣ x i ∧ 2 ∣ y i := fun i ↦ by
          have hi := hlin i
          rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
          rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩
          · exact ⟨⟨x i / 2, by omega⟩, ⟨y i / 2, by omega⟩⟩
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
        obtain ⟨hk4_pos, hk4_lt, hn4, hx4, hy4⟩ :=
          halve_zero_sum_quad hkpos hk0 h2dvd hnorm hxsum hysum
        exact ih (k / 4) hk4_lt hk4_pos _ _ hn4 hx4 hy4
      · refine sum_eq_zero_not_all_odd hn (fun i ↦ x i + y i)
          (by rw [Finset.sum_add_distrib, hxsum, hysum, add_zero]) fun i ↦ ?_
        have hi := hlin i
        rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
        rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega
      · refine sum_eq_zero_not_all_odd hn x hxsum fun i ↦ ?_
        have hi := hlin i
        rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
        rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega
      · exfalso
        have hi := hlin ⟨0, hi₀⟩
        rcases sq_emod_four (x ⟨0, hi₀⟩) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
        rcases sq_emod_four (y ⟨0, hi₀⟩) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, m = 4 * q + 2 := ⟨m / 4, by omega⟩
      have hlin : ∀ i : Fin n, (x i) ^ 2 + 2 * (y i) ^ 2 + 4 * (q * (y i) ^ 2) = (k : ℤ) :=
        fun i ↦ by
          linarith [hnorm i, show (x i) ^ 2 + (4 * q + 2) * (y i) ^ 2 =
            (x i) ^ 2 + 2 * (y i) ^ 2 + 4 * (q * (y i) ^ 2) by ring]
      rcases h4 with hk0 | hk1 | hk2 | hk3
      · have h2dvd : ∀ i : Fin n, 2 ∣ x i ∧ 2 ∣ y i := fun i ↦ by
          have hi := hlin i
          rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
          rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩
          · exact ⟨⟨x i / 2, by omega⟩, ⟨y i / 2, by omega⟩⟩
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
        obtain ⟨hk4_pos, hk4_lt, hn4, hx4, hy4⟩ :=
          halve_zero_sum_quad hkpos hk0 h2dvd hnorm hxsum hysum
        exact ih (k / 4) hk4_lt hk4_pos _ _ hn4 hx4 hy4
      · refine sum_eq_zero_not_all_odd hn x hxsum fun i ↦ ?_
        have hi := hlin i
        rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
        rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega
      · refine sum_eq_zero_not_all_odd hn y hysum fun i ↦ ?_
        have hi := hlin i
        rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
        rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega
      · refine sum_eq_zero_not_all_odd hn x hxsum fun i ↦ ?_
        have hi := hlin i
        rcases sq_emod_four (x i) with ⟨hx0, hx4⟩ | ⟨hx1, hx4⟩ <;>
        rcases sq_emod_four (y i) with ⟨hy0, hy4⟩ | ⟨hy1, hy4⟩ <;> omega

/-- **Maehara (2019)**: if `0 < m`, `Squarefree m`, and `rectLattice m` contains an odd equilateral
`n`-gon, then `m ≡ 3 [ZMOD 4]`. -/
theorem rectLattice_odd_equilateral_imp_modEq_three {m : ℤ} (hm : 0 < m) (hsf : Squarefree m)
    {n : ℕ} (hodd : Odd n) {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsLatticeEquilateralPolygon (rectLattice m) poly) : m ≡ 3 [ZMOD 4] := by
  obtain ⟨hn3, hmem, heq, hnd⟩ := hpoly
  obtain ⟨e, he_mem, he_ne, he_sum, he_norm⟩ :=
    (lattice_equilateral_iff_exists_vectors (rectLattice m) hn3).mp ⟨poly, hn3, hmem, heq, hnd⟩
  have hnot0 : m % 4 ≠ 0 := fun h0 ↦ by
    have hdvd : (2 : ℤ) * 2 ∣ m := ⟨m / 4, by omega⟩
    have hunit := Int.isUnit_iff.mp (hsf 2 hdvd)
    omega
  have hm_nonneg : 0 ≤ m % 4 := Int.emod_nonneg m (by decide)
  have hm_lt : m % 4 < 4 := Int.emod_lt_of_pos m (by decide)
  let x : Fin n → ℤ := fun i ↦ (mem_rectLattice_iff.mp (he_mem i)).choose
  let y : Fin n → ℤ := fun i ↦ (mem_rectLattice_iff.mp (he_mem i)).choose_spec.choose
  have hx : ∀ i : Fin n, e i 0 = (x i : ℝ) :=
    fun i ↦ (mem_rectLattice_iff.mp (he_mem i)).choose_spec.choose_spec.1
  have hy : ∀ i : Fin n, e i 1 = (y i : ℝ) * Real.sqrt (m : ℝ) :=
    fun i ↦ (mem_rectLattice_iff.mp (he_mem i)).choose_spec.choose_spec.2
  have hxsum : ∑ i : Fin n, x i = 0 := by
    have h0 : (∑ i : Fin n, e i) 0 = 0 := by rw [he_sum]; simp
    rw [euclideanSpace_sum_apply] at h0
    simp only [hx, ← Int.cast_sum] at h0
    exact_mod_cast h0
  have hysum : ∑ i : Fin n, y i = 0 := by
    have h1 : (∑ i : Fin n, e i) 1 = 0 := by rw [he_sum]; simp
    rw [euclideanSpace_sum_apply] at h1
    simp only [hy, ← Finset.sum_mul, ← Int.cast_sum] at h1
    have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hm)
    exact_mod_cast (mul_eq_zero.mp h1).resolve_right hsq_ne
  let i₀ : Fin n := ⟨0, hodd.pos⟩
  let N : ℤ := (x i₀) ^ 2 + m * (y i₀) ^ 2
  have hN_pos : 0 < N := by
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by exact_mod_cast hm.le)
    have hnsq : ‖e i₀‖ ^ 2 = (N : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx, hy, mul_pow, hsq]
      simp only [N]; push_cast; ring
    have hpos : (0 : ℝ) < (N : ℝ) := hnsq ▸ sq_pos_of_pos (norm_pos_iff.mpr (he_ne i₀))
    exact_mod_cast hpos
  have hnorm : ∀ i : Fin n, (x i) ^ 2 + m * (y i) ^ 2 = (N.natAbs : ℤ) := fun i ↦ by
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by exact_mod_cast hm.le)
    have hNabs : ((N.natAbs : ℕ) : ℝ) = (N : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hN_pos.le]
    have hi_eq : (((x i ^ 2 + m * y i ^ 2 : ℤ)) : ℝ) = (((N.natAbs : ℤ)) : ℝ) := by
      rw [Int.cast_natCast, hNabs]
      have heq_sq : ‖e i‖ ^ 2 = ‖e i₀‖ ^ 2 := by rw [he_norm i i₀]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, hx, hy, hx, hy] at heq_sq
      dsimp [N]; push_cast
      linear_combination heq_sq + ((y i₀ : ℝ) ^ 2 - (y i : ℝ) ^ 2) * hsq
    exact Int.cast_injective hi_eq
  have hm_cases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm_cases with hm1 | hm2 | hm3
  · exact False.elim (no_odd_equal_norm_zero_sum_of_mod_one_or_two hodd (Or.inl hm1)
      N.natAbs (Int.natAbs_pos.mpr hN_pos.ne') x y hnorm hxsum hysum)
  · exact False.elim (no_odd_equal_norm_zero_sum_of_mod_one_or_two hodd (Or.inr hm2)
      N.natAbs (Int.natAbs_pos.mpr hN_pos.ne') x y hnorm hxsum hysum)
  · exact Int.ModEq.symm (by rw [Int.ModEq, hm3]; rfl)

/-- **Maehara (2019)**: if a planar integral full lattice `L` contains an odd equilateral `n`-gon,
then `latticeSqFreeInvariant L ≡ 3 [ZMOD 4]`. -/
theorem integralLattice_odd_equilateral_imp_modEq_three
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ} (hodd : Odd n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hpoly : IsLatticeEquilateralPolygon L poly) : latticeSqFreeInvariant L ≡ 3 [ZMOD 4] := by
  obtain ⟨L', hle, _, _, hsim⟩ := integralLattice_similar_sublattice_rectLattice hL
  obtain ⟨q, hq⟩ := exists_isLatticeEquilateralPolygon_of_areSimilar hsim ⟨poly, hpoly⟩
  exact rectLattice_odd_equilateral_imp_modEq_three (latticeSqFreeInvariant_pos hL)
    (squarefree_latticeSqFreeInvariant hL) hodd (isLatticeEquilateralPolygon_mono hle hq)

/-- **Maehara (2019)**: a planar integral full lattice `L` contains an equilateral `n`-gon
(equivalently, a weakly convex simple equilateral `n`-gon) for some odd `n ≥ 3` if and only if
`latticeSqFreeInvariant L ≡ 3 [ZMOD 4]`. -/
theorem integralLattice_exists_odd_equilateral_iff_modEq_three
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (∃ n : ℕ, 3 ≤ n ∧ Odd n ∧
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsLatticeEquilateralPolygon L poly) ↔
      latticeSqFreeInvariant L ≡ 3 [ZMOD 4] := by
  refine ⟨fun ⟨_, _, hodd, _, hpoly⟩ ↦
    integralLattice_odd_equilateral_imp_modEq_three hL hodd hpoly, fun hmod ↦ ?_⟩
  obtain ⟨N, hN3, hNodd, poly, hpoly⟩ :=
    exists_odd_equilateral_of_modEq_three (latticeSqFreeInvariant_pos hL) hmod
  obtain ⟨L', hle, _, _, hsim⟩ := rectLattice_similar_sublattice_integralLattice hL
  obtain ⟨poly', hpoly'⟩ :=
    exists_isWeaklyConvexLatticeEquilateralPolygon_of_areSimilar hsim ⟨poly, hpoly⟩
  exact ⟨N, hN3, hNodd, poly', (isWeaklyConvexLatticeEquilateralPolygon_mono hle hpoly').1.1⟩

end OddModFour

end Papers.arxiv_2512_07839
