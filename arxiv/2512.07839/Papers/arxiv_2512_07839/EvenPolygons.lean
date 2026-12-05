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

/-!
# Even-n Parallelogram Constructions in Rectangular Lattices

Formalization of the even-`n` equilateral parallelogram construction (`evenParallelogram`,
`evenParallelogramCCW`) from Section 3 and Figure 1 of Ghaura
Mahabaduge, "Equilateral n-gons in planar integer lattices" (`arXiv:2512.07839v1`, submitted
2025-11-20), under standard Lean axioms.

For even `n > 2` and `0 < m`, `evenParallelogram m n` uses `n / 2 - 1` copies of `v₁ = (1, √m)`,
one copy of `v₂ = (1, -√m)`, `n / 2 - 1` copies of `-v₁`, and one copy of `-v₂`, yielding a
simple (and, upon reversal, weakly positively convex) equilateral `n`-gon in `rectLattice m`.

## Main declarations

* `evenParallelogramVectors`, `evenParallelogramVectors_apply`, `evenParallelogram`,
  `evenParallelogram_def`, `evenParallelogramCCW`, `evenParallelogramCCW_def`.
* `evenParallelogramVectors_mem_rectLattice`, `evenParallelogramVectors_norm_sq`,
  `evenParallelogramVectors_sum_eq_zero`.
* `evenParallelogramCCW_isWeaklyConvex`, `evenParallelogram_isSimple`,
  `evenParallelogram_isWeaklyPosConvex_neg`.
* `figParallelogram_twelve_isSimple`.

## Source correspondence

Section 3 and Figure 1 of
`Equilateral_n-gons.tex` (`arXiv:2512.07839v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_07839

open Set
open scoped EuclideanGeometry RealInnerProductSpace

private lemma sum_range_shift_eq_even {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ)
    (v : α) (h : ∀ j < b, f (a + j) = v) : ∑ j ∈ Finset.range b, f (a + j) = b • v :=
  (Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_range.mp hj)).trans
    (by rw [Finset.sum_const, Finset.card_range])

/-! ### Even-n Parallelogram Construction -/

section EvenParallelogram

/-- Step vectors of the equilateral parallelogram in `rectLattice m` for even `n > 2`. -/
noncomputable def evenParallelogramVectors (m : ℤ) (n : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin 2) :=
  let k := n / 2 - 1
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, Real.sqrt (m : ℝ)]
  let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, -Real.sqrt (m : ℝ)]
  fun i ↦ if i.val < k then v₁ else if i.val = k then v₂
    else if i.val < 2 * k + 1 then -v₁ else -v₂

/-- Evaluation of `evenParallelogramVectors m n` at index `i`. -/
theorem evenParallelogramVectors_apply (m : ℤ) (n : ℕ) (i : Fin n) :
    evenParallelogramVectors m n i =
      let k := n / 2 - 1
      let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, Real.sqrt (m : ℝ)]
      let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, -Real.sqrt (m : ℝ)]
      if i.val < k then v₁ else if i.val = k then v₂
      else if i.val < 2 * k + 1 then -v₁ else -v₂ := rfl

/-- Clockwise equilateral parallelogram `n`-gon in `rectLattice m`. -/
noncomputable def evenParallelogram (m : ℤ) (n : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  Polygon.ofEdgeVectors (evenParallelogramVectors m n)

/-- Definitional unfolding of `evenParallelogram`. -/
theorem evenParallelogram_def (m : ℤ) (n : ℕ) :
    evenParallelogram m n = Polygon.ofEdgeVectors (evenParallelogramVectors m n) := rfl

/-- Counterclockwise reversal of `evenParallelogram m n`. -/
noncomputable def evenParallelogramCCW (m : ℤ) (n : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  (evenParallelogram m n).reverse

/-- Definitional unfolding of `evenParallelogramCCW`. -/
theorem evenParallelogramCCW_def (m : ℤ) (n : ℕ) :
    evenParallelogramCCW m n = (evenParallelogram m n).reverse := rfl

/-- Every step vector of `evenParallelogramVectors m n` lies in `rectLattice m`. -/
theorem evenParallelogramVectors_mem_rectLattice (m : ℤ) (n : ℕ) (i : Fin n) :
    evenParallelogramVectors m n i ∈ rectLattice m := by
  have hv₁ : !₂[(1 : ℝ), Real.sqrt (m : ℝ)] ∈ rectLattice m :=
    (by simpa using pair_mem_rectLattice m 1 1)
  have hv₂ : !₂[(1 : ℝ), -Real.sqrt (m : ℝ)] ∈ rectLattice m :=
    (by simpa using pair_mem_rectLattice m 1 (-1))
  dsimp [evenParallelogramVectors]; split_ifs
  exacts [hv₁, hv₂, (rectLattice m).neg_mem hv₁, (rectLattice m).neg_mem hv₂]

/-- Every step vector of `evenParallelogramVectors m n` has squared norm `1 + m` when `0 ≤ m`. -/
theorem evenParallelogramVectors_norm_sq {m : ℤ} (hm : 0 ≤ m) (n : ℕ) (i : Fin n) :
    ‖evenParallelogramVectors m n i‖ ^ 2 = 1 + (m : ℝ) := by
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR
  dsimp [evenParallelogramVectors]; split_ifs <;>
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.neg_apply]; linarith

/-- For even `n > 2`, `evenParallelogramVectors m n` sums to `0`. -/
theorem evenParallelogramVectors_sum_eq_zero (m : ℤ) {n : ℕ} (hn_even : Even n) (hn2 : 2 < n) :
    ∑ i : Fin n, evenParallelogramVectors m n i = 0 := by
  obtain ⟨r, rfl⟩ := hn_even; have hr : 2 ≤ r := (by omega)
  let k := (r + r) / 2 - 1; have hk : k = r - 1 := (by dsimp [k]; omega)
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, Real.sqrt (m : ℝ)]
  let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, -Real.sqrt (m : ℝ)]
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦
    if j < k then v₁ else if j = k then v₂ else if j < 2 * k + 1 then -v₁ else -v₂
  have seg a b v (h : ∀ j < b, f (a + j) = v) := sum_range_shift_eq_even f a b v h
  have hconv : (∑ i : Fin (r + r), evenParallelogramVectors m (r + r) i) =
      ∑ j ∈ Finset.range (r + r), f j := Fin.sum_univ_eq_sum_range f (r + r)
  have h0 : ∑ j ∈ Finset.range k, f j = k • v₁ := by
    simpa [zero_add] using seg 0 k v₁ (fun j hj ↦ by
      dsimp only [f, k]; split_ifs <;> first | omega | rfl)
  have h1 : f k = v₂ := by dsimp only [f, k]; split_ifs <;> first | omega | rfl
  have h2 : ∑ j ∈ Finset.range k, f (k + 1 + j) = k • (-v₁) :=
    seg (k + 1) k (-v₁) (fun j hj ↦ by dsimp only [f, k]; split_ifs <;> first | omega | rfl)
  have h3 : f (k + 1 + k) = -v₂ := by dsimp only [f, k]; split_ifs <;> first | omega | rfl
  rw [hconv, show r + r = k + 1 + k + 1 by omega,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one, Finset.sum_range_one, add_zero, add_zero, h0, h1, h2, h3, smul_neg]
  abel

private noncomputable def paraCoordVertex (k : ℕ) (i : Fin (2 * k + 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i.val = 0 then !₂[0, 0] else if i.val ≤ k + 1 then !₂[1, ((i.val - 1 : ℕ) : ℝ)]
  else !₂[0, ((2 * k + 2 - i.val : ℕ) : ℝ)]

private noncomputable def paraCoordPoly (k : ℕ) : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k + 2) :=
  ⟨paraCoordVertex k⟩

private lemma paraCoordVertex_zero (k : ℕ) {i : Fin (2 * k + 2)} (h : i.val = 0) :
    paraCoordPoly k i = !₂[0, 0] := by simp [paraCoordPoly, paraCoordVertex, h]

private lemma paraCoordVertex_mid (k : ℕ) {i : Fin (2 * k + 2)} (h0 : i.val ≠ 0)
    (h1 : i.val ≤ k + 1) : paraCoordPoly k i = !₂[1, ((i.val - 1 : ℕ) : ℝ)] :=
  by simp [paraCoordPoly, paraCoordVertex, h0, h1]

private lemma paraCoordVertex_high (k : ℕ) {i : Fin (2 * k + 2)} (h1 : ¬ i.val ≤ k + 1) :
    paraCoordPoly k i = !₂[0, ((2 * k + 2 - i.val : ℕ) : ℝ)] :=
  by have h0 : i.val ≠ 0 := (by omega); simp [paraCoordPoly, paraCoordVertex, h0, h1]

private lemma paraCoordPoly_edge_cases {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k + 2)) :
    (i.val = 0 ∧ paraCoordPoly k i = !₂[0, 0] ∧
      paraCoordPoly k (finRotate (2 * k + 2) i) = !₂[1, 0]) ∨
    (1 ≤ i.val ∧ i.val ≤ k ∧ paraCoordPoly k i = !₂[1, ((i.val - 1 : ℕ) : ℝ)] ∧
      paraCoordPoly k (finRotate (2 * k + 2) i) = !₂[1, (i.val : ℝ)]) ∨
    (i.val = k + 1 ∧ paraCoordPoly k i = !₂[1, (k : ℝ)] ∧
      paraCoordPoly k (finRotate (2 * k + 2) i) = !₂[0, (k : ℝ)]) ∨
    (k + 2 ≤ i.val ∧ paraCoordPoly k i = !₂[0, ((2 * k + 2 - i.val : ℕ) : ℝ)] ∧
      paraCoordPoly k (finRotate (2 * k + 2) i) = !₂[0, ((2 * k + 1 - i.val : ℕ) : ℝ)]) := by
  have hi_lt := i.isLt
  have hrot : i.val ≠ 2 * k + 1 → (finRotate (2 * k + 2) i).val = i.val + 1 :=
    fun h ↦ by rw [finRotate_apply, Fin.val_add_one_of_lt' (by omega)]
  by_cases hi0 : i.val = 0
  · exact Or.inl ⟨hi0, paraCoordVertex_zero k hi0,
      by rw [paraCoordVertex_mid k (by omega) (by omega), hrot (by omega), hi0]; norm_num⟩
  · by_cases hik : i.val ≤ k
    · exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hi0, hik, paraCoordVertex_mid k hi0 (by omega),
        by rw [paraCoordVertex_mid k (by omega) (by omega), hrot (by omega), Nat.add_sub_cancel]⟩)
    · by_cases hik1 : i.val = k + 1
      · exact Or.inr (Or.inr (Or.inl ⟨hik1,
          by rw [paraCoordVertex_mid k hi0 (by omega), hik1, Nat.add_sub_cancel],
          by rw [paraCoordVertex_high k (by omega), hrot (by omega), hik1,
            show 2 * k + 2 - (k + 1 + 1) = k by omega]⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, paraCoordVertex_high k (by omega), ?_⟩))
        by_cases hlast : i.val = 2 * k + 1
        · rw [show finRotate (2 * k + 2) i = 0 from
            by rw [show i = Fin.last (2 * k + 1) from Fin.ext hlast, finRotate_last],
            paraCoordVertex_zero k rfl, show 2 * k + 1 - i.val = 0 by omega]; norm_num
        · rw [paraCoordVertex_high k (by omega), hrot hlast,
            show 2 * k + 2 - (i.val + 1) = 2 * k + 1 - i.val by omega]

private lemma paraCoordPoly_isWeaklyPosConvex {k : ℕ} (hk : 1 ≤ k) :
    (paraCoordPoly k).IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  have hnd : (paraCoordPoly k).HasNondegenerateEdges := fun i heq ↦ by
    have proj (c : Fin 2) {u v : EuclideanSpace ℝ (Fin 2)} (h : u = v) :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p c) h
    rcases paraCoordPoly_edge_cases hk i with ⟨_, hp, hq⟩ | ⟨_, _, hp, hq⟩ |
      ⟨_, hp, hq⟩ | ⟨_, hp, hq⟩
    · have := proj 0 (hp.symm.trans (heq.trans hq)); norm_num at this
    · have h1 := proj 1 (hp.symm.trans (heq.trans hq))
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have : i.val - 1 = i.val := (by exact_mod_cast h1); omega
    · have := proj 0 (hp.symm.trans (heq.trans hq)); norm_num at this
    · have h1 := proj 1 (hp.symm.trans (heq.trans hq))
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have : 2 * k + 2 - i.val = 2 * k + 1 - i.val := (by exact_mod_cast h1)
      have := i.isLt; omega
  refine ⟨hnd, fun i j ↦ ?_⟩
  rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  have hb0 : 0 ≤ paraCoordPoly k j 0 ∧ paraCoordPoly k j 0 ≤ 1 :=
    (by dsimp [paraCoordPoly, paraCoordVertex]; split_ifs <;> simp)
  have hb1 : 0 ≤ paraCoordPoly k j 1 ∧ paraCoordPoly k j 1 ≤ (k : ℝ) := by
    dsimp [paraCoordPoly, paraCoordVertex]; split_ifs with h0 h1
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by omega)⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by have := j.isLt; omega)⟩
  rcases paraCoordPoly_edge_cases hk i with ⟨_, hp, hq⟩ | ⟨hi1, _, hp, hq⟩ |
    ⟨_, hp, hq⟩ | ⟨_, hp, hq⟩ <;> rw [hp, hq] <;>
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linarith [hb1.1]
  · have hsub : (i.val : ℝ) - ((i.val - 1 : ℕ) : ℝ) = 1 :=
      (by rw [Nat.cast_sub hi1, Nat.cast_one]; ring)
    nlinarith [hb0.2, hsub]
  · linarith [hb1.2]
  · have hsub : ((2 * k + 1 - i.val : ℕ) : ℝ) - ((2 * k + 2 - i.val : ℕ) : ℝ) = -1 := by
      rw [Nat.cast_sub (by have := i.isLt; omega), Nat.cast_sub (by have := i.isLt; omega)]
      push_cast; ring
    nlinarith [hb0.1, hsub]

private lemma paraCoordPoly_edgeSet_coords {k : ℕ} (hk : 1 ≤ k) {i : Fin (2 * k + 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (paraCoordPoly k).edgeSet ℝ i) :
    (i.val = 0 ∧ x 0 ∈ Icc 0 1 ∧ x 1 = 0) ∨
    (1 ≤ i.val ∧ i.val ≤ k ∧ x 0 = 1 ∧ x 1 ∈ Icc ((i.val - 1 : ℕ) : ℝ) (i.val : ℝ)) ∨
    (i.val = k + 1 ∧ x 0 ∈ Icc 0 1 ∧ x 1 = k) ∨ (k + 2 ≤ i.val ∧ x 0 = 0 ∧
      x 1 ∈ Icc ((2 * k + 1 - i.val : ℕ) : ℝ) ((2 * k + 2 - i.val : ℕ) : ℝ)) := by
  obtain ⟨s, hs, rfl⟩ := hx
  rcases paraCoordPoly_edge_cases hk i with ⟨hi0, hp, hq⟩ | ⟨hi1, hik, hp, hq⟩ |
    ⟨hik1, hp, hq⟩ | ⟨hik2, hp, hq⟩ <;> simp only [AffineMap.lineMap_apply_module, hp, hq,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact Or.inl ⟨hi0, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
  · have : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) :=
      (by rw [Nat.cast_sub hi1, Nat.cast_one]; ring)
    exact Or.inr (Or.inl ⟨hi1, hik, by ring,
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hik1,
      ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩, by ring⟩))
  · have : ((2 * k + 1 - i.val : ℕ) : ℝ) + 1 = ((2 * k + 2 - i.val : ℕ) : ℝ) := (by
      exact_mod_cast (show 2 * k + 1 - i.val + 1 = 2 * k + 2 - i.val by have := i.isLt; omega))
    exact Or.inr (Or.inr (Or.inr ⟨hik2, by ring,
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩⟩))

private lemma paraCoordPoly_isSimple {k : ℕ} (hk : 1 ≤ k) : (paraCoordPoly k).IsSimple ℝ := by
  refine ⟨(paraCoordPoly_isWeaklyPosConvex hk).hasNondegenerateEdges, ?_⟩
  intro i j x hij hxi hxj
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm hxj hxi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have pt {a : Fin (2 * k + 2)} (h0 : x 0 = paraCoordPoly k a 0) (h1 : x 1 = paraCoordPoly k a 1) :
      x = paraCoordPoly k a := by ext c; fin_cases c <;> simp [h0, h1]
  have adj {a b : Fin (2 * k + 2)} (ha : a.val + 1 = b.val) : b = finRotate (2 * k + 2) a :=
    by ext; rw [finRotate_apply, Fin.val_add_one_of_lt' (by omega), ha]
  have pm {a : Fin (2 * k + 2)} (h0 : a.val ≠ 0) (h1 : a.val ≤ k + 1) (hx0 : x 0 = 1)
      (hx1 : x 1 = ((a.val - 1 : ℕ) : ℝ)) : x = paraCoordPoly k a :=
    pt (by rw [paraCoordVertex_mid k h0 h1]; simp [hx0])
       (by rw [paraCoordVertex_mid k h0 h1]; simp [hx1])
  have ph {a : Fin (2 * k + 2)} (h1 : ¬ a.val ≤ k + 1) (hx0 : x 0 = 0)
      (hx1 : x 1 = ((2 * k + 2 - a.val : ℕ) : ℝ)) : x = paraCoordPoly k a :=
    pt (by rw [paraCoordVertex_high k h1]; simp [hx0])
       (by rw [paraCoordVertex_high k h1]; simp [hx1])
  rcases paraCoordPoly_edgeSet_coords hk hxi with
    ⟨hi0, _, hx1i⟩ | ⟨hi1, hik, hx0i, hx1i⟩ | ⟨hik1, _, hx1i⟩ | ⟨hik2, hx0i, hx1i⟩ <;>
  rcases paraCoordPoly_edgeSet_coords hk hxj with
    ⟨hj0, _, hx1j⟩ | ⟨hj1, hjk, hx0j, hx1j⟩ | ⟨hjk1, _, hx1j⟩ | ⟨hjk2, hx0j, hx1j⟩
  all_goals try (exfalso; have := hlt; omega)
  · have hj1' : j.val - 1 = 0 := (by exact_mod_cast
      ((by linarith [hx1i, hx1j.1] : ((j.val - 1 : ℕ) : ℝ) ≤ 0).antisymm (by positivity)))
    exact Or.inl ⟨adj (by omega), pm (by omega) (by omega) hx0j
      (by rw [show j.val = 1 by omega]; simp [hx1i])⟩
  · exfalso; have hk0 : (k : ℝ) = 0 := (by linarith)
    have : k = 0 := (by exact_mod_cast hk0); omega
  · have hj1' : 2 * k + 1 - j.val = 0 := (by exact_mod_cast
      ((by linarith [hx1i, hx1j.1] : ((2 * k + 1 - j.val : ℕ) : ℝ) ≤ 0).antisymm (by positivity)))
    exact Or.inr ⟨by
        rw [show j = Fin.last (2 * k + 1) from Fin.ext (by simp; have := j.isLt; omega),
          finRotate_last]; exact Fin.ext hi0,
      pt (by rw [paraCoordVertex_zero k hi0]; simp [hx0j])
         (by rw [paraCoordVertex_zero k hi0]; simp [hx1i])⟩
  · have h_eq : j.val - 1 = i.val := (by
      have : (i.val : ℝ) ≤ ((j.val - 1 : ℕ) : ℝ) :=
        (by exact_mod_cast (show i.val ≤ j.val - 1 by have := hlt; omega))
      exact_mod_cast (by linarith [hx1i.2, hx1j.1] : ((j.val - 1 : ℕ) : ℝ) = (i.val : ℝ)))
    exact Or.inl ⟨adj (by omega), pm (by omega) (by omega) hx0j (by
      have hcast : ((j.val - 1 : ℕ) : ℝ) = (i.val : ℝ) := congrArg Nat.cast h_eq
      linarith [hx1i.2, hx1j.1])⟩
  · have hik_eq : i.val = k := (by
      have : (i.val : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hik)
      exact_mod_cast (by linarith [hx1i.2] : (i.val : ℝ) = (k : ℝ)))
    exact Or.inl ⟨adj (by omega), pm (by omega) (by omega) hx0i (by rw [hjk1]; simp [hx1j])⟩
  · exfalso; linarith [hx0i, hx0j]
  · have hj_eq : j.val = k + 2 := (by
      have : ((2 * k + 2 - j.val : ℕ) : ℝ) ≤ (k : ℝ) :=
        (by exact_mod_cast (show 2 * k + 2 - j.val ≤ k by have := j.isLt; omega))
      have : 2 * k + 2 - j.val = k :=
        (by exact_mod_cast (by linarith [hx1j.2] : ((2 * k + 2 - j.val : ℕ) : ℝ) = (k : ℝ)))
      have := j.isLt; omega)
    exact Or.inl ⟨adj (by omega), ph (by omega) hx0j
      (by rw [hj_eq, show 2 * k + 2 - (k + 2) = k by omega]; exact hx1i)⟩
  · have h_eq : 2 * k + 2 - j.val = 2 * k + 1 - i.val := (by
      have : ((2 * k + 2 - j.val : ℕ) : ℝ) ≤ ((2 * k + 1 - i.val : ℕ) : ℝ) :=
        (by exact_mod_cast (show 2 * k + 2 - j.val ≤ 2 * k + 1 - i.val by
          have := hlt; have := j.isLt; omega))
      exact_mod_cast (by linarith [hx1i.1, hx1j.2] :
        ((2 * k + 2 - j.val : ℕ) : ℝ) = ((2 * k + 1 - i.val : ℕ) : ℝ)))
    exact Or.inl ⟨adj (by have := j.isLt; omega), ph (by omega) hx0j (by
      have hcast : ((2 * k + 2 - j.val : ℕ) : ℝ) = ((2 * k + 1 - i.val : ℕ) : ℝ) :=
        congrArg Nat.cast h_eq
      linarith [hx1i.1, hx1j.2])⟩

private noncomputable def paraLinearEquiv (m : ℤ) (hm : 0 < m) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := u 0 • !₂[(1 : ℝ), -Real.sqrt (m : ℝ)] + u 1 • !₂[(1 : ℝ), Real.sqrt (m : ℝ)]
  invFun y := !₂[(y 0 - y 1 / Real.sqrt (m : ℝ)) / 2, (y 0 + y 1 / Real.sqrt (m : ℝ)) / 2]
  map_add' u v := by ext c; fin_cases c <;> simp <;> ring
  map_smul' a u := by ext c; fin_cases c <;> simp; ring
  left_inv u := by
    have hsq := Real.sqrt_ne_zero'.mpr (Int.cast_pos.mpr hm)
    ext c; fin_cases c <;> dsimp <;> simp <;> field_simp [hsq] <;> ring
  right_inv y := by
    have hsq := Real.sqrt_ne_zero'.mpr (Int.cast_pos.mpr hm)
    ext c; fin_cases c <;> dsimp <;> simp <;> field_simp [hsq] <;> ring

private lemma areaForm_paraLinearEquiv (m : ℤ) (hm : 0 < m) (u w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (paraLinearEquiv m hm u)
        (paraLinearEquiv m hm w) =
      2 * Real.sqrt (m : ℝ) * EuclideanGeometry.stdPlaneOrientation.areaForm u w := by
  simp only [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, paraLinearEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma evenParallelogramCCW_eq_map (m : ℤ) (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) :
    evenParallelogramCCW m (2 * k + 2) =
      (paraCoordPoly k).map (paraLinearEquiv m hm).toAffineMap := by
  have hsum := evenParallelogramVectors_sum_eq_zero m (n := 2 * k + 2) ⟨k + 1, by ring⟩ (by omega)
  have hedge (i : Fin (2 * k + 2)) : (evenParallelogramCCW m (2 * k + 2)).edgeVec i =
      paraLinearEquiv m hm ((paraCoordPoly k).edgeVec i) := by
    rw [evenParallelogramCCW, Polygon.edgeVec_reverse, evenParallelogram,
      Polygon.ofEdgeVectors_edgeVec hsum, Polygon.edgeVec_def, vsub_eq_sub]
    have hneg_rot : (-finRotate (2 * k + 2) i).val = 2 * k + 1 - i.val := by
      have hi_lt := i.isLt; by_cases hlast : i.val = 2 * k + 1
      · rw [show i = Fin.last (2 * k + 1) from Fin.ext hlast, finRotate_last, neg_zero,
          Fin.val_zero, Fin.val_last]; omega
      · have hi1 : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt' (by omega)
        have hnz : i + 1 ≠ 0 :=
          fun h ↦ by have := congrArg Fin.val h; rw [hi1] at this; simp at this
        rw [finRotate_apply, Fin.val_neg]; simp only [hnz, ↓reduceIte, hi1]; omega
    dsimp [evenParallelogramVectors]; rw [show (2 * k + 2) / 2 - 1 = k by omega, hneg_rot]
    have hi_lt := i.isLt
    rcases paraCoordPoly_edge_cases hk i with ⟨_, hp, hq⟩ | ⟨hi1, _, hp, hq⟩ |
      ⟨_, hp, hq⟩ | ⟨_, hp, hq⟩
    · rw [hp, hq]; split_ifs <;> try omega
      ext c; fin_cases c <;> simp [paraLinearEquiv]
    · rw [hp, hq, show ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 by
        rw [Nat.cast_sub hi1, Nat.cast_one]]; split_ifs <;> try omega
      ext c; fin_cases c <;> simp [paraLinearEquiv]
    · rw [hp, hq]; split_ifs <;> try omega
      ext c; fin_cases c <;> simp [paraLinearEquiv]
    · rw [hp, hq, show ((2 * k + 2 - i.val : ℕ) : ℝ) = 2 * (k : ℝ) + 2 - (i.val : ℝ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring,
        show ((2 * k + 1 - i.val : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - (i.val : ℝ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
      split_ifs <;> try omega
      ext c; fin_cases c <;> simp [paraLinearEquiv] <;> ring
  have hidx : ∀ t : ℕ, (ht : t < 2 * k + 2) → evenParallelogramCCW m (2 * k + 2) ⟨t, ht⟩ =
      ((paraCoordPoly k).map (paraLinearEquiv m hm).toAffineMap) ⟨t, ht⟩ := by
    intro t ht; induction t with
    | zero =>
      have h0 : Finset.Iio (0 : Fin (2 * k + 2)) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j hj ↦ Fin.not_lt_zero j (Finset.mem_Iio.mp hj)
      ext c; simp [evenParallelogramCCW, evenParallelogram, Polygon.ofEdgeVectors_apply, h0,
        paraCoordPoly, paraCoordVertex, paraLinearEquiv]
    | succ s ih =>
      have hs : s < 2 * k + 2 := (by omega)
      have hed := hedge ⟨s, hs⟩
      rw [Polygon.edgeVec_def, Polygon.edgeVec_def, show finRotate (2 * k + 2) ⟨s, hs⟩ =
        ⟨s + 1, ht⟩ from Fin.ext (by rw [finRotate_apply, Fin.val_add_one_of_lt' ht]),
        vsub_eq_sub, vsub_eq_sub, map_sub] at hed
      have ih' : evenParallelogramCCW m (2 * k + 2) ⟨s, hs⟩ =
          paraLinearEquiv m hm (paraCoordPoly k ⟨s, hs⟩) := by simpa [Polygon.map_apply] using ih hs
      rw [← ih'] at hed; simpa [Polygon.map_apply] using (sub_left_inj.mp hed.symm).symm
  ext i c; exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p c) (hidx i.val i.isLt)

/-- For `0 < m`, `Even n`, and `2 < n`, `evenParallelogramCCW m n` is a weakly convex simple
equilateral lattice `n`-gon in `rectLattice m`. -/
theorem evenParallelogramCCW_isWeaklyConvex {m : ℤ} (hm : 0 < m) {n : ℕ}
    (hn_even : Even n) (hn2 : 2 < n) :
    IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) (evenParallelogramCCW m n) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 1 ≤ k ∧ n = 2 * k + 2 :=
    (by obtain ⟨r, rfl⟩ := hn_even; exact ⟨r - 1, by omega, by omega⟩)
  have hcontains : ContainsPolygon (rectLattice m) (evenParallelogramCCW m (2 * k + 2)) := by
    rw [evenParallelogramCCW_def, containsPolygon_def, Polygon.vertexSet_reverse,
      ← containsPolygon_def, containsPolygon_iff, evenParallelogram_def]
    exact Polygon.ofEdgeVectors_mem_submodule _
      (evenParallelogramVectors_mem_rectLattice m (2 * k + 2))
  have heq : (evenParallelogramCCW m (2 * k + 2)).IsEquilateral := by
    rw [evenParallelogramCCW_def, Polygon.isEquilateral_reverse_iff, evenParallelogram_def]
    exact Polygon.ofEdgeVectors_isEquilateral (evenParallelogramVectors_sum_eq_zero m
      (n := 2 * k + 2) ⟨k + 1, by ring⟩ (by omega)) fun i j ↦
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          ((evenParallelogramVectors_norm_sq hm.le _ i).trans
            (evenParallelogramVectors_norm_sq hm.le _ j).symm)
  rw [evenParallelogramCCW_eq_map m hm k hk] at hcontains heq ⊢
  have hsimp : ((paraCoordPoly k).map (paraLinearEquiv m hm).toAffineMap).IsSimple ℝ :=
    (paraCoordPoly_isSimple hk).map (paraLinearEquiv m hm).toAffineEquiv.injective
  refine ⟨⟨⟨by omega, hcontains, heq, hsimp.hasNondegenerateEdges⟩, hsimp⟩,
    ⟨hsimp.hasNondegenerateEdges, fun i j ↦ ?_⟩⟩
  rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_map_affineMap, Polygon.map_apply,
    Polygon.map_apply, ← AffineMap.linear_apply_vsub]
  change 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm
    (paraLinearEquiv m hm ((paraCoordPoly k).edgeVec i))
    (paraLinearEquiv m hm (paraCoordPoly k j -ᵥ paraCoordPoly k i))
  rw [areaForm_paraLinearEquiv]
  have hmem := (paraCoordPoly_isWeaklyPosConvex hk).vertex_mem_closedEdgeHalfPlane i j
  rw [Polygon.mem_closedEdgeHalfPlane_iff] at hmem; exact mul_nonneg (by positivity) hmem

/-- For `0 < m`, `Even n`, and `2 < n`, `evenParallelogram m n` is a simple equilateral lattice
`n`-gon in `rectLattice m`. -/
theorem evenParallelogram_isSimple {m : ℤ} (hm : 0 < m) {n : ℕ} (hn_even : Even n) (hn2 : 2 < n) :
    IsSimpleLatticeEquilateralPolygon (rectLattice m) (evenParallelogram m n) := by
  obtain ⟨⟨⟨h3, hsub, heq, _⟩, hsimp⟩, -⟩ := evenParallelogramCCW_isWeaklyConvex hm hn_even hn2
  rw [evenParallelogramCCW_def, containsPolygon_def, Polygon.vertexSet_reverse,
    ← containsPolygon_def] at hsub
  rw [evenParallelogramCCW_def, Polygon.isEquilateral_reverse_iff] at heq
  rw [evenParallelogramCCW_def, Polygon.isSimple_reverse_iff] at hsimp
  exact ⟨⟨h3, hsub, heq, hsimp.hasNondegenerateEdges⟩, hsimp⟩

/-- `evenParallelogram m n` is weakly positively convex with respect to
`-EuclideanGeometry.stdPlaneOrientation`. -/
theorem evenParallelogram_isWeaklyPosConvex_neg {m : ℤ} (hm : 0 < m) {n : ℕ}
    (hn_even : Even n) (hn2 : 2 < n) :
    (evenParallelogram m n).IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation) := by
  have h := (Polygon.isWeaklyPosConvex_reverse_neg_orientation_iff
    (-EuclideanGeometry.stdPlaneOrientation) (evenParallelogram m n)).mp
  rw [neg_neg] at h
  exact h (evenParallelogramCCW_isWeaklyConvex hm hn_even hn2).2

/-- Concrete `12`-gon parallelogram in `rectLattice m` (`0 < m`): `evenParallelogram m 12` is simple
and equilateral in `rectLattice m`, with five-step longer sides from `(0, 0)` to `5 • v₁` and
shorter side step `v₂` whose reflection across the `x`-axis equals `v₁`. -/
theorem figParallelogram_twelve_isSimple {m : ℤ} (hm : 0 < m) :
    IsSimpleLatticeEquilateralPolygon (rectLattice m) (evenParallelogram m 12) ∧
      evenParallelogram m 12 ⟨5, by omega⟩ =
        (5 : ℝ) • !₂[(1 : ℝ), Real.sqrt (m : ℝ)] ∧
      evenParallelogram m 12 ⟨6, by omega⟩ - evenParallelogram m 12 ⟨5, by omega⟩ =
        !₂[(1 : ℝ), -Real.sqrt (m : ℝ)] ∧
      !₂[(!₂[(1 : ℝ), -Real.sqrt (m : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0,
         -!₂[(1 : ℝ), -Real.sqrt (m : ℝ)] 1] =
        (!₂[(1 : ℝ), Real.sqrt (m : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨evenParallelogram_isSimple hm ⟨6, by ring⟩ (by omega), ?_, ?_, ?_⟩
  · rw [evenParallelogram_def, Polygon.ofEdgeVectors_apply]
    have hIio : Finset.Iio (⟨5, by omega⟩ : Fin 12) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
      ext j; fin_cases j <;> simp
    rw [hIio]
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Finset.mem_insert,
      zero_ne_one, Fin.reduceEq, Finset.mem_singleton, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    ext c; fin_cases c <;> simp [evenParallelogramVectors_apply] <;> ring
  · have hsum := evenParallelogramVectors_sum_eq_zero m (n := 12) ⟨6, by ring⟩ (by omega)
    have hedge := Polygon.ofEdgeVectors_edgeVec hsum ⟨5, by omega⟩
    rw [← evenParallelogram_def, Polygon.edgeVec_def, vsub_eq_sub,
      show finRotate 12 ⟨5, by omega⟩ = ⟨6, by omega⟩ from
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (i := ⟨5, by omega⟩) (by simp))] at hedge
    rw [hedge, evenParallelogramVectors_apply]
    simp
  · ext c; fin_cases c <;> simp

end EvenParallelogram

end Papers.arxiv_2512_07839
