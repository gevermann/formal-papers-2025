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

public import PaperLib.Geometry.Polygon.VectorReconstruction
public import Papers.arxiv_2512_07839.Background
public import Papers.arxiv_2512_07839.EvenPolygons
public import Papers.arxiv_2512_07839.Existence

/-!
# Explicit Construction and the m = 7 Illustration

Formalization of Section 4 and Figure 2
of Ghaura Mahabaduge, "Equilateral n-gons in planar integer lattices" (`arXiv:2512.07839v1`,
submitted 2025-11-20), under standard Lean axioms.

For `m = 4k - 1` with `k = 4k' + i`, `i ∈ {-1, 0, 1, 2}`, and `χᵢ = k' - i(k - 1) / 2`, we set
`t₁ = -χᵢ(16k' + 4i + 3)` and `t₂ = -t₁ - i`, prove `-c = 2(a₁t₁ + a₂t₂)`, and deduce an explicit
threshold `explicitOddBound m` above which `rectLattice m` contains weakly positively convex,
simple, equilateral `n`-gons. For `m = 7`, we also formalize the explicit 49-gon from Figure 2.

## Main declarations

* `explicitK`, `explicitK_def`, `explicitK'`, `explicitK'_def`, `explicitI`, `explicitI_def`,
  `explicitChi`, `explicitChi_def`, `explicitT₁`, `explicitT₁_def`, `explicitT₂`, `explicitT₂_def`,
  `explicitOddBound`, `explicitOddBound_def`.
* `four_mul_explicitK`, `four_mul_explicitK'_add_explicitI`, `explicitI_mem`,
  `two_dvd_explicitI_mul_k_sub_one`, `two_mul_explicitChi`, `explicitBalance_eq`.
* `explicitOddBound_spec`, `theorem1_explicit`.
* `figIllustration_m7_params`, `figIllustrationCWVecs`, `figIllustrationPolygon`,
  `figIllustrationPolygon_isSimple`.

## Source correspondence

Section 4 and Figure 2 of
`Equilateral_n-gons.tex` (`arXiv:2512.07839v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_07839

open Set
open scoped EuclideanGeometry

/-! ### Explicit Parameters and Balance Identity -/

section ExplicitParams

/-- Integer `k = (m + 1) / 4` such that `m = 4k - 1` when `m ≡ 3 [ZMOD 4]`. -/
def explicitK (m : ℤ) : ℤ := (m + 1) / 4

/-- Definitional unfolding of `explicitK`. -/
theorem explicitK_def (m : ℤ) : explicitK m = (m + 1) / 4 := rfl

/-- Integer `k' = (k + 1) / 4` in `k = 4k' + i` with `i ∈ {-1, 0, 1, 2}`. -/
def explicitK' (m : ℤ) : ℤ := (explicitK m + 1) / 4

/-- Definitional unfolding of `explicitK'`. -/
theorem explicitK'_def (m : ℤ) : explicitK' m = (explicitK m + 1) / 4 := rfl

/-- Remainder `i ∈ {-1, 0, 1, 2}` in `k = 4k' + i`. -/
def explicitI (m : ℤ) : ℤ := (explicitK m + 1) % 4 - 1

/-- Definitional unfolding of `explicitI`. -/
theorem explicitI_def (m : ℤ) : explicitI m = (explicitK m + 1) % 4 - 1 := rfl

/-- Integer parameter `χᵢ = k' - i(k - 1)/2` associated with `m`. -/
def explicitChi (m : ℤ) : ℤ := explicitK' m - (explicitI m * (explicitK m - 1)) / 2

/-- Definitional unfolding of `explicitChi`. -/
theorem explicitChi_def (m : ℤ) :
    explicitChi m = explicitK' m - (explicitI m * (explicitK m - 1)) / 2 := rfl

/-- Explicit multiplier `t₁ = -χᵢ(16k' + 4i + 3)` for the quadratic walk parameters. -/
def explicitT₁ (m : ℤ) : ℤ := -explicitChi m * (16 * explicitK' m + 4 * explicitI m + 3)

/-- Definitional unfolding of `explicitT₁`. -/
theorem explicitT₁_def (m : ℤ) :
    explicitT₁ m = -explicitChi m * (16 * explicitK' m + 4 * explicitI m + 3) := rfl

/-- Explicit multiplier `t₂ = -t₁ - i` paired with `explicitT₁ m`. -/
def explicitT₂ (m : ℤ) : ℤ := -explicitT₁ m - explicitI m

/-- Definitional unfolding of `explicitT₂`. -/
theorem explicitT₂_def (m : ℤ) : explicitT₂ m = -explicitT₁ m - explicitI m := rfl

/-- Explicit odd side-count threshold `N = 1 + 2(|t₁| + |t₂|)` for `rectLattice m`. -/
def explicitOddBound (m : ℤ) : ℕ := walkLen (explicitT₁ m) (explicitT₂ m)

/-- Definitional unfolding of `explicitOddBound`. -/
theorem explicitOddBound_def (m : ℤ) :
    explicitOddBound m = walkLen (explicitT₁ m) (explicitT₂ m) := rfl

/-- When `m ≡ 3 [ZMOD 4]`, `4 * explicitK m - 1 = m`. -/
theorem four_mul_explicitK {m : ℤ} (hmod : m ≡ 3 [ZMOD 4]) : 4 * explicitK m - 1 = m := by
  have hdiv : (4 : ℤ) ∣ m + 1 := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    exact ⟨q + 1, by linarith⟩
  dsimp [explicitK]
  linarith [Int.mul_ediv_cancel' hdiv]

/-- Decomposition `4 * explicitK' m + explicitI m = explicitK m`. -/
theorem four_mul_explicitK'_add_explicitI (m : ℤ) :
    4 * explicitK' m + explicitI m = explicitK m := by
  dsimp [explicitK', explicitI]
  linarith [Int.mul_ediv_add_emod (explicitK m + 1) 4]

/-- The remainder `explicitI m` always lies in `{-1, 0, 1, 2}`. -/
theorem explicitI_mem (m : ℤ) :
    explicitI m = -1 ∨ explicitI m = 0 ∨ explicitI m = 1 ∨ explicitI m = 2 := by
  dsimp [explicitI]
  have h0 : 0 ≤ (explicitK m + 1) % 4 := Int.emod_nonneg _ (by decide)
  have h4 : (explicitK m + 1) % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- Exactness of the division by `2` in `explicitChi m`: `i * (k - 1)` is always even. -/
theorem two_dvd_explicitI_mul_k_sub_one (m : ℤ) :
    (2 : ℤ) ∣ explicitI m * (explicitK m - 1) := by
  have hk := four_mul_explicitK'_add_explicitI m
  rcases explicitI_mem m with h | h | h | h
  · exact ⟨-(2 * explicitK' m - 1), by rw [h] at hk ⊢; linarith⟩
  · exact ⟨0, by rw [h]; ring⟩
  · exact ⟨2 * explicitK' m, by rw [h] at hk ⊢; linarith⟩
  · exact ⟨explicitK m - 1, by rw [h]⟩

/-- Exact identity `2 * explicitChi m = 2 * explicitK' m - explicitI m * (explicitK m - 1)`. -/
theorem two_mul_explicitChi (m : ℤ) :
    2 * explicitChi m = 2 * explicitK' m - explicitI m * (explicitK m - 1) := by
  dsimp [explicitChi]
  have hdiv := Int.mul_ediv_cancel' (two_dvd_explicitI_mul_k_sub_one m)
  linarith

/-- Algebraic balance identity
`-paramC m = 2 * (paramA₁ m * explicitT₁ m + paramA₂ m * explicitT₂ m)` for `m ≡ 3 [ZMOD 4]`. -/
theorem explicitBalance_eq {m : ℤ} (hmod : m ≡ 3 [ZMOD 4]) :
    -paramC m = 2 * (paramA₁ m * explicitT₁ m + paramA₂ m * explicitT₂ m) := by
  set k := explicitK m
  set k' := explicitK' m
  set i := explicitI m
  set chi := explicitChi m
  set t₁ := explicitT₁ m
  set t₂ := explicitT₂ m
  have hm_eq : m = 4 * k - 1 := (four_mul_explicitK hmod).symm
  have hk_eq : k = 4 * k' + i := (four_mul_explicitK'_add_explicitI m).symm
  have h4chi : 4 * chi = 4 * k' - 2 * i * (k - 1) := by linarith [two_mul_explicitChi m]
  have ht1_eq : t₁ = -chi * (16 * k' + 4 * i + 3) := explicitT₁_def m
  have ht2_eq : t₂ = -t₁ - i := explicitT₂_def m
  have ha2_eq : paramA₂ m = paramA₁ m - 4 := paramA₂_eq_paramA₁_sub_four m
  have ha2_k : paramA₂ m = 8 * k ^ 2 + 2 * k - 3 := by
    linarith [two_mul_paramA₂ m, show m ^ 2 + 3 * m - 4 = 2 * (8 * k ^ 2 + 2 * k - 3) by
      rw [hm_eq]; ring]
  have hc_eq : 2 * paramC m = m ^ 2 + 5 * m + 4 := two_mul_paramC m
  have h4k'_eq : 4 * k' = k - i := by linarith
  have h16k' : 16 * k' + 4 * i + 3 = 4 * k + 3 := by linarith
  have h4 : 4 * (paramA₁ m * t₁ + paramA₂ m * t₂) = -2 * paramC m := by
    calc 4 * (paramA₁ m * t₁ + paramA₂ m * t₂)
        = 4 * (paramA₁ m * t₁ + (paramA₁ m - 4) * (-t₁ - i)) := by rw [ha2_eq, ht2_eq]
      _ = -4 * (-4 * t₁ + i * (paramA₁ m - 4)) := by ring
      _ = -4 * (4 * chi * (16 * k' + 4 * i + 3) + i * paramA₂ m) := by
          rw [ht1_eq, ← ha2_eq]; ring
      _ = -4 * ((4 * k' - 2 * i * (k - 1)) * (4 * k + 3) + i * (8 * k ^ 2 + 2 * k - 3)) := by
          rw [h4chi, h16k', ha2_k]
      _ = -4 * ((k - i - 2 * i * (k - 1)) * (4 * k + 3) + i * (8 * k ^ 2 + 2 * k - 3)) := by
          rw [h4k'_eq]
      _ = -(4 * k * (4 * k + 3)) := by ring
      _ = -((m + 1) * (m + 4)) := by rw [hm_eq]; ring
      _ = -(m ^ 2 + 5 * m + 4) := by ring
      _ = -2 * paramC m := by linarith [hc_eq]
  linarith

/-- For `0 < m` and `m ≡ 3 [ZMOD 4]`, `explicitOddBound m` is an odd integer `≥ 3`, and
`rectLattice m` contains a weakly positively convex, simple, equilateral
`explicitOddBound m`-gon. -/
theorem explicitOddBound_spec {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    3 ≤ explicitOddBound m ∧ Odd (explicitOddBound m) ∧
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (explicitOddBound m),
        IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly :=
  exists_weaklyConvex_of_walk_balance hm (explicitBalance_eq hmod)

/-- For every `m > 0` with `m ≡ 3 [ZMOD 4]` and every `n ≥ explicitOddBound m`, `rectLattice m`
contains a weakly positively convex, simple, equilateral `n`-gon. -/
theorem theorem1_explicit {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    ∀ n ≥ explicitOddBound m, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  obtain ⟨hN3, hNodd, poly₀, hpoly₀⟩ := explicitOddBound_spec hm hmod
  intro n hn
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨evenParallelogramCCW m n, evenParallelogramCCW_isWeaklyConvex hm heven (by omega)⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = explicitOddBound m + 2 * k := by
      obtain ⟨a, ha⟩ := hNodd
      obtain ⟨b, hb⟩ := hodd
      exact ⟨b - a, by omega⟩
    subst hk
    have hmem₀ : poly₀.vertexSet ⊆ ((rectLattice m).toAddSubgroup : Set _) :=
      hpoly₀.1.1.2.1
    obtain ⟨poly', hmem', heq', hnd', hwp', hs', _⟩ :=
      Polygon.exists_equilateral_add_two_mul_of_mem_addSubgroup (rectLattice m).toAddSubgroup
        hN3 hmem₀ hpoly₀.1.1.2.2.1 hpoly₀.1.2 k
    exact ⟨poly', ⟨⟨⟨by omega, hmem', heq', hnd'⟩, hs'⟩, hwp'⟩⟩

end ExplicitParams

/-! ### Concrete m = 7 Example (49-gon in Λ(7)) -/

section IllustrationM7

/-- Numerical evaluation of the explicit construction parameters at `m = 7`:
`c = 44`, `a₁ = 37`, `b₁ = 9`, `a₂ = 33`, `b₂ = 11`, `t₁ = 11`, `t₂ = -13`, `N = 49`. -/
theorem figIllustration_m7_params :
    explicitK 7 = 2 ∧ explicitK' 7 = 0 ∧ explicitI 7 = 2 ∧ explicitChi 7 = -1 ∧
      explicitT₁ 7 = 11 ∧ explicitT₂ 7 = -13 ∧ paramC 7 = 44 ∧ paramA₁ 7 = 37 ∧
      paramB₁ 7 = 9 ∧ paramA₂ 7 = 33 ∧ paramB₂ 7 = 11 ∧ explicitOddBound 7 = 49 := by
  norm_num [explicitK, explicitK', explicitI, explicitChi, explicitT₁, explicitT₂,
    explicitOddBound, walkLen_def, paramC_def, paramA₁_def, paramB₁_def, paramA₂_def, paramB₂_def]

/-- Clockwise step vector sequence of the 49-gon in `rectLattice 7`:
`11` steps of `(37, 9√7)`, `1` step of `(44, 0)`, `11` steps of `(37, -9√7)`,
`13` steps of `(-33, -11√7)`, and `13` steps of `(-33, 11√7)`. -/
noncomputable def figIllustrationCWVecs : Fin 49 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  if i.val < 11 then !₂[37, 9 * Real.sqrt 7]
  else if i.val = 11 then !₂[44, 0]
  else if i.val < 23 then !₂[37, -9 * Real.sqrt 7]
  else if i.val < 36 then !₂[-33, -11 * Real.sqrt 7]
  else !₂[-33, 11 * Real.sqrt 7]

/-- Prefix-sum 49-gon in `rectLattice 7` reconstructed from `figIllustrationCWVecs` (scaled by `10`
relative to decimal grid coordinates so all vertices lie in `rectLattice 7`). -/
noncomputable def figIllustrationPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 49 :=
  Polygon.ofEdgeVectors figIllustrationCWVecs

private noncomputable def figIllustrationCWAt (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if j < 11 then !₂[37, 9 * Real.sqrt 7]
  else if j = 11 then !₂[44, 0]
  else if j < 23 then !₂[37, -9 * Real.sqrt 7]
  else if j < 36 then !₂[-33, -11 * Real.sqrt 7]
  else !₂[-33, 11 * Real.sqrt 7]

private lemma figIllustrationCWVecs_eq (i : Fin 49) :
    figIllustrationCWVecs i = figIllustrationCWAt i.val := rfl

private noncomputable def sv₁ : EuclideanSpace ℝ (Fin 2) := !₂[33, 11 * Real.sqrt 7]
private noncomputable def sv₂ : EuclideanSpace ℝ (Fin 2) := !₂[-37, 9 * Real.sqrt 7]
private noncomputable def sv₃ : EuclideanSpace ℝ (Fin 2) := !₂[-44, 0]
private noncomputable def sv₄ : EuclideanSpace ℝ (Fin 2) := !₂[-37, -9 * Real.sqrt 7]
private noncomputable def sv₅ : EuclideanSpace ℝ (Fin 2) := !₂[33, -11 * Real.sqrt 7]

private noncomputable def figIllustrationSortedAt (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if j < 13 then sv₁
  else if j < 24 then sv₂
  else if j = 24 then sv₃
  else if j < 36 then sv₄
  else sv₅

private noncomputable def figIllustrationSortedVecs : Fin 49 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ figIllustrationSortedAt i.val

private lemma sum_Iio_fin_eq_sum_range {V : Type*} [AddCommMonoid V] {n : ℕ} (f : ℕ → V)
    (i : Fin n) : ∑ j ∈ Finset.Iio i, f j.val = ∑ m ∈ Finset.range i.val, f m := by
  refine Finset.sum_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
      Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hm)), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_range_shift_const {V : Type*} [AddCommMonoid V] (f : ℕ → V) (a b : ℕ) (v : V)
    (h : ∀ j < b, f (a + j) = v) : ∑ j ∈ Finset.range b, f (a + j) = b • v :=
  (Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_range.mp hj)).trans
    (by rw [Finset.sum_const, Finset.card_range])

private lemma sum_range_figCWAt_11 :
    ∑ m ∈ Finset.range 11, figIllustrationCWAt m = (11 : ℕ) • !₂[37, 9 * Real.sqrt 7] := by
  simpa using sum_range_shift_const figIllustrationCWAt 0 11 _ (fun j hj ↦ by
    dsimp [figIllustrationCWAt]; split_ifs <;> first | omega | rfl)

private lemma sum_range_figCWAt_12 :
    ∑ m ∈ Finset.range 12, figIllustrationCWAt m =
      (11 : ℕ) • !₂[37, 9 * Real.sqrt 7] + !₂[44, 0] := by
  rw [show (12 : ℕ) = 11 + 1 by rfl, Finset.sum_range_add, sum_range_figCWAt_11,
    Finset.sum_range_one, add_zero]
  have h11 : figIllustrationCWAt 11 = !₂[44, 0] := by simp [figIllustrationCWAt]
  rw [h11]

private lemma sum_range_figCWAt_23 :
    ∑ m ∈ Finset.range 23, figIllustrationCWAt m =
      (11 : ℕ) • !₂[37, 9 * Real.sqrt 7] + !₂[44, 0] +
        (11 : ℕ) • !₂[37, -9 * Real.sqrt 7] := by
  rw [show (23 : ℕ) = 12 + 11 by rfl, Finset.sum_range_add, sum_range_figCWAt_12,
    sum_range_shift_const figIllustrationCWAt 12 11 !₂[37, -9 * Real.sqrt 7] (fun j hj ↦ by
      dsimp [figIllustrationCWAt]; split_ifs <;> first | omega | rfl)]

private lemma sum_range_figCWAt_36 :
    ∑ m ∈ Finset.range 36, figIllustrationCWAt m =
      (11 : ℕ) • !₂[37, 9 * Real.sqrt 7] + !₂[44, 0] +
        (11 : ℕ) • !₂[37, -9 * Real.sqrt 7] + (13 : ℕ) • !₂[-33, -11 * Real.sqrt 7] := by
  have h36 : (36 : ℕ) = 23 + 13 := rfl
  conv_lhs => rw [h36]
  rw [Finset.sum_range_add, sum_range_figCWAt_23,
    sum_range_shift_const figIllustrationCWAt 23 13 !₂[-33, -11 * Real.sqrt 7] (fun j hj ↦ by
      dsimp [figIllustrationCWAt]; split_ifs <;> first | omega | rfl)]

private lemma figIllustrationCWVecs_sum : ∑ i : Fin 49, figIllustrationCWVecs i = 0 := by
  simp only [figIllustrationCWVecs_eq]
  rw [Fin.sum_univ_eq_sum_range figIllustrationCWAt 49, show (49 : ℕ) = 36 + 13 by rfl,
    Finset.sum_range_add, sum_range_figCWAt_36,
    sum_range_shift_const figIllustrationCWAt 36 13 !₂[-33, 11 * Real.sqrt 7] (fun j hj ↦ by
      dsimp [figIllustrationCWAt]; split_ifs <;> first | omega | rfl)]
  ext c; fin_cases c
  · simp; ring
  · simp

private lemma figIllustrationSortedVecs_norm_sq (i : Fin 49) :
    ‖figIllustrationSortedVecs i‖ ^ 2 = (44 : ℝ) ^ 2 := by
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  dsimp [figIllustrationSortedVecs, figIllustrationSortedAt, sv₁, sv₂, sv₃, sv₄, sv₅]
  split_ifs <;>
    (rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
     simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
     nlinarith [hsq7])

private lemma sum_range_sortedAt_36 :
    ∑ m ∈ Finset.range 36, figIllustrationSortedAt m =
      (13 : ℕ) • sv₁ + (11 : ℕ) • sv₂ + sv₃ + (11 : ℕ) • sv₄ := by
  have h13 : ∑ m ∈ Finset.range 13, figIllustrationSortedAt m = (13 : ℕ) • sv₁ := by
    simpa using sum_range_shift_const figIllustrationSortedAt 0 13 _ (fun j hj ↦ by
      dsimp [figIllustrationSortedAt]; split_ifs <;> first | omega | rfl)
  have h24 : ∑ m ∈ Finset.range 24, figIllustrationSortedAt m =
      (13 : ℕ) • sv₁ + (11 : ℕ) • sv₂ := by
    rw [show (24 : ℕ) = 13 + 11 by rfl, Finset.sum_range_add, h13,
      sum_range_shift_const figIllustrationSortedAt 13 11 sv₂ (fun j hj ↦ by
        dsimp [figIllustrationSortedAt]; split_ifs <;> first | omega | rfl)]
  have h25 : ∑ m ∈ Finset.range 25, figIllustrationSortedAt m =
      (13 : ℕ) • sv₁ + (11 : ℕ) • sv₂ + sv₃ := by
    rw [show (25 : ℕ) = 24 + 1 by rfl, Finset.sum_range_add, h24, Finset.sum_range_one, add_zero]
    have hat : figIllustrationSortedAt 24 = sv₃ := by simp [figIllustrationSortedAt]
    rw [hat]
  have h36 : (36 : ℕ) = 25 + 11 := rfl
  conv_lhs => rw [h36]
  rw [Finset.sum_range_add, h25,
    sum_range_shift_const figIllustrationSortedAt 25 11 sv₄ (fun j hj ↦ by
      dsimp [figIllustrationSortedAt]; split_ifs <;> first | omega | rfl)]

private lemma figIllustrationSortedVecs_sum : ∑ i : Fin 49, figIllustrationSortedVecs i = 0 := by
  simp only [figIllustrationSortedVecs]
  rw [Fin.sum_univ_eq_sum_range figIllustrationSortedAt 49, show (49 : ℕ) = 36 + 13 by rfl,
    Finset.sum_range_add, sum_range_sortedAt_36,
    sum_range_shift_const figIllustrationSortedAt 36 13 sv₅ (fun j hj ↦ by
      dsimp [figIllustrationSortedAt]; split_ifs <;> first | omega | rfl)]
  simp only [sv₁, sv₂, sv₃, sv₄, sv₅]
  ext c; fin_cases c
  · simp; ring
  · simp

private lemma figIllustrationSortedVecs_polarAngle_mono :
    Monotone (fun i ↦ Polygon.polarAngle (figIllustrationSortedVecs i)) := by
  have hsq7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hupper {v : EuclideanSpace ℝ (Fin 2)} (hv1 : 0 < v 1) :
      0 < Polygon.polarAngle v ∧ Polygon.polarAngle v < Real.pi := by
    rw [Polygon.polarAngle_def, Polygon.ccwAngle_mem_Ioo_pi_iff, div_one,
      EuclideanGeometry.planeToComplexL2_im]
    exact hv1
  have hlower {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v 1 < 0) :
      Real.pi < Polygon.polarAngle v := by
    rw [Polygon.polarAngle_def, Polygon.pi_lt_ccwAngle_iff, div_one,
      EuclideanGeometry.planeToComplexL2_im]
    exact hv1
  have horder {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
      (harea : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm u v)
      (hno : ¬ Polygon.polarAngle v + Real.pi < Polygon.polarAngle u) :
      Polygon.polarAngle u < Polygon.polarAngle v := by
    rcases (Polygon.stdPlaneOrientation_areaForm_pos_iff_polarAngle hu hv).mp harea with h | h
    · exact h.1
    · exact absurd h hno
  have hv1_ne : sv₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun p ↦ p 0) h; norm_num [sv₁] at this
  have hv2_ne : sv₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun p ↦ p 0) h; norm_num [sv₂] at this
  have hv4_ne : sv₄ ≠ 0 := fun h ↦ by
    have := congrArg (fun p ↦ p 0) h; norm_num [sv₄] at this
  have hv5_ne : sv₅ ≠ 0 := fun h ↦ by
    have := congrArg (fun p ↦ p 0) h; norm_num [sv₅] at this
  have hv1_Ioo := hupper (v := sv₁)
    (by simp only [sv₁, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
  have hv2_Ioo := hupper (v := sv₂)
    (by simp only [sv₂, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
  have hv3_eq : Polygon.polarAngle sv₃ = Real.pi := by
    have hz : EuclideanGeometry.planeToComplexL2 sv₃ = (44 : ℝ) • (-1 : ℂ) :=
      Complex.ext (by norm_num [sv₃]) (by norm_num [sv₃])
    rw [Polygon.polarAngle_def, hz]
    simpa only [one_smul] using
      (Polygon.ccwAngle_smul zero_lt_one (by norm_num : (0 : ℝ) < 44) (1 : ℂ) (-1 : ℂ)).trans
        (Polygon.ccwAngle_neg_right one_ne_zero)
  have hv4_gt : Real.pi < Polygon.polarAngle sv₄ := hlower (v := sv₄)
    (by simp only [sv₄, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
  have hv5_gt : Real.pi < Polygon.polarAngle sv₅ := hlower (v := sv₅)
    (by simp only [sv₅, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith)
  have hv12 : Polygon.polarAngle sv₁ < Polygon.polarAngle sv₂ := by
    refine horder hv1_ne hv2_ne ?_ (by linarith)
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [sv₁, sv₂, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hv45 : Polygon.polarAngle sv₄ < Polygon.polarAngle sv₅ := by
    refine horder hv4_ne hv5_ne ?_
      (by linarith [Polygon.polarAngle_lt_two_pi sv₄])
    rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp only [sv₄, sv₅, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  dsimp only [figIllustrationSortedVecs, figIllustrationSortedAt]
  split_ifs <;> first | exact le_rfl | omega | linarith [Real.pi_pos]

private lemma val_pow_finRotate (n k : ℕ) [NeZero n] (i : Fin n) :
    ((finRotate n ^ k) i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Fin.coe_finRotate_eq_ite, ih]
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      split_ifs with hlt
      · have hdvd : m + 1 ∣ i.val + (k + 1) := by
          have hdm := Nat.div_add_mod (i.val + k) (m + 1)
          have hrem : (i.val + k) % (m + 1) = m := by omega
          rw [hrem] at hdm
          exact ⟨(i.val + k) / (m + 1) + 1, by linarith⟩
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      · have hmod_lt := Nat.mod_lt (i.val + k) hpos
        have hm_pos : 0 < m := by omega
        have h1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : ((i.val + k) % (m + 1) + 1) % (m + 1) = (i.val + k) % (m + 1) + 1 :=
          Nat.mod_eq_of_lt (by omega)
        conv_rhs => rw [← Nat.add_assoc, Nat.add_mod, h1, h2]

private lemma iterate_rotate_edgeVec {V P : Type*} [AddCommGroup V] [AddTorsor V P] (k : ℕ)
    {n : ℕ} (poly : Polygon P n) (i : Fin n) :
    (Polygon.rotate^[k] poly).edgeVec i = poly.edgeVec ((finRotate n ^ k) i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polygon.edgeVec_rotate, ih, pow_succ, Equiv.Perm.mul_apply]

private lemma iterate_rotate_apply {P : Type*} (k : ℕ) {n : ℕ} (poly : Polygon P n) (i : Fin n) :
    (Polygon.rotate^[k] poly) i = poly ((finRotate n ^ k) i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polygon.rotate_apply, ih, pow_succ, Equiv.Perm.mul_apply]

private lemma figIllustrationPolygon_eq_rotated :
    figIllustrationPolygon.reverse =
      (Polygon.rotate^[36] (Polygon.ofEdgeVectors figIllustrationSortedVecs)).map
        (AffineEquiv.vaddConst ℝ
          (!₂[429, -143 * Real.sqrt 7] : EuclideanSpace ℝ (Fin 2))).toAffineMap := by
  let vshift : EuclideanSpace ℝ (Fin 2) := !₂[429, -143 * Real.sqrt 7]
  let fshift : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ vshift).toAffineMap
  have hcw_sum := figIllustrationCWVecs_sum
  have hrot_sum := figIllustrationSortedVecs_sum
  have hedge : ∀ i : Fin 49, figIllustrationPolygon.reverse.edgeVec i =
      ((Polygon.rotate^[36] (Polygon.ofEdgeVectors figIllustrationSortedVecs)).map
        fshift).edgeVec i := fun i ↦ by
    have hmap_e : ((Polygon.rotate^[36] (Polygon.ofEdgeVectors figIllustrationSortedVecs)).map
        fshift).edgeVec i =
        (Polygon.rotate^[36] (Polygon.ofEdgeVectors figIllustrationSortedVecs)).edgeVec i := by
      rw [Polygon.edgeVec_map_affineMap]
      rfl
    rw [hmap_e, figIllustrationPolygon, Polygon.edgeVec_reverse,
      Polygon.ofEdgeVectors_edgeVec hcw_sum, iterate_rotate_edgeVec,
      Polygon.ofEdgeVectors_edgeVec hrot_sum]
    have hneg_rot : (-finRotate 49 i).val = 48 - i.val := by
      have hi := i.isLt
      by_cases hlast : i.val = 48
      · rw [show i = Fin.last 48 from Fin.ext hlast, finRotate_last, neg_zero, Fin.val_zero,
          Fin.val_last]
      · have hi1 : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt' (by omega)
        have hnz : i + 1 ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [hi1] at this; simp at this
        rw [finRotate_apply, Fin.val_neg]; simp only [hnz, ↓reduceIte, hi1]; omega
    have hpow : ((finRotate 49 ^ 36) i).val = (i.val + 36) % 49 := val_pow_finRotate 49 36 i
    rw [figIllustrationCWVecs_eq, hneg_rot, figIllustrationSortedVecs, hpow]
    dsimp only [figIllustrationCWAt, figIllustrationSortedAt, sv₁, sv₂, sv₃, sv₄, sv₅]
    have hi := i.isLt
    by_cases h13 : i.val < 13
    · have hmod : (i.val + 36) % 49 = i.val + 36 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; split_ifs <;> try omega
      ext c; fin_cases c <;> simp
    · by_cases h26 : i.val < 26
      · have hmod : (i.val + 36) % 49 = i.val - 13 := by
          rw [show i.val + 36 = (i.val - 13) + 49 * 1 by omega, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; split_ifs <;> try omega
        ext c; fin_cases c <;> simp
      · by_cases h37 : i.val < 37
        · have hmod : (i.val + 36) % 49 = i.val - 13 := by
            rw [show i.val + 36 = (i.val - 13) + 49 * 1 by omega, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; split_ifs <;> try omega
          ext c; fin_cases c <;> simp
        · by_cases heq37 : i.val = 37
          · have hmod : (i.val + 36) % 49 = 24 := by rw [heq37]
            rw [hmod, heq37]; split_ifs <;> try omega
            ext c; fin_cases c <;> simp
          · have hmod : (i.val + 36) % 49 = i.val - 13 := by
              rw [show i.val + 36 = (i.val - 13) + 49 * 1 by omega, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod]; split_ifs <;> try omega
            ext c; fin_cases c <;> simp
  have h0 : figIllustrationPolygon.reverse 0 =
      ((Polygon.rotate^[36] (Polygon.ofEdgeVectors figIllustrationSortedVecs)).map fshift) 0 := by
    rw [Polygon.reverse_apply, neg_zero, figIllustrationPolygon, Polygon.ofEdgeVectors_zero,
      Polygon.map_apply, iterate_rotate_apply,
      show (finRotate 49 ^ 36) (0 : Fin 49) = ⟨36, by decide⟩ from
        Fin.ext (by rw [val_pow_finRotate]; decide),
      Polygon.ofEdgeVectors_apply]
    simp only [fshift, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply]
    change (0 : EuclideanSpace ℝ (Fin 2)) =
      (∑ j ∈ Finset.Iio (⟨36, by decide⟩ : Fin 49), figIllustrationSortedAt j.val) +ᵥ vshift
    rw [sum_Iio_fin_eq_sum_range figIllustrationSortedAt ⟨36, by decide⟩, sum_range_sortedAt_36,
      vadd_eq_add]
    simp only [vshift, sv₁, sv₂, sv₃, sv₄]
    ext c; fin_cases c
    · simp; ring
    · simp; ring
  have hind : ∀ t : ℕ, (ht : t < 49) → figIllustrationPolygon.reverse ⟨t, ht⟩ =
      ((Polygon.rotate^[36] (Polygon.ofEdgeVectors figIllustrationSortedVecs)).map
        fshift) ⟨t, ht⟩ := by
    intro t ht; induction t with
    | zero => exact h0
    | succ s ih =>
      have hs : s < 49 := by omega
      have he := hedge ⟨s, hs⟩
      rw [Polygon.edgeVec_def, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
        show finRotate 49 ⟨s, hs⟩ = ⟨s + 1, ht⟩ from
          Fin.ext (Fin.coe_finRotate_of_add_one_lt (i := ⟨s, hs⟩) ht)] at he
      rw [ih hs] at he
      exact (sub_left_inj.mp he.symm).symm
  ext i c
  exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p c) (hind i.val i.isLt)

/-- `figIllustrationPolygon` is a simple equilateral lattice 49-gon in `rectLattice 7` of edge
length `44`, with vertex `11` at `(407, 99√7)`, vertex `12` at `(451, 99√7)`, vertex `23` at
`(858, 0)`, and vertex `36` at `(429, -143√7)`, and its reversal is weakly positively convex. -/
theorem figIllustrationPolygon_isSimple :
    IsSimpleLatticeEquilateralPolygon (rectLattice 7) figIllustrationPolygon ∧
      IsWeaklyConvexLatticeEquilateralPolygon (rectLattice 7) figIllustrationPolygon.reverse ∧
      (∀ i : Fin 49, figIllustrationPolygon.edgeLength i = 44) ∧
      figIllustrationPolygon ⟨11, by decide⟩ = !₂[407, 99 * Real.sqrt 7] ∧
      figIllustrationPolygon ⟨12, by decide⟩ = !₂[451, 99 * Real.sqrt 7] ∧
      figIllustrationPolygon ⟨23, by decide⟩ = !₂[858, 0] ∧
      figIllustrationPolygon ⟨36, by decide⟩ = !₂[429, -143 * Real.sqrt 7] := by
  have hne : ∀ i : Fin 49, figIllustrationSortedVecs i ≠ 0 := fun i h ↦ by
    have hsq := figIllustrationSortedVecs_norm_sq i; rw [h, norm_zero] at hsq; norm_num at hsq
  have hwp0 := Polygon.ofEdgeVectors_isWeaklyPosConvex hne figIllustrationSortedVecs_sum
    figIllustrationSortedVecs_polarAngle_mono
  have hsimp0 := Polygon.ofEdgeVectors_isSimple (by decide) hne figIllustrationSortedVecs_sum
    figIllustrationSortedVecs_polarAngle_mono ⟨0, 24, by
      norm_num [figIllustrationSortedVecs, figIllustrationSortedAt, sv₁, sv₃,
        EuclideanGeometry.stdPlaneOrientation_areaForm_apply]⟩
  let vshift : EuclideanSpace ℝ (Fin 2) := !₂[429, -143 * Real.sqrt 7]
  let fshift : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ vshift).toAffineMap
  have hwp_rev : figIllustrationPolygon.reverse.IsWeaklyPosConvex
      EuclideanGeometry.stdPlaneOrientation := by
    rw [figIllustrationPolygon_eq_rotated]
    have hrot : (Polygon.rotate^[36]
        (Polygon.ofEdgeVectors figIllustrationSortedVecs)).IsWeaklyPosConvex
        EuclideanGeometry.stdPlaneOrientation := by
      clear hsimp0; induction 36 with
      | zero => exact hwp0
      | succ k ih =>
        rw [Function.iterate_succ_apply', Polygon.isWeaklyPosConvex_rotate_iff]
        exact ih
    refine ⟨fun i heq ↦ hrot.hasNondegenerateEdges i ?_, fun i k ↦ ?_⟩
    · simp only [Polygon.map_apply, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply,
        vadd_eq_add, add_right_cancel_iff] at heq
      exact heq
    · rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_map_affineMap, Polygon.map_apply,
        Polygon.map_apply]
      have hlin : fshift.linear = LinearMap.id := rfl
      have hvadd : ∀ a b : EuclideanSpace ℝ (Fin 2), fshift a -ᵥ fshift b = a -ᵥ b := fun a b ↦ by
        simp [fshift]
      rw [hlin, LinearMap.id_apply, hvadd]
      exact Polygon.mem_closedEdgeHalfPlane_iff.mp (hrot.vertex_mem_closedEdgeHalfPlane i k)
  have hsimp_rev : figIllustrationPolygon.reverse.IsSimple ℝ := by
    rw [figIllustrationPolygon_eq_rotated]
    have hrot : (Polygon.rotate^[36]
        (Polygon.ofEdgeVectors figIllustrationSortedVecs)).IsSimple ℝ := by
      clear hwp0 hwp_rev; induction 36 with
      | zero => exact hsimp0
      | succ k ih =>
        rw [Function.iterate_succ_apply', Polygon.isSimple_rotate_iff]
        exact ih
    exact hrot.map ((AffineEquiv.vaddConst ℝ vshift).injective : Function.Injective fshift)
  have hcw_sum := figIllustrationCWVecs_sum
  have hlen : ∀ i : Fin 49, figIllustrationPolygon.edgeLength i = 44 := fun i ↦ by
    rw [figIllustrationPolygon, Polygon.edgeLength_eq_norm_edgeVec,
      Polygon.ofEdgeVectors_edgeVec hcw_sum]
    have hsq : ‖figIllustrationCWVecs i‖ ^ 2 = (44 : ℝ) ^ 2 := by
      have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      dsimp [figIllustrationCWVecs]; split_ifs <;>
        (rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
         simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
         nlinarith [hsq7])
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hmem : ContainsPolygon (rectLattice 7) figIllustrationPolygon :=
    containsPolygon_iff.mpr (Polygon.ofEdgeVectors_mem_submodule (rectLattice 7) fun i ↦ by
      dsimp [figIllustrationCWVecs]; split_ifs
      · simpa using pair_mem_rectLattice 7 37 9
      · simpa using pair_mem_rectLattice 7 44 0
      · simpa [neg_mul] using pair_mem_rectLattice 7 37 (-9)
      · simpa [neg_mul] using pair_mem_rectLattice 7 (-33) (-11)
      · simpa using pair_mem_rectLattice 7 (-33) 11)
  have heq : figIllustrationPolygon.IsEquilateral := fun i j ↦ by rw [hlen i, hlen j]
  have hsimp : figIllustrationPolygon.IsSimple ℝ :=
    (Polygon.isSimple_reverse_iff (R := ℝ) figIllustrationPolygon).mp hsimp_rev
  have hlat : IsSimpleLatticeEquilateralPolygon (rectLattice 7) figIllustrationPolygon :=
    ⟨⟨by decide, hmem, heq, hsimp.hasNondegenerateEdges⟩, hsimp⟩
  have hlat_rev : IsWeaklyConvexLatticeEquilateralPolygon (rectLattice 7)
      figIllustrationPolygon.reverse :=
    ⟨⟨⟨by decide, by rwa [containsPolygon_def, Polygon.vertexSet_reverse, ← containsPolygon_def],
      (Polygon.isEquilateral_reverse_iff figIllustrationPolygon).mpr heq,
      hsimp_rev.hasNondegenerateEdges⟩, hsimp_rev⟩, hwp_rev⟩
  refine ⟨hlat, hlat_rev, hlen, ?_, ?_, ?_, ?_⟩
  · rw [figIllustrationPolygon, Polygon.ofEdgeVectors_apply]
    change ∑ j ∈ Finset.Iio (⟨11, by decide⟩ : Fin 49), figIllustrationCWAt j.val = _
    rw [sum_Iio_fin_eq_sum_range figIllustrationCWAt ⟨11, by decide⟩, sum_range_figCWAt_11]
    ext c; fin_cases c <;> simp <;> ring
  · rw [figIllustrationPolygon, Polygon.ofEdgeVectors_apply]
    change ∑ j ∈ Finset.Iio (⟨12, by decide⟩ : Fin 49), figIllustrationCWAt j.val = _
    rw [sum_Iio_fin_eq_sum_range figIllustrationCWAt ⟨12, by decide⟩, sum_range_figCWAt_12]
    ext c; fin_cases c <;> simp <;> ring
  · rw [figIllustrationPolygon, Polygon.ofEdgeVectors_apply]
    change ∑ j ∈ Finset.Iio (⟨23, by decide⟩ : Fin 49), figIllustrationCWAt j.val = _
    rw [sum_Iio_fin_eq_sum_range figIllustrationCWAt ⟨23, by decide⟩, sum_range_figCWAt_23]
    ext c; fin_cases c
    · simp; ring
    · simp
  · rw [figIllustrationPolygon, Polygon.ofEdgeVectors_apply]
    change ∑ j ∈ Finset.Iio (⟨36, by decide⟩ : Fin 49), figIllustrationCWAt j.val = _
    rw [sum_Iio_fin_eq_sum_range figIllustrationCWAt ⟨36, by decide⟩, sum_range_figCWAt_36]
    ext c; fin_cases c <;> simp <;> ring

end IllustrationM7

end Papers.arxiv_2512_07839
