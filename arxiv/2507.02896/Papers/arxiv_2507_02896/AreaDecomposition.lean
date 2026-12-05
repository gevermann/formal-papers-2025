module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nathanael Chang, "Dissecting Circles
   to Prove a Square: A Novel Geometric Proof of the Pythagorean Theorem Using Circular Segments
   and Area Decomposition", arXiv:2507.02896 (v1), https://arxiv.org/abs/2507.02896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02896.CoordinateInequalities

/-!
# Formal Area Decomposition and Repaired Section 6.1 Lemmas (`arXiv:2507.02896v1`)

This module proves the almost-everywhere signed indicator decomposition
`1_{S_c} = 1_{S_a} + 1_{S_b} + 1_A + 1_B - 1_C - 1_D - 1_E - 1_F`, derives the Section 6.1
formal area decomposition `[S_c] = [S_a] + [S_b] + [A] + [B] - [C] - [D] - [E] - [F]`
(Equation (12)), and establishes the sharp repaired statements of Lemma 6.1 and Lemma 6.2.

## Main declarations

* `indicator_ae_decomposition`: almost-everywhere signed indicator identity
  `1_{S_c} = 1_{S_a} + 1_{S_b} + 1_A + 1_B - 1_C - 1_D - 1_E - 1_F`.
* `area_decomposition_eq`: Section 6.1 area decomposition
  `[S_c] = [S_a] + [S_b] + [A] + [B] - [C] - [D] - [E] - [F]`.
* `repaired_lemma_6_1_regionCD_sum`: true area identity
  `[C] + [D] = π * b ^ 2 / 8 - a * b ^ 3 / (2 * c ^ 2)` on `circleE A C`.
* `repaired_lemma_6_1_union`: union form `[C ∪ D] = π * b ^ 2 / 8 - a * b ^ 3 / (2 * c ^ 2)`
  via null intersection of `regionC` and `regionD`.
* `repaired_lemma_6_2_partition`: repaired set-theoretic containment and union partition for
  Lemma 6.2.

## Source correspondence

* Section 6.1 (`Formal Area Decomposition`, Equation (12), Lemma 6.1, Lemma 6.2).
  The sharp repaired versions of Lemma 6.1 (`Region A Congruence`) and Lemma 6.2
  (`Region Partition Exhaustiveness`) are proved here as `repaired_lemma_6_1_regionCD_sum`,
  `repaired_lemma_6_1_union`, and `repaired_lemma_6_2_partition` (see
  `README.md#formalization-notes` for details).
-/

@[expose] public section

namespace Papers.arxiv_2507_02896

open MeasureTheory Set
open scoped EuclideanGeometry InnerProductSpace Real

private lemma volume_hyperplane_eq_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    volume ({p : EuclideanSpace ℝ (Fin 2) | ⟪u, p - p₀⟫_ℝ = c}) = 0 := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := p₀ + (c / ⟪u, u⟫_ℝ) • u
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.rot90 u
  have huu : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hu
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | ⟪u, p - p₀⟫_ℝ = c} ⊆
      (line[ℝ, q₀, q₀ + v] : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp
    change ⟪u, p - p₀⟫_ℝ = c at hp
    have hpq : ⟪u, p - q₀⟫_ℝ = 0 := by
      have hdiff : p - q₀ = (p - p₀) - (c / ⟪u, u⟫_ℝ) • u := by dsimp [q₀]; abel
      rw [hdiff, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ huu, hp, sub_self]
    set e := ‖u‖⁻¹ • u
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have he_p : ⟪p - q₀, e⟫_ℝ = 0 := by
      rw [real_inner_smul_right, (real_inner_comm u (p - q₀)).trans hpq, mul_zero]
    have hdec := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one he_norm (p - q₀)
    rw [he_p, zero_smul, zero_add] at hdec
    have hrot_e : EuclideanGeometry.rot90 e = ‖u‖⁻¹ • v := by
      dsimp [e, v]
      exact EuclideanGeometry.rot90_smul ‖u‖⁻¹ u
    let t : ℝ := ⟪p - q₀, EuclideanGeometry.rot90 e⟫_ℝ * ‖u‖⁻¹
    have hline : AffineMap.lineMap q₀ (q₀ + v) t = p := by
      rw [AffineMap.lineMap_apply]
      change t • (q₀ + v - q₀) + q₀ = p
      rw [add_sub_cancel_left]
      calc
        t • v + q₀ = (⟪p - q₀, EuclideanGeometry.rot90 e⟫_ℝ • (‖u‖⁻¹ • v)) + q₀ := by
            dsimp [t]; rw [smul_smul]
        _ = (p - q₀) + q₀ := by rw [← hrot_e, ← hdec]
        _ = p := by abel
    rw [← hline]
    exact AffineMap.lineMap_mem_affineSpan_pair t q₀ (q₀ + v)
  exact measure_mono_null hsub (volume_affineSpan_pair_eq_zero q₀ (q₀ + v))

private lemma diskB_poly_identity (a b x y : ℝ) :
    (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2 - b * y) =
      (b * x + a * y - a * b) ^ 2 + (a * x - b * y) ^ 2 +
        a * b * (b * x + a * y - a * b) + b ^ 2 * (a * x - b * y) := by
  ring

private lemma diskA_poly_identity (a b x y : ℝ) :
    (a ^ 2 + b ^ 2) * (x ^ 2 - a * x + y ^ 2) =
      (b * x + a * y - a * b) ^ 2 + (b * y - a * x) ^ 2 +
        a * b * (b * x + a * y - a * b) + a ^ 2 * (b * y - a * x) := by
  ring

private lemma diskB_bounds {b x y : ℝ} (hb : 0 < b) (hd : x ^ 2 + y ^ 2 - b * y ≤ 0) :
    0 ≤ y ∧ y ≤ b := by
  refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (y - b)]

private lemma diskA_bounds {a x y : ℝ} (ha : 0 < a) (hd : x ^ 2 - a * x + y ^ 2 ≤ 0) :
    0 ≤ x ∧ x ≤ a := by
  refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - a)]

private lemma diskA_of_triangle_sector {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : b * x + a * y ≤ a * b) (hm : b * y ≤ a * x) :
    x ^ 2 - a * x + y ^ 2 ≤ 0 := by
  have h1 : a ^ 2 * b * (x ^ 2 - a * x + y ^ 2) ≤ 0 := by
    calc
      a ^ 2 * b * (x ^ 2 - a * x + y ^ 2)
          = a ^ 2 * x * (b * x + a * y - a * b) + a ^ 2 * y * (b * y - a * x) := by ring
      _ ≤ 0 := by
          have t1 : a ^ 2 * x * (b * x + a * y - a * b) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg a) hx) (by linarith)
          have t2 : a ^ 2 * y * (b * y - a * x) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg a) hy) (by linarith)
          linarith
  exact nonpos_of_mul_nonpos_right h1 (mul_pos (sq_pos_of_pos ha) hb)

private lemma diskB_of_triangle_sector {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : b * x + a * y ≤ a * b) (hm : a * x ≤ b * y) :
    x ^ 2 + y ^ 2 - b * y ≤ 0 := by
  have h1 : a * b ^ 2 * (x ^ 2 + y ^ 2 - b * y) ≤ 0 := by
    calc
      a * b ^ 2 * (x ^ 2 + y ^ 2 - b * y)
          = b ^ 2 * y * (b * x + a * y - a * b) + b ^ 2 * x * (a * x - b * y) := by ring
      _ ≤ 0 := by
          have t1 : b ^ 2 * y * (b * x + a * y - a * b) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg b) hy) (by linarith)
          have t2 : b ^ 2 * x * (a * x - b * y) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg b) hx) (by linarith)
          linarith
  exact nonpos_of_mul_nonpos_right h1 (mul_pos ha (sq_pos_of_pos hb))

private lemma indicator_sa_sub_ef {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hx0 : legCoordX B C p ≠ 0)
    (hxy_hyp : dist A C * legCoordX B C p + dist B C * legCoordY A C p ≠ dist B C * dist A C)
    (hxy_alt : dist B C * legCoordX B C p ≠ dist A C * legCoordY A C p) :
    (semicircleA A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionE A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionF A B C).indicator (fun _ ↦ (1 : ℝ)) p =
      if legCoordX B C p ^ 2 - dist B C * legCoordX B C p + legCoordY A C p ^ 2 ≤ 0 ∧
          0 ≤ legCoordY A C p ∧
          dist A C * legCoordX B C p + dist B C * legCoordY A C p ≤ dist B C * dist A C ∧
          dist A C * legCoordY A C p ≤ dist B C * legCoordX B C p then 1 else 0 := by
  simp only [Set.indicator, mem_semicircleA_iff h_right h_a h_b,
    mem_regionE_iff h_right h_a h_b, mem_regionF_iff h_right h_a h_b]
  set a := dist B C
  set b := dist A C
  set x := legCoordX B C p
  set y := legCoordY A C p
  by_cases hA : x ^ 2 - a * x + y ^ 2 ≤ 0
  · have hx_pos : 0 < x := by
      rcases lt_trichotomy x 0 with hx | hx0' | hx
      · exfalso; nlinarith [sq_nonneg x, sq_nonneg y]
      · exact absurd hx0' hx0
      · exact hx
    have hx_le_a : x ≤ a := (diskA_bounds h_a hA).2
    by_cases hy : 0 ≤ y
    · by_cases hl : b * x + a * y ≤ a * b
      · have hF : ¬(a * b ≤ b * x + a * y) := fun h ↦ hxy_hyp (le_antisymm hl h)
        by_cases hm : b * y ≤ a * x
        · have hE : ¬(a * x ≤ b * y) := fun h ↦ hxy_alt (le_antisymm h hm)
          split_ifs <;> simp_all
        · have hm' : a * x ≤ b * y := le_of_not_ge hm
          split_ifs <;> simp_all
      · have hgt : a * b ≤ b * x + a * y := le_of_not_ge hl
        have hlt : ¬(a * x ≤ b * y) := by
          have hA_poly := diskA_poly_identity a b x y
          nlinarith [sq_nonneg (b * x + a * y - a * b), sq_nonneg (b * y - a * x)]
        split_ifs <;> simp_all
    · have hy' : y < 0 := lt_of_not_ge hy
      have hE : ¬(a * x ≤ b * y) := by nlinarith
      have hF : ¬(a * b ≤ b * x + a * y) := by nlinarith
      split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma indicator_sb_sub_cd {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hy0 : legCoordY A C p ≠ 0)
    (hxy_hyp : dist A C * legCoordX B C p + dist B C * legCoordY A C p ≠ dist B C * dist A C)
    (hxy_alt : dist B C * legCoordX B C p ≠ dist A C * legCoordY A C p) :
    (semicircleB A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionC A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionD A B C).indicator (fun _ ↦ (1 : ℝ)) p =
      if legCoordX B C p ^ 2 + legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
          0 ≤ legCoordX B C p ∧
          dist A C * legCoordX B C p + dist B C * legCoordY A C p ≤ dist B C * dist A C ∧
          dist B C * legCoordX B C p ≤ dist A C * legCoordY A C p then 1 else 0 := by
  simp only [Set.indicator, mem_semicircleB_iff h_right h_a h_b,
    mem_regionC_iff h_right h_a h_b, mem_regionD_iff h_right h_a h_b]
  set a := dist B C
  set b := dist A C
  set x := legCoordX B C p
  set y := legCoordY A C p
  by_cases hB : x ^ 2 + y ^ 2 - b * y ≤ 0
  · have hy_pos : 0 < y := by
      rcases lt_trichotomy y 0 with hy | hy0' | hy
      · exfalso; nlinarith [sq_nonneg x, sq_nonneg y]
      · exact absurd hy0' hy0
      · exact hy
    have hy_le_b : y ≤ b := (diskB_bounds h_b hB).2
    by_cases hx : 0 ≤ x
    · by_cases hl : b * x + a * y ≤ a * b
      · have hC : ¬(a * b ≤ b * x + a * y) := fun h ↦ hxy_hyp (le_antisymm hl h)
        by_cases hm : a * x ≤ b * y
        · have hD : ¬(b * y ≤ a * x) := fun h ↦ hxy_alt (le_antisymm hm h)
          split_ifs <;> simp_all
        · have hm' : b * y ≤ a * x := le_of_not_ge hm
          split_ifs <;> simp_all
      · have hgt : a * b ≤ b * x + a * y := le_of_not_ge hl
        have hlt : ¬(b * y ≤ a * x) := by
          have hB_poly := diskB_poly_identity a b x y
          nlinarith [sq_nonneg (b * x + a * y - a * b), sq_nonneg (a * x - b * y)]
        split_ifs <;> simp_all
    · have hx' : x < 0 := lt_of_not_ge hx
      have hC : ¬(a * b ≤ b * x + a * y) := by nlinarith
      have hD : ¬(b * y ≤ a * x) := by nlinarith
      split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma pointwise_indicator_off_lines {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hx0 : legCoordX B C p ≠ 0)
    (hy0 : legCoordY A C p ≠ 0)
    (hxy_hyp : dist A C * legCoordX B C p + dist B C * legCoordY A C p ≠ dist B C * dist A C)
    (hxy_alt : dist B C * legCoordX B C p ≠ dist A C * legCoordY A C p) :
    (semicircleC A B C).indicator (fun _ ↦ (1 : ℝ)) p =
      (semicircleA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (semicircleB A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (regionA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (regionB A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionC A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionD A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionE A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionF A B C).indicator (fun _ ↦ (1 : ℝ)) p := by
  have h1 := indicator_sa_sub_ef h_right h_a h_b hx0 hxy_hyp hxy_alt
  have h2 := indicator_sb_sub_cd h_right h_a h_b hy0 hxy_hyp hxy_alt
  have h3 : (semicircleC A B C).indicator (fun _ ↦ (1 : ℝ)) p =
      (if legCoordX B C p ^ 2 - dist B C * legCoordX B C p + legCoordY A C p ^ 2 ≤ 0 ∧
          0 ≤ legCoordY A C p ∧
          dist A C * legCoordX B C p + dist B C * legCoordY A C p ≤ dist B C * dist A C ∧
          dist A C * legCoordY A C p ≤ dist B C * legCoordX B C p then 1 else 0) +
      (if legCoordX B C p ^ 2 + legCoordY A C p ^ 2 - dist A C * legCoordY A C p ≤ 0 ∧
          0 ≤ legCoordX B C p ∧
          dist A C * legCoordX B C p + dist B C * legCoordY A C p ≤ dist B C * dist A C ∧
          dist B C * legCoordX B C p ≤ dist A C * legCoordY A C p then 1 else 0) +
      (regionA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
      (regionB A B C).indicator (fun _ ↦ (1 : ℝ)) p := by
    clear h1 h2
    simp only [Set.indicator, mem_semicircleC_iff h_right h_a h_b,
      mem_regionA_iff h_right h_a h_b, mem_regionB_iff h_right h_a h_b]
    set a := dist B C
    set b := dist A C
    set x := legCoordX B C p
    set y := legCoordY A C p
    by_cases hC : x ^ 2 - a * x + y ^ 2 - b * y ≤ 0
    · by_cases hx : x ≤ 0
      · have hx_neg : x < 0 := lt_of_le_of_ne hx hx0
        have hy_pos : 0 < y := by
          rcases lt_trichotomy y 0 with hy | hy0' | hy
          · exfalso; nlinarith [sq_nonneg x, sq_nonneg y]
          · exact absurd hy0' hy0
          · exact hy
        have hy_le_b : y ≤ b := by nlinarith [sq_nonneg x, sq_nonneg (y - b)]
        have hl : b * x + a * y ≤ a * b := by nlinarith
        have h1_neg : ¬(x ^ 2 - a * x + y ^ 2 ≤ 0) := by nlinarith [sq_nonneg x, sq_nonneg y]
        split_ifs <;> simp_all <;> linarith
      · have hx_pos : 0 < x := lt_of_not_ge hx
        by_cases hy : y ≤ 0
        · have hy_neg : y < 0 := lt_of_le_of_ne hy hy0
          have hx_le_a : x ≤ a := by nlinarith [sq_nonneg y, sq_nonneg (x - a)]
          have hl : b * x + a * y ≤ a * b := by nlinarith
          have h2_neg : ¬(x ^ 2 + y ^ 2 - b * y ≤ 0) := by nlinarith [sq_nonneg x, sq_nonneg y]
          split_ifs <;> simp_all; linarith
        · have hy_pos : 0 < y := lt_of_not_ge hy
          by_cases hl : b * x + a * y ≤ a * b
          · by_cases hm : b * y ≤ a * x
            · have hA := diskA_of_triangle_sector h_a h_b hx_pos.le hy_pos.le hl hm
              have hB_neg : ¬(a * x ≤ b * y) := fun h ↦ hxy_alt (le_antisymm h hm)
              split_ifs <;> simp_all; linarith
            · have hm' : a * x ≤ b * y := le_of_not_ge hm
              have hB := diskB_of_triangle_sector h_a h_b hx_pos.le hy_pos.le hl hm'
              split_ifs <;> simp_all; linarith
          · split_ifs <;> simp_all
    · have h1_neg : ¬(x ^ 2 - a * x + y ^ 2 ≤ 0 ∧ 0 ≤ y) := fun h ↦ hC (by nlinarith)
      have h2_neg : ¬(x ^ 2 + y ^ 2 - b * y ≤ 0 ∧ 0 ≤ x) := fun h ↦ hC (by nlinarith)
      split_ifs <;> simp_all
  linarith

/-- **Almost-everywhere signed indicator decomposition (Section 6.1)**: off the four boundary
lines `AC`, `BC`, `AB`, and `CG` (of planar Lebesgue measure zero),
`1_{S_c} = 1_{S_a} + 1_{S_b} + 1_A + 1_B - 1_C - 1_D - 1_E - 1_F`. -/
theorem indicator_ae_decomposition {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    (fun p ↦ (semicircleC A B C).indicator (fun _ ↦ (1 : ℝ)) p) =ᵐ[volume]
      (fun p ↦ (semicircleA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (semicircleB A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (regionA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (regionB A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionC A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionD A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionE A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionF A B C).indicator (fun _ ↦ (1 : ℝ)) p) := by
  have hx_ne : legUnitX B C ≠ 0 := by
    intro h0; have hn := norm_legUnitX h_a; rw [h0, norm_zero] at hn; norm_num at hn
  have hy_ne : legUnitY A C ≠ 0 := by
    intro h0; have hn := norm_legUnitY h_b; rw [h0, norm_zero] at hn; norm_num at hn
  have hhyp_ne : dist A C • legUnitX B C + dist B C • legUnitY A C ≠ 0 := by
    intro h0
    have hdot : ⟪dist A C • legUnitX B C + dist B C • legUnitY A C, legUnitX B C⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legUnitX h_a, one_pow,
      (real_inner_comm (legUnitX B C) (legUnitY A C)).trans (inner_legUnitX_legUnitY h_right)]
      at hdot
    nlinarith
  have halt_ne : dist B C • legUnitX B C + (-dist A C) • legUnitY A C ≠ 0 := by
    intro h0
    have hdot : ⟪dist B C • legUnitX B C + (-dist A C) • legUnitY A C, legUnitX B C⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legUnitX h_a, one_pow,
      (real_inner_comm (legUnitX B C) (legUnitY A C)).trans (inner_legUnitX_legUnitY h_right)]
      at hdot
    nlinarith
  let N : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | ⟪legUnitX B C, p - C⟫_ℝ = 0} ∪
    {p | ⟪legUnitY A C, p - C⟫_ℝ = 0} ∪
    {p | ⟪dist A C • legUnitX B C + dist B C • legUnitY A C, p - C⟫_ℝ = dist B C * dist A C} ∪
    {p | ⟪dist B C • legUnitX B C + (-dist A C) • legUnitY A C, p - C⟫_ℝ = 0}
  have hN : volume N = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null
      (volume_hyperplane_eq_zero hx_ne C 0)
      (volume_hyperplane_eq_zero hy_ne C 0))
      (volume_hyperplane_eq_zero hhyp_ne C (dist B C * dist A C)))
      (volume_hyperplane_eq_zero halt_ne C 0)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hN
  by_contra hpN
  simp only [N, mem_union, mem_ofPred_eq, not_or] at hpN
  rcases hpN with ⟨⟨⟨hx0, hy0⟩, hhyp⟩, halt⟩
  apply hp
  refine pointwise_indicator_off_lines h_right h_a h_b ?_ ?_ ?_ ?_
  · rw [legCoordX_def, real_inner_comm]; exact hx0
  · rw [legCoordY_def, real_inner_comm]; exact hy0
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (p - C) (legUnitX B C), real_inner_comm (p - C) (legUnitY A C)] at hhyp
    exact hhyp
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (p - C) (legUnitX B C), real_inner_comm (p - C) (legUnitY A C)] at halt
    intro heq
    rw [legCoordX_def, legCoordY_def] at heq
    apply halt
    linarith

private lemma integrable_indicator_one {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hSm : MeasurableSet S) (hSc : IsCompact S) :
    Integrable (S.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (integrableOn_const (hs := hSc.measure_lt_top.ne)).integrable_indicator hSm

/-- **Section 6.1 Formal Area Decomposition (Equation (12))**:
`[S_c] = [S_a] + [S_b] + [A] + [B] - [C] - [D] - [E] - [F]`. -/
theorem area_decomposition_eq {A B C : EuclideanSpace ℝ (Fin 2)} (h_right : ∠ A C B = π / 2)
    (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (semicircleC A B C) =
      volume.real (semicircleA A B C) + volume.real (semicircleB A B C) +
        volume.real (regionA A B C) + volume.real (regionB A B C) -
        volume.real (regionC A B C) - volume.real (regionD A B C) -
        volume.real (regionE A B C) - volume.real (regionF A B C) := by
  have h_ae := indicator_ae_decomposition h_right h_a h_b
  have h_int_eq := integral_congr_ae h_ae
  have iSc := integrable_indicator_one (measurableSet_semicircleC A B C)
    (isCompact_circularSector _ _ _ _)
  have iSa := integrable_indicator_one (measurableSet_semicircleA A B C)
    (isCompact_circularSector _ _ _ _)
  have iSb := integrable_indicator_one (measurableSet_semicircleB A B C)
    (isCompact_circularSector _ _ _ _)
  have iA := integrable_indicator_one (measurableSet_regionA A B C)
    (isCompact_circularSegment _ _ _ _)
  have iB := integrable_indicator_one (measurableSet_regionB A B C)
    (isCompact_circularSegment _ _ _ _)
  have iC := integrable_indicator_one (measurableSet_regionC A B C)
    (isCompact_circularSegment _ _ _ _)
  have iD := integrable_indicator_one (measurableSet_regionD A B C)
    (isCompact_circularSegment _ _ _ _)
  have iE := integrable_indicator_one (measurableSet_regionE A B C)
    (isCompact_circularSegment _ _ _ _)
  have iF := integrable_indicator_one (measurableSet_regionF A B C)
    (isCompact_circularSegment _ _ _ _)
  rw [integral_indicator_const (1 : ℝ) (measurableSet_semicircleC A B C)] at h_int_eq
  have h_rhs :
      (∫ p, ((semicircleA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (semicircleB A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (regionA A B C).indicator (fun _ ↦ (1 : ℝ)) p +
        (regionB A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionC A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionD A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionE A B C).indicator (fun _ ↦ (1 : ℝ)) p -
        (regionF A B C).indicator (fun _ ↦ (1 : ℝ)) p)) =
      volume.real (semicircleA A B C) + volume.real (semicircleB A B C) +
        volume.real (regionA A B C) + volume.real (regionB A B C) -
        volume.real (regionC A B C) - volume.real (regionD A B C) -
        volume.real (regionE A B C) - volume.real (regionF A B C) := by
    rw [integral_sub _ iF, integral_sub _ iE, integral_sub _ iD, integral_sub _ iC,
      integral_add _ iB, integral_add _ iA, integral_add iSa iSb]
    · simp only [integral_indicator_const (1 : ℝ) (measurableSet_semicircleA A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_semicircleB A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_regionA A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_regionB A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_regionC A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_regionD A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_regionE A B C),
        integral_indicator_const (1 : ℝ) (measurableSet_regionF A B C),
        smul_eq_mul, mul_one]
    all_goals
      repeat' first
        | exact iSa | exact iSb | exact iA | exact iB | exact iC | exact iD | exact iE
        | apply Integrable.sub | apply Integrable.add
  rw [h_rhs, smul_eq_mul, mul_one] at h_int_eq
  exact h_int_eq

/-- **Repaired Lemma 6.1 (`Region A Congruence` erratum repair)**: the two circular segments
`regionC` and `regionD` on `circleE A C` have combined area equal to the semicircle `semicircleB`
minus `△ A G C`, namely `π * b ^ 2 / 8 - a * b ^ 3 / (2 * c ^ 2)` (not the area of `regionA` on
`circleD A B`). -/
theorem repaired_lemma_6_1_regionCD_sum {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionC A B C) + volume.real (regionD A B C) =
      π * dist A C ^ 2 / 8 - dist B C * dist A C ^ 3 / (2 * dist A B ^ 2) := by
  rw [measureReal_regionC h_right h_a h_b, measureReal_regionD h_right h_a h_b]
  ring

/-- **Repaired Lemma 6.1 (union form)**: `regionC` and `regionD` intersect in a null set,
so the area of their union `regionC ∪ regionD` equals
`π * b ^ 2 / 8 - a * b ^ 3 / (2 * c ^ 2)`. -/
theorem repaired_lemma_6_1_union {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    volume.real (regionC A B C ∪ regionD A B C) =
      π * dist A C ^ 2 / 8 - dist B C * dist A C ^ 3 / (2 * dist A B ^ 2) := by
  have hhyp_ne : dist A C • legUnitX B C + dist B C • legUnitY A C ≠ 0 := by
    intro h0
    have hdot : ⟪dist A C • legUnitX B C + dist B C • legUnitY A C, legUnitX B C⟫_ℝ = 0 := by
      rw [h0, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_legUnitX h_a, one_pow,
      (real_inner_comm (legUnitX B C) (legUnitY A C)).trans (inner_legUnitX_legUnitY h_right)]
      at hdot
    nlinarith
  have h_inter_sub : regionC A B C ∩ regionD A B C ⊆
      {p | ⟪dist A C • legUnitX B C + dist B C • legUnitY A C, p - C⟫_ℝ =
        dist B C * dist A C} := by
    intro p ⟨hpC, hpD⟩
    rcases (mem_regionC_iff h_right h_a h_b p).mp hpC with ⟨hd, hl⟩
    rcases (mem_regionD_iff h_right h_a h_b p).mp hpD with ⟨_, hm⟩
    set a := dist B C
    set b := dist A C
    set x := legCoordX B C p
    set y := legCoordY A C p
    have hid := diskB_poly_identity a b x y
    have h_lhs_nonpos : (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2 - b * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
    have ht1 : 0 ≤ (b * x + a * y - a * b) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ (a * x - b * y) ^ 2 := sq_nonneg _
    have ht3 : 0 ≤ a * b * (b * x + a * y - a * b) :=
      mul_nonneg (mul_pos h_a h_b).le (sub_nonneg.mpr hl)
    have ht4 : 0 ≤ b ^ 2 * (a * x - b * y) :=
      mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hm)
    have ht3_nonpos : a * b * (b * x + a * y - a * b) ≤ 0 := by linarith
    have hlin_nonpos : b * x + a * y - a * b ≤ 0 :=
      nonpos_of_mul_nonpos_right ht3_nonpos (mul_pos h_a h_b)
    have hlin_eq : b * x + a * y = a * b := by linarith
    have hx_inner : ⟪legUnitX B C, p - C⟫_ℝ = x := real_inner_comm _ _
    have hy_inner : ⟪legUnitY A C, p - C⟫_ℝ = y := real_inner_comm _ _
    change ⟪b • legUnitX B C + a • legUnitY A C, p - C⟫_ℝ = a * b
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx_inner, hy_inner]
    exact hlin_eq
  have h_inter_null : volume (regionC A B C ∩ regionD A B C) = 0 :=
    measure_mono_null h_inter_sub (volume_hyperplane_eq_zero hhyp_ne C (dist B C * dist A C))
  have hC_comp : IsCompact (regionC A B C) := isCompact_circularSegment _ _ _ _
  have hD_comp : IsCompact (regionD A B C) := isCompact_circularSegment _ _ _ _
  rw [measureReal_union_of_inter_null (measurableSet_regionD A B C) h_inter_null
      hC_comp.measure_lt_top.ne hD_comp.measure_lt_top.ne,
    repaired_lemma_6_1_regionCD_sum h_right h_a h_b]

/-- **Repaired Lemma 6.2 (`Region Partition Exhaustiveness` erratum repair)**:
1. Every region `semicircleC`, `semicircleA`, `semicircleB`, `regionA`–`regionF` lies inside
   `Metric.closedBall (pointD A B) (dist A B / 2)`.
2. `regionC ∪ regionD ⊆ semicircleB` and `regionE ∪ regionF ⊆ semicircleA`.
3. `semicircleC ∪ regionC ∪ regionD ∪ regionE ∪ regionF =
   semicircleA ∪ semicircleB ∪ regionA ∪ regionB` as sets, and the signed indicator identity
   `1_{S_c} = 1_{S_a} + 1_{S_b} + 1_A + 1_B - 1_C - 1_D - 1_E - 1_F` holds almost everywhere
   with respect to planar Lebesgue measure. -/
theorem repaired_lemma_6_2_partition {A B C : EuclideanSpace ℝ (Fin 2)}
    (h_right : ∠ A C B = π / 2) (h_a : 0 < dist B C) (h_b : 0 < dist A C) :
    (semicircleC A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      semicircleA A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      semicircleB A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      regionA A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      regionB A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      regionC A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      regionD A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      regionE A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2) ∧
      regionF A B C ⊆ Metric.closedBall (pointD A B) (dist A B / 2)) ∧
    (regionC A B C ∪ regionD A B C ⊆ semicircleB A B C ∧
      regionE A B C ∪ regionF A B C ⊆ semicircleA A B C ∧
      semicircleC A B C ∪ regionC A B C ∪ regionD A B C ∪ regionE A B C ∪ regionF A B C =
        semicircleA A B C ∪ semicircleB A B C ∪ regionA A B C ∪ regionB A B C) := by
  have h_ball_iff := mem_closedBall_pointD_iff h_right h_a h_b
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p hp; rw [h_ball_iff]; exact ((mem_semicircleC_iff h_right h_a h_b p).mp hp).1
  · intro p hp
    rcases (mem_semicircleA_iff h_right h_a h_b p).mp hp with ⟨hd, hy⟩
    rw [h_ball_iff]; nlinarith
  · intro p hp
    rcases (mem_semicircleB_iff h_right h_a h_b p).mp hp with ⟨hd, hx⟩
    rw [h_ball_iff]; nlinarith
  · intro p hp; rw [h_ball_iff]; exact ((mem_regionA_iff h_right h_a h_b p).mp hp).1
  · intro p hp; rw [h_ball_iff]; exact ((mem_regionB_iff h_right h_a h_b p).mp hp).1
  · intro p hp
    rcases (mem_regionC_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
    have hy := diskB_bounds h_b hd
    have hx : 0 ≤ legCoordX B C p := by nlinarith
    rw [h_ball_iff]; nlinarith
  · intro p hp
    rcases (mem_regionD_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
    have hy := diskB_bounds h_b hd
    rw [h_ball_iff]; nlinarith
  · intro p hp
    rcases (mem_regionE_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
    have hx := diskA_bounds h_a hd
    rw [h_ball_iff]; nlinarith
  · intro p hp
    rcases (mem_regionF_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
    have hx := diskA_bounds h_a hd
    have hy : 0 ≤ legCoordY A C p := by nlinarith
    rw [h_ball_iff]; nlinarith
  · rintro p (hp | hp)
    · rcases (mem_regionC_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
      have hy := diskB_bounds h_b hd
      rw [mem_semicircleB_iff h_right h_a h_b]; exact ⟨hd, by nlinarith⟩
    · rcases (mem_regionD_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
      have hy := diskB_bounds h_b hd
      rw [mem_semicircleB_iff h_right h_a h_b]; exact ⟨hd, by nlinarith⟩
  · rintro p (hp | hp)
    · rcases (mem_regionE_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
      have hx := diskA_bounds h_a hd
      rw [mem_semicircleA_iff h_right h_a h_b]; exact ⟨hd, by nlinarith⟩
    · rcases (mem_regionF_iff h_right h_a h_b p).mp hp with ⟨hd, hl⟩
      have hx := diskA_bounds h_a hd
      rw [mem_semicircleA_iff h_right h_a h_b]; exact ⟨hd, by nlinarith⟩
  · ext p
    set a := dist B C
    set b := dist A C
    set x := legCoordX B C p
    set y := legCoordY A C p
    simp only [mem_union, mem_semicircleC_iff h_right h_a h_b, mem_semicircleA_iff h_right h_a h_b,
      mem_semicircleB_iff h_right h_a h_b, mem_regionA_iff h_right h_a h_b,
      mem_regionB_iff h_right h_a h_b, mem_regionC_iff h_right h_a h_b,
      mem_regionD_iff h_right h_a h_b, mem_regionE_iff h_right h_a h_b,
      mem_regionF_iff h_right h_a h_b]
    constructor
    · rintro ((((⟨hd, hl⟩ | ⟨hd, hl⟩) | ⟨hd, hl⟩) | ⟨hd, hl⟩) | ⟨hd, hl⟩)
      · by_cases hx : x ≤ 0
        · exact Or.inl (Or.inr ⟨hd, hx⟩)
        · push Not at hx
          by_cases hy : y ≤ 0
          · exact Or.inr ⟨hd, hy⟩
          · push Not at hy
            by_cases hxy : b * y ≤ a * x
            · have hA := diskA_of_triangle_sector h_a h_b hx.le hy.le hl hxy
              exact Or.inl (Or.inl (Or.inl ⟨hA, hy.le⟩))
            · push Not at hxy
              have hB := diskB_of_triangle_sector h_a h_b hx.le hy.le hl hxy.le
              exact Or.inl (Or.inl (Or.inr ⟨hB, hx.le⟩))
      · have hy := diskB_bounds h_b hd
        exact Or.inl (Or.inl (Or.inr ⟨hd, by nlinarith⟩))
      · have hy := diskB_bounds h_b hd
        exact Or.inl (Or.inl (Or.inr ⟨hd, by nlinarith⟩))
      · have hx := diskA_bounds h_a hd
        exact Or.inl (Or.inl (Or.inl ⟨hd, by nlinarith⟩))
      · have hx := diskA_bounds h_a hd
        exact Or.inl (Or.inl (Or.inl ⟨hd, by nlinarith⟩))
    · rintro (((⟨hd, hy⟩ | ⟨hd, hx⟩) | ⟨hd, hx⟩) | ⟨hd, hy⟩)
      · by_cases hl : b * x + a * y ≤ a * b
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by nlinarith, hl⟩)))
        · push Not at hl
          exact Or.inr ⟨hd, hl.le⟩
      · by_cases hl : b * x + a * y ≤ a * b
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by nlinarith, hl⟩)))
        · push Not at hl
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hd, hl.le⟩)))
      · have hy := diskB_bounds h_b (by nlinarith : x ^ 2 + y ^ 2 - b * y ≤ 0)
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hd, by nlinarith⟩)))
      · have hx := diskA_bounds h_a (by nlinarith : x ^ 2 - a * x + y ^ 2 ≤ 0)
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hd, by nlinarith⟩)))

end Papers.arxiv_2507_02896
