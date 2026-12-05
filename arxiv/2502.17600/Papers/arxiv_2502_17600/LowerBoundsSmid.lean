module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.Perturbation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Quadratic Lower Bound for `m(m + 1) ≤ n` (`arXiv:2502.17600`, Section 3)

This module provides planar point helpers and proves **Theorem `thm:smid-set`**
(`theorem_smid_set`, `main.tex:513-569`): for all positive integers `n` and `m` with
`n ≥ m * (m + 1)`, `f_2(n, m) = (m + 1).choose 2`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Planar point helpers and trivial lower bound -/

/-- Construct a planar point `(x, y) ∈ ℝ^2`. -/
noncomputable def pt2 (x y : ℝ) : Point 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by simp [pt2]

@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by simp [pt2]

theorem firstCoord_pt2 (x y : ℝ) : firstCoord (by omega : 0 < 2) (pt2 x y) = x := by
  simp [firstCoord_eq_coord, pt2]

theorem pt2_inj {x₁ y₁ x₂ y₂ : ℝ} (h : pt2 x₁ y₁ = pt2 x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h0 := congrArg (fun p : Point 2 ↦ p 0) h
  have h1 := congrArg (fun p : Point 2 ↦ p 1) h
  simp only [pt2_zero] at h0
  simp only [pt2_one] at h1
  exact ⟨h0, h1⟩

theorem dist_pt2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem dist_pt2_ge_abs_y (x₁ y₁ x₂ y₂ : ℝ) :
    |y₁ - y₂| ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) := by
  rw [← Real.sqrt_sq (abs_nonneg _)]
  have hsq : |y₁ - y₂| ^ 2 ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 := by
    rw [dist_pt2_sq, sq_abs]; nlinarith [sq_nonneg (x₁ - x₂)]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg] at this

theorem dist_pt2_ge_abs_x (x₁ y₁ x₂ y₂ : ℝ) :
    |x₁ - x₂| ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) := by
  rw [← Real.sqrt_sq (abs_nonneg _)]
  have hsq : |x₁ - x₂| ^ 2 ≤ dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 := by
    rw [dist_pt2_sq, sq_abs]; nlinarith [sq_nonneg (y₁ - y₂)]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg] at this

theorem dist_pt2_le_add (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ≤ |x₁ - x₂| + |y₁ - y₂| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ |x₁ - x₂| + |y₁ - y₂|)]
  apply Real.sqrt_le_sqrt
  rw [dist_pt2_sq]
  have h1 : (|x₁ - x₂| + |y₁ - y₂|) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 +
      2 * |x₁ - x₂| * |y₁ - y₂| := by
    rw [add_sq, sq_abs, sq_abs]; ring
  have h2 : 0 ≤ 2 * |x₁ - x₂| * |y₁ - y₂| := by positivity
  linarith

/-- Whenever `n ≥ 2` and `m ≥ 1`, every general-position `n`-point set has at least one slab
closest pair (from the full slab `⟦H_{a_0}, H_{a_m}⟧`), so `1 ≤ f_d(n, m)`. -/
theorem one_le_maxClosestPairs {d : ℕ} (hd : 0 < d) {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    1 ≤ maxClosestPairs d hd n m := by
  classical
  obtain ⟨S, hcard, hgp⟩ := exists_inGeneralPosition hd n
  obtain ⟨a, ha⟩ := exists_isSlabPartition hd hgp.1 hm
  have hsub : slabPoints hd S (a ⟨0, by omega⟩) (a ⟨m, by omega⟩) = S := by
    apply Finset.eq_of_subset_of_card_le (slabPoints_subset hd S _ _)
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
        Disjoint (slabPointsOpen hd S (a k₁.castSucc) (a k₁.succ))
          (slabPointsOpen hd S (a k₂.castSucc) (a k₂.succ)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases (mem_slabPointsOpen hd).mp hp₁ with ⟨_, h1l, h1r⟩
      rcases (mem_slabPointsOpen hd).mp hp₂ with ⟨_, h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a k₁.succ ≤ a k₂.castSucc :=
          ha.1.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
      · have : a k₂.succ ≤ a k₁.castSucc :=
          ha.1.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
    have hunion : Finset.univ.biUnion
        (fun k : Fin m ↦ slabPointsOpen hd S (a k.castSucc) (a k.succ)) ⊆
        slabPoints hd S (a ⟨0, by omega⟩) (a ⟨m, by omega⟩) := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
      rcases (mem_slabPointsOpen hd).mp hpk with ⟨hpS, h1, h2⟩
      refine (mem_slabPoints hd).mpr ⟨hpS, ?_, ?_⟩
      · exact le_trans (ha.1.monotone (by rw [Fin.le_def]; simp)) (le_of_lt h1)
      · exact le_trans (le_of_lt h2) (ha.1.monotone (by rw [Fin.le_def]; simp))
    calc
      S.card = ∑ k ∈ Finset.range m, blockSize S.card m k := by
        rw [sum_blockSize, Nat.mul_div_right _ (by omega)]
      _ = ∑ k : Fin m, (slabPointsOpen hd S (a k.castSucc) (a k.succ)).card := by
        rw [← Fin.sum_univ_eq_sum_range]; simp_rw [ha.2]
      _ = (Finset.univ.biUnion
            (fun k : Fin m ↦ slabPointsOpen hd S (a k.castSucc) (a k.succ))).card :=
          (Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne).symm
      _ ≤ (slabPoints hd S (a ⟨0, by omega⟩) (a ⟨m, by omega⟩)).card := Finset.card_le_card hunion
  have h2 : 2 ≤ (slabPoints hd S (a ⟨0, by omega⟩) (a ⟨m, by omega⟩)).card := by
    rw [hsub, hcard]; exact hn
  obtain ⟨e, he⟩ := exists_closestPair?_eq_some (hgp.2.subset (slabPoints_subset hd S _ _)) h2
  have hcp : slabClosestPair hd S (a ⟨0, by omega⟩) (a ⟨m, by omega⟩) = some e :=
    (slabClosestPair_eq_some_iff hd).mpr ((closestPair?_eq_some_iff).mp he)
  have hmem : e ∈ slabClosestPairs hd S m := by
    rw [slabClosestPairs_eq_with hd hgp.1 hm ha, mem_slabClosestPairsWith]
    exact ⟨⟨0, by omega⟩, ⟨m, by omega⟩, by rw [Fin.lt_def]; simp; omega, hcp⟩
  have hpos : 1 ≤ (slabClosestPairs hd S m).card := Finset.one_le_card.mpr ⟨e, hmem⟩
  exact le_trans hpos (card_slabClosestPairs_le_maxClosestPairs hd hcard hgp)

/-! ### Smid's construction for Theorem `thm:smid-set` (`main.tex:513-569`) -/

/-- Closed-form rank of a slab `(i, j)` (`0 ≤ i < j ≤ m`) ordered by strictly decreasing span
`j - i` and breaking ties by `i`. -/
private def smidRank (m i j : ℕ) : ℕ :=
  (m - (j - i)) * (m - (j - i) + 1) / 2 + i

private theorem smidRank_strict_span {m i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (hj1 : j₁ ≤ m) (h2 : i₂ < j₂) (hj2 : j₂ ≤ m)
    (hspan : j₂ - i₂ < j₁ - i₁) :
    smidRank m i₁ j₁ < smidRank m i₂ j₂ := by
  unfold smidRank
  set t₁ := m - (j₁ - i₁)
  set t₂ := m - (j₂ - i₂)
  have ht : t₁ + 1 ≤ t₂ := by omega
  have hi1 : i₁ ≤ t₁ := by omega
  have htri1 : t₁ * (t₁ + 1) / 2 + t₁ + 1 = (t₁ + 1) * (t₁ + 2) / 2 := by
    have hev : 2 ∣ t₁ * (t₁ + 1) := Nat.even_mul_succ_self t₁ |>.two_dvd
    have hev2 : 2 ∣ (t₁ + 1) * (t₁ + 2) := Nat.even_mul_succ_self (t₁ + 1) |>.two_dvd
    have hmul : (t₁ + 1) * (t₁ + 2) = t₁ * (t₁ + 1) + 2 * (t₁ + 1) := by ring
    omega
  have hmono : (t₁ + 1) * (t₁ + 2) / 2 ≤ t₂ * (t₂ + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul ht (by omega))
  omega

private theorem smidRank_lt_choose {m i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    smidRank m i j < (m + 1).choose 2 := by
  rw [Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  unfold smidRank
  set t := m - (j - i)
  have ht : t + 1 ≤ m := by omega
  have hi : i ≤ t := by omega
  have htri : t * (t + 1) / 2 + t + 1 = (t + 1) * (t + 2) / 2 := by
    have hev : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
    have hev2 : 2 ∣ (t + 1) * (t + 2) := Nat.even_mul_succ_self (t + 1) |>.two_dvd
    have hmul : (t + 1) * (t + 2) = t * (t + 1) + 2 * (t + 1) := by ring
    omega
  have hmono : (t + 1) * (t + 2) / 2 ≤ m * (m + 1) / 2 := by
    have h1 : (t + 1) * (t + 2) ≤ m * (m + 1) := Nat.mul_le_mul ht (by omega)
    exact Nat.div_le_div_right h1
  have hcomm : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
  omega

private theorem smidRank_inj {m i₁ j₁ i₂ j₂ : ℕ}
    (h1 : i₁ < j₁) (hj1 : j₁ ≤ m) (h2 : i₂ < j₂) (hj2 : j₂ ≤ m)
    (heq : smidRank m i₁ j₁ = smidRank m i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rcases lt_trichotomy (j₁ - i₁) (j₂ - i₂) with hlt | hsp | hgt
  · exact absurd heq (ne_of_gt (smidRank_strict_span h2 hj2 h1 hj1 hlt))
  · unfold smidRank at heq
    rw [hsp] at heq
    have hi : i₁ = i₂ := by omega
    exact ⟨hi, by omega⟩
  · exact absurd heq (ne_of_lt (smidRank_strict_span h1 hj1 h2 hj2 hgt))

private noncomputable def smidDmax (m : ℕ) : ℝ :=
  (m : ℝ) + ((m + 1).choose 2 : ℝ) + 10

private noncomputable def smidH (m : ℕ) : ℝ :=
  2 * smidDmax m + 10

private def smidI (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2

private noncomputable def smidXP (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  (ij.1.val : ℝ) +
    ((smidRank m ij.1.val ij.2.val : ℝ) + 1) / (3 * (((m + 1).choose 2 : ℝ) + 1))

private noncomputable def smidXQ (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  ((ij.2.val - 1 : ℕ) : ℝ) + 1 / 3 +
    ((smidRank m ij.1.val ij.2.val : ℝ) + 1) / (3 * (((m + 1).choose 2 : ℝ) + 1))

private noncomputable def smidDval (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  (m : ℝ) + (smidRank m ij.1.val ij.2.val : ℝ) + 1

private noncomputable def smidYP (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  (smidRank m ij.1.val ij.2.val : ℝ) * smidH m

private noncomputable def smidYQ (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  smidYP m ij + Real.sqrt (smidDval m ij ^ 2 - (smidXQ m ij - smidXP m ij) ^ 2)

private noncomputable def smidPPt (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : Point 2 :=
  pt2 (smidXP m ij) (smidYP m ij)

private noncomputable def smidQPt (m : ℕ) (ij : Fin (m + 1) × Fin (m + 1)) : Point 2 :=
  pt2 (smidXQ m ij) (smidYQ m ij)

private noncomputable def smidFPt (n m : ℕ) (u : Fin m) (t : ℕ) : Point 2 :=
  pt2 ((u.val : ℝ) + 2 / 3 + ((t : ℝ) + 1) / (3 * ((n : ℝ) + 1)))
    (((((m + 1).choose 2 + 1 + u.val * n + t : ℕ) : ℝ)) * smidH m)

private def smidF (n m : ℕ) : Finset (Fin m × ℕ) :=
  Finset.univ.biUnion fun u : Fin m ↦
    (Finset.range (blockSize n m u.val - (m + 1))).image fun t ↦ (u, t)

private noncomputable def smidS (n m : ℕ) : Finset (Point 2) := by
  classical
  exact (smidI m).image (smidPPt m) ∪ (smidI m).image (smidQPt m) ∪
    (smidF n m).image fun ut ↦ smidFPt n m ut.1 ut.2

private theorem smidI_card (m : ℕ) : (smidI m).card = (m + 1).choose 2 := by
  classical
  have hinj : Set.InjOn (fun ij : Fin (m + 1) × Fin (m + 1) ↦
      ({ij.1.val, ij.2.val} : Finset ℕ)) (smidI m) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, smidI, Finset.mem_filter] at ha hb
    dsimp only at heq
    have h1 : a.1.val ∈ ({b.1.val, b.2.val} : Finset ℕ) := by rw [← heq]; simp
    have h2 : a.2.val ∈ ({b.1.val, b.2.val} : Finset ℕ) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have ha' : a.1.val < a.2.val := ha.2
    have hb' : b.1.val < b.2.val := hb.2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · omega
    · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · omega
    · omega
  have himg : (smidI m).image (fun ij ↦ ({ij.1.val, ij.2.val} : Finset ℕ)) =
      (Finset.range (m + 1)).powersetCard 2 := by
    ext s
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range,
      smidI, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ij, hij, rfl⟩
      have hlt : ij.1.val < ij.2.val := hij
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (by omega)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ij.1.isLt
      · exact ij.2.isLt
    · rintro ⟨hsub, hcard2⟩
      rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, rfl⟩
      have hx : x < m + 1 := hsub (by simp)
      have hy : y < m + 1 := hsub (by simp)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hlt, rfl⟩
      · refine ⟨(⟨y, hy⟩, ⟨x, hx⟩), hgt, ?_⟩
        ext z; simp [or_comm]
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard, Finset.card_range]

private theorem smidXP_bounds {m : ℕ} {ij : Fin (m + 1) × Fin (m + 1)} (hij : ij ∈ smidI m) :
    (ij.1.val : ℝ) < smidXP m ij ∧ smidXP m ij < (ij.1.val : ℝ) + 1 / 3 := by
  rw [smidI, Finset.mem_filter] at hij
  have hr : smidRank m ij.1.val ij.2.val < (m + 1).choose 2 :=
    smidRank_lt_choose hij.2 (Nat.le_of_lt_succ ij.2.isLt)
  have hrR : (smidRank m ij.1.val ij.2.val : ℝ) + 1 < ((m + 1).choose 2 : ℝ) + 1 := by
    exact_mod_cast (by omega : smidRank m ij.1.val ij.2.val + 1 < (m + 1).choose 2 + 1)
  have hKpos : (0 : ℝ) < 3 * (((m + 1).choose 2 : ℝ) + 1) := by positivity
  have hfrac1 : 0 < ((smidRank m ij.1.val ij.2.val : ℝ) + 1) /
      (3 * (((m + 1).choose 2 : ℝ) + 1)) := by positivity
  have hfrac2 : ((smidRank m ij.1.val ij.2.val : ℝ) + 1) /
      (3 * (((m + 1).choose 2 : ℝ) + 1)) < 1 / 3 := by
    rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 3)]; linarith
  dsimp [smidXP]; constructor <;> linarith

private theorem smidXQ_bounds {m : ℕ} {ij : Fin (m + 1) × Fin (m + 1)} (hij : ij ∈ smidI m) :
    ((ij.2.val - 1 : ℕ) : ℝ) + 1 / 3 < smidXQ m ij ∧
    smidXQ m ij < ((ij.2.val - 1 : ℕ) : ℝ) + 2 / 3 := by
  rw [smidI, Finset.mem_filter] at hij
  have hr : smidRank m ij.1.val ij.2.val < (m + 1).choose 2 :=
    smidRank_lt_choose hij.2 (Nat.le_of_lt_succ ij.2.isLt)
  have hrR : (smidRank m ij.1.val ij.2.val : ℝ) + 1 < ((m + 1).choose 2 : ℝ) + 1 := by
    exact_mod_cast (by omega : smidRank m ij.1.val ij.2.val + 1 < (m + 1).choose 2 + 1)
  have hKpos : (0 : ℝ) < 3 * (((m + 1).choose 2 : ℝ) + 1) := by positivity
  have hfrac1 : 0 < ((smidRank m ij.1.val ij.2.val : ℝ) + 1) /
      (3 * (((m + 1).choose 2 : ℝ) + 1)) := by positivity
  have hfrac2 : ((smidRank m ij.1.val ij.2.val : ℝ) + 1) /
      (3 * (((m + 1).choose 2 : ℝ) + 1)) < 1 / 3 := by
    rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 3)]; linarith
  dsimp [smidXQ]; constructor <;> linarith

private theorem smid_dx_bound {m : ℕ} {ij : Fin (m + 1) × Fin (m + 1)} (hij : ij ∈ smidI m) :
    0 < smidXQ m ij - smidXP m ij ∧ smidXQ m ij - smidXP m ij < (m : ℝ) := by
  have hp := smidXP_bounds hij
  have hq := smidXQ_bounds hij
  rw [smidI, Finset.mem_filter] at hij
  have hlt : ij.1.val < ij.2.val := hij.2
  have hle1 : ij.1.val ≤ ij.2.val - 1 := by omega
  have hle2 : ij.2.val - 1 < m := by have := ij.2.isLt; omega
  have h1R : (ij.1.val : ℝ) ≤ ((ij.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hle1
  have h2R : ((ij.2.val - 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega :
    ij.2.val - 1 + 1 ≤ m)
  have hi0 : (0 : ℝ) ≤ (ij.1.val : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

private theorem smid_dist_pq {m : ℕ} {ij : Fin (m + 1) × Fin (m + 1)} (hij : ij ∈ smidI m) :
    dist (smidPPt m ij) (smidQPt m ij) = smidDval m ij := by
  have hdx := smid_dx_bound hij
  have hDge : (m : ℝ) < smidDval m ij := by
    dsimp [smidDval]; linarith [Nat.cast_nonneg (α := ℝ) (smidRank m ij.1.val ij.2.val)]
  have hsub_pos : 0 ≤ smidDval m ij ^ 2 - (smidXQ m ij - smidXP m ij) ^ 2 := by nlinarith
  have hsq : dist (smidPPt m ij) (smidQPt m ij) ^ 2 = smidDval m ij ^ 2 := by
    dsimp [smidPPt, smidQPt]
    rw [dist_pt2_sq]
    have hy : smidYP m ij - smidYQ m ij =
        -Real.sqrt (smidDval m ij ^ 2 - (smidXQ m ij - smidXP m ij) ^ 2) := by
      dsimp [smidYQ]; ring
    rw [hy, neg_sq, Real.sq_sqrt hsub_pos]
    ring
  have hD0 : 0 ≤ smidDval m ij := by linarith
  nlinarith [dist_nonneg (x := smidPPt m ij) (y := smidQPt m ij)]

private theorem smidYQ_bounds {m : ℕ} {ij : Fin (m + 1) × Fin (m + 1)} (hij : ij ∈ smidI m) :
    smidYP m ij ≤ smidYQ m ij ∧ smidYQ m ij < smidYP m ij + smidDmax m := by
  have hdx := smid_dx_bound hij
  rw [smidI, Finset.mem_filter] at hij
  have hr : smidRank m ij.1.val ij.2.val < (m + 1).choose 2 :=
    smidRank_lt_choose hij.2 (Nat.le_of_lt_succ ij.2.isLt)
  have hrR : (smidRank m ij.1.val ij.2.val : ℝ) < ((m + 1).choose 2 : ℝ) := by exact_mod_cast hr
  have hDlt : smidDval m ij < smidDmax m := by dsimp [smidDval, smidDmax]; linarith
  have hsq_le : Real.sqrt (smidDval m ij ^ 2 - (smidXQ m ij - smidXP m ij) ^ 2) ≤
      smidDval m ij := by
    calc Real.sqrt (smidDval m ij ^ 2 - (smidXQ m ij - smidXP m ij) ^ 2)
        ≤ Real.sqrt (smidDval m ij ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = smidDval m ij := Real.sqrt_sq (by dsimp [smidDval]; positivity)
  dsimp [smidYQ]
  constructor
  · linarith [Real.sqrt_nonneg (smidDval m ij ^ 2 - (smidXQ m ij - smidXP m ij) ^ 2)]
  · linarith

private theorem smidFPt_x_bounds {n m : ℕ} (hm : 1 ≤ m) {ut : Fin m × ℕ} (hut : ut ∈ smidF n m) :
    (ut.1.val : ℝ) + 2 / 3 < (smidFPt n m ut.1 ut.2) 0 ∧
    (smidFPt n m ut.1 ut.2) 0 < (ut.1.val : ℝ) + 1 := by
  rcases ut with ⟨u, t⟩
  simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq] at hut
  rcases hut with ⟨u', t', ht', hu', ht''⟩
  subst hu'; subst ht''
  have hble : blockSize n m u'.val ≤ n := by
    have hsum : blockSize n m u'.val ≤ ∑ k ∈ Finset.range m, blockSize n m k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr u'.isLt)
    rw [sum_blockSize, Nat.mul_div_right n (by omega)] at hsum
    exact hsum
  have ht_lt : t' + 1 < n + 1 := by omega
  have htR : (t' : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast ht_lt
  have hnpos : (0 : ℝ) < 3 * ((n : ℝ) + 1) := by positivity
  have h1 : 0 < ((t' : ℝ) + 1) / (3 * ((n : ℝ) + 1)) := by positivity
  have h2 : ((t' : ℝ) + 1) / (3 * ((n : ℝ) + 1)) < 1 / 3 := by
    rw [div_lt_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 3)]; linarith
  simp only [smidFPt, pt2_zero]; constructor <;> linarith

private theorem smidXP_inj {m : ℕ} {a b : Fin (m + 1) × Fin (m + 1)}
    (ha : a ∈ smidI m) (hb : b ∈ smidI m) (heq : smidXP m a = smidXP m b) : a = b := by
  have haB := smidXP_bounds ha
  have hbB := smidXP_bounds hb
  have hi_eq : a.1.val = b.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a.1.val : ℝ) + 1 ≤ (b.1.val : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (b.1.val : ℝ) + 1 ≤ (a.1.val : ℝ) := by exact_mod_cast hgt
      linarith
  have hKpos : (0 : ℝ) < 3 * (((m + 1).choose 2 : ℝ) + 1) := by positivity
  have hfrac : (smidRank m a.1.val a.2.val : ℝ) = (smidRank m b.1.val b.2.val : ℝ) := by
    dsimp [smidXP] at heq
    rw [hi_eq] at heq
    have h1 : ((smidRank m b.1.val a.2.val : ℝ) + 1) / (3 * (((m + 1).choose 2 : ℝ) + 1)) =
        ((smidRank m b.1.val b.2.val : ℝ) + 1) / (3 * (((m + 1).choose 2 : ℝ) + 1)) := by linarith
    have h2 := (div_left_inj₀ (ne_of_gt hKpos)).mp h1
    rw [hi_eq]; linarith
  have hr_eq : smidRank m a.1.val a.2.val = smidRank m b.1.val b.2.val := by exact_mod_cast hfrac
  rw [smidI, Finset.mem_filter] at ha hb
  have ⟨h1, h2⟩ := smidRank_inj ha.2 (Nat.le_of_lt_succ a.2.isLt)
    hb.2 (Nat.le_of_lt_succ b.2.isLt) hr_eq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem smidXQ_inj {m : ℕ} {a b : Fin (m + 1) × Fin (m + 1)}
    (ha : a ∈ smidI m) (hb : b ∈ smidI m) (heq : smidXQ m a = smidXQ m b) : a = b := by
  have haB := smidXQ_bounds ha
  have hbB := smidXQ_bounds hb
  have hj_eq : a.2.val - 1 = b.2.val - 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((a.2.val - 1 : ℕ) : ℝ) + 1 ≤ ((b.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · have : ((b.2.val - 1 : ℕ) : ℝ) + 1 ≤ ((a.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  have hKpos : (0 : ℝ) < 3 * (((m + 1).choose 2 : ℝ) + 1) := by positivity
  have hfrac : (smidRank m a.1.val a.2.val : ℝ) = (smidRank m b.1.val b.2.val : ℝ) := by
    dsimp [smidXQ] at heq
    rw [hj_eq] at heq
    have h1 : ((smidRank m a.1.val a.2.val : ℝ) + 1) / (3 * (((m + 1).choose 2 : ℝ) + 1)) =
        ((smidRank m b.1.val b.2.val : ℝ) + 1) / (3 * (((m + 1).choose 2 : ℝ) + 1)) := by linarith
    have h2 := (div_left_inj₀ (ne_of_gt hKpos)).mp h1
    linarith
  have hr_eq : smidRank m a.1.val a.2.val = smidRank m b.1.val b.2.val := by exact_mod_cast hfrac
  rw [smidI, Finset.mem_filter] at ha hb
  have ⟨h1, h2⟩ := smidRank_inj ha.2 (Nat.le_of_lt_succ a.2.isLt)
    hb.2 (Nat.le_of_lt_succ b.2.isLt) hr_eq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem smidXF_inj {n m : ℕ} (hm : 1 ≤ m) {a b : Fin m × ℕ}
    (ha : a ∈ smidF n m) (hb : b ∈ smidF n m)
    (heq : (smidFPt n m a.1 a.2) 0 = (smidFPt n m b.1 b.2) 0) : a = b := by
  rcases a with ⟨u₁, t₁⟩; rcases b with ⟨u₂, t₂⟩
  have haB := smidFPt_x_bounds hm ha
  have hbB := smidFPt_x_bounds hm hb
  dsimp only at haB hbB heq
  have hu_eq : u₁.val = u₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u₁.val : ℝ) + 1 ≤ (u₂.val : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (u₂.val : ℝ) + 1 ≤ (u₁.val : ℝ) := by exact_mod_cast hgt
      linarith
  have hu : u₁ = u₂ := Fin.ext hu_eq
  subst hu
  simp only [smidFPt, pt2_zero] at heq
  have hnpos : (0 : ℝ) < 3 * ((n : ℝ) + 1) := by positivity
  have h1 : ((t₁ : ℝ) + 1) / (3 * ((n : ℝ) + 1)) =
      ((t₂ : ℝ) + 1) / (3 * ((n : ℝ) + 1)) := by linarith
  have h2 := (div_left_inj₀ (ne_of_gt hnpos)).mp h1
  have ht : t₁ = t₂ := by exact_mod_cast (by linarith : (t₁ : ℝ) = (t₂ : ℝ))
  exact Prod.ext rfl ht

private theorem smidXP_ne_XQ {m : ℕ} {a b : Fin (m + 1) × Fin (m + 1)}
    (ha : a ∈ smidI m) (hb : b ∈ smidI m) : smidXP m a ≠ smidXQ m b := by
  intro heq
  have haB := smidXP_bounds ha
  have hbB := smidXQ_bounds hb
  rcases lt_trichotomy a.1.val (b.2.val - 1) with hlt | hEq | hgt
  · have : (a.1.val : ℝ) + 1 ≤ ((b.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · rw [hEq] at haB; linarith
  · have : ((b.2.val - 1 : ℕ) : ℝ) + 1 ≤ (a.1.val : ℝ) := by exact_mod_cast hgt
    linarith

private theorem smidXP_ne_XF {n m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) × Fin (m + 1)}
    {b : Fin m × ℕ} (ha : a ∈ smidI m) (hb : b ∈ smidF n m) :
    smidXP m a ≠ (smidFPt n m b.1 b.2) 0 := by
  intro heq
  rcases b with ⟨u, t⟩
  have haB := smidXP_bounds ha
  have hbB := smidFPt_x_bounds hm hb
  dsimp only at hbB heq
  rcases lt_trichotomy a.1.val u.val with hlt | hEq | hgt
  · have : (a.1.val : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast hlt
    linarith
  · rw [hEq] at haB; linarith
  · have : (u.val : ℝ) + 1 ≤ (a.1.val : ℝ) := by exact_mod_cast hgt
    linarith

private theorem smidXQ_ne_XF {n m : ℕ} (hm : 1 ≤ m) {a : Fin (m + 1) × Fin (m + 1)}
    {b : Fin m × ℕ} (ha : a ∈ smidI m) (hb : b ∈ smidF n m) :
    smidXQ m a ≠ (smidFPt n m b.1 b.2) 0 := by
  intro heq
  rcases b with ⟨u, t⟩
  have haB := smidXQ_bounds ha
  have hbB := smidFPt_x_bounds hm hb
  dsimp only at hbB heq
  rcases lt_trichotomy (a.2.val - 1) u.val with hlt | hEq | hgt
  · have : ((a.2.val - 1 : ℕ) : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast hlt
    linarith
  · rw [hEq] at haB; linarith
  · have : (u.val : ℝ) + 1 ≤ ((a.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith

private theorem smidS_distinctFirstCoord {n m : ℕ} (hm : 1 ≤ m) :
    DistinctFirstCoord (by omega : 0 < 2) (smidS n m) := by
  classical
  intro u hu v hv huv heq
  simp only [smidS, Finset.mem_union, Finset.mem_image] at hu hv
  rcases hu with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩ <;>
    rcases hv with (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · exact huv (congrArg (smidPPt m)
      (smidXP_inj ha hb (by simpa [smidPPt, firstCoord_pt2] using heq)))
  · exact smidXP_ne_XQ ha hb (by simpa [smidPPt, smidQPt, firstCoord_pt2] using heq)
  · exact smidXP_ne_XF hm ha hb (by simpa [smidPPt, firstCoord_eq_coord] using heq)
  · exact smidXP_ne_XQ hb ha (by simpa [smidPPt, smidQPt, firstCoord_pt2] using heq.symm)
  · exact huv (congrArg (smidQPt m)
      (smidXQ_inj ha hb (by simpa [smidQPt, firstCoord_pt2] using heq)))
  · exact smidXQ_ne_XF hm ha hb (by simpa [smidQPt, firstCoord_eq_coord] using heq)
  · exact smidXP_ne_XF hm hb ha (by simpa [smidPPt, firstCoord_eq_coord] using heq.symm)
  · exact smidXQ_ne_XF hm hb ha (by simpa [smidQPt, firstCoord_eq_coord] using heq.symm)
  · exact huv (congrArg (fun ut : Fin m × ℕ ↦ smidFPt n m ut.1 ut.2)
      (smidXF_inj hm ha hb (by simpa [firstCoord_eq_coord] using heq)))

private theorem smidS_slab_partition {n m : ℕ} (hm : 1 ≤ m) (hnm : m * (m + 1) ≤ n) :
    (smidS n m).card = n ∧
    IsSlabPartition (by omega : 0 < 2) (smidS n m) m (fun r : Fin (m + 1) ↦ (r.val : ℝ)) := by
  classical
  let a : Fin (m + 1) → ℝ := fun r ↦ (r.val : ℝ)
  have ha_strict : StrictMono a := fun i j hij ↦ by dsimp [a]; exact Nat.cast_lt.mpr hij
  have hblock_ge : ∀ u : Fin m, m + 1 ≤ blockSize n m u.val := by
    intro u
    have h1 : m + 1 ≤ n / m := by rw [Nat.le_div_iff_mul_le (by omega)]; linarith
    exact le_trans h1 div_le_blockSize
  have hslab_card : ∀ u : Fin m,
      (slabPointsOpen (by omega : 0 < 2) (smidS n m) (a u.castSucc) (a u.succ)).card =
        blockSize n m u.val := by
    intro u
    let PLu := ((smidI m).filter fun ij ↦ ij.1.val = u.val).image (smidPPt m)
    let PRu := ((smidI m).filter fun ij ↦ ij.2.val = u.val + 1).image (smidQPt m)
    let PFu := (Finset.range (blockSize n m u.val - (m + 1))).image fun t ↦ smidFPt n m u t
    have hEq : slabPointsOpen (by omega : 0 < 2) (smidS n m) (a u.castSucc) (a u.succ) =
        PLu ∪ PRu ∪ PFu := by
      ext z
      rw [mem_slabPointsOpen]
      simp only [smidS, PLu, PRu, PFu, a, Fin.val_castSucc, Fin.val_succ,
        Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨(⟨ij, hij, rfl⟩ | ⟨ij, hij, rfl⟩) | ⟨⟨u', t⟩, hut, rfl⟩, h1, h2⟩
        · left; left
          have hB := smidXP_bounds hij
          simp only [smidPPt, firstCoord_pt2] at h1 h2
          have huEq : ij.1.val = u.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (ij.1.val : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (u.val : ℝ) + 1 ≤ (ij.1.val : ℝ) := by exact_mod_cast hgt
              push_cast at h2; linarith
          exact ⟨ij, ⟨hij, huEq⟩, rfl⟩
        · left; right
          have hB := smidXQ_bounds hij
          simp only [smidQPt, firstCoord_pt2] at h1 h2
          have huEq : ij.2.val - 1 = u.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : ((ij.2.val - 1 : ℕ) : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (u.val : ℝ) + 1 ≤ ((ij.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hgt
              push_cast at h2; linarith
          have hij' := Finset.mem_filter.mp hij
          have hpos : 0 < ij.2.val := Nat.zero_lt_of_lt hij'.2
          exact ⟨ij, ⟨hij, by omega⟩, rfl⟩
        · right
          have hB := smidFPt_x_bounds hm hut
          dsimp only at hB
          have h1' : (u.val : ℝ) < (smidFPt n m u' t) 0 := by
            simpa [firstCoord_eq_coord] using h1
          have h2' : (smidFPt n m u' t) 0 < ((u.val + 1 : ℕ) : ℝ) := by
            simpa [firstCoord_eq_coord] using h2
          have huEq : u'.val = u.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (u'.val : ℝ) + 1 ≤ (u.val : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (u.val : ℝ) + 1 ≤ (u'.val : ℝ) := by exact_mod_cast hgt
              push_cast at h2'; linarith
          have hu' : u' = u := Fin.ext huEq
          subst hu'
          simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range, Prod.mk.injEq] at hut
          rcases hut with ⟨u'', t', ht', hu'', ht''⟩
          subst hu''; subst ht''
          exact ⟨t', ht', rfl⟩
      · rintro ((⟨ij, ⟨hij, huEq⟩, rfl⟩ | ⟨ij, ⟨hij, huEq⟩, rfl⟩) | ⟨t, ht, rfl⟩)
        · have hB := smidXP_bounds hij
          refine ⟨Or.inl (Or.inl ⟨ij, hij, rfl⟩), ?_, ?_⟩ <;>
            · simp only [smidPPt, firstCoord_pt2]; rw [huEq] at hB; push_cast; linarith
        · have hB := smidXQ_bounds hij
          have hsub : ij.2.val - 1 = u.val := by omega
          refine ⟨Or.inl (Or.inr ⟨ij, hij, rfl⟩), ?_, ?_⟩ <;>
            · simp only [smidQPt, firstCoord_pt2]; rw [hsub] at hB; push_cast; linarith
        · have hut : (u, t) ∈ smidF n m := by
            simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_range]
            exact ⟨u, t, ht, rfl⟩
          have hB := smidFPt_x_bounds hm hut
          dsimp only at hB
          refine ⟨Or.inr ⟨(u, t), hut, rfl⟩, ?_, ?_⟩
          · change (u.val : ℝ) < (smidFPt n m u t) 0; linarith
          · change (smidFPt n m u t) 0 < ((u.val + 1 : ℕ) : ℝ); push_cast; linarith
    rw [hEq]
    have hdisjLR : Disjoint PLu PRu := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b', hb', heq⟩
      exact smidXP_ne_XQ (Finset.mem_filter.mp ha').1 (Finset.mem_filter.mp hb').1
        (pt2_inj heq.symm).1
    have hdisjLF : Disjoint (PLu ∪ PRu) PFu := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨t, ht, rfl⟩
      have hut : (u, t) ∈ smidF n m := by
        simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        exact ⟨u, t, Finset.mem_range.mp ht, rfl⟩
      rcases Finset.mem_union.mp hz1 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a', ha', heq⟩
        exact smidXP_ne_XF hm (Finset.mem_filter.mp ha').1 hut
          (by simpa [smidPPt] using congrArg (fun p : Point 2 ↦ p 0) heq)
      · rcases Finset.mem_image.mp h2 with ⟨a', ha', heq⟩
        exact smidXQ_ne_XF hm (Finset.mem_filter.mp ha').1 hut
          (by simpa [smidQPt] using congrArg (fun p : Point 2 ↦ p 0) heq)
    rw [Finset.card_union_of_disjoint hdisjLF, Finset.card_union_of_disjoint hdisjLR]
    have hcPLu : PLu.card = m - u.val := by
      dsimp only [PLu]
      rw [Finset.card_image_of_injOn (fun x hx y hy h ↦
        smidXP_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
          (pt2_inj (by simpa [smidPPt] using h)).1)]
      have hbij : ((smidI m).filter fun ij ↦ ij.1.val = u.val).card =
          (Finset.Ico (u.val + 1) (m + 1)).card := by
        refine Finset.card_bij (fun ij _ ↦ ij.2.val) ?_ ?_ ?_
        · intro ij hij
          simp only [smidI, Finset.mem_filter, Finset.mem_univ, true_and] at hij
          rw [Finset.mem_Ico]; exact ⟨by omega, ij.2.isLt⟩
        · intro a₁ h₁ a₂ h₂ heq
          simp only [smidI, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq)
        · intro j hj
          rw [Finset.mem_Ico] at hj
          refine ⟨(⟨u.val, by omega⟩, ⟨j, hj.2⟩), ?_, rfl⟩
          simp only [smidI, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [Fin.lt_def]; simp; omega, trivial⟩
      rw [hbij, Nat.card_Ico]; omega
    have hcPRu : PRu.card = u.val + 1 := by
      dsimp only [PRu]
      rw [Finset.card_image_of_injOn (fun x hx y hy h ↦
        smidXQ_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
          (pt2_inj (by simpa [smidQPt] using h)).1)]
      have hbij : ((smidI m).filter fun ij ↦ ij.2.val = u.val + 1).card =
          (Finset.range (u.val + 1)).card := by
        refine Finset.card_bij (fun ij _ ↦ ij.1.val) ?_ ?_ ?_
        · intro ij hij
          simp only [smidI, Finset.mem_filter, Finset.mem_univ, true_and] at hij
          rw [Finset.mem_range]; have : ij.1.val < ij.2.val := hij.1; omega
        · intro a₁ h₁ a₂ h₂ heq
          simp only [smidI, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨(⟨i, by omega⟩, ⟨u.val + 1, by omega⟩), ?_, rfl⟩
          simp only [smidI, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [Fin.lt_def]; simp; omega, trivial⟩
      rw [hbij, Finset.card_range]
    have hcPFu : PFu.card = blockSize n m u.val - (m + 1) := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : (u, t₁) ∈ smidF n m := by
          simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range]
          exact ⟨u, t₁, Finset.mem_range.mp ht₁, rfl⟩
        have h2 : (u, t₂) ∈ smidF n m := by
          simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range]
          exact ⟨u, t₂, Finset.mem_range.mp ht₂, rfl⟩
        exact congrArg Prod.snd (smidXF_inj hm h1 h2 (congrArg (fun p : Point 2 ↦ p 0) heq))
    have hbg := hblock_ge u
    rw [hcPLu, hcPRu, hcPFu]; omega
  have hS_card : (smidS n m).card = n := by
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
        Disjoint (slabPointsOpen (by omega : 0 < 2) (smidS n m) (a k₁.castSucc) (a k₁.succ))
          (slabPointsOpen (by omega : 0 < 2) (smidS n m) (a k₂.castSucc) (a k₂.succ)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases (mem_slabPointsOpen (by omega)).mp hp₁ with ⟨_, h1l, h1r⟩
      rcases (mem_slabPointsOpen (by omega)).mp hp₂ with ⟨_, h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a k₁.succ ≤ a k₂.castSucc :=
          ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
      · have : a k₂.succ ≤ a k₁.castSucc :=
          ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
    have hunion : Finset.univ.biUnion (fun k : Fin m ↦
        slabPointsOpen (by omega : 0 < 2) (smidS n m) (a k.castSucc) (a k.succ)) = smidS n m := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_slabPointsOpen]
      constructor
      · rintro ⟨_, hzS, _, _⟩; exact hzS
      · intro hzS
        have hzS' := hzS
        simp only [smidS, Finset.mem_union, Finset.mem_image] at hzS'
        rcases hzS' with (⟨ij, hij, rfl⟩ | ⟨ij, hij, rfl⟩) | ⟨⟨u, t⟩, hut, rfl⟩
        · have hB := smidXP_bounds hij
          have hij' := Finset.mem_filter.mp hij
          have hlt : ij.1.val < m := by have : ij.1.val < ij.2.val := hij'.2; omega
          refine ⟨⟨ij.1.val, hlt⟩, hzS, ?_, ?_⟩ <;>
            · simp only [a, Fin.val_castSucc, Fin.val_succ, smidPPt, firstCoord_pt2]
              push_cast; linarith
        · have hB := smidXQ_bounds hij
          have hlt : ij.2.val - 1 < m := by have := ij.2.isLt; omega
          refine ⟨⟨ij.2.val - 1, hlt⟩, hzS, ?_, ?_⟩ <;>
            · simp only [a, Fin.val_castSucc, Fin.val_succ, smidQPt, firstCoord_pt2]
              push_cast; linarith
        · have hB := smidFPt_x_bounds hm hut
          dsimp only at hB
          refine ⟨u, hzS, ?_, ?_⟩
          · change (u.val : ℝ) < (smidFPt n m u t) 0; linarith
          · change (smidFPt n m u t) 0 < ((u.val + 1 : ℕ) : ℝ); push_cast; linarith
    rw [← hunion, Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne]
    simp_rw [hslab_card]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockSize n m k) m, sum_blockSize,
      Nat.mul_div_right n (by omega)]
  exact ⟨hS_card, ha_strict, fun u ↦ by rw [hslab_card u, hS_card]⟩

private theorem smidS_unique_closest {n m : ℕ} (hm : 1 ≤ m) :
    ∀ e ∈ (smidI m).image (fun ij ↦ s(smidPPt m ij, smidQPt m ij)),
      ∃ i j : Fin (m + 1), i < j ∧
        IsUniqueClosestPair
          (slabPoints (by omega : 0 < 2) (smidS n m) (i.val : ℝ) (j.val : ℝ)) e := by
  classical
  set K : ℕ := (m + 1).choose 2
  have hDmax_pos : 0 < smidDmax m := by dsimp [smidDmax]; positivity
  have hH_ge : smidDmax m + 10 ≤ smidH m - smidDmax m := by dsimp [smidH]; linarith
  have hy_sep : ∀ (z₁ z₂ : Point 2) (r₁ r₂ : ℕ), r₁ ≠ r₂ →
      (r₁ : ℝ) * smidH m ≤ z₁ 1 → z₁ 1 < (r₁ : ℝ) * smidH m + smidDmax m →
      (r₂ : ℝ) * smidH m ≤ z₂ 1 → z₂ 1 < (r₂ : ℝ) * smidH m + smidDmax m →
      smidDmax m < dist z₁ z₂ := by
    intro z₁ z₂ r₁ r₂ hne h1l h1u h2l h2u
    have hge : |z₁ 1 - z₂ 1| ≤ dist z₁ z₂ := by
      have h1 : z₁ = pt2 (z₁ 0) (z₁ 1) := by ext c; fin_cases c <;> simp
      have h2 : z₂ = pt2 (z₂ 0) (z₂ 1) := by ext c; fin_cases c <;> simp
      rw [h1, h2]; exact dist_pt2_ge_abs_y _ _ _ _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
      have hdiff : smidH m - smidDmax m < z₂ 1 - z₁ 1 := by nlinarith
      have habs : z₂ 1 - z₁ 1 ≤ |z₁ 1 - z₂ 1| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
      have hdiff : smidH m - smidDmax m < z₁ 1 - z₂ 1 := by nlinarith
      have habs : z₁ 1 - z₂ 1 ≤ |z₁ 1 - z₂ 1| := le_abs_self _
      linarith
  have hS_lvl : ∀ z ∈ smidS n m, ∃ r : ℕ, (r : ℝ) * smidH m ≤ z 1 ∧
      z 1 < (r : ℝ) * smidH m + smidDmax m ∧
      ((∃ ij ∈ smidI m, r = smidRank m ij.1.val ij.2.val ∧
          (z = smidPPt m ij ∨ z = smidQPt m ij)) ∨ K < r) := by
    intro z hz
    simp only [smidS, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with (⟨ij, hij, rfl⟩ | ⟨ij, hij, rfl⟩) | ⟨⟨u, t⟩, _, rfl⟩
    · refine ⟨smidRank m ij.1.val ij.2.val, ?_, ?_, Or.inl ⟨ij, hij, rfl, Or.inl rfl⟩⟩
      · simp [smidPPt, smidYP]
      · simp [smidPPt, smidYP, hDmax_pos]
    · have hyq := smidYQ_bounds hij
      refine ⟨smidRank m ij.1.val ij.2.val, ?_, ?_, Or.inl ⟨ij, hij, rfl, Or.inr rfl⟩⟩
      · simpa [smidQPt, smidYP] using hyq.1
      · simpa [smidQPt, smidYP] using hyq.2
    · refine ⟨K + 1 + u.val * n + t, ?_, ?_, Or.inr (by omega)⟩
      · simp [smidFPt, K]
      · simp [smidFPt, K, hDmax_pos]
  intro e he
  rcases Finset.mem_image.mp he with ⟨ij, hij, rfl⟩
  have hij_lt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2
  have hxpB := smidXP_bounds hij
  have hxqB := smidXQ_bounds hij
  have hp_mem : smidPPt m ij ∈
      slabPoints (by omega : 0 < 2) (smidS n m) (ij.1.val : ℝ) (ij.2.val : ℝ) := by
    rw [mem_slabPoints]
    have hle : (ij.1.val : ℝ) + 1 ≤ (ij.2.val : ℝ) := by exact_mod_cast hij_lt
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hij)),
      by simp [smidPPt, firstCoord_pt2]; linarith, by simp [smidPPt, firstCoord_pt2]; linarith⟩
  have hq_mem : smidQPt m ij ∈
      slabPoints (by omega : 0 < 2) (smidS n m) (ij.1.val : ℝ) (ij.2.val : ℝ) := by
    rw [mem_slabPoints]
    have hpos : 0 < ij.2.val := Nat.zero_lt_of_lt hij_lt
    have h1 : (ij.1.val : ℝ) ≤ ((ij.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega :
      ij.1.val ≤ ij.2.val - 1)
    have h2 : ((ij.2.val - 1 : ℕ) : ℝ) + 1 = (ij.2.val : ℝ) := by exact_mod_cast (by omega :
      ij.2.val - 1 + 1 = ij.2.val)
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hij)),
      by simp [smidQPt, firstCoord_pt2]; linarith, by simp [smidQPt, firstCoord_pt2]; linarith⟩
  have hpq_ne : smidPPt m ij ≠ smidQPt m ij := fun h ↦ smidXP_ne_XQ hij hij (pt2_inj h).1
  refine ⟨ij.1, ij.2, hij_lt, smidPPt m ij, hp_mem, smidQPt m ij, hq_mem, hpq_ne, rfl, ?_⟩
  intro u hu v hv huv hne_sym
  rcases (mem_slabPoints (by omega)).mp hu with ⟨huS, hu1, hu2⟩
  rcases (mem_slabPoints (by omega)).mp hv with ⟨hvS, hv1, hv2⟩
  obtain ⟨ru, hru1, hru2, hru_cls⟩ := hS_lvl u huS
  obtain ⟨rv, hrv1, hrv2, hrv_cls⟩ := hS_lvl v hvS
  have hdist_eq : dist (smidPPt m ij) (smidQPt m ij) = smidDval m ij := smid_dist_pq hij
  have hD_lt : smidDval m ij < smidDmax m := by
    have hr : smidRank m ij.1.val ij.2.val < K :=
      smidRank_lt_choose hij_lt (Nat.le_of_lt_succ ij.2.isLt)
    have hrR : (smidRank m ij.1.val ij.2.val : ℝ) < (K : ℝ) := by exact_mod_cast hr
    dsimp [smidDval, smidDmax, K]; linarith
  by_cases hreq : ru = rv
  · subst hreq
    rcases hru_cls with ⟨ab, hab, hru_eq, hu_pq⟩ | hruK
    · rcases hrv_cls with ⟨cd, hcd, hrv_eq, hv_pq⟩ | hrvK
      · have hab_eq : ab = cd := by
          have hab' := Finset.mem_filter.mp hab
          have hcd' := Finset.mem_filter.mp hcd
          have ⟨h1, h2⟩ := smidRank_inj hab'.2 (Nat.le_of_lt_succ ab.2.isLt)
            hcd'.2 (Nat.le_of_lt_succ cd.2.isLt) (hru_eq.symm.trans hrv_eq)
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [← hab_eq] at hv_pq
        have huv_cases : (u = smidPPt m ab ∧ v = smidQPt m ab) ∨
            (u = smidQPt m ab ∧ v = smidPPt m ab) := by
          rcases hu_pq with hu_p | hu_q <;> rcases hv_pq with hv_p | hv_q
          · exact absurd (hu_p.trans hv_p.symm) huv
          · exact Or.inl ⟨hu_p, hv_q⟩
          · exact Or.inr ⟨hu_q, hv_p⟩
          · exact absurd (hu_q.trans hv_q.symm) huv
        have hab_ne : ab ≠ ij := by
          intro h; apply hne_sym
          rcases huv_cases with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · rw [hu', hv', h]
          · rw [hu', hv', h, Sym2.eq_swap]
        have hdist_uv : dist u v = smidDval m ab := by
          rcases huv_cases with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · rw [hu', hv']; exact smid_dist_pq hab
          · rw [hu', hv', dist_comm]; exact smid_dist_pq hab
        have hab_in_x : (ij.1.val : ℝ) ≤ smidXP m ab ∧ smidXQ m ab ≤ (ij.2.val : ℝ) := by
          rcases huv_cases with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
          · rw [hu'] at hu1; rw [hv'] at hv2
            exact ⟨by simpa [smidPPt, firstCoord_pt2] using hu1,
              by simpa [smidQPt, firstCoord_pt2] using hv2⟩
          · rw [hv'] at hv1; rw [hu'] at hu2
            exact ⟨by simpa [smidPPt, firstCoord_pt2] using hv1,
              by simpa [smidQPt, firstCoord_pt2] using hu2⟩
        have hab_xpB := smidXP_bounds hab
        have hab_xqB := smidXQ_bounds hab
        have h1 : ij.1.val ≤ ab.1.val := by
          by_contra hlt
          have hlt' : ab.1.val + 1 ≤ ij.1.val := by omega
          have hR : (ab.1.val : ℝ) + 1 ≤ (ij.1.val : ℝ) := by exact_mod_cast hlt'
          linarith
        have h2 : ab.2.val ≤ ij.2.val := by
          by_contra hlt
          have hlt' : ij.2.val ≤ ab.2.val - 1 := by omega
          have hR : (ij.2.val : ℝ) ≤ ((ab.2.val - 1 : ℕ) : ℝ) := by exact_mod_cast hlt'
          linarith
        have hab_lt : ab.1.val < ab.2.val := (Finset.mem_filter.mp hab).2
        have hspan : ab.2.val - ab.1.val < ij.2.val - ij.1.val := by
          by_contra hge
          have heq1 : ab.1.val = ij.1.val := by omega
          have heq2 : ab.2.val = ij.2.val := by omega
          exact hab_ne (Prod.ext (Fin.ext heq1) (Fin.ext heq2))
        have hrlt : smidRank m ij.1.val ij.2.val < smidRank m ab.1.val ab.2.val :=
          smidRank_strict_span hij_lt (Nat.le_of_lt_succ ij.2.isLt)
            hab_lt (Nat.le_of_lt_succ ab.2.isLt) hspan
        have hrltR : (smidRank m ij.1.val ij.2.val : ℝ) <
            (smidRank m ab.1.val ab.2.val : ℝ) := by exact_mod_cast hrlt
        rw [hdist_eq, hdist_uv]; dsimp [smidDval]; linarith
      · have hr : smidRank m ab.1.val ab.2.val < K :=
          smidRank_lt_choose (Finset.mem_filter.mp hab).2 (Nat.le_of_lt_succ ab.2.isLt)
        omega
    · exfalso
      have hfiller : ∀ z ∈ smidS n m, (K : ℝ) * smidH m + smidDmax m < z 1 →
          ∃ ut ∈ smidF n m, z = smidFPt n m ut.1 ut.2 ∧
            z 1 = (((K + 1 + ut.1.val * n + ut.2 : ℕ) : ℝ) * smidH m) := by
        intro z hz hbig
        simp only [smidS, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩) | ⟨ut, hut, rfl⟩
        · have hr : smidRank m ab.1.val ab.2.val < K :=
            smidRank_lt_choose (Finset.mem_filter.mp hab).2 (Nat.le_of_lt_succ ab.2.isLt)
          have hrR : (smidRank m ab.1.val ab.2.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hr
          simp only [smidPPt, pt2_one, smidYP] at hbig
          nlinarith
        · have hr : smidRank m ab.1.val ab.2.val < K :=
            smidRank_lt_choose (Finset.mem_filter.mp hab).2 (Nat.le_of_lt_succ ab.2.isLt)
          have hrR : (smidRank m ab.1.val ab.2.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hr
          have hyq := smidYQ_bounds hab
          simp only [smidQPt, pt2_one] at hbig
          dsimp [smidYP] at hyq
          nlinarith
        · exact ⟨ut, hut, rfl, by simp [smidFPt, K]⟩
      have hruR : (K : ℝ) + 1 ≤ (ru : ℝ) := by exact_mod_cast hruK
      have huBig : (K : ℝ) * smidH m + smidDmax m < u 1 := by nlinarith
      have hvBig : (K : ℝ) * smidH m + smidDmax m < v 1 := by nlinarith
      obtain ⟨⟨u₁, t₁⟩, hut1, rfl, hu1y⟩ := hfiller u huS huBig
      obtain ⟨⟨u₂, t₂⟩, hut2, rfl, hv1y⟩ := hfiller v hvS hvBig
      have ht1_lt : t₁ < n := by
        simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range, Prod.mk.injEq] at hut1
        rcases hut1 with ⟨u₁', t', ht', hu₁', ht''⟩
        subst hu₁'; subst ht''
        have hble : blockSize n m u₁'.val ≤ n := by
          have hsum : blockSize n m u₁'.val ≤ ∑ k ∈ Finset.range m, blockSize n m k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr u₁'.isLt)
          rw [sum_blockSize, Nat.mul_div_right n (by omega)] at hsum
          exact hsum
        omega
      have ht2_lt : t₂ < n := by
        simp only [smidF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range, Prod.mk.injEq] at hut2
        rcases hut2 with ⟨u₂', t', ht', hu₂', ht''⟩
        subst hu₂'; subst ht''
        have hble : blockSize n m u₂'.val ≤ n := by
          have hsum : blockSize n m u₂'.val ≤ ∑ k ∈ Finset.range m, blockSize n m k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr u₂'.isLt)
          rw [sum_blockSize, Nat.mul_div_right n (by omega)] at hsum
          exact hsum
        omega
      have hidx1 : K + 1 + u₁.val * n + t₁ = ru := by
        rw [hu1y] at hru1 hru2
        have h1 : (ru : ℝ) ≤ (K + 1 + u₁.val * n + t₁ : ℕ) := by nlinarith
        have h2 : ((K + 1 + u₁.val * n + t₁ : ℕ) : ℝ) < (ru : ℝ) + 1 := by nlinarith
        have h1N : ru ≤ K + 1 + u₁.val * n + t₁ := by exact_mod_cast h1
        have h2N : K + 1 + u₁.val * n + t₁ < ru + 1 := by exact_mod_cast h2
        omega
      have hidx2 : K + 1 + u₂.val * n + t₂ = ru := by
        rw [hv1y] at hrv1 hrv2
        have h1 : (ru : ℝ) ≤ (K + 1 + u₂.val * n + t₂ : ℕ) := by nlinarith
        have h2 : ((K + 1 + u₂.val * n + t₂ : ℕ) : ℝ) < (ru : ℝ) + 1 := by nlinarith
        have h1N : ru ≤ K + 1 + u₂.val * n + t₂ := by exact_mod_cast h1
        have h2N : K + 1 + u₂.val * n + t₂ < ru + 1 := by exact_mod_cast h2
        omega
      have hu12 : u₁.val * n + t₁ = u₂.val * n + t₂ := by omega
      have hn_pos : 0 < n := by omega
      have hq1 : (u₁.val * n + t₁) / n = u₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt ht1_lt, add_zero]
      have hq2 : (u₂.val * n + t₂) / n = u₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt ht2_lt, add_zero]
      have huEq : u₁ = u₂ := Fin.ext (by rw [← hq1, ← hq2, hu12])
      subst huEq
      have htEq : t₁ = t₂ := by omega
      subst htEq
      exact huv rfl
  · have hgt := hy_sep u v ru rv hreq hru1 hru2 hrv1 hrv2
    linarith

/-- **Theorem `thm:smid-set`** (`main.tex:513-569`):
For all positive integers `n` and `m` with `n ≥ m * (m + 1)`, `f_2(n, m) = C(m + 1, 2)`. -/
theorem theorem_smid_set {n m : ℕ} (hm : 1 ≤ m) (hnm : m * (m + 1) ≤ n) :
    maxClosestPairs 2 (by omega) n m = (m + 1).choose 2 := by
  classical
  refine le_antisymm (maxClosestPairs_le_choose 2 (by omega) n m) ?_
  have hS_dfc := smidS_distinctFirstCoord (n := n) hm
  obtain ⟨hS_card, ha_part⟩ := smidS_slab_partition hm hnm
  let W : Finset (Sym2 (Point 2)) := (smidI m).image fun ij ↦ s(smidPPt m ij, smidQPt m ij)
  have hW_card : W.card = (m + 1).choose 2 := by
    rw [Finset.card_image_of_injOn, smidI_card]
    intro a₁ ha₁ a₂ ha₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact smidXP_inj ha₁ ha₂ (pt2_inj h1).1
    · exact absurd (pt2_inj h1).1 (smidXP_ne_XQ ha₁ ha₂)
  have hge := exists_generalPosition_card_slabClosestPairs_ge hS_dfc hm ha_part W
    (smidS_unique_closest hm)
  rw [hW_card, hS_card] at hge
  exact hge

end Papers.arxiv_2502_17600
