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

public import Papers.arxiv_2502_17600.LowerBoundsHypercube
public import Papers.arxiv_2502_17600.UpperBounds

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-`m` Hypercube Lower Bound and Main Theorem 1 (`arXiv:2502.17600`, Sections 1 & 3)

This module proves **Theorem `prop:toth-set`** (`theorem_toth_set`, `main.tex:722-913`) and
combines all upper and lower bounds into **Theorem `thm-main1`** (`theorem_main1`,
`main.tex:264-274`).
-/

public section

namespace Papers.arxiv_2502_17600

private theorem abs_sub_one_le_dist_two (p q : Point 2) : |p 1 - q 1| ≤ dist p q := by
  have hp : p = pt2 (p 0) (p 1) := by ext c; fin_cases c <;> simp
  have hq : q = pt2 (q 0) (q 1) := by ext c; fin_cases c <;> simp
  conv_rhs => rw [hp, hq]
  exact dist_pt2_ge_abs_y (p 0) (p 1) (q 0) (q 1)

/-! ### Construction helpers for Theorem `prop:toth-set` -/

private def tothG (n m : ℕ) : ℕ := n / m

private def tothKg (m g : ℕ) : ℕ := Nat.log 2 (m / (2 * g - 1))

private noncomputable def tothΔ (m : ℕ) : ℝ :=
  1 + (2 * (m : ℝ) + 2) * (8 : ℝ) ^ m

private noncomputable def tothEps (n m g : ℕ) : ℝ :=
  (g : ℝ) / (2 * ((tothG n m : ℝ) + 1))

private def tothCopyIdx (g i : ℕ) : ℕ := (g - 1) ^ 2 + (i - 1)

private noncomputable def tothVecG (m g : ℕ) (j : Fin (tothKg m g)) : Point 2 :=
  hcVec m ((2 * g - 1) * 2 ^ j.val)

private def tothXInt (m g i : ℕ) (β : Fin (tothKg m g) → Bool) : ℕ :=
  i + (2 * g - 1) * ∑ j : Fin (tothKg m g), if β j then 2 ^ j.val else 0

private noncomputable def tothSPt (n m g i : ℕ) (β : Fin (tothKg m g) → Bool) : Point 2 :=
  hcSum (tothVecG m g) β +
    pt2 ((i : ℝ) + tothEps n m g) (2 * (tothCopyIdx g i : ℝ) * tothΔ m)

private noncomputable def tothSgi (n m g i : ℕ) : Finset (Point 2) := by
  classical
  exact Finset.univ.image (tothSPt n m g i)

private noncomputable def tothS' (n m : ℕ) : Finset (Point 2) := by
  classical
  exact (Finset.Icc 1 (tothG n m)).biUnion fun g ↦
    (Finset.Icc 1 (2 * g - 1)).biUnion fun i ↦ tothSgi n m g i

private noncomputable def tothA (m : ℕ) (r : Fin (m + 1)) : ℝ := ((r.val + 1 : ℕ) : ℝ)

private noncomputable def tothExtra (n m : ℕ) (u : Fin m) : ℕ :=
  blockSize n m u.val -
    (slabPointsOpen (by omega : 0 < 2) (tothS' n m)
      (tothA m u.castSucc) (tothA m u.succ)).card

private noncomputable def tothFPt (n m : ℕ) (u : Fin m) (t : ℕ) : Point 2 :=
  pt2 (((u.val + 1 : ℕ) : ℝ) + 1 / 2 + ((t : ℝ) + 1) / (2 * ((n : ℝ) + 2)))
    ((2 * ((tothG n m : ℝ) ^ 2) + 2 +
      2 * (((u.val * (n + 1) + t : ℕ) : ℝ))) * tothΔ m)

private noncomputable def tothF (n m : ℕ) : Finset (Fin m × ℕ) :=
  Finset.univ.biUnion fun u : Fin m ↦
    (Finset.range (tothExtra n m u)).image fun t ↦ (u, t)

private noncomputable def tothS (n m : ℕ) : Finset (Point 2) := by
  classical
  exact tothS' n m ∪ (tothF n m).image fun ut ↦ tothFPt n m ut.1 ut.2

private noncomputable def tothWgi (n m g i : ℕ) : Finset (Sym2 (Point 2)) := by
  classical
  exact ((Finset.univ : Finset (Fin (tothKg m g) × (Fin (tothKg m g) → Bool))).filter
    fun tb ↦ tb.2 tb.1 = false).image fun tb ↦
      s(tothSPt n m g i tb.2, tothSPt n m g i (Function.update tb.2 tb.1 true))

private noncomputable def tothW (n m : ℕ) : Finset (Sym2 (Point 2)) := by
  classical
  exact (Finset.Icc 1 (tothG n m)).biUnion fun g ↦
    (Finset.Icc 1 (2 * g - 1)).biUnion fun i ↦ tothWgi n m g i

private theorem tothΔ_pos (m : ℕ) : 0 < tothΔ m := by
  unfold tothΔ; positivity

private theorem tothA_strictMono (m : ℕ) : StrictMono (tothA m) := fun _ _ hij ↦ by
  unfold tothA; exact Nat.cast_lt.mpr (by omega)

private theorem tothKg_ge2 {n m g : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m)
    (hg1 : 1 ≤ g) (hgG : g ≤ tothG n m) : 2 ≤ tothKg m g := by
  have hGm : tothG n m * m ≤ n := Nat.div_mul_le_self n m
  have h9G : 9 * tothG n m < m := by nlinarith
  have h9g : 9 * (2 * g - 1) < 2 * m := by omega
  have hdiv4 : 4 ≤ m / (2 * g - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hdiv4

private theorem tothKg_bound {n m g : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m)
    (hg1 : 1 ≤ g) (hgG : g ≤ tothG n m) : (2 * g - 1) * 2 ^ tothKg m g ≤ m := by
  have hGm : tothG n m * m ≤ n := Nat.div_mul_le_self n m
  have h9G : 9 * tothG n m < m := by nlinarith
  have hdiv_pos : 1 ≤ m / (2 * g - 1) := Nat.div_pos (by omega) (by omega)
  have h1 : 2 ^ tothKg m g ≤ m / (2 * g - 1) := Nat.pow_log_le_self 2 (by omega)
  exact le_trans (Nat.mul_le_mul_left (2 * g - 1) h1) (Nat.mul_div_le m (2 * g - 1))

private theorem tothEps_bounds {n m g : ℕ} (hg1 : 1 ≤ g) (hgG : g ≤ tothG n m) :
    0 < tothEps n m g ∧ tothEps n m g < 1 / 2 := by
  have h1 : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (g : ℝ) < (tothG n m : ℝ) + 1 := by exact_mod_cast (by omega : g < tothG n m + 1)
  unfold tothEps
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem tothEps_inj {n m g₁ g₂ : ℕ} (heq : tothEps n m g₁ = tothEps n m g₂) :
    g₁ = g₂ := by
  unfold tothEps at heq
  have hR : (g₁ : ℝ) = (g₂ : ℝ) :=
    (div_left_inj₀ (by positivity : 2 * ((tothG n m : ℝ) + 1) ≠ 0)).mp heq
  exact_mod_cast hR

private theorem tothCopyIdx_lt {G g i : ℕ} (hg1 : 1 ≤ g) (hgG : g ≤ G)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * g - 1) : tothCopyIdx g i < G ^ 2 := by
  unfold tothCopyIdx
  have h1 : (g - 1) ^ 2 + (2 * g - 1) = g ^ 2 := by
    zify [hg1, show 1 ≤ 2 * g by omega]; ring
  have h2 : g ^ 2 ≤ G ^ 2 := Nat.pow_le_pow_left hgG 2
  omega

private theorem tothCopyIdx_inj {g₁ i₁ g₂ i₂ : ℕ}
    (hg1 : 1 ≤ g₁) (hi1a : 1 ≤ i₁) (hi1b : i₁ ≤ 2 * g₁ - 1)
    (hg2 : 1 ≤ g₂) (hi2a : 1 ≤ i₂) (hi2b : i₂ ≤ 2 * g₂ - 1)
    (heq : tothCopyIdx g₁ i₁ = tothCopyIdx g₂ i₂) : g₁ = g₂ ∧ i₁ = i₂ := by
  unfold tothCopyIdx at heq
  have hg : g₁ = g₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (g₁ - 1) ^ 2 + (2 * g₁ - 1) = g₁ ^ 2 := by
        zify [hg1, show 1 ≤ 2 * g₁ by omega]; ring
      have h2 : g₁ ^ 2 ≤ (g₂ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · have h1 : (g₂ - 1) ^ 2 + (2 * g₂ - 1) = g₂ ^ 2 := by
        zify [hg2, show 1 ≤ 2 * g₂ by omega]; ring
      have h2 : g₂ ^ 2 ≤ (g₁ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  subst hg
  exact ⟨rfl, by omega⟩

private theorem tothSPt_x (n m g i : ℕ) (β : Fin (tothKg m g) → Bool) :
    (tothSPt n m g i β) 0 = (tothXInt m g i β : ℝ) + tothEps n m g := by
  simp only [tothSPt, PiLp.add_apply, hcSum_zero, pt2_zero, tothXInt, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sum, Finset.mul_sum]
  have hsum : (∑ j : Fin (tothKg m g), if β j then (tothVecG m g j) 0 else 0) =
      ∑ j : Fin (tothKg m g),
        (↑(2 * g - 1) : ℝ) * ((if β j then 2 ^ j.val else 0 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases β j <;> simp [tothVecG]
  rw [hsum]; ring

private theorem tothSPt_y {n m g : ℕ} (i : ℕ) (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m)
    (hg1 : 1 ≤ g) (hgG : g ≤ tothG n m) (β : Fin (tothKg m g) → Bool) :
    2 * (tothCopyIdx g i : ℝ) * tothΔ m ≤ (tothSPt n m g i β) 1 ∧
    (tothSPt n m g i β) 1 < 2 * (tothCopyIdx g i : ℝ) * tothΔ m + tothΔ m := by
  simp only [tothSPt, PiLp.add_apply, hcSum_one, pt2_one]
  have hge0 : 0 ≤ ∑ j : Fin (tothKg m g), if β j then (tothVecG m g j) 1 else 0 :=
    Finset.sum_nonneg fun j _ ↦ by
      cases β j
      · simp
      · simp only [↓reduceIte, tothVecG, hcVec_one]; positivity
  have hltΔ : (∑ j : Fin (tothKg m g), if β j then (tothVecG m g j) 1 else 0) < tothΔ m := by
    have hvecX : ∀ j : Fin (tothKg m g), (2 * g - 1) * 2 ^ j.val ≤ m := fun j ↦
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_of_lt j.isLt)))
        (tothKg_bound h9 hm hg1 hgG)
    have hle : ∑ j : Fin (tothKg m g), (if β j then (tothVecG m g j) 1 else 0) ≤
        ∑ j : Fin (tothKg m g), ((m : ℝ) + 1) * (8 : ℝ) ^ (m - (2 * g - 1) * 2 ^ j.val) :=
      Finset.sum_le_sum fun j _ ↦ by
        cases β j
        · simp only [Bool.false_eq_true, ↓reduceIte]; positivity
        · simp only [↓reduceIte, tothVecG, hcVec_one, le_refl]
    have hsub_inj : Set.InjOn
        (fun j : Fin (tothKg m g) ↦ m - (2 * g - 1) * 2 ^ j.val) Set.univ := by
      intro a _ b _ heq
      have ha := hvecX a; have hb := hvecX b
      have hmul : (2 * g - 1) * 2 ^ a.val = (2 * g - 1) * 2 ^ b.val := by
        dsimp only at heq; omega
      exact Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2)
        (Nat.mul_left_cancel (by omega) hmul))
    have hsub_range : (Finset.univ.image fun j : Fin (tothKg m g) ↦
        m - (2 * g - 1) * 2 ^ j.val) ⊆ Finset.range m := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      have hpos : 1 ≤ (2 * g - 1) * 2 ^ j.val :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by norm_num))
      have hle' := hvecX j
      rw [Finset.mem_range]; omega
    have hsum_le : ∑ j : Fin (tothKg m g),
        (8 : ℝ) ^ (m - (2 * g - 1) * 2 ^ j.val) ≤ (8 : ℝ) ^ m := by
      calc _ = ∑ r ∈ Finset.univ.image
                (fun j : Fin (tothKg m g) ↦ m - (2 * g - 1) * 2 ^ j.val), (8 : ℝ) ^ r :=
              (Finset.sum_image (fun a _ b _ h ↦
                hsub_inj (Set.mem_univ a) (Set.mem_univ b) h)).symm
        _ ≤ ∑ r ∈ Finset.range m, (8 : ℝ) ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
        _ = ((8 : ℝ) ^ m - 1) / 7 := by linarith [geom_sum_eight m]
        _ ≤ (8 : ℝ) ^ m := by linarith [show (0 : ℝ) ≤ (8 : ℝ) ^ m by positivity]
    rw [← Finset.mul_sum] at hle
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hpow : (0 : ℝ) ≤ (8 : ℝ) ^ m := by positivity
    unfold tothΔ; nlinarith
  constructor <;> linarith

private theorem tothXInt_bounds {n m g i : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m)
    (hg1 : 1 ≤ g) (hgG : g ≤ tothG n m) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * g - 1)
    (β : Fin (tothKg m g) → Bool) :
    1 ≤ tothXInt m g i β ∧ tothXInt m g i β ≤ m := by
  unfold tothXInt
  refine ⟨by omega, ?_⟩
  have hsum_le : (∑ j : Fin (tothKg m g), if β j then 2 ^ j.val else 0) ≤
      2 ^ tothKg m g - 1 := by
    have hle : (∑ j : Fin (tothKg m g), if β j then 2 ^ j.val else 0) ≤
        ∑ j : Fin (tothKg m g), 2 ^ j.val :=
      Finset.sum_le_sum fun j _ ↦ by cases β j <;> simp
    have hsum : ∑ j : Fin (tothKg m g), 2 ^ j.val = 2 ^ tothKg m g - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j) (tothKg m g)]
      have hR : (∑ j ∈ Finset.range (tothKg m g), (2 : ℝ) ^ j) =
          (2 : ℝ) ^ tothKg m g - 1 := by
        simpa using geom_sum_two_Ico (Nat.zero_le (tothKg m g))
      have h1 : (∑ j ∈ Finset.range (tothKg m g), 2 ^ j) + 1 = 2 ^ tothKg m g := by
        have hR' : ((∑ j ∈ Finset.range (tothKg m g), 2 ^ j : ℕ) : ℝ) + 1 =
            ((2 ^ tothKg m g : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hR'
      omega
    omega
  have hpos : 1 ≤ 2 ^ tothKg m g := Nat.one_le_pow _ _ (by norm_num)
  have hbd := tothKg_bound h9 hm hg1 hgG
  have hmul : (2 * g - 1) * (2 ^ tothKg m g - 1) + (2 * g - 1) =
      (2 * g - 1) * 2 ^ tothKg m g := by zify [hpos]; ring
  nlinarith

private theorem tothXInt_inj_g {m g i₁ i₂ : ℕ} (_hg1 : 1 ≤ g)
    (hi1a : 1 ≤ i₁) (hi1b : i₁ ≤ 2 * g - 1)
    (hi2a : 1 ≤ i₂) (hi2b : i₂ ≤ 2 * g - 1)
    (β₁ β₂ : Fin (tothKg m g) → Bool)
    (heq : tothXInt m g i₁ β₁ = tothXInt m g i₂ β₂) : i₁ = i₂ ∧ β₁ = β₂ := by
  unfold tothXInt at heq
  set q₁ := ∑ j : Fin (tothKg m g), if β₁ j then 2 ^ j.val else 0
  set q₂ := ∑ j : Fin (tothKg m g), if β₂ j then 2 ^ j.val else 0
  have hmod : i₁ - 1 = i₂ - 1 := by
    have h1 : (i₁ - 1) + (2 * g - 1) * q₁ = (i₂ - 1) + (2 * g - 1) * q₂ := by omega
    have hm1 : ((i₁ - 1) + (2 * g - 1) * q₁) % (2 * g - 1) = i₁ - 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hm2 : ((i₂ - 1) + (2 * g - 1) * q₂) % (2 * g - 1) = i₂ - 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← hm1, ← hm2, h1]
  have hi : i₁ = i₂ := by omega
  have hq : q₁ = q₂ := Nat.mul_left_cancel (by omega : 0 < 2 * g - 1) (by omega)
  refine ⟨hi, ?_⟩
  by_contra hne
  obtain ⟨ℓ, hdiff, hmin⟩ := exists_min_diff hne
  have hge := hc_binary_x_diff_ge (c := 1) (by omega) hdiff hmin
  have hsub : (∑ j : Fin (tothKg m g), if β₁ j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) -
      (∑ j : Fin (tothKg m g), if β₂ j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) = 0 := by
    have h1 : (∑ j : Fin (tothKg m g), if β₁ j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) =
        (q₁ : ℝ) := by
      simp only [one_mul, q₁, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases β₁ j <;> simp
    have h2 : (∑ j : Fin (tothKg m g), if β₂ j then ((1 * 2 ^ j.val : ℕ) : ℝ) else 0) =
        (q₂ : ℝ) := by
      simp only [one_mul, q₂, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by cases β₂ j <;> simp
    rw [h1, h2, hq, sub_self]
  rw [hsub, abs_zero] at hge
  have hpos : (0 : ℝ) < ((1 * 2 ^ ℓ.val : ℕ) : ℝ) := by positivity
  linarith

private theorem mem_tothS'_iff {n m : ℕ} {z : Point 2} :
    z ∈ tothS' n m ↔ ∃ g ∈ Finset.Icc 1 (tothG n m), ∃ i ∈ Finset.Icc 1 (2 * g - 1),
      ∃ β : Fin (tothKg m g) → Bool, z = tothSPt n m g i β := by
  classical
  simp only [tothS', tothSgi, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, i, hi, β, rfl⟩; exact ⟨g, hg, i, hi, β, rfl⟩
  · rintro ⟨g, hg, i, hi, β, rfl⟩; exact ⟨g, hg, i, hi, β, rfl⟩

private theorem tothS'_slab_le {n m : ℕ} (u : Fin m) :
    (slabPointsOpen (by omega : 0 < 2) (tothS' n m)
      (tothA m u.castSucc) (tothA m u.succ)).card ≤ blockSize n m u.val := by
  classical
  refine le_trans ?_ (div_le_blockSize (n := n) (m := m) (i := u.val))
  set S'u := slabPointsOpen (by omega : 0 < 2) (tothS' n m)
    (tothA m u.castSucc) (tothA m u.succ)
  let bucket (g : ℕ) : Finset (Point 2) :=
    S'u ∩ (Finset.Icc 1 (2 * g - 1)).biUnion fun i ↦ tothSgi n m g i
  have hsub : S'u ⊆ (Finset.Icc 1 (tothG n m)).biUnion bucket := by
    intro z hz
    have hzS' : z ∈ tothS' n m := ((mem_slabPointsOpen (by omega)).mp hz).1
    rcases mem_tothS'_iff.mp hzS' with ⟨g, hg, i, hi, β, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_inter.mpr ⟨hz, ?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi,
      Finset.mem_image.mpr ⟨β, Finset.mem_univ _, rfl⟩⟩
  have hbucket_le : ∀ g ∈ Finset.Icc 1 (tothG n m), (bucket g).card ≤ 1 := by
    intro g hg
    have hg' := Finset.mem_Icc.mp hg
    have hε := tothEps_bounds (n := n) (m := m) hg'.1 hg'.2
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rcases Finset.mem_inter.mp hz₁ with ⟨hz₁S, hz₁B⟩
    rcases Finset.mem_inter.mp hz₂ with ⟨hz₂S, hz₂B⟩
    rcases Finset.mem_biUnion.mp hz₁B with ⟨i₁, hi₁, hβ₁⟩
    rcases Finset.mem_biUnion.mp hz₂B with ⟨i₂, hi₂, hβ₂⟩
    rcases Finset.mem_image.mp hβ₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp hβ₂ with ⟨β₂, _, rfl⟩
    have hi₁' := Finset.mem_Icc.mp hi₁
    have hi₂' := Finset.mem_Icc.mp hi₂
    have hx_eq : ∀ i (β : Fin (tothKg m g) → Bool),
        tothSPt n m g i β ∈ S'u → tothXInt m g i β = u.val + 1 := by
      intro i β hmem
      rcases (mem_slabPointsOpen (by omega)).mp hmem with ⟨_, h1, h2⟩
      simp only [tothA, Fin.val_castSucc, Fin.val_succ, firstCoord_two, tothSPt_x] at h1 h2
      have hlo : u.val + 1 ≤ tothXInt m g i β := by
        by_contra hlt
        have : (tothXInt m g i β : ℝ) + 1 ≤ ((u.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : tothXInt m g i β + 1 ≤ u.val + 1)
        linarith
      have hhi : tothXInt m g i β ≤ u.val + 1 := by
        by_contra hlt
        have : ((u.val + 2 : ℕ) : ℝ) ≤ (tothXInt m g i β : ℝ) := by
          exact_mod_cast (by omega : u.val + 2 ≤ tothXInt m g i β)
        push_cast at h2 this; linarith
      omega
    have hx1 := hx_eq i₁ β₁ hz₁S
    have hx2 := hx_eq i₂ β₂ hz₂S
    have ⟨hiEq, hβEq⟩ := tothXInt_inj_g hg'.1 hi₁'.1 hi₁'.2 hi₂'.1 hi₂'.2 β₁ β₂ (hx1.trans hx2.symm)
    rw [hiEq, hβEq]
  calc S'u.card
      ≤ ((Finset.Icc 1 (tothG n m)).biUnion bucket).card := Finset.card_le_card hsub
    _ ≤ ∑ g ∈ Finset.Icc 1 (tothG n m), (bucket g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ Finset.Icc 1 (tothG n m), 1 := Finset.sum_le_sum hbucket_le
    _ = tothG n m := by simp [Nat.card_Icc]

private theorem tothS'_dfc (n m : ℕ) :
    DistinctFirstCoord (by omega : 0 < 2) (tothS' n m) := by
  intro z₁ hz₁ z₂ hz₂ hne heq
  rcases mem_tothS'_iff.mp hz₁ with ⟨g₁, hg1, i₁, hi1, β₁, rfl⟩
  rcases mem_tothS'_iff.mp hz₂ with ⟨g₂, hg2, i₂, hi2, β₂, rfl⟩
  have hg1' := Finset.mem_Icc.mp hg1; have hi1' := Finset.mem_Icc.mp hi1
  have hg2' := Finset.mem_Icc.mp hg2; have hi2' := Finset.mem_Icc.mp hi2
  simp only [firstCoord_two, tothSPt_x] at heq
  have hε1 := tothEps_bounds (n := n) (m := m) hg1'.1 hg1'.2
  have hε2 := tothEps_bounds (n := n) (m := m) hg2'.1 hg2'.2
  have hxEq : tothXInt m g₁ i₁ β₁ = tothXInt m g₂ i₂ β₂ := by
    by_contra hne_x
    rcases lt_or_gt_of_ne hne_x with hlt | hgt
    · have : (tothXInt m g₁ i₁ β₁ : ℝ) + 1 ≤ (tothXInt m g₂ i₂ β₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (tothXInt m g₂ i₂ β₂ : ℝ) + 1 ≤ (tothXInt m g₁ i₁ β₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hgEq : g₁ = g₂ := tothEps_inj (n := n) (m := m) (by rw [hxEq] at heq; linarith)
  subst hgEq
  have ⟨hiEq, hβEq⟩ := tothXInt_inj_g hg1'.1 hi1'.1 hi1'.2 hi2'.1 hi2'.2 β₁ β₂ hxEq
  subst hiEq; subst hβEq
  exact hne rfl

private theorem tothExtra_le {n m : ℕ} (hm : 1 ≤ m) (u : Fin m) : tothExtra n m u ≤ n := by
  have hble : blockSize n m u.val ≤ n := by
    have hsum : blockSize n m u.val ≤ ∑ r ∈ Finset.range m, blockSize n m r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr u.isLt)
    rw [sum_blockSize, Nat.mul_div_right n (by omega)] at hsum
    exact hsum
  unfold tothExtra; omega

private theorem tothFPt_x_bounds {n m : ℕ} (hm : 1 ≤ m) {ut : Fin m × ℕ}
    (hut : ut ∈ tothF n m) :
    ((ut.1.val + 1 : ℕ) : ℝ) + 1 / 2 < (tothFPt n m ut.1 ut.2) 0 ∧
    (tothFPt n m ut.1 ut.2) 0 < ((ut.1.val + 2 : ℕ) : ℝ) := by
  rcases ut with ⟨u, t⟩
  simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq] at hut
  rcases hut with ⟨u', t', ht', hu', ht''⟩
  subst hu'; subst ht''
  have ht_lt : t' < n := lt_of_lt_of_le ht' (tothExtra_le hm u')
  have htR : (t' : ℝ) + 1 < (n : ℝ) + 2 := by exact_mod_cast (by omega : t' + 1 < n + 2)
  have h1 : 0 < ((t' : ℝ) + 1) / (2 * ((n : ℝ) + 2)) := by positivity
  have h2 : ((t' : ℝ) + 1) / (2 * ((n : ℝ) + 2)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
  simp only [tothFPt, pt2_zero]; push_cast; constructor <;> linarith

private theorem tothFPt_x_ne_S' {n m : ℕ} (hm : 1 ≤ m) {ut : Fin m × ℕ} (hut : ut ∈ tothF n m)
    {z : Point 2} (hz : z ∈ tothS' n m) : (tothFPt n m ut.1 ut.2) 0 ≠ z 0 := by
  rcases ut with ⟨u, t⟩
  intro heq
  have hfB := tothFPt_x_bounds hm hut
  rcases mem_tothS'_iff.mp hz with ⟨g, hg, i, hi, β, rfl⟩
  have hg' := Finset.mem_Icc.mp hg
  have hε := tothEps_bounds (n := n) (m := m) hg'.1 hg'.2
  rw [tothSPt_x] at heq
  rcases lt_trichotomy (u.val + 1) (tothXInt m g i β) with hlt | hEq | hgt
  · have : ((u.val + 2 : ℕ) : ℝ) ≤ (tothXInt m g i β : ℝ) := by exact_mod_cast hlt
    linarith
  · rw [← hEq] at heq; linarith
  · have : (tothXInt m g i β : ℝ) + 1 ≤ ((u.val + 1 : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith

private theorem tothFPt_x_inj {n m : ℕ} (hm : 1 ≤ m) {a₁ a₂ : Fin m × ℕ}
    (h₁ : a₁ ∈ tothF n m) (h₂ : a₂ ∈ tothF n m)
    (heq : (tothFPt n m a₁.1 a₁.2) 0 = (tothFPt n m a₂.1 a₂.2) 0) : a₁ = a₂ := by
  rcases a₁ with ⟨u₁, t₁⟩; rcases a₂ with ⟨u₂, t₂⟩
  have hb1 := tothFPt_x_bounds hm h₁
  have hb2 := tothFPt_x_bounds hm h₂
  have hu : u₁ = u₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : u₁.val < u₂.val := Fin.lt_def.mp hlt
      have : ((u₁.val + 2 : ℕ) : ℝ) ≤ ((u₂.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : u₁.val + 2 ≤ u₂.val + 1)
      linarith
    · have hgt' : u₂.val < u₁.val := Fin.lt_def.mp hgt
      have : ((u₂.val + 2 : ℕ) : ℝ) ≤ ((u₁.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : u₂.val + 2 ≤ u₁.val + 1)
      linarith
  subst hu
  simp only [tothFPt, pt2_zero] at heq
  have h1 : ((t₁ : ℝ) + 1) / (2 * ((n : ℝ) + 2)) =
      ((t₂ : ℝ) + 1) / (2 * ((n : ℝ) + 2)) := by linarith
  have h2 := (div_left_inj₀ (by positivity : 2 * ((n : ℝ) + 2) ≠ 0)).mp h1
  exact Prod.ext rfl (by exact_mod_cast (by linarith : (t₁ : ℝ) = (t₂ : ℝ)))

private theorem tothS_dfc {n m : ℕ} (hm : 1 ≤ m) :
    DistinctFirstCoord (by omega : 0 < 2) (tothS n m) := by
  classical
  intro p hp q hq hpq heq
  unfold tothS at hp hq
  rcases Finset.mem_union.mp hp with hp' | hpF <;> rcases Finset.mem_union.mp hq with hq' | hqF
  · exact tothS'_dfc n m p hp' q hq' hpq heq
  · rcases Finset.mem_image.mp hqF with ⟨ut, hut, rfl⟩
    exact tothFPt_x_ne_S' hm hut hp' (by simpa [firstCoord_two] using heq.symm)
  · rcases Finset.mem_image.mp hpF with ⟨ut, hut, rfl⟩
    exact tothFPt_x_ne_S' hm hut hq' (by simpa [firstCoord_two] using heq)
  · rcases Finset.mem_image.mp hpF with ⟨ut₁, hut₁, rfl⟩
    rcases Finset.mem_image.mp hqF with ⟨ut₂, hut₂, rfl⟩
    exact hpq (congrArg (fun x : Fin m × ℕ ↦ tothFPt n m x.1 x.2)
      (tothFPt_x_inj hm hut₁ hut₂ (by simpa [firstCoord_two] using heq)))

private theorem tothS_slab_card {n m : ℕ} (hm : 1 ≤ m) (u : Fin m) :
    (slabPointsOpen (by omega : 0 < 2) (tothS n m)
      (tothA m u.castSucc) (tothA m u.succ)).card = blockSize n m u.val := by
  classical
  set S'u := slabPointsOpen (by omega : 0 < 2) (tothS' n m)
    (tothA m u.castSucc) (tothA m u.succ)
  let PFu : Finset (Point 2) := (Finset.range (tothExtra n m u)).image fun t ↦ tothFPt n m u t
  have hEq : slabPointsOpen (by omega : 0 < 2) (tothS n m)
      (tothA m u.castSucc) (tothA m u.succ) = S'u ∪ PFu := by
    ext z
    simp only [mem_slabPointsOpen, tothS, S'u, PFu, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hzS' | ⟨⟨u', t⟩, hut, rfl⟩, h1, h2⟩
      · exact Or.inl ⟨hzS', h1, h2⟩
      · right
        have hfB := tothFPt_x_bounds hm hut
        dsimp only at hfB
        have h1' : ((u.val + 1 : ℕ) : ℝ) < (tothFPt n m u' t) 0 := by
          simpa [tothA, firstCoord_two] using h1
        have h2' : (tothFPt n m u' t) 0 < ((u.val + 2 : ℕ) : ℝ) := by
          simp only [tothA, Fin.val_succ, firstCoord_two] at h2
          push_cast at h2 ⊢; linarith
        have huEq : u' = u := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : u'.val < u.val := Fin.lt_def.mp hlt
            have : ((u'.val + 2 : ℕ) : ℝ) ≤ ((u.val + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : u'.val + 2 ≤ u.val + 1)
            linarith
          · have hgt' : u.val < u'.val := Fin.lt_def.mp hgt
            have : ((u.val + 2 : ℕ) : ℝ) ≤ ((u'.val + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : u.val + 2 ≤ u'.val + 1)
            linarith
        subst huEq
        simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range, Prod.mk.injEq] at hut
        rcases hut with ⟨u'', t', ht', hu'', ht''⟩
        subst hu''; subst ht''
        exact ⟨t', ht', rfl⟩
    · rintro (⟨hzS', h1, h2⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨Or.inl hzS', h1, h2⟩
      · have hut : (u, t) ∈ tothF n m := by
          simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range]
          exact ⟨u, t, ht, rfl⟩
        have hfB := tothFPt_x_bounds hm hut
        dsimp only at hfB
        refine ⟨Or.inr ⟨(u, t), hut, rfl⟩, ?_, ?_⟩
        · change ((u.val + 1 : ℕ) : ℝ) < (tothFPt n m u t) 0; linarith
        · change (tothFPt n m u t) 0 < ((u.val + 1 + 1 : ℕ) : ℝ)
          push_cast at hfB ⊢; linarith
  rw [hEq]
  have hdisj : Disjoint S'u PFu := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz2 with ⟨t, ht, rfl⟩
    have hut : (u, t) ∈ tothF n m := by
      simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      exact ⟨u, t, Finset.mem_range.mp ht, rfl⟩
    exact tothFPt_x_ne_S' hm hut ((mem_slabPointsOpen (by omega)).mp hz1).1 rfl
  rw [Finset.card_union_of_disjoint hdisj]
  have hcPFu : PFu.card = tothExtra n m u := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : (u, t₁) ∈ tothF n m := by
        simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        exact ⟨u, t₁, Finset.mem_range.mp ht₁, rfl⟩
      have h2 : (u, t₂) ∈ tothF n m := by
        simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        exact ⟨u, t₂, Finset.mem_range.mp ht₂, rfl⟩
      exact congrArg Prod.snd (tothFPt_x_inj hm h1 h2 (congrArg (fun p : Point 2 ↦ p 0) heq))
  have hle := tothS'_slab_le (n := n) u
  rw [hcPFu]; dsimp only [S'u, tothExtra]; omega

private theorem tothS_card_and_part {n m : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m) :
    (tothS n m).card = n ∧ IsSlabPartition (by omega : 0 < 2) (tothS n m) m (tothA m) := by
  classical
  have hcard : (tothS n m).card = n := by
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
        Disjoint (slabPointsOpen (by omega : 0 < 2) (tothS n m)
            (tothA m k₁.castSucc) (tothA m k₁.succ))
          (slabPointsOpen (by omega : 0 < 2) (tothS n m)
            (tothA m k₂.castSucc) (tothA m k₂.succ)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases (mem_slabPointsOpen (by omega)).mp hp₁ with ⟨_, h1l, h1r⟩
      rcases (mem_slabPointsOpen (by omega)).mp hp₂ with ⟨_, h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : tothA m k₁.succ ≤ tothA m k₂.castSucc :=
          (tothA_strictMono m).monotone (by rw [Fin.le_def]; simp; omega)
        linarith
      · have : tothA m k₂.succ ≤ tothA m k₁.castSucc :=
          (tothA_strictMono m).monotone (by rw [Fin.le_def]; simp; omega)
        linarith
    have hunion : Finset.univ.biUnion (fun k : Fin m ↦
        slabPointsOpen (by omega : 0 < 2) (tothS n m)
          (tothA m k.castSucc) (tothA m k.succ)) = tothS n m := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_slabPointsOpen]
      constructor
      · rintro ⟨_, hzS, _, _⟩; exact hzS
      · intro hzS
        unfold tothS at hzS
        rcases Finset.mem_union.mp hzS with hzS' | hzF
        · rcases mem_tothS'_iff.mp hzS' with ⟨g, hg, i, hi, β, rfl⟩
          have hg' := Finset.mem_Icc.mp hg; have hi' := Finset.mem_Icc.mp hi
          have hxb := tothXInt_bounds h9 hm hg'.1 hg'.2 hi'.1 hi'.2 β
          have hε := tothEps_bounds (n := n) (m := m) hg'.1 hg'.2
          refine ⟨⟨tothXInt m g i β - 1, by omega⟩,
            Finset.mem_union_left _ (mem_tothS'_iff.mpr ⟨g, hg, i, hi, β, rfl⟩), ?_, ?_⟩
          · simp only [tothA, Fin.val_castSucc, firstCoord_two, tothSPt_x]
            have : ((tothXInt m g i β - 1 + 1 : ℕ) : ℝ) = (tothXInt m g i β : ℝ) := by
              exact_mod_cast (by omega : tothXInt m g i β - 1 + 1 = tothXInt m g i β)
            linarith
          · simp only [tothA, Fin.val_succ, firstCoord_two, tothSPt_x]
            have : ((tothXInt m g i β - 1 + 1 + 1 : ℕ) : ℝ) = (tothXInt m g i β : ℝ) + 1 := by
              exact_mod_cast (by omega : tothXInt m g i β - 1 + 1 + 1 = tothXInt m g i β + 1)
            linarith
        · rcases Finset.mem_image.mp hzF with ⟨⟨u, t⟩, hut, rfl⟩
          have hfB := tothFPt_x_bounds hm hut
          dsimp only at hfB
          refine ⟨u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hut), ?_, ?_⟩
          · change ((u.val + 1 : ℕ) : ℝ) < (tothFPt n m u t) 0; linarith
          · change (tothFPt n m u t) 0 < ((u.val + 1 + 1 : ℕ) : ℝ)
            push_cast at hfB ⊢; linarith
    rw [← hunion, Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne]
    simp_rw [tothS_slab_card hm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockSize n m k) m, sum_blockSize,
      Nat.mul_div_right n (by omega)]
  exact ⟨hcard, tothA_strictMono m, fun u ↦ by rw [tothS_slab_card hm u, hcard]⟩

private theorem tothDist_diff_block {m : ℕ} {u w : Point 2} {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (h1l : 2 * (k₁ : ℝ) * tothΔ m ≤ u 1) (h1u : u 1 < 2 * (k₁ : ℝ) * tothΔ m + tothΔ m)
    (h2l : 2 * (k₂ : ℝ) * tothΔ m ≤ w 1) (h2u : w 1 < 2 * (k₂ : ℝ) * tothΔ m + tothΔ m) :
    tothΔ m ≤ dist u w := by
  have hΔ := tothΔ_pos m
  have hge : |u 1 - w 1| ≤ dist u w := abs_sub_one_le_dist_two u w
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
    have hdiff : tothΔ m < w 1 - u 1 := by nlinarith
    have habs : w 1 - u 1 ≤ |u 1 - w 1| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
    have hdiff : tothΔ m < u 1 - w 1 := by nlinarith
    have habs : u 1 - w 1 ≤ |u 1 - w 1| := le_abs_self _
    linarith

private theorem tothW_card {n m : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m) :
    (tothW n m).card = ∑ g ∈ Finset.Icc 1 (tothG n m),
      (2 * g - 1) * (tothKg m g * 2 ^ (tothKg m g - 1)) := by
  classical
  have hWgi_card : ∀ g ∈ Finset.Icc 1 (tothG n m), ∀ i ∈ Finset.Icc 1 (2 * g - 1),
      (tothWgi n m g i).card = tothKg m g * 2 ^ (tothKg m g - 1) := by
    intro g hg i hi
    have hg' := Finset.mem_Icc.mp hg; have hi' := Finset.mem_Icc.mp hi
    have hk1 : 1 ≤ tothKg m g := le_trans (by omega) (tothKg_ge2 h9 hm hg'.1 hg'.2)
    have hidx_card : ((Finset.univ :
        Finset (Fin (tothKg m g) × (Fin (tothKg m g) → Bool))).filter
        fun tb ↦ tb.2 tb.1 = false).card = tothKg m g * 2 ^ (tothKg m g - 1) := by
      have hEq : ((Finset.univ :
          Finset (Fin (tothKg m g) × (Fin (tothKg m g) → Bool))).filter
          fun tb ↦ tb.2 tb.1 = false) = Finset.univ.biUnion fun t : Fin (tothKg m g) ↦
          (Finset.univ.filter fun β : Fin (tothKg m g) → Bool ↦ β t = false).image
            fun β ↦ (t, β) := by
        ext ⟨t, β⟩; simp
      rw [hEq, Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
        simp_rw [card_bool_fun_at_false hk1]; simp
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    unfold tothWgi
    rw [Finset.card_image_of_injOn, hidx_card]
    intro ⟨t₁, β₁⟩ h₁ ⟨t₂, β₂⟩ h₂ heq
    have hf1 : β₁ t₁ = false := (Finset.mem_filter.mp h₁).2
    have hf2 : β₂ t₂ = false := (Finset.mem_filter.mp h₂).2
    have hdiff : ∀ (t : Fin (tothKg m g)) (β : Fin (tothKg m g) → Bool), β t = false →
        tothSPt n m g i (Function.update β t true) - tothSPt n m g i β = tothVecG m g t := by
      intro t β hft
      unfold tothSPt
      rw [add_sub_add_right_eq_sub, hcSum_sub_eq, Finset.sum_eq_single t]
      · simp [hft]
      · intro j _ hjt; simp [Function.update_of_ne hjt]
      · intro h; exact absurd (Finset.mem_univ t) h
    have hxlt : ∀ (t : Fin (tothKg m g)) (β : Fin (tothKg m g) → Bool), β t = false →
        (tothSPt n m g i β) 0 < (tothSPt n m g i (Function.update β t true)) 0 := by
      intro t β hft
      have hd := congrArg (fun p : Point 2 ↦ p 0) (hdiff t β hft)
      rw [PiLp.sub_apply,
        show (tothVecG m g t) 0 = (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) by
          simp [tothVecG]] at hd
      have hpos : (0 : ℝ) < (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by omega) (by positivity : 0 < 2 ^ t.val)
      linarith
    have hxlt1 := hxlt t₁ β₁ hf1
    have hxlt2 := hxlt t₂ β₂ hf2
    rw [Sym2.eq_iff] at heq
    have hβ_eq : β₁ = β₂ ∧ Function.update β₁ t₁ true = Function.update β₂ t₂ true := by
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : β₁ = β₂ := by
          have h0 := congrArg (fun p : Point 2 ↦ p 0) ha
          rw [tothSPt_x, tothSPt_x] at h0
          have hN : tothXInt m g i β₁ = tothXInt m g i β₂ := by
            exact_mod_cast (by linarith : (tothXInt m g i β₁ : ℝ) = (tothXInt m g i β₂ : ℝ))
          exact (tothXInt_inj_g hg'.1 hi'.1 hi'.2 hi'.1 hi'.2 β₁ β₂ hN).2
        have h2 : Function.update β₁ t₁ true = Function.update β₂ t₂ true := by
          have h0 := congrArg (fun p : Point 2 ↦ p 0) hb
          rw [tothSPt_x, tothSPt_x] at h0
          have hN : tothXInt m g i (Function.update β₁ t₁ true) =
              tothXInt m g i (Function.update β₂ t₂ true) := by
            exact_mod_cast (by linarith :
              (tothXInt m g i (Function.update β₁ t₁ true) : ℝ) =
              (tothXInt m g i (Function.update β₂ t₂ true) : ℝ))
          exact (tothXInt_inj_g hg'.1 hi'.1 hi'.2 hi'.1 hi'.2 _ _ hN).2
        exact ⟨h1, h2⟩
      · exfalso
        have h0a := congrArg (fun p : Point 2 ↦ p 0) ha
        have h0b := congrArg (fun p : Point 2 ↦ p 0) hb
        linarith
    rcases hβ_eq with ⟨rfl, hupd⟩
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      have hval := congrFun hupd t₁
      simp [Function.update_self, Function.update_of_ne hne, hf1] at hval
    exact Prod.ext ht_eq rfl
  have hW_disj : ∀ g₁ ∈ Finset.Icc 1 (tothG n m), ∀ i₁ ∈ Finset.Icc 1 (2 * g₁ - 1),
      ∀ g₂ ∈ Finset.Icc 1 (tothG n m), ∀ i₂ ∈ Finset.Icc 1 (2 * g₂ - 1),
      (g₁, i₁) ≠ (g₂, i₂) → Disjoint (tothWgi n m g₁ i₁) (tothWgi n m g₂ i₂) := by
    intro g₁ hg1 i₁ hi1 g₂ hg2 i₂ hi2 hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    unfold tothWgi at he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨⟨t₁, β₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨t₂, β₂⟩, _, heq⟩
    have hg1' := Finset.mem_Icc.mp hg1; have hi1' := Finset.mem_Icc.mp hi1
    have hg2' := Finset.mem_Icc.mp hg2; have hi2' := Finset.mem_Icc.mp hi2
    have hidx_ne : tothCopyIdx g₁ i₁ ≠ tothCopyIdx g₂ i₂ := fun h ↦
      hne (by
        have ⟨h1, h2⟩ := tothCopyIdx_inj hg1'.1 hi1'.1 hi1'.2 hg2'.1 hi2'.1 hi2'.2 h
        exact Prod.ext h1 h2)
    have hmem : tothSPt n m g₁ i₁ β₁ ∈
        s(tothSPt n m g₂ i₂ β₂, tothSPt n m g₂ i₂ (Function.update β₂ t₂ true)) := by
      rw [heq]; exact Sym2.mem_mk_left _ _
    rw [Sym2.mem_iff] at hmem
    have hy1 := tothSPt_y i₁ h9 hm hg1'.1 hg1'.2 β₁
    have hΔ := tothΔ_pos m
    rcases hmem with hEq | hEq
    · have hy2 := tothSPt_y i₂ h9 hm hg2'.1 hg2'.2 β₂
      have := tothDist_diff_block hidx_ne hy1.1 hy1.2 hy2.1 hy2.2
      rw [hEq, dist_self] at this; linarith
    · have hy2 := tothSPt_y i₂ h9 hm hg2'.1 hg2'.2 (Function.update β₂ t₂ true)
      have := tothDist_diff_block hidx_ne hy1.1 hy1.2 hy2.1 hy2.2
      rw [hEq, dist_self] at this; linarith
  unfold tothW
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.card_biUnion]
    · calc ∑ i ∈ Finset.Icc 1 (2 * g - 1), (tothWgi n m g i).card
          = ∑ _i ∈ Finset.Icc 1 (2 * g - 1), (tothKg m g * 2 ^ (tothKg m g - 1)) :=
            Finset.sum_congr rfl fun i hi ↦ hWgi_card g hg i hi
        _ = (Finset.Icc 1 (2 * g - 1)).card * (tothKg m g * 2 ^ (tothKg m g - 1)) := by simp
        _ = (2 * g - 1) * (tothKg m g * 2 ^ (tothKg m g - 1)) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel]
    · intro i₁ hi₁ i₂ hi₂ hne
      exact hW_disj g hg i₁ hi₁ g hg i₂ hi₂ (fun h ↦ hne (Prod.mk.inj h).2)
  · intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_biUnion.mp he₁ with ⟨i₁, hi₁, h1⟩
    rcases Finset.mem_biUnion.mp he₂ with ⟨i₂, hi₂, h2⟩
    exact Finset.disjoint_left.mp (hW_disj g₁ hg₁ i₁ hi₁ g₂ hg₂ i₂ hi₂
      (fun h ↦ hne (Prod.mk.inj h).1)) h1 h2

private theorem tothS_block {n m : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m) {z : Point 2}
    (hz : z ∈ tothS n m) :
    ∃ kIdx : ℕ, 2 * (kIdx : ℝ) * tothΔ m ≤ z 1 ∧ z 1 < 2 * (kIdx : ℝ) * tothΔ m + tothΔ m ∧
      ((∃ g ∈ Finset.Icc 1 (tothG n m), ∃ i ∈ Finset.Icc 1 (2 * g - 1),
          ∃ β : Fin (tothKg m g) → Bool, kIdx = tothCopyIdx g i ∧ z = tothSPt n m g i β) ∨
        tothG n m ^ 2 ≤ kIdx) := by
  classical
  have hΔ := tothΔ_pos m
  unfold tothS at hz
  rcases Finset.mem_union.mp hz with hzS' | hzF
  · rcases mem_tothS'_iff.mp hzS' with ⟨g, hg, i, hi, β, rfl⟩
    have hg' := Finset.mem_Icc.mp hg
    have hy := tothSPt_y i h9 hm hg'.1 hg'.2 β
    exact ⟨tothCopyIdx g i, hy.1, hy.2, Or.inl ⟨g, hg, i, hi, β, rfl, rfl⟩⟩
  · rcases Finset.mem_image.mp hzF with ⟨⟨u, t⟩, _, rfl⟩
    refine ⟨tothG n m ^ 2 + 1 + u.val * (n + 1) + t, ?_, ?_, Or.inr (by omega)⟩
    · simp only [tothFPt, pt2_one]; push_cast; ring_nf; exact le_rfl
    · simp only [tothFPt, pt2_one]; push_cast; linarith

private theorem tothS_filler_same_block_eq {n m ku : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m)
    {u w : Point 2} (huS : u ∈ tothS n m) (hwS : w ∈ tothS n m)
    (hkuG : tothG n m ^ 2 ≤ ku)
    (hku1 : 2 * (ku : ℝ) * tothΔ m ≤ u 1) (hku2 : u 1 < 2 * (ku : ℝ) * tothΔ m + tothΔ m)
    (hkw1 : 2 * (ku : ℝ) * tothΔ m ≤ w 1) (hkw2 : w 1 < 2 * (ku : ℝ) * tothΔ m + tothΔ m) :
    u = w := by
  classical
  have hΔ := tothΔ_pos m
  have hfiller : ∀ z ∈ tothS n m, 2 * ((tothG n m : ℝ) ^ 2) * tothΔ m ≤ z 1 →
      ∃ ut ∈ tothF n m, z = tothFPt n m ut.1 ut.2 ∧
        z 1 = (2 * ((tothG n m : ℝ) ^ 2) + 2 +
          2 * (((ut.1.val * (n + 1) + ut.2 : ℕ) : ℝ))) * tothΔ m := by
    intro z hz hbig
    unfold tothS at hz
    rcases Finset.mem_union.mp hz with hzS' | hzF
    · rcases mem_tothS'_iff.mp hzS' with ⟨g', hg', i', hi', β', rfl⟩
      have hg'' := Finset.mem_Icc.mp hg'; have hi'' := Finset.mem_Icc.mp hi'
      have hy := tothSPt_y i' h9 hm hg''.1 hg''.2 β'
      have hlt := tothCopyIdx_lt hg''.1 hg''.2 hi''.1 hi''.2
      have hltR : (tothCopyIdx g' i' : ℝ) + 1 ≤ ((tothG n m : ℝ) ^ 2) := by exact_mod_cast hlt
      nlinarith
    · rcases Finset.mem_image.mp hzF with ⟨ut, hut, rfl⟩
      exact ⟨ut, hut, rfl, by simp [tothFPt]⟩
  have hkuR : ((tothG n m : ℝ) ^ 2) ≤ (ku : ℝ) := by exact_mod_cast hkuG
  obtain ⟨⟨u₁, t₁⟩, hut1, rfl, hu1y⟩ := hfiller u huS (by nlinarith)
  obtain ⟨⟨u₂, t₂⟩, hut2, rfl, hw1y⟩ := hfiller w hwS (by nlinarith)
  have hidx_eq : ∀ (u' : Fin m) (t' : ℕ),
      2 * (ku : ℝ) * tothΔ m ≤ (2 * ((tothG n m : ℝ) ^ 2) + 2 +
        2 * (((u'.val * (n + 1) + t' : ℕ) : ℝ))) * tothΔ m →
      (2 * ((tothG n m : ℝ) ^ 2) + 2 +
        2 * (((u'.val * (n + 1) + t' : ℕ) : ℝ))) * tothΔ m <
        2 * (ku : ℝ) * tothΔ m + tothΔ m →
      tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' = ku := by
    intro u' t' hlo hhi
    have h1 : 2 * (ku : ℝ) ≤ 2 * ((tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' : ℕ) : ℝ) := by
      push_cast at hlo ⊢; nlinarith
    have h2 : 2 * ((tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' : ℕ) : ℝ) <
        2 * (ku : ℝ) + 1 := by
      push_cast at hhi ⊢; nlinarith
    have h1N : ku ≤ tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' := by
      exact_mod_cast (by linarith :
        (ku : ℝ) ≤ ((tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' : ℕ) : ℝ))
    have h2N : tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' < ku + 1 := by
      exact_mod_cast (by linarith :
        ((tothG n m ^ 2 + 1 + u'.val * (n + 1) + t' : ℕ) : ℝ) < (ku : ℝ) + 1)
    omega
  have hidx1 := hidx_eq u₁ t₁ (hu1y ▸ hku1) (hu1y ▸ hku2)
  have hidx2 := hidx_eq u₂ t₂ (hw1y ▸ hkw1) (hw1y ▸ hkw2)
  have ht_lt : ∀ (u' : Fin m) (t' : ℕ), (u', t') ∈ tothF n m → t' < n + 1 := by
    intro u' t' hut'
    simp only [tothF, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq] at hut'
    rcases hut' with ⟨u'', t'', ht'', hu'', ht'''⟩
    subst hu''; subst ht'''
    exact lt_of_lt_of_le ht'' (le_trans (tothExtra_le hm u'') (Nat.le_succ n))
  have ht1 := ht_lt u₁ t₁ hut1
  have ht2 := ht_lt u₂ t₂ hut2
  have hu12 : u₁.val * (n + 1) + t₁ = u₂.val * (n + 1) + t₂ := by omega
  have hq1 : (u₁.val * (n + 1) + t₁) / (n + 1) = u₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt ht1, add_zero]
  have hq2 : (u₂.val * (n + 1) + t₂) / (n + 1) = u₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt ht2, add_zero]
  have huEq : u₁ = u₂ := Fin.ext (by rw [← hq1, ← hq2, hu12])
  subst huEq
  have htEq : t₁ = t₂ := by omega
  subst htEq
  rfl

private theorem tothW_spec {n m : ℕ} (h9 : 9 * n < m ^ 2) (hm : 1 ≤ m) :
    ∀ e ∈ tothW n m, ∃ (iIdx jIdx : Fin (m + 1)), iIdx < jIdx ∧
      ∃ p ∈ slabPoints (by omega : 0 < 2) (tothS n m) (tothA m iIdx) (tothA m jIdx),
      ∃ q ∈ slabPoints (by omega : 0 < 2) (tothS n m) (tothA m iIdx) (tothA m jIdx),
        p ≠ q ∧ e = s(p, q) ∧
        ∀ u ∈ slabPoints (by omega : 0 < 2) (tothS n m) (tothA m iIdx) (tothA m jIdx),
        ∀ w ∈ slabPoints (by omega : 0 < 2) (tothS n m) (tothA m iIdx) (tothA m jIdx),
          u ≠ w → s(u, w) ≠ s(p, q) → dist p q < dist u w := by
  classical
  have hΔ := tothΔ_pos m
  intro e he
  simp only [tothW, tothWgi, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  rcases he with ⟨g, hg, i, hi, ⟨t, β⟩, hβt, rfl⟩
  dsimp only at hβt
  have hg' := Finset.mem_Icc.mp hg; have hi' := Finset.mem_Icc.mp hi
  let γ : Fin (tothKg m g) → Bool := Function.update β t true
  let r : Point 2 := tothSPt n m g i β
  let s : Point 2 := tothSPt n m g i γ
  have hrs_diff : s - r = tothVecG m g t := by
    dsimp [r, s, γ]; unfold tothSPt
    rw [add_sub_add_right_eq_sub, hcSum_sub_eq, Finset.sum_eq_single t]
    · simp [hβt]
    · intro j _ hjt; simp [Function.update_of_ne hjt]
    · intro h; exact absurd (Finset.mem_univ t) h
  have hrs_dist : dist r s = ‖tothVecG m g t‖ := by rw [dist_comm, dist_eq_norm, hrs_diff]
  have hrs_lt_Δ : dist r s < tothΔ m := by
    rw [hrs_dist]
    have h2 : (2 * g - 1) * 2 ^ t.val ≤ m :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_of_lt t.isLt)))
        (tothKg_bound h9 hm hg'.1 hg'.2)
    have hle := norm_hcVec_le h2
    have hpow : (8 : ℝ) ^ (m - (2 * g - 1) * 2 ^ t.val) ≤ (8 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    unfold tothVecG tothΔ; nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity]
  have hrs_x : tothXInt m g i γ = tothXInt m g i β + (2 * g - 1) * 2 ^ t.val := by
    have h0 := congrArg (fun p : Point 2 ↦ p 0) hrs_diff
    rw [PiLp.sub_apply,
      show (tothVecG m g t) 0 = (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) by
        simp [tothVecG]] at h0
    simp only [r, s, tothSPt_x] at h0
    have hR : (tothXInt m g i γ : ℝ) =
        (tothXInt m g i β : ℝ) + (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) := by linarith
    exact_mod_cast hR
  have hxr_b := tothXInt_bounds h9 hm hg'.1 hg'.2 hi'.1 hi'.2 β
  have hxs_b := tothXInt_bounds h9 hm hg'.1 hg'.2 hi'.1 hi'.2 γ
  have hεg := tothEps_bounds (n := n) (m := m) hg'.1 hg'.2
  let iIdx : Fin (m + 1) := ⟨tothXInt m g i β - 1, by omega⟩
  let jIdx : Fin (m + 1) := ⟨tothXInt m g i γ, by omega⟩
  have hgt_pos : 0 < (2 * g - 1) * 2 ^ t.val := Nat.mul_pos (by omega) (by positivity)
  have hij : iIdx < jIdx := by rw [Fin.lt_def]; dsimp [iIdx, jIdx]; omega
  have hai : tothA m iIdx = (tothXInt m g i β : ℝ) := by
    dsimp [tothA, iIdx]; exact_mod_cast (by omega : tothXInt m g i β - 1 + 1 = tothXInt m g i β)
  have haj : tothA m jIdx = (tothXInt m g i γ : ℝ) + 1 := by
    dsimp [tothA, jIdx]; push_cast; ring
  have hrS : r ∈ tothS n m :=
    Finset.mem_union_left _ (mem_tothS'_iff.mpr ⟨g, hg, i, hi, β, rfl⟩)
  have hsS : s ∈ tothS n m :=
    Finset.mem_union_left _ (mem_tothS'_iff.mpr ⟨g, hg, i, hi, γ, rfl⟩)
  have hle_rs : (tothXInt m g i β : ℝ) ≤ (tothXInt m g i γ : ℝ) := by
    exact_mod_cast (by omega : tothXInt m g i β ≤ tothXInt m g i γ)
  have hr_slab : r ∈ slabPoints (by omega : 0 < 2) (tothS n m) (tothA m iIdx) (tothA m jIdx) := by
    rw [mem_slabPoints, hai, haj]
    exact ⟨hrS, by simp only [firstCoord_two, r, tothSPt_x]; linarith,
      by simp only [firstCoord_two, r, tothSPt_x]; linarith⟩
  have hs_slab : s ∈ slabPoints (by omega : 0 < 2) (tothS n m) (tothA m iIdx) (tothA m jIdx) := by
    rw [mem_slabPoints, hai, haj]
    exact ⟨hsS, by simp only [firstCoord_two, s, tothSPt_x]; linarith,
      by simp only [firstCoord_two, s, tothSPt_x]; linarith⟩
  have hrs_ne : r ≠ s := by
    intro h; have h0 := congrArg (fun p : Point 2 ↦ p 0) h
    simp only [r, s, tothSPt_x] at h0
    have hN : tothXInt m g i β = tothXInt m g i γ := by
      exact_mod_cast (by linarith : (tothXInt m g i β : ℝ) = (tothXInt m g i γ : ℝ))
    omega
  refine ⟨iIdx, jIdx, hij, r, hr_slab, s, hs_slab, hrs_ne, rfl, ?_⟩
  intro u hu w hw huw hne_sym
  rcases (mem_slabPoints (by omega)).mp hu with ⟨huS, hu1, hu2⟩
  rcases (mem_slabPoints (by omega)).mp hw with ⟨hwS, hw1, hw2⟩
  obtain ⟨ku, hku1, hku2, hku_cls⟩ := tothS_block h9 hm huS
  obtain ⟨kw, hkw1, hkw2, hkw_cls⟩ := tothS_block h9 hm hwS
  by_cases hkeq : ku = kw
  · subst hkeq
    rcases hku_cls with ⟨g₁, hg1, i₁, hi1, β₁, hku_eq, rfl⟩ | hkuG
    · rcases hkw_cls with ⟨g₂, hg2, i₂, hi2, β₂, hkw_eq, rfl⟩ | hkwG
      · have hg1' := Finset.mem_Icc.mp hg1; have hi1' := Finset.mem_Icc.mp hi1
        have hg2' := Finset.mem_Icc.mp hg2; have hi2' := Finset.mem_Icc.mp hi2
        have ⟨hgg, hii⟩ := tothCopyIdx_inj hg1'.1 hi1'.1 hi1'.2 hg2'.1 hi2'.1 hi2'.2
          (hku_eq.symm.trans hkw_eq)
        subst hgg; subst hii
        have hβne : β₁ ≠ β₂ := fun h ↦ huw (by rw [h])
        obtain ⟨ℓ, hdiff, hmin⟩ := exists_min_diff hβne
        have hvecX1 : ∀ j : Fin (tothKg m g₁), (2 * g₁ - 1) * 2 ^ j.val ≤ m := fun j ↦
          le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_of_lt j.isLt)))
            (tothKg_bound h9 hm hg1'.1 hg1'.2)
        have hdist_uw : (1 / 2 : ℝ) * ‖tothVecG m g₁ ℓ‖ <
            dist (tothSPt n m g₁ i₁ β₁) (tothSPt n m g₁ i₁ β₂) := by
          have h := hc_binary_dist_gt_half (c := 2 * g₁ - 1) (X := m) (by omega) hvecX1 hdiff hmin
          unfold tothSPt tothVecG; simpa [dist_add_right] using h
        have hx_diff := hc_binary_x_diff_ge (c := 2 * g₁ - 1) (by omega) hdiff hmin
        have hε1 := tothEps_bounds (n := n) (m := m) hg1'.1 hg1'.2
        rw [hai] at hu1 hw1
        rw [haj] at hu2 hw2
        simp only [firstCoord_two, tothSPt_x] at hu1 hu2 hw1 hw2
        have hx_in : ∀ b : Fin (tothKg m g₁) → Bool,
            (tothXInt m g i β : ℝ) ≤ (tothXInt m g₁ i₁ b : ℝ) + tothEps n m g₁ →
            (tothXInt m g₁ i₁ b : ℝ) + tothEps n m g₁ ≤ (tothXInt m g i γ : ℝ) + 1 →
            tothXInt m g i β ≤ tothXInt m g₁ i₁ b ∧ tothXInt m g₁ i₁ b ≤ tothXInt m g i γ := by
          intro b hb1 hb2
          constructor
          · by_contra hlt
            have : (tothXInt m g₁ i₁ b : ℝ) + 1 ≤ (tothXInt m g i β : ℝ) := by
              exact_mod_cast (by omega : tothXInt m g₁ i₁ b + 1 ≤ tothXInt m g i β)
            linarith
          · by_contra hlt
            have : (tothXInt m g i γ : ℝ) + 1 ≤ (tothXInt m g₁ i₁ b : ℝ) := by
              exact_mod_cast (by omega : tothXInt m g i γ + 1 ≤ tothXInt m g₁ i₁ b)
            linarith
        have hx1_in := hx_in β₁ hu1 hu2
        have hx2_in := hx_in β₂ hw1 hw2
        have hsum_eq : ∀ b : Fin (tothKg m g₁) → Bool,
            (∑ z : Fin (tothKg m g₁),
              if b z then (((2 * g₁ - 1) * 2 ^ z.val : ℕ) : ℝ) else 0) =
              (tothXInt m g₁ i₁ b : ℝ) - (i₁ : ℝ) := by
          intro b
          have hrew : (∑ z : Fin (tothKg m g₁),
              if b z then (((2 * g₁ - 1) * 2 ^ z.val : ℕ) : ℝ) else 0) =
              ∑ z : Fin (tothKg m g₁),
                ((2 * g₁ - 1 : ℕ) : ℝ) * ((if b z then 2 ^ z.val else 0 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun z _ ↦ by cases b z <;> simp
          rw [hrew]
          simp only [tothXInt, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
          ring
        rw [hsum_eq β₁, hsum_eq β₂, sub_sub_sub_cancel_right] at hx_diff
        have h1 : (tothXInt m g i β : ℝ) ≤ (tothXInt m g₁ i₁ β₁ : ℝ) := by exact_mod_cast hx1_in.1
        have h2 : (tothXInt m g₁ i₁ β₁ : ℝ) ≤ (tothXInt m g i γ : ℝ) := by exact_mod_cast hx1_in.2
        have h3 : (tothXInt m g i β : ℝ) ≤ (tothXInt m g₁ i₁ β₂ : ℝ) := by exact_mod_cast hx2_in.1
        have h4 : (tothXInt m g₁ i₁ β₂ : ℝ) ≤ (tothXInt m g i γ : ℝ) := by exact_mod_cast hx2_in.2
        have h5 : (tothXInt m g i γ : ℝ) = (tothXInt m g i β : ℝ) +
            (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) := by exact_mod_cast hrs_x
        have habs_le : |(tothXInt m g₁ i₁ β₁ : ℝ) - (tothXInt m g₁ i₁ β₂ : ℝ)| ≤
            (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have hx_le_nat : (2 * g₁ - 1) * 2 ^ ℓ.val ≤ (2 * g - 1) * 2 ^ t.val := by
          exact_mod_cast le_trans hx_diff habs_le
        have hx_lt_nat : (2 * g₁ - 1) * 2 ^ ℓ.val < (2 * g - 1) * 2 ^ t.val := by
          refine lt_of_le_of_ne hx_le_nat fun heq ↦ hne_sym ?_
          have ⟨hgEq, _⟩ := odd_mul_pow_two_inj hg1'.1 hg'.1 heq
          subst g₁
          have habs_eq : |(tothXInt m g i₁ β₁ : ℝ) - (tothXInt m g i₁ β₂ : ℝ)| =
              (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) := by
            have hR : (((2 * g - 1) * 2 ^ ℓ.val : ℕ) : ℝ) =
                (((2 * g - 1) * 2 ^ t.val : ℕ) : ℝ) := by exact_mod_cast heq
            linarith
          rcases eq_or_eq_neg_of_abs_eq habs_eq with hpos | hneg
          · have hb1 : tothXInt m g i₁ β₁ = tothXInt m g i γ := by
              exact_mod_cast (by linarith : (tothXInt m g i₁ β₁ : ℝ) = (tothXInt m g i γ : ℝ))
            have hb2 : tothXInt m g i₁ β₂ = tothXInt m g i β := by
              exact_mod_cast (by linarith : (tothXInt m g i₁ β₂ : ℝ) = (tothXInt m g i β : ℝ))
            have ⟨hiEq, hβ1Eq⟩ := tothXInt_inj_g hg'.1 hi1'.1 hi1'.2 hi'.1 hi'.2 β₁ γ hb1
            subst hiEq
            have ⟨_, hβ2Eq⟩ := tothXInt_inj_g hg'.1 hi1'.1 hi1'.2 hi1'.1 hi1'.2 β₂ β hb2
            rw [hβ1Eq, hβ2Eq, Sym2.eq_swap]
          · have hb1 : tothXInt m g i₁ β₁ = tothXInt m g i β := by
              exact_mod_cast (by linarith : (tothXInt m g i₁ β₁ : ℝ) = (tothXInt m g i β : ℝ))
            have hb2 : tothXInt m g i₁ β₂ = tothXInt m g i γ := by
              exact_mod_cast (by linarith : (tothXInt m g i₁ β₂ : ℝ) = (tothXInt m g i γ : ℝ))
            have ⟨hiEq, hβ1Eq⟩ := tothXInt_inj_g hg'.1 hi1'.1 hi1'.2 hi'.1 hi'.2 β₁ β hb1
            subst hiEq
            have ⟨_, hβ2Eq⟩ := tothXInt_inj_g hg'.1 hi1'.1 hi1'.2 hi1'.1 hi1'.2 β₂ γ hb2
            rw [hβ1Eq, hβ2Eq]
        have hnorm_gt : 2 * ‖tothVecG m g t‖ < ‖tothVecG m g₁ ℓ‖ := by
          have h := two_mul_sum_norm_hcVec_lt (X := m) (x := (2 * g₁ - 1) * 2 ^ ℓ.val)
            {(2 * g - 1) * 2 ^ t.val} fun x' hx' ↦ by
            rw [Finset.mem_singleton] at hx'; subst hx'
            exact ⟨hx_lt_nat, le_trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by norm_num) (le_of_lt t.isLt)))
              (tothKg_bound h9 hm hg'.1 hg'.2)⟩
          simpa [tothVecG] using h
        rw [hrs_dist]; linarith
      · have hlt := tothCopyIdx_lt (Finset.mem_Icc.mp hg1).1 (Finset.mem_Icc.mp hg1).2
          (Finset.mem_Icc.mp hi1).1 (Finset.mem_Icc.mp hi1).2
        omega
    · exact absurd (tothS_filler_same_block_eq h9 hm huS hwS hkuG hku1 hku2 hkw1 hkw2) huw
  · have hge := tothDist_diff_block hkeq hku1 hku2 hkw1 hkw2
    linarith

private theorem toth_sum_lower_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hm3 : 3 * Real.sqrt n < (m : ℝ)) (h9 : 9 * n < m ^ 2) :
    (1 / (12 * Real.log 2)) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
      (∑ g ∈ Finset.Icc 1 (tothG n m),
        (2 * g - 1) * (tothKg m g * 2 ^ (tothKg m g - 1)) : ℕ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG_pos : 1 ≤ tothG n m := Nat.div_pos hmn (by omega)
  have hGm_le : tothG n m * m ≤ n := Nat.div_mul_le_self n m
  have hcast : ((∑ g ∈ Finset.Icc 1 (tothG n m),
      (2 * g - 1) * (tothKg m g * 2 ^ (tothKg m g - 1)) : ℕ) : ℝ) =
      ∑ g ∈ Finset.Icc 1 (tothG n m),
        ((2 * g - 1 : ℕ) : ℝ) * ((tothKg m g : ℕ) : ℝ) *
          ((2 ^ (tothKg m g - 1) : ℕ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcast]
  have hterm : ∀ g ∈ Finset.Icc 1 (tothG n m),
      ((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n)) ≤
        ((2 * g - 1 : ℕ) : ℝ) * ((tothKg m g : ℕ) : ℝ) *
          ((2 ^ (tothKg m g - 1) : ℕ) : ℝ) := by
    intro g hg
    have hg' := Finset.mem_Icc.mp hg
    have hkg2 := tothKg_ge2 h9 hm hg'.1 hg'.2
    have hlt_pow : m / (2 * g - 1) < 2 ^ (tothKg m g + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hm_lt : (m : ℝ) < ((2 * g - 1 : ℕ) : ℝ) * ((2 ^ (tothKg m g + 1) : ℕ) : ℝ) := by
      have hdiv : m < (m / (2 * g - 1) + 1) * (2 * g - 1) := by
        have h1 := Nat.div_add_mod m (2 * g - 1)
        have h2 := Nat.mod_lt m (by omega : 0 < 2 * g - 1)
        nlinarith
      have hltN : m < (2 * g - 1) * 2 ^ (tothKg m g + 1) := by nlinarith
      exact_mod_cast hltN
    have h4pow : ((2 ^ (tothKg m g + 1) : ℕ) : ℝ) = 4 * ((2 ^ (tothKg m g - 1) : ℕ) : ℝ) := by
      have : 2 ^ (tothKg m g + 1) = 4 * 2 ^ (tothKg m g - 1) := by
        conv_lhs => rw [show tothKg m g + 1 = (tothKg m g - 1) + 2 by omega, pow_add]
        ring
      exact_mod_cast this
    have hprod_ge : (m : ℝ) / 4 ≤
        ((2 * g - 1 : ℕ) : ℝ) * ((2 ^ (tothKg m g - 1) : ℕ) : ℝ) := by
      rw [h4pow] at hm_lt; linarith
    have h2g_le : ((2 * g - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
      have h2g : 2 * g - 1 ≤ 2 * tothG n m := by omega
      have h1 : (2 * g - 1) * m ≤ 2 * n := by nlinarith
      have h1R : ((2 * g - 1 : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
    have hrat_ge : (m : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ (m : ℝ) / ((2 * g - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < 2 * g - 1))]
      have hmul := mul_le_mul_of_nonneg_left h2g_le (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      have hrew : (m : ℝ) ^ 2 * (2 * (n : ℝ) / (m : ℝ)) = (m : ℝ) * (2 * (n : ℝ)) := by
        field_simp [show (m : ℝ) ≠ 0 by positivity]
      linarith
    have h2pow_gt : (m : ℝ) ^ 2 / (2 * (n : ℝ)) < (2 : ℝ) ^ (tothKg m g + 1 : ℕ) := by
      have h1 : (m : ℝ) / ((2 * g - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (tothKg m g + 1 : ℕ) := by
        rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < 2 * g - 1))]
        push_cast at hm_lt; linarith
      linarith
    have hlog_lt : Real.logb 2 ((m : ℝ) ^ 2 / (2 * (n : ℝ))) < (tothKg m g : ℝ) + 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity),
        show (tothKg m g : ℝ) + 1 = ((tothKg m g + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact h2pow_gt
    have hlog_split : Real.logb 2 ((m : ℝ) ^ 2 / (2 * (n : ℝ))) =
        2 * Real.logb 2 ((m : ℝ) / Real.sqrt n) - 1 := by
      have hsq : ((m : ℝ) / Real.sqrt n) ^ 2 = (m : ℝ) ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hdiv2 : (m : ℝ) ^ 2 / (2 * (n : ℝ)) = ((m : ℝ) / Real.sqrt n) ^ 2 / 2 := by
        rw [hsq]; field_simp [show (n : ℝ) ≠ 0 by positivity]
      rw [hdiv2, Real.logb_div (by positivity) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      simp
    have hlog_gt_3 : 3 < 2 * Real.logb 2 ((m : ℝ) / Real.sqrt n) := by
      have hsq : ((m : ℝ) / Real.sqrt n) ^ 2 = (m : ℝ) ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hgt8 : (8 : ℝ) < ((m : ℝ) / Real.sqrt n) ^ 2 := by
        rw [hsq, lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        have h9R : (9 : ℝ) * (n : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast h9
        linarith
      have hlt : (3 : ℝ) < Real.logb 2 (((m : ℝ) / Real.sqrt n) ^ 2) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        norm_num; exact hgt8
      rw [Real.logb_pow] at hlt
      simpa using hlt
    have hkg_ge_log : (2 / 3 : ℝ) * Real.logb 2 ((m : ℝ) / Real.sqrt n) ≤ (tothKg m g : ℝ) := by
      linarith
    have hlog_pos : 0 ≤ (2 / 3 : ℝ) * Real.logb 2 ((m : ℝ) / Real.sqrt n) := by linarith
    calc ((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n))
        ≤ (((2 * g - 1 : ℕ) : ℝ) * ((2 ^ (tothKg m g - 1) : ℕ) : ℝ)) * (tothKg m g : ℝ) :=
          mul_le_mul hprod_ge hkg_ge_log hlog_pos (by positivity)
      _ = ((2 * g - 1 : ℕ) : ℝ) * ((tothKg m g : ℕ) : ℝ) *
          ((2 ^ (tothKg m g - 1) : ℕ) : ℝ) := by ring
  have hsum_ge : (tothG n m : ℝ) *
      (((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n))) ≤
      ∑ g ∈ Finset.Icc 1 (tothG n m),
        ((2 * g - 1 : ℕ) : ℝ) * ((tothKg m g : ℕ) : ℝ) *
          ((2 ^ (tothKg m g - 1) : ℕ) : ℝ) := by
    calc _ = ∑ _g ∈ Finset.Icc 1 (tothG n m),
            (((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hG_ge : (n : ℝ) / (2 * (m : ℝ)) ≤ (tothG n m : ℝ) := by
    have hdiv := Nat.div_add_mod n m
    have hmod := Nat.mod_lt n (by omega : 0 < m)
    have hleN : n ≤ 2 * tothG n m * m := by unfold tothG at hG_pos ⊢; nlinarith
    have hleR : (n : ℝ) ≤ 2 * (tothG n m : ℝ) * (m : ℝ) := by exact_mod_cast hleN
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 ((m : ℝ) / Real.sqrt n) := by
    unfold Real.logb
    have h1 : 1 ≤ (m : ℝ) / Real.sqrt n := by
      rw [one_le_div (by positivity : 0 < Real.sqrt n)]
      linarith [Real.sqrt_nonneg n]
    exact div_nonneg (Real.log_nonneg h1) (le_of_lt hlog2)
  have h1 : ((n : ℝ) / (2 * (m : ℝ))) *
      (((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n))) ≤
      (tothG n m : ℝ) * (((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n))) :=
    mul_le_mul_of_nonneg_right hG_ge (by positivity)
  have h2 : ((n : ℝ) / (2 * (m : ℝ))) *
      (((m : ℝ) / 4) * ((2 / 3) * Real.logb 2 ((m : ℝ) / Real.sqrt n))) =
      (1 / (12 * Real.log 2)) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by
    unfold Real.logb
    field_simp [show (m : ℝ) ≠ 0 by positivity, ne_of_gt hlog2]
    ring
  linarith

/-! ### Theorem `prop:toth-set`: `f_2(n, m) = Ω(n log(m / √n))` for `3√n < m ≤ n` -/

/-- **Theorem `prop:toth-set`** (`main.tex:722-913`):
For all positive integers `n` and `m` with `3 * √n < m ≤ n`,
`(1 / (12 * log 2)) * n * log(m / √n) ≤ f_2(n, m)` (hence `f_2(n, m) = Ω(n log(m / √n))`). -/
theorem theorem_toth_set :
    ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ≤ n → 3 * Real.sqrt n < (m : ℝ) →
      c * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
        (maxClosestPairs 2 (by omega) n m : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (12 * Real.log 2), by positivity, fun n m hn hm hmn hm3 ↦ ?_⟩
  have h9n_lt_m2 : 9 * n < m ^ 2 := by
    have h1 : (3 * Real.sqrt n) ^ 2 < (m : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hm3 (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
    have h2 : ((9 * n : ℕ) : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  obtain ⟨hcard, hpart⟩ := tothS_card_and_part h9n_lt_m2 hm
  have hge := exists_generalPosition_card_slabClosestPairs_ge
    (tothS_dfc hm) hm hpart (tothW n m) (tothW_spec h9n_lt_m2 hm)
  rw [tothW_card h9n_lt_m2 hm, hcard] at hge
  have hgeR : ((∑ g ∈ Finset.Icc 1 (tothG n m),
      (2 * g - 1) * (tothKg m g * 2 ^ (tothKg m g - 1)) : ℕ) : ℝ) ≤
      (maxClosestPairs 2 (by omega) n m : ℝ) := by exact_mod_cast hge
  exact le_trans (toth_sum_lower_bound hn hm hmn hm3 h9n_lt_m2) hgeR

/-! ### Main Theorem 1 (`thm-main1`, `main.tex:264-274`) -/

/-- **Theorem `thm-main1`** (`main.tex:264-274`):
Let `d ≥ 2` be a constant. For integers `1 ≤ m ≤ n`:
1. If `m = O(√n)` (for any `C > 0`, `m ≤ C * √n`), then `f_d(n, m) = Θ(m^2)` (for `n ≥ 2`).
2. If `m = ω(√n)` (for any threshold `c₀ > 1`, `c₀ * √n ≤ m`), then
   `f_d(n, m) = Θ(n log(m / √n))`.
3. In particular, if `m = n` (`n ≥ 4`), then `f_d(n, n) = Θ(n log n)`. -/
theorem theorem_main1 {d : ℕ} (hd : 2 ≤ d) :
    (∀ C : ℝ, 0 < C → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n → (m : ℝ) ≤ C * Real.sqrt n →
        c₁ * (m : ℝ) ^ 2 ≤ (maxClosestPairs d (by omega) n m : ℝ) ∧
        (maxClosestPairs d (by omega) n m : ℝ) ≤ c₂ * (m : ℝ) ^ 2) ∧
    (∀ c₀ : ℝ, 1 < c₀ → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n m : ℕ, 1 ≤ m → m ≤ n → c₀ * Real.sqrt n ≤ (m : ℝ) →
        c₁ * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
          (maxClosestPairs d (by omega) n m : ℝ) ∧
        (maxClosestPairs d (by omega) n m : ℝ) ≤
          c₂ * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 4 ≤ n →
        c₁ * (n : ℝ) * Real.log n ≤ (maxClosestPairs d (by omega) n n : ℝ) ∧
        (maxClosestPairs d (by omega) n n : ℝ) ≤ c₂ * (n : ℝ) * Real.log n) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `m ≤ C * √n` ⇒ `f_d(n, m) = Θ(m^2)`.
    intro C hC
    obtain ⟨c₁, hc₁, hlo⟩ := lower_bound_small_m hC
    refine ⟨c₁, 1, hc₁, zero_lt_one, fun n m hn hm hmn hmC ↦ ⟨?_, ?_⟩⟩
    · have hmono : (maxClosestPairs 2 (by omega) n m : ℝ) ≤
          (maxClosestPairs d (by omega) n m : ℝ) := by
        exact_mod_cast maxClosestPairs_mono_dim hd n m
      exact le_trans (hlo n m hn hm hmn hmC) hmono
    · have hch : maxClosestPairs d (by omega) n m ≤ m ^ 2 := by
        have h1 := maxClosestPairs_le_choose d (by omega : 0 < d) n m
        have h2 : (m + 1).choose 2 ≤ m ^ 2 := by
          rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
          have hle : (m + 1) * m ≤ 2 * m ^ 2 := by nlinarith
          have := Nat.div_le_div_right (c := 2) hle
          rwa [Nat.mul_div_right _ (by norm_num)] at this
        exact le_trans h1 h2
      have hchR : (maxClosestPairs d (by omega) n m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hch
      linarith
  · -- Part 2: `c₀ * √n ≤ m` (`c₀ > 1`) ⇒ `f_d(n, m) = Θ(n log(m / √n))`.
    intro c₀ hc₀
    obtain ⟨c₂, hc₂, hup⟩ := theorem_odak_set hd hc₀
    obtain ⟨cT, hcT, hToth⟩ := theorem_toth_set
    obtain ⟨cS, hcS, hSmall⟩ := lower_bound_small_m (C := 3) (by norm_num)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    let c₁ : ℝ := min cT (cS * c₀ ^ 2 / Real.log 3)
    refine ⟨c₁, c₂, lt_min hcT (by positivity), hc₂,
      fun n m hm hmn hcm ↦ ⟨?_, hup n m hm hmn hcm⟩⟩
    have hmono : (maxClosestPairs 2 (by omega) n m : ℝ) ≤
        (maxClosestPairs d (by omega) n m : ℝ) := by
      exact_mod_cast maxClosestPairs_mono_dim hd n m
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      have hm1 : m = 1 := by omega
      subst hn1; subst hm1
      simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hcm
      linarith
    by_cases hm3 : 3 * Real.sqrt n < (m : ℝ)
    · have h1 := hToth n m (by omega) hm hmn hm3
      have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / Real.sqrt n) :=
        Real.log_nonneg ((one_le_div (by positivity : 0 < Real.sqrt n)).mpr (by
          linarith [Real.sqrt_nonneg n]))
      have h2 : c₁ * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
          cT * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by
        have hle := min_le_left cT (cS * c₀ ^ 2 / Real.log 3)
        have hprod : 0 ≤ (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by positivity
        nlinarith
      linarith
    · push Not at hm3
      have h1 := hSmall n m hn2 hm hmn hm3
      have hm2_ge : c₀ ^ 2 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hcm 2
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
      have hlog_le : Real.log ((m : ℝ) / Real.sqrt n) ≤ Real.log 3 := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ (by positivity : 0 < Real.sqrt n)]
        exact hm3
      have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / Real.sqrt n) :=
        Real.log_nonneg ((one_le_div (by positivity : 0 < Real.sqrt n)).mpr (by
          nlinarith [Real.sqrt_nonneg n]))
      have h2 : (cS * c₀ ^ 2 / Real.log 3) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
          cS * (m : ℝ) ^ 2 := by
        have hstep1 :
            (cS * c₀ ^ 2 / Real.log 3) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
            (cS * c₀ ^ 2 / Real.log 3) * (n : ℝ) * Real.log 3 :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have hstep2 : (cS * c₀ ^ 2 / Real.log 3) * (n : ℝ) * Real.log 3 =
            cS * (c₀ ^ 2 * (n : ℝ)) := by
          field_simp [ne_of_gt hlog3]
        nlinarith
      have h3 : c₁ * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) ≤
          (cS * c₀ ^ 2 / Real.log 3) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by
        have hle := min_le_right cT (cS * c₀ ^ 2 / Real.log 3)
        have hprod : 0 ≤ (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by positivity
        nlinarith
      linarith
  · -- Part 3: `m = n` (`n ≥ 4`) ⇒ `f_d(n, n) = Θ(n log n)`.
    obtain ⟨c₁, hc₁, hlo⟩ := theorem_odak_set_lower
    obtain ⟨c₂, hc₂, hup⟩ := theorem_odak_set hd (c := 2) (by norm_num)
    refine ⟨c₁, c₂ / 2, hc₁, by positivity, fun n hn4 ↦ ⟨?_, ?_⟩⟩
    · have hmono : (maxClosestPairs 2 (by omega) n n : ℝ) ≤
          (maxClosestPairs d (by omega) n n : ℝ) := by
        exact_mod_cast maxClosestPairs_mono_dim hd n n
      exact le_trans (hlo n hn4) hmono
    · have h2sq : 2 * Real.sqrt n ≤ (n : ℝ) := by
        have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have h1 : (2 * Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg n]
      have hu := hup n n (by omega) le_rfl h2sq
      have hdiv_sq : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
        have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
        rw [div_eq_iff (ne_of_gt hsq_pos), Real.mul_self_sqrt (Nat.cast_nonneg n)]
      have hlog_sq : Real.log ((n : ℝ) / Real.sqrt n) = Real.log n / 2 := by
        rw [hdiv_sq, Real.log_sqrt (Nat.cast_nonneg n)]
      rw [hlog_sq] at hu
      linarith

end Papers.arxiv_2502_17600
