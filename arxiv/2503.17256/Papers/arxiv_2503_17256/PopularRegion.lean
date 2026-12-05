module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17256.BarrierDecomposition
public import Papers.arxiv_2503_17256.ContainedParking

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Popular-Region Run Lengths and Final-Car Step Decomposition

This module formalizes the popular-region run lengths and single-car final-step preference counts
from Subsection 3.2 and Section 4 (item 3) of Elder et al. (`arXiv:2503.17256v1`) under standard
Lean axioms:

1. The bijection between `containedPullbackPF a b k ℓ` and `pullbackPFAvoiding a (b + 1) k ℓ 0`,
   yielding Christensen et al.'s enumeration `|(containedPullbackPF r r k ℓ)| = (r + 1) ^ (r - 1)`
   whenever `r - 1 ≤ ℓ`.
2. Right and left popular-region run lengths `rightPopularLen`, `leftPopularLen`, and
   `suffixOccupiedLen`, their compatibility with barrier projections, and single-car preference
   counts into a vacant spot `b ∉ occ`.
3. The last-car step sum decomposition of `|(pullbackPF (m' + 1) n k ℓ)|` and the interior
   popular-region fiber enumerations via two-barrier decoupling.

## Main declarations

* `Papers.arxiv_2503_17256.image_succ_containedPullbackPF_eq_pullbackPFAvoiding_zero`,
  `Papers.arxiv_2503_17256.card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero`,
  `Papers.arxiv_2503_17256.card_containedPullbackPF_kNaples_self`.
* `Papers.arxiv_2503_17256.rightPopularLen`, `Papers.arxiv_2503_17256.leftPopularLen`,
  `Papers.arxiv_2503_17256.suffixOccupiedLen`,
  `Papers.arxiv_2503_17256.rightPopularLen_occupiedSpotSet_eq`,
  `Papers.arxiv_2503_17256.leftPopularLen_occupiedSpotSet_eq`.
* `Papers.arxiv_2503_17256.card_filter_eq_pullbackStep`,
  `Papers.arxiv_2503_17256.card_filter_gt_pullbackStep`,
  `Papers.arxiv_2503_17256.card_filter_lt_pullbackStep`,
  `Papers.arxiv_2503_17256.card_filter_pullbackStep_eq`,
  `Papers.arxiv_2503_17256.card_pullbackPF_succ_eq_sum`.
* `Papers.arxiv_2503_17256.rightPopularLen_zero_eq_max_iff`,
  `Papers.arxiv_2503_17256.suffixOccupiedLen_eq_max_iff`,
  `Papers.arxiv_2503_17256.card_filter_rightPopularLen_eq_of_lt`,
  `Papers.arxiv_2503_17256.card_filter_suffixOccupiedLen_eq_of_lt`.

## Source correspondence

* `arXiv:2503.17256v1`, Subsection 3.2 (lines 714–960): `\label{def:popular region}` and the
  popular-region fiber decomposition in the proof of `\label{thm:pullback}` (Figures 3–7).
* `arXiv:2503.17256v1`, Section 4, item 3 (line 1027, Christensen et al. Lemma 3.4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Bridge between `containedPullbackPF` and `pullbackPFAvoiding ... 0` -/

/-- Shifting every car's preference by `Fin.succ` maps `containedPullbackPF a b k ℓ` onto
`pullbackPFAvoiding a (b + 1) k ℓ 0`. -/
theorem image_succ_containedPullbackPF_eq_pullbackPFAvoiding_zero (a b k ℓ : ℕ) :
    (containedPullbackPF a b k ℓ).image (fun α c ↦ (α c).succ) =
      pullbackPFAvoiding a (b + 1) k ℓ 0 := by
  rw [image_succ_containedPullbackPF]; ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pullbackPFAvoiding]

/-- The number of contained `(k, ℓ)`-pullback `(a, b)`-parking functions equals the number of
`(k, ℓ)`-pullback `(a, b + 1)`-parking functions that leave spot `0` unoccupied. -/
theorem card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero (a b k ℓ : ℕ) :
    (containedPullbackPF a b k ℓ).card = (pullbackPFAvoiding a (b + 1) k ℓ 0).card := by
  have hinj : Function.Injective (fun (α : Fin a → Fin b) c ↦ (α c).succ) :=
    fun _ _ h ↦ funext fun c ↦ Fin.succ_inj.mp (congrFun h c)
  rw [← Finset.card_image_of_injective _ hinj,
    image_succ_containedPullbackPF_eq_pullbackPFAvoiding_zero]

/-- **Christensen et al. enumeration of contained `k`-Naples parking functions**: whenever
`r - 1 ≤ ℓ`, `|(containedPullbackPF r r k ℓ)| = (r + 1) ^ (r - 1)`. -/
theorem card_containedPullbackPF_kNaples_self (r k : ℕ) {ℓ : ℕ} (hℓ : r - 1 ≤ ℓ) :
    (containedPullbackPF r r k ℓ).card = (r + 1) ^ (r - 1) := by
  rw [card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero,
    card_pullbackPFAvoiding_zero_naples r k hℓ]

/-! ### Popular-region run lengths and single-car final-step preference counts -/

/-- Length `R` of the right popular region immediately after spot `b : Fin n` with respect to
`occ`: the largest `R ≤ n - 1 - b.1` such that all spots `t` with `b.1 < t.1 ≤ b.1 + R` lie in
`occ`. -/
def rightPopularLen {n : ℕ} (occ : Finset (Fin n)) (b : Fin n) : ℕ :=
  let valid := (Finset.range (n - (b : ℕ))).filter fun R ↦
    ∀ t : Fin n, (b : ℕ) < (t : ℕ) → (t : ℕ) ≤ (b : ℕ) + R → t ∈ occ
  valid.max' ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.sub_pos_of_lt b.2), fun _ hgt hle ↦ by omega⟩⟩

/-- Definitional unfolding of `rightPopularLen`. -/
theorem rightPopularLen_def {n : ℕ} (occ : Finset (Fin n)) (b : Fin n) :
    rightPopularLen occ b =
      let valid := (Finset.range (n - (b : ℕ))).filter fun R ↦
        ∀ t : Fin n, (b : ℕ) < (t : ℕ) → (t : ℕ) ≤ (b : ℕ) + R → t ∈ occ
      valid.max' ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.sub_pos_of_lt b.2), fun _ hgt hle ↦ by omega⟩⟩ := rfl

/-- `R ≤ rightPopularLen occ b` iff `R ≤ n - 1 - b.1` and all `R` spots immediately to the right of
`b` belong to `occ`. -/
theorem le_rightPopularLen_iff {n : ℕ} {occ : Finset (Fin n)} {b : Fin n} {R : ℕ} :
    R ≤ rightPopularLen occ b ↔
      R ≤ n - 1 - (b : ℕ) ∧
        ∀ t : Fin n, (b : ℕ) < (t : ℕ) → (t : ℕ) ≤ (b : ℕ) + R → t ∈ occ := by
  rw [rightPopularLen_def]
  let valid := (Finset.range (n - (b : ℕ))).filter fun y ↦
    ∀ t : Fin n, (b : ℕ) < (t : ℕ) → (t : ℕ) ≤ (b : ℕ) + y → t ∈ occ
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.sub_pos_of_lt b.2), fun _ hgt hle ↦ by omega⟩⟩
  change R ≤ valid.max' hne ↔ _
  have hmax := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hlt_max : valid.max' hne < n - (b : ℕ) := Finset.mem_range.mp hmax.1
  have hb := b.2
  exact ⟨fun hR ↦ ⟨by omega, fun t hgt hle ↦ hmax.2 t hgt (by omega)⟩,
    fun ⟨hle, hall⟩ ↦ Finset.le_max' valid R
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall⟩)⟩

/-- The right popular region from `b` has length at most `n - 1 - b.1`. -/
theorem rightPopularLen_le {n : ℕ} (occ : Finset (Fin n)) (b : Fin n) :
    rightPopularLen occ b ≤ n - 1 - (b : ℕ) := (le_rightPopularLen_iff.mp le_rfl).1

/-- When `rightPopularLen occ b < n - 1 - b.1`, spot `b.1 + rightPopularLen occ b + 1` is vacant. -/
theorem notMem_after_rightPopularLen {n : ℕ} {occ : Finset (Fin n)} {b : Fin n}
    (h : rightPopularLen occ b < n - 1 - (b : ℕ)) :
    (⟨(b : ℕ) + rightPopularLen occ b + 1, by omega⟩ : Fin n) ∉ occ := by
  intro hmem
  have hle : rightPopularLen occ b + 1 ≤ rightPopularLen occ b := by
    refine le_rightPopularLen_iff.mpr ⟨by omega, fun t hgt hle' ↦ ?_⟩
    rcases lt_or_eq_of_le hle' with hlt | heq
    · exact (le_rightPopularLen_iff.mp le_rfl).2 t hgt (by omega)
    · exact (show t = ⟨(b : ℕ) + rightPopularLen occ b + 1, by omega⟩ from Fin.ext heq) ▸ hmem
  omega

/-- Length `R` of the left popular region immediately before spot `b : Fin n` with respect to `occ`:
the largest `R ≤ b.1` such that all spots `t` with `b.1 - R ≤ t.1 < b.1` lie in `occ`. -/
def leftPopularLen {n : ℕ} (occ : Finset (Fin n)) (b : Fin n) : ℕ :=
  let valid := (Finset.range ((b : ℕ) + 1)).filter fun R ↦
    ∀ t : Fin n, (b : ℕ) - R ≤ (t : ℕ) → (t : ℕ) < (b : ℕ) → t ∈ occ
  valid.max' ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), fun _ hge hlt ↦ by omega⟩⟩

/-- Definitional unfolding of `leftPopularLen`. -/
theorem leftPopularLen_def {n : ℕ} (occ : Finset (Fin n)) (b : Fin n) :
    leftPopularLen occ b =
      let valid := (Finset.range ((b : ℕ) + 1)).filter fun R ↦
        ∀ t : Fin n, (b : ℕ) - R ≤ (t : ℕ) → (t : ℕ) < (b : ℕ) → t ∈ occ
      valid.max' ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos _), fun _ hge hlt ↦ by omega⟩⟩ := rfl

/-- `R ≤ leftPopularLen occ b` iff `R ≤ b.1` and all `R` spots immediately to the left of `b`
belong to `occ`. -/
theorem le_leftPopularLen_iff {n : ℕ} {occ : Finset (Fin n)} {b : Fin n} {R : ℕ} :
    R ≤ leftPopularLen occ b ↔
      R ≤ (b : ℕ) ∧
        ∀ t : Fin n, (b : ℕ) - R ≤ (t : ℕ) → (t : ℕ) < (b : ℕ) → t ∈ occ := by
  rw [leftPopularLen_def]
  let valid := (Finset.range ((b : ℕ) + 1)).filter fun y ↦
    ∀ t : Fin n, (b : ℕ) - y ≤ (t : ℕ) → (t : ℕ) < (b : ℕ) → t ∈ occ
  have hne : valid.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), fun _ hge hlt ↦ by omega⟩⟩
  change R ≤ valid.max' hne ↔ _
  have hmax := Finset.mem_filter.mp (Finset.max'_mem valid hne)
  have hle_max : valid.max' hne ≤ (b : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmax.1)
  exact ⟨fun hR ↦ ⟨by omega, fun t hge hlt ↦ hmax.2 t (by omega) hlt⟩,
    fun ⟨hle, hall⟩ ↦ Finset.le_max' valid R
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hall⟩)⟩

/-- The left popular region from `b` has length at most `b.1`. -/
theorem leftPopularLen_le {n : ℕ} (occ : Finset (Fin n)) (b : Fin n) :
    leftPopularLen occ b ≤ (b : ℕ) := (le_leftPopularLen_iff.mp le_rfl).1

/-- When `leftPopularLen occ b < b.1`, spot `b.1 - leftPopularLen occ b - 1` is vacant. -/
theorem notMem_before_leftPopularLen {n : ℕ} {occ : Finset (Fin n)} {b : Fin n}
    (h : leftPopularLen occ b < (b : ℕ)) :
    (⟨(b : ℕ) - leftPopularLen occ b - 1, by omega⟩ : Fin n) ∉ occ := by
  intro hmem
  have hle : leftPopularLen occ b + 1 ≤ leftPopularLen occ b := by
    refine le_leftPopularLen_iff.mpr ⟨by omega, fun t hge hlt ↦ ?_⟩
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact (show t = ⟨(b : ℕ) - leftPopularLen occ b - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)) ▸ hmem
    · exact (le_leftPopularLen_iff.mp le_rfl).2 t (by omega) hlt
  omega

/-- Length of the contiguous occupied suffix at the right end of `Fin r`. -/
def suffixOccupiedLen {r : ℕ} (occL : Finset (Fin r)) : ℕ :=
  leftPopularLen (occL.image Fin.castSucc) (Fin.last r)

/-- Definitional unfolding of `suffixOccupiedLen`. -/
theorem suffixOccupiedLen_def {r : ℕ} (occL : Finset (Fin r)) :
    suffixOccupiedLen occL = leftPopularLen (occL.image Fin.castSucc) (Fin.last r) := rfl

/-- `R ≤ suffixOccupiedLen occL` iff `R ≤ r` and all `s : Fin r` with `r - R ≤ s.1` lie in
`occL`. -/
theorem le_suffixOccupiedLen_iff {r : ℕ} {occL : Finset (Fin r)} {R : ℕ} :
    R ≤ suffixOccupiedLen occL ↔ R ≤ r ∧ ∀ s : Fin r, r - R ≤ (s : ℕ) → s ∈ occL := by
  rw [suffixOccupiedLen_def, le_leftPopularLen_iff, Fin.val_last]
  refine and_congr_right fun _ ↦ ⟨fun hall s hs ↦ ?_,
    fun hall t hge hlt ↦ Finset.mem_image.mpr ⟨⟨t.1, hlt⟩, hall ⟨t.1, hlt⟩ hge, Fin.ext rfl⟩⟩
  obtain ⟨u, hu, hus⟩ := Finset.mem_image.mp
    (hall s.castSucc (by simpa only [Fin.val_castSucc] using hs) s.2)
  exact Fin.castSucc_injective r hus ▸ hu

/-- `suffixOccupiedLen occL` is bounded above by `r`. -/
theorem suffixOccupiedLen_le {r : ℕ} (occL : Finset (Fin r)) : suffixOccupiedLen occL ≤ r :=
  (le_suffixOccupiedLen_iff.mp le_rfl).1

/-- `rightPopularLen (occupiedSpotSet k ℓ α) b` equals the occupied prefix length
`rightPopularLen (rightBarrierOcc k ℓ b α) 0` on the right suffix. -/
theorem rightPopularLen_occupiedSpotSet_eq {m n : ℕ} (k ℓ : ℕ) (b : Fin n) (α : Fin m → Fin n) :
    rightPopularLen (occupiedSpotSet k ℓ α) b = rightPopularLen (rightBarrierOcc k ℓ b α) 0 := by
  have hb2 := b.2
  apply le_antisymm
  · rw [le_rightPopularLen_iff]; simp only [Fin.val_zero, Nat.sub_zero]
    have hle_b := rightPopularLen_le (occupiedSpotSet k ℓ α) b
    refine ⟨hle_b, fun s hs_pos hs_le ↦ mem_rightBarrierOcc.mpr ?_⟩
    simp only [zero_add] at hs_le
    exact (le_rightPopularLen_iff (b := b).mp le_rfl).2 (rightSuffixEmb b s)
      (by simp only [coe_rightSuffixEmb]; omega) (by simp only [coe_rightSuffixEmb]; omega)
  · rw [le_rightPopularLen_iff]
    have hle0 := rightPopularLen_le (rightBarrierOcc k ℓ b α) 0
    simp only [Fin.val_zero, Nat.sub_zero] at hle0
    refine ⟨hle0, fun t hgt hle ↦ ?_⟩
    have ht2 := t.2
    let s : Fin ((n - 1 - (b : ℕ)) + 1) := ⟨t.1 - (b : ℕ), by omega⟩
    have hs : s ∈ rightBarrierOcc k ℓ b α :=
      (le_rightPopularLen_iff (b := 0).mp le_rfl).2 s
        (by simp only [Fin.val_zero, s]; omega)
        (by simp only [Fin.val_zero, zero_add, s]; omega)
    rwa [mem_rightBarrierOcc,
      show rightSuffixEmb b s = t by ext; simp [coe_rightSuffixEmb, s]; omega] at hs

/-- `leftPopularLen (occupiedSpotSet k ℓ α) b` equals the occupied suffix length
`suffixOccupiedLen (leftBarrierOcc k ℓ b α)` on `Fin b.1`. -/
theorem leftPopularLen_occupiedSpotSet_eq {m n : ℕ} (k ℓ : ℕ) (b : Fin n) (α : Fin m → Fin n) :
    leftPopularLen (occupiedSpotSet k ℓ α) b = suffixOccupiedLen (leftBarrierOcc k ℓ b α) := by
  apply le_antisymm
  · exact le_suffixOccupiedLen_iff.mpr ⟨leftPopularLen_le _ b, fun s hs ↦ mem_leftBarrierOcc.mpr
      ((le_leftPopularLen_iff.mp le_rfl).2 (Fin.castLE (le_of_lt b.2) s) hs s.2)⟩
  · refine le_leftPopularLen_iff.mpr ⟨suffixOccupiedLen_le _, fun t hge hlt ↦ ?_⟩
    have hs := (le_suffixOccupiedLen_iff.mp le_rfl).2 ⟨t.1, hlt⟩ hge
    rwa [mem_leftBarrierOcc, show Fin.castLE (le_of_lt b.2) ⟨t.1, hlt⟩ = t from Fin.ext rfl] at hs

private lemma card_filter_Ioc_spot {n : ℕ} (b : Fin n) (r : ℕ) (hr : (b : ℕ) + r < n) :
    (Finset.univ.filter fun a : Fin n ↦ (b : ℕ) < (a : ℕ) ∧ (a : ℕ) ≤ (b : ℕ) + r).card = r := by
  refine Eq.trans ?_ (Finset.card_range r)
  refine Finset.card_bij (fun a _ ↦ (a : ℕ) - ((b : ℕ) + 1))
    (fun a ha ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ha).2; omega))
    (fun a₁ ha₁ a₂ ha₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2; omega))
    (fun u hu ↦ ⟨⟨(b : ℕ) + 1 + u, by have := Finset.mem_range.mp hu; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega,
        by have := Finset.mem_range.mp hu; simp only; omega⟩, by simp only; omega⟩)

private lemma card_filter_Ico_spot {n : ℕ} (lo : ℕ) (b : Fin n) (hlo : lo ≤ (b : ℕ)) :
    (Finset.univ.filter fun a : Fin n ↦ lo ≤ (a : ℕ) ∧ (a : ℕ) < (b : ℕ)).card =
      (b : ℕ) - lo := by
  refine Eq.trans ?_ (Finset.card_range ((b : ℕ) - lo))
  refine Finset.card_bij (fun a _ ↦ (a : ℕ) - lo)
    (fun a ha ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ha).2; omega))
    (fun a₁ ha₁ a₂ ha₂ h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp ha₁).2; have := (Finset.mem_filter.mp ha₂).2; omega))
    (fun u hu ↦ ⟨⟨lo + u, by have := Finset.mem_range.mp hu; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega,
        by have := Finset.mem_range.mp hu; simp only; omega⟩, by simp only; omega⟩)

/-- Direct preference count (`a = b`) into an unoccupied spot `b ∉ occ`: exactly `1`. -/
theorem card_filter_eq_pullbackStep {n : ℕ} (k ℓ : ℕ) {occ : Finset (Fin n)} {b : Fin n}
    (hb : b ∉ occ) :
    (Finset.univ.filter fun a : Fin n ↦ a = b ∧ pullbackStep k ℓ occ a = some b).card = 1 := by
  rw [show (Finset.univ.filter fun a : Fin n ↦ a = b ∧ pullbackStep k ℓ occ a = some b) = {b} by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨And.left, by rintro rfl; exact ⟨rfl, pullbackStep_eq_some_of_notMem k ℓ hb⟩⟩,
    Finset.card_singleton]

/-- Backward preference count (`b < a`) into an unoccupied spot `b ∉ occ`:
`min (rightPopularLen occ b) k`. -/
theorem card_filter_gt_pullbackStep {n : ℕ} (k ℓ : ℕ) {occ : Finset (Fin n)} {b : Fin n}
    (hb : b ∉ occ) :
    (Finset.univ.filter fun a : Fin n ↦ b < a ∧ pullbackStep k ℓ occ a = some b).card =
      min (rightPopularLen occ b) k := by
  let r := min (rightPopularLen occ b) k
  have hlt_r : (b : ℕ) + r < n := by have := rightPopularLen_le occ b; have := b.2; omega
  have hset : (Finset.univ.filter fun a : Fin n ↦ b < a ∧ pullbackStep k ℓ occ a = some b) =
      Finset.univ.filter fun a : Fin n ↦ (b : ℕ) < (a : ℕ) ∧ (a : ℕ) ≤ (b : ℕ) + r := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hba, hstep⟩ ↦ ?_, fun ⟨hba, hle⟩ ↦ ?_⟩
    · obtain ⟨_, hge, hall⟩ := (pullbackStep_eq_some_iff_back (le_of_lt hba)).mp hstep
      have hlr : (a : ℕ) - (b : ℕ) ≤ rightPopularLen occ b :=
        le_rightPopularLen_iff.mpr ⟨by have := a.2; omega,
          fun t hgt hle' ↦ hall t hgt (Fin.le_def.mpr (by omega))⟩
      exact ⟨hba, by dsimp [r]; omega⟩
    · have hba' : b < a := hba
      exact ⟨hba', (pullbackStep_eq_some_iff_back (le_of_lt hba')).mpr
        ⟨hb, by dsimp [r] at hle; omega, fun t hgt hta ↦
          (le_rightPopularLen_iff.mp (min_le_left _ k)).2 t hgt (le_trans hta hle)⟩⟩
  rw [hset, card_filter_Ioc_spot b r hlt_r]

/-- Forward preference count (`a < b`) into an unoccupied spot `b ∉ occ`: `min b.1 ℓ` when all
spots `< b` are occupied, and `min (leftPopularLen occ b - k) ℓ` otherwise. -/
theorem card_filter_lt_pullbackStep {n : ℕ} (k ℓ : ℕ) {occ : Finset (Fin n)} {b : Fin n}
    (hb : b ∉ occ) :
    (Finset.univ.filter fun a : Fin n ↦ a < b ∧ pullbackStep k ℓ occ a = some b).card =
      if leftPopularLen occ b = (b : ℕ) then min (b : ℕ) ℓ
      else min (leftPopularLen occ b - k) ℓ := by
  have hf_iff : ∀ {a : Fin n} (hab : a < b), pullbackStep k ℓ occ a = some b ↔
      (b : ℕ) ≤ (a : ℕ) + ℓ ∧ ∀ t : Fin n, (a : ℕ) - k ≤ (t : ℕ) → t < b → t ∈ occ := by
    intro a hab; rw [pullbackStep_eq_some_iff_fwd hab]; simp only [hb, not_false_eq_true, true_and]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ t hge htb ↦ ?_, fun hall ↦
      ⟨fun t hge hta ↦ hall t hge (lt_of_le_of_lt hta hab),
       fun t hat htb ↦ hall t (by omega) htb⟩⟩
    rcases le_or_gt t a with hta | hat
    · exact h1 t hge hta
    · exact h2 t hat htb
  split_ifs with hLb
  · have hset : (Finset.univ.filter fun a : Fin n ↦ a < b ∧ pullbackStep k ℓ occ a = some b) =
        Finset.univ.filter fun a : Fin n ↦ (b : ℕ) - ℓ ≤ (a : ℕ) ∧ (a : ℕ) < (b : ℕ) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hab, hs⟩ ↦ ⟨by have := ((hf_iff hab).mp hs).1; omega, hab⟩,
        fun ⟨hge, hab⟩ ↦ ⟨hab, (hf_iff hab).mpr ⟨by omega, fun t _ htb ↦
          (le_leftPopularLen_iff.mp (le_of_eq hLb.symm)).2 t (by omega) htb⟩⟩⟩
    rw [hset, card_filter_Ico_spot ((b : ℕ) - ℓ) b (Nat.sub_le _ _)]; omega
  · have hlt : leftPopularLen occ b < (b : ℕ) := lt_of_le_of_ne (leftPopularLen_le occ b) hLb
    let lo := min (max ((b : ℕ) - leftPopularLen occ b + k) ((b : ℕ) - ℓ)) (b : ℕ)
    have hset : (Finset.univ.filter fun a : Fin n ↦ a < b ∧ pullbackStep k ℓ occ a = some b) =
        Finset.univ.filter fun a : Fin n ↦ lo ≤ (a : ℕ) ∧ (a : ℕ) < (b : ℕ) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hab, hs⟩ ↦ ?_, fun ⟨hge, hab⟩ ↦ ?_⟩
      · obtain ⟨hle, hall⟩ := (hf_iff hab).mp hs
        have hak : (b : ℕ) - leftPopularLen occ b + k ≤ (a : ℕ) := by
          by_contra hnot
          exact notMem_before_leftPopularLen hlt
            (hall ⟨(b : ℕ) - leftPopularLen occ b - 1, by omega⟩
              (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega)))
        exact ⟨by dsimp [lo]; omega, hab⟩
      · have hab' : a < b := hab
        have hge' : max ((b : ℕ) - leftPopularLen occ b + k) ((b : ℕ) - ℓ) ≤ (a : ℕ) := by
          dsimp [lo] at hge; omega
        exact ⟨hab', (hf_iff hab').mpr ⟨by omega, fun t htge htb ↦
          (le_leftPopularLen_iff.mp le_rfl).2 t (by omega) htb⟩⟩
    rw [hset, card_filter_Ico_spot lo b (min_le_right _ _)]; dsimp [lo]; omega

/-- Total single-car preference count into an unoccupied spot `b ∉ occ`, decomposing into direct
(`1`), backward (`min (rightPopularLen occ b) k`), and forward preferences. -/
theorem card_filter_pullbackStep_eq {n : ℕ} (k ℓ : ℕ) {occ : Finset (Fin n)} {b : Fin n}
    (hb : b ∉ occ) :
    (Finset.univ.filter fun a : Fin n ↦ pullbackStep k ℓ occ a = some b).card =
      1 + min (rightPopularLen occ b) k +
        (if leftPopularLen occ b = (b : ℕ) then min (b : ℕ) ℓ
         else min (leftPopularLen occ b - k) ℓ) := by
  let S := Finset.univ.filter fun a : Fin n ↦ pullbackStep k ℓ occ a = some b
  let S_eq := Finset.univ.filter fun a : Fin n ↦ a = b ∧ pullbackStep k ℓ occ a = some b
  let S_gt := Finset.univ.filter fun a : Fin n ↦ b < a ∧ pullbackStep k ℓ occ a = some b
  let S_lt := Finset.univ.filter fun a : Fin n ↦ a < b ∧ pullbackStep k ℓ occ a = some b
  have hunion : S = (S_eq ∪ S_gt) ∪ S_lt := by
    ext a; simp only [S, S_eq, S_gt, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab, ne_of_lt hab, not_lt_of_gt hab]
    · simp
    · simp [hba, ne_of_gt hba, not_lt_of_gt hba]
  have hd1 : Disjoint S_eq S_gt := Finset.disjoint_left.mpr fun a h1 h2 ↦
    ne_of_gt (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd2 : Disjoint (S_eq ∪ S_gt) S_lt := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
    have hlt := (Finset.mem_filter.mp h2).2.1
    exact (Finset.mem_union.mp h1).elim (fun h ↦ ne_of_lt hlt (Finset.mem_filter.mp h).2.1)
      (fun h ↦ not_lt_of_gt (Finset.mem_filter.mp h).2.1 hlt)
  change S.card = _
  rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_filter_eq_pullbackStep k ℓ hb, card_filter_gt_pullbackStep k ℓ hb,
    card_filter_lt_pullbackStep k ℓ hb]

/-! ### Last-car step sum and popular-region fiber enumerations -/

private theorem pullbackPrefix_snoc_init {m' n k ℓ : ℕ} (α : Fin m' → Fin n) (a : Fin n) :
    pullbackPrefix k ℓ (Fin.snoc α a) m' (Nat.le_succ m') = pullbackPositions k ℓ α := by
  rw [pullbackPositions_def]
  suffices ∀ (t : ℕ) (ht : t ≤ m'),
      pullbackPrefix k ℓ (Fin.snoc α a) t (ht.trans (Nat.le_succ m')) =
        pullbackPrefix k ℓ α t ht from this m' le_rfl
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hsnoc : (Fin.snoc α a : Fin (m' + 1) → Fin n) ⟨t, ht.trans (Nat.le_succ m')⟩ =
        α ⟨t, ht⟩ :=
      Fin.snoc_castSucc (α := fun _ ↦ Fin n) a α ⟨t, ht⟩
    rw [pullbackPrefix_succ, pullbackPrefix_succ, ih (Nat.le_of_succ_le ht), hsnoc]

private theorem mem_pullbackPF_snoc_iff {m' n k ℓ : ℕ} (α : Fin m' → Fin n) (a : Fin n) :
    Fin.snoc α a ∈ pullbackPF (m' + 1) n k ℓ ↔
      ∃ b : Fin n, α ∈ pullbackPFAvoiding m' n k ℓ b ∧
        pullbackStep k ℓ (occupiedSpotSet k ℓ α) a = some b := by
  have hlast : (Fin.snoc α a : Fin (m' + 1) → Fin n) ⟨m', Nat.lt_succ_self m'⟩ = a :=
    Fin.snoc_last (α := fun _ ↦ Fin n) a α
  rw [mem_pullbackPF, isPullbackPF_iff, pullbackPositions_def, pullbackPrefix_succ,
    pullbackPrefix_snoc_init, hlast]
  cases hp : pullbackPositions k ℓ α with
  | none =>
    refine ⟨fun ⟨_, h⟩ ↦ (nomatch h), fun ⟨_, hb, _⟩ ↦ ?_⟩
    obtain ⟨_, hpos, _⟩ := mem_pullbackPFAvoiding.mp hb
    exact nomatch hp.symm.trans hpos
  | some prev =>
    dsimp only; rw [occupiedSpotSet_of_eq_some hp]
    refine ⟨fun ⟨_, hstep⟩ ↦ ?_, fun ⟨b, _, hs⟩ ↦ by rw [hs]; exact ⟨Fin.snoc prev b, rfl⟩⟩
    cases hs : pullbackStep k ℓ (Finset.univ.image prev) a with
    | none => simp [hs] at hstep
    | some b => exact ⟨b, mem_pullbackPFAvoiding.mpr ⟨prev, hp, pullbackStep_notMem hs⟩, rfl⟩

/-- Decomposition of `|(pullbackPF (m' + 1) n k ℓ)|` by the final parking spot `b : Fin n` of car
`m' + 1` and the prefix preference tuple `α ∈ pullbackPFAvoiding m' n k ℓ b`. -/
theorem card_pullbackPF_succ_eq_sum (m' n k ℓ : ℕ) :
    (pullbackPF (m' + 1) n k ℓ).card =
      ∑ b : Fin n, ∑ α ∈ pullbackPFAvoiding m' n k ℓ b,
        (Finset.univ.filter fun a : Fin n ↦
          pullbackStep k ℓ (occupiedSpotSet k ℓ α) a = some b).card := by
  let F : Fin n → Finset ((Fin m' → Fin n) × Fin n) := fun b ↦
    (pullbackPFAvoiding m' n k ℓ b).biUnion fun α ↦
      (Finset.univ.filter fun a : Fin n ↦
        pullbackStep k ℓ (occupiedSpotSet k ℓ α) a = some b).image (fun a ↦ (α, a))
  have hbij : (pullbackPF (m' + 1) n k ℓ).card = (Finset.univ.biUnion F).card := by
    refine Finset.card_bij (fun β _ ↦ (Fin.init β, β (Fin.last m')))
      (fun β hβ ↦ ?_)
      (fun β₁ _ β₂ _ heq ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        rw [← Fin.snoc_init_self β₁, ← Fin.snoc_init_self β₂, h1, h2])
      (fun p hp ↦ ?_)
    · rw [← Fin.snoc_init_self β, mem_pullbackPF_snoc_iff] at hβ
      obtain ⟨b, hb, hs⟩ := hβ
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_biUnion.mpr
        ⟨Fin.init β, hb, Finset.mem_image.mpr
          ⟨β (Fin.last m'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩⟩⟩
    · obtain ⟨b, _, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨α, hα, ha'⟩ := Finset.mem_biUnion.mp hp'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
      exact ⟨Fin.snoc α a, (mem_pullbackPF_snoc_iff α a).mpr
        ⟨b, hα, (Finset.mem_filter.mp ha).2⟩, Prod.ext (by simp) (by simp)⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [F]; rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun α _ ↦
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
    · intro α₁ _ α₂ _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact (Prod.mk.inj heq).1.symm
  · intro b₁ _ b₂ _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hne ?_
    obtain ⟨_, _, ha₁⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, hf₁, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨_, _, ha₂⟩ := Finset.mem_biUnion.mp h2; obtain ⟨_, hf₂, heq⟩ := Finset.mem_image.mp ha₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact Option.some.inj ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)

/-- For `αR ∈ pullbackPFAvoiding y (r + 1) k ℓ 0`, the right popular region from `0` fills all `r`
spots if and only if `y = r`. -/
theorem rightPopularLen_zero_eq_max_iff {y r k ℓ : ℕ} {αR : Fin y → Fin (r + 1)}
    (hαR : αR ∈ pullbackPFAvoiding y (r + 1) k ℓ 0) :
    rightPopularLen (occupiedSpotSet k ℓ αR) 0 = r ↔ y = r := by
  have hcard : (occupiedSpotSet k ℓ αR).card = y :=
    card_occupiedSpotSet (Finset.mem_filter.mp hαR).1
  have h0_not : (0 : Fin (r + 1)) ∉ occupiedSpotSet k ℓ αR := (Finset.mem_filter.mp hαR).2
  have hsub : occupiedSpotSet k ℓ αR ⊆ Finset.univ.erase 0 := fun s hs ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ h0_not (h0 ▸ hs), Finset.mem_univ s⟩
  have herase : (Finset.univ.erase (0 : Fin (r + 1))).card = r := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨fun hlen ↦ ?_, fun hy ↦ ?_⟩
  · have hall := (le_rightPopularLen_iff.mp (le_of_eq hlen.symm)).2
    have heq : occupiedSpotSet k ℓ αR = Finset.univ.erase 0 :=
      Finset.Subset.antisymm hsub fun s hs ↦ hall s
        (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hs).1))
        (by have := s.2; dsimp; omega)
    rw [← hcard, heq, herase]
  · subst hy
    have heq : occupiedSpotSet k ℓ αR = Finset.univ.erase 0 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, herase])
    refine le_antisymm (by simpa using rightPopularLen_le (occupiedSpotSet k ℓ αR) 0)
      (le_rightPopularLen_iff.mpr ⟨by simp, fun t hgt _ ↦ ?_⟩)
    rw [heq]; exact Finset.mem_erase.mpr
      ⟨Fin.ne_of_val_ne (by dsimp at hgt ⊢; omega), Finset.mem_univ t⟩

/-- For `αL ∈ pullbackPF x r k ℓ`, the occupied suffix fills all `r` spots if and only if
`x = r`. -/
theorem suffixOccupiedLen_eq_max_iff {x r k ℓ : ℕ} {αL : Fin x → Fin r}
    (hαL : αL ∈ pullbackPF x r k ℓ) :
    suffixOccupiedLen (occupiedSpotSet k ℓ αL) = r ↔ x = r := by
  have hcard : (occupiedSpotSet k ℓ αL).card = x := card_occupiedSpotSet hαL
  refine ⟨fun hlen ↦ ?_, fun hx ↦ ?_⟩
  · have hall := (le_suffixOccupiedLen_iff.mp (le_of_eq hlen.symm)).2
    rw [← hcard, Finset.eq_univ_iff_forall.mpr fun s ↦ hall s (by omega),
      Finset.card_univ, Fintype.card_fin]
  · subst hx
    have huniv : occupiedSpotSet k ℓ αL = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
    exact le_antisymm (suffixOccupiedLen_le _)
      (le_suffixOccupiedLen_iff.mpr ⟨le_rfl, fun s _ ↦ huniv ▸ Finset.mem_univ s⟩)

/-- Enumeration of `0`-avoiding `(k, ℓ)`-pullback `(y, r + 1)`-parking functions whose right
popular region from `0` has interior length `R < r` (leaving spot `R + 1` vacant). -/
theorem card_filter_rightPopularLen_eq_of_lt {y r k ℓ R : ℕ} (hR : R < r) :
    ((pullbackPFAvoiding y (r + 1) k ℓ 0).filter
        fun αR ↦ rightPopularLen (occupiedSpotSet k ℓ αR) 0 = R).card =
      y.choose R * (containedPullbackPF R R k ℓ).card *
        (containedPullbackPF (y - R) (r - R - 1) k ℓ).card := by
  let u : Fin r := ⟨R, hR⟩
  let wL : Finset (Fin ((u : ℕ) + 1)) → ℕ :=
    fun occL ↦ if rightPopularLen occL 0 = R then 1 else 0
  have hiff : ∀ αR ∈ pullbackPFAvoiding y (r + 1) k ℓ 0,
      rightPopularLen (occupiedSpotSet k ℓ αR) 0 = R ↔
        u.succ ∉ occupiedSpotSet k ℓ αR ∧
          rightPopularLen (leftBarrierOcc k ℓ u.succ αR) (0 : Fin ((u : ℕ) + 1)) = R := by
    intro αR _
    refine ⟨fun hlen ↦ ?_, fun ⟨hu_not, hL_eq⟩ ↦ ?_⟩
    · have hu_not : u.succ ∉ occupiedSpotSet k ℓ αR := by
        simpa [hlen, u] using notMem_after_rightPopularLen (occ := occupiedSpotSet k ℓ αR) (b := 0)
          (by simpa [hlen] using hR)
      refine ⟨hu_not,
        le_antisymm (by simpa [u] using rightPopularLen_le _ (0 : Fin ((u : ℕ) + 1))) ?_⟩
      refine le_rightPopularLen_iff.mpr ⟨by simp [u], fun s hs_pos _ ↦ mem_leftBarrierOcc.mpr ?_⟩
      exact (le_rightPopularLen_iff.mp (le_of_eq hlen.symm)).2 _ (by simpa using hs_pos)
        (by have := s.2; dsimp [u] at this ⊢; omega)
    · refine le_antisymm ?_ (le_rightPopularLen_iff.mpr ⟨by dsimp; omega, fun t hgt hle ↦ ?_⟩)
      · by_contra hnot
        exact hu_not ((le_rightPopularLen_iff.mp (show R + 1 ≤ _ by omega)).2
          u.succ (Fin.succ_pos u) (by simp [u]))
      · simp only [Fin.val_zero, zero_add] at hgt hle
        have ht_lt : (t : ℕ) < ((u : ℕ) + 1) := by dsimp [u]; omega
        have hs := (le_rightPopularLen_iff.mp (le_of_eq hL_eq.symm)).2 ⟨t.1, ht_lt⟩
          (by simpa using hgt) (by simpa using hle)
        rwa [mem_leftBarrierOcc,
          show Fin.castLE (le_of_lt u.succ.2) ⟨t.1, ht_lt⟩ = t from Fin.ext rfl] at hs
  have hsum : ((pullbackPFAvoiding y (r + 1) k ℓ 0).filter
        fun αR ↦ rightPopularLen (occupiedSpotSet k ℓ αR) 0 = R).card =
      ∑ αR ∈ (pullbackPFAvoiding y (r + 1) k ℓ 0).filter
          (fun αR ↦ u.succ ∉ occupiedSpotSet k ℓ αR),
        wL (leftBarrierOcc k ℓ u.succ αR) * (1 : ℕ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun αR hαR ↦ ?_
    simp only [hiff αR hαR, wL]
    by_cases h1 : u.succ ∉ occupiedSpotSet k ℓ αR <;>
      by_cases h2 : rightPopularLen (leftBarrierOcc k ℓ u.succ αR) (0 : Fin ((u : ℕ) + 1)) = R <;>
      simp [h1, h2]
  rw [hsum, sum_pullbackPFAvoiding_zero_and_succ_mul y r k ℓ u wL (fun _ ↦ 1)]
  have hterm : ∀ z ∈ Finset.range (y + 1),
      y.choose z * (∑ αL ∈ pullbackPFAvoiding z ((u : ℕ) + 1) k ℓ 0, wL (occupiedSpotSet k ℓ αL)) *
          (∑ _ ∈ pullbackPFAvoiding (y - z) ((r - ((u : ℕ) + 1)) + 1) k ℓ 0, (1 : ℕ)) =
        if z = R then y.choose R * (containedPullbackPF R R k ℓ).card *
          (containedPullbackPF (y - R) (r - R - 1) k ℓ).card else 0 := by
    intro z _
    have hL : ∑ αL ∈ pullbackPFAvoiding z (R + 1) k ℓ 0, wL (occupiedSpotSet k ℓ αL) =
        if z = R then (containedPullbackPF R R k ℓ).card else 0 := by
      trans ∑ _ ∈ pullbackPFAvoiding z (R + 1) k ℓ 0, (if z = R then (1 : ℕ) else 0)
      · exact Finset.sum_congr rfl fun αL hαL ↦ by
          dsimp [wL]; simp only [rightPopularLen_zero_eq_max_iff hαL]
      · split_ifs with hz
        · subst hz; rw [Finset.sum_const, smul_eq_mul, mul_one,
            card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero]
        · simp
    change y.choose z * (∑ αL ∈ pullbackPFAvoiding z (R + 1) k ℓ 0, wL (occupiedSpotSet k ℓ αL)) *
      (∑ _ ∈ pullbackPFAvoiding (y - z) ((r - ((u : ℕ) + 1)) + 1) k ℓ 0, (1 : ℕ)) = _
    rw [hL, Finset.sum_const, smul_eq_mul, mul_one,
      show r - ((u : ℕ) + 1) = r - R - 1 by dsimp [u]; omega,
      ← card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero]
    split_ifs with hz
    · subst hz; rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hRy
  · rfl
  · rw [Finset.mem_range] at hRy; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Enumeration of `(k, ℓ)`-pullback `(z, rL)`-parking functions whose occupied suffix has interior
length `R < rL` (leaving spot `rL - R - 1` vacant). -/
theorem card_filter_suffixOccupiedLen_eq_of_lt {z rL k ℓ R : ℕ} (hR : R < rL) :
    ((pullbackPF z rL k ℓ).filter
        fun αL ↦ suffixOccupiedLen (occupiedSpotSet k ℓ αL) = R).card =
      z.choose R * (pullbackPF (z - R) (rL - R - 1) k ℓ).card *
        (containedPullbackPF R R k ℓ).card := by
  let b' : Fin rL := ⟨rL - R - 1, by omega⟩
  have hb'_sub : rL - 1 - (b' : ℕ) = R := by dsimp [b']; omega
  let wR : Finset (Fin ((rL - 1 - (b' : ℕ)) + 1)) → ℕ :=
    fun occR ↦ if rightPopularLen occR 0 = rL - 1 - (b' : ℕ) then 1 else 0
  have hiff : ∀ αL ∈ pullbackPF z rL k ℓ,
      suffixOccupiedLen (occupiedSpotSet k ℓ αL) = R ↔
        b' ∉ occupiedSpotSet k ℓ αL ∧
          rightPopularLen (rightBarrierOcc k ℓ b' αL) 0 = rL - 1 - (b' : ℕ) := by
    intro αL _; rw [← rightPopularLen_occupiedSpotSet_eq, hb'_sub]
    refine ⟨fun hlen ↦ ?_, fun ⟨hb'_not, hlen⟩ ↦ ?_⟩
    · have hb'_not : b' ∉ occupiedSpotSet k ℓ αL := fun hmem ↦ by
        have h1 : R + 1 ≤ suffixOccupiedLen (occupiedSpotSet k ℓ αL) := by
          refine le_suffixOccupiedLen_iff.mpr ⟨by omega, fun s hs ↦ ?_⟩
          rcases eq_or_lt_of_le hs with heq | hgt
          · exact (show s = b' from Fin.ext (by dsimp [b']; omega)) ▸ hmem
          · exact (le_suffixOccupiedLen_iff.mp (le_of_eq hlen.symm)).2 s (by omega)
        omega
      refine ⟨hb'_not, le_antisymm (by rw [← hb'_sub]; exact rightPopularLen_le _ _)
        (le_rightPopularLen_iff.mpr ⟨by omega, fun t hgt _ ↦ ?_⟩)⟩
      exact (le_suffixOccupiedLen_iff.mp (le_of_eq hlen.symm)).2 t (by dsimp [b'] at hgt; omega)
    · refine le_antisymm ?_ (le_suffixOccupiedLen_iff.mpr ⟨by omega, fun s hs ↦ ?_⟩)
      · by_contra hnot
        exact hb'_not ((le_suffixOccupiedLen_iff.mp (show R + 1 ≤ _ by omega)).2 b'
          (by dsimp [b']; omega))
      · exact (le_rightPopularLen_iff.mp (le_of_eq hlen.symm)).2 s
          (by dsimp [b']; omega) (by have := s.2; dsimp [b']; omega)
  have hsum : ((pullbackPF z rL k ℓ).filter
        fun αL ↦ suffixOccupiedLen (occupiedSpotSet k ℓ αL) = R).card =
      ∑ αL ∈ pullbackPFAvoiding z rL k ℓ b',
        (1 : ℕ) * wR (rightBarrierOcc k ℓ b' αL) := by
    rw [pullbackPFAvoiding_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun αL hαL ↦ ?_
    simp only [hiff αL hαL, wR, one_mul]
    by_cases h1 : b' ∉ occupiedSpotSet k ℓ αL <;>
      by_cases h2 : rightPopularLen (rightBarrierOcc k ℓ b' αL) 0 = rL - 1 - (b' : ℕ) <;>
      simp [h1, h2]
  rw [hsum, sum_pullbackPFAvoiding_mul z rL k ℓ b' (fun _ ↦ 1) wR]
  have hterm : ∀ x ∈ Finset.range (z + 1),
      z.choose x * (∑ _ ∈ pullbackPF x (b' : ℕ) k ℓ, (1 : ℕ)) *
          (∑ αR ∈ pullbackPFAvoiding (z - x) ((rL - 1 - (b' : ℕ)) + 1) k ℓ 0,
            wR (occupiedSpotSet k ℓ αR)) =
        if R ≤ z ∧ x = z - R then z.choose R * (pullbackPF (z - R) (rL - R - 1) k ℓ).card *
          (containedPullbackPF R R k ℓ).card else 0 := by
    intro x hx
    have hxz : x ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hR_sum : ∑ αR ∈ pullbackPFAvoiding (z - x) ((rL - 1 - (b' : ℕ)) + 1) k ℓ 0,
        wR (occupiedSpotSet k ℓ αR) =
        if z - x = R then (containedPullbackPF R R k ℓ).card else 0 := by
      trans ∑ _ ∈ pullbackPFAvoiding (z - x) ((rL - 1 - (b' : ℕ)) + 1) k ℓ 0,
          (if z - x = rL - 1 - (b' : ℕ) then (1 : ℕ) else 0)
      · exact Finset.sum_congr rfl fun αR hαR ↦ by
          dsimp [wR]; simp only [rightPopularLen_zero_eq_max_iff hαR]
      · rw [hb'_sub]; split_ifs with hzx
        · rw [hzx, Finset.sum_const, smul_eq_mul, mul_one,
            card_containedPullbackPF_eq_card_pullbackPFAvoiding_zero]
        · simp
    rw [Finset.sum_const, smul_eq_mul, mul_one, hR_sum]
    by_cases hzx : z - x = R
    · have hcond : R ≤ z ∧ x = z - R := ⟨by omega, by omega⟩
      simp only [hzx, ↓reduceIte]
      simp only [hcond, and_self, ↓reduceIte]
      rw [hcond.2, Nat.choose_symm hcond.1]
    · have hcond : ¬ (R ≤ z ∧ x = z - R) := by omega
      simp only [hzx, hcond, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hRz : R ≤ z
  · simp only [hRz, true_and, Finset.sum_ite_eq', Finset.mem_range,
      show z - R < z + 1 by omega, ↓reduceIte]
  · simp only [hRz, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

end Papers.arxiv_2503_17256
