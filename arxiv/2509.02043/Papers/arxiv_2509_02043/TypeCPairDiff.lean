module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.BoxCounting
public import Papers.arxiv_2509_02043.ShiArrangement
public import Papers.arxiv_2509_02043.TypeCSingle

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Type C Difference-Hyperplane Restrictions of the Shi Arrangement

Formalizes the characteristic quasi-polynomials of the difference-hyperplane restrictions of the
type `C` Shi arrangement `C_m` — namely on `{x_i - x_j = 0}` (Theorem 2.4) and `{x_i - x_j = 1}`
(Theorem 2.5) for `i < j` — together with their deletions and shared pair-restriction box-counting
helpers from Sections 2.4–2.5 of Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and
Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type
D* (`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.AllowedPairBox`,
  `Papers.arxiv_2509_02043.boxEquiv_sub_ne_one_iff`,
  `Papers.arxiv_2509_02043.no_last_false_iff_of_boundary`: shared box-counting and
  betweenness helpers for pair restrictions of `shiTypeC`.
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_diffHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_erase_diffHyp_zero`: restriction and deletion
  formulas for `{x_i - x_j = 0}` (Theorem 2.4).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_diffHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_erase_diffHyp_one`: restriction and deletion
  formulas for `{x_i - x_j = 1}` (Theorem 2.5).

## Source correspondence

- `main.tex` lines 605–674:
  `resCharQuasiPoly_shiTypeC_diffHyp_zero`, `charQuasiPoly_shiTypeC_erase_diffHyp_zero`.
- `main.tex` lines 675–742: `resCharQuasiPoly_shiTypeC_diffHyp_one`,
  `charQuasiPoly_shiTypeC_erase_diffHyp_one`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Hyperplane distinctness and shared pair-restriction counting helpers -/

private lemma doubleCoordHyp_ne_diffHyp {m : ℕ} (k : Fin m) {i j : Fin m} (hij : i < j)
    (c₁ c₂ : ℤ) : doubleCoordHyp k c₁ ≠ diffHyp i j c₂ := by
  intro h
  rw [doubleCoordHyp_def, diffHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, _⟩ | ⟨hα, _⟩
  · have hv := LinearMap.congr_fun hα (Pi.single i (1 : ℤ))
    simp only [LinearMap.smul_apply, LinearMap.proj_apply,
      HyperplaneArrangement.braidForm_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.ne'] at hv
    by_cases hki : k = i <;> simp [hki] at hv
  · have hv := LinearMap.congr_fun hα (Pi.single i (1 : ℤ))
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.neg_apply,
      HyperplaneArrangement.braidForm_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.ne'] at hv
    by_cases hki : k = i <;> simp [hki] at hv

/-- A doubled-coordinate hyperplane never equals a coordinate-sum hyperplane (`i < j`). -/
theorem shiPair_doubleCoordHyp_ne_sumHyp {m : ℕ} (k : Fin m) {i j : Fin m} (hij : i < j)
    (c₁ c₂ : ℤ) : doubleCoordHyp k c₁ ≠ sumHyp i j c₂ := by
  intro h
  rw [doubleCoordHyp_def, sumHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, _⟩ | ⟨hα, _⟩
  · have hv := LinearMap.congr_fun hα (Pi.single i (1 : ℤ))
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'] at hv
    by_cases hki : k = i <;> simp [hki] at hv
  · have hv := LinearMap.congr_fun hα (Pi.single i (1 : ℤ))
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hij.ne'] at hv
    by_cases hki : k = i <;> simp [hki] at hv

/-- A coordinate-difference hyperplane never equals a coordinate-sum hyperplane (`a < b`,
`i < j`). -/
theorem shiPair_diffHyp_ne_sumHyp {m : ℕ} {a b i j : Fin m} (hab : a < b) (hij : i < j)
    (c₁ c₂ : ℤ) : diffHyp a b c₁ ≠ sumHyp i j c₂ := by
  intro h
  rw [diffHyp_def, sumHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, _⟩ | ⟨hα, _⟩
  · have hv := LinearMap.congr_fun hα (Pi.single b (1 : ℤ))
    simp only [HyperplaneArrangement.braidForm_apply, LinearMap.add_apply, LinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hab.ne] at hv
    by_cases hbi : b = i
    · subst b; simp [hij.ne] at hv
    · by_cases hbj : b = j
      · subst b; simp [hij.ne'] at hv
      · simp [hbi, hbj] at hv
  · have hv := LinearMap.congr_fun hα (Pi.single a (1 : ℤ))
    simp only [HyperplaneArrangement.braidForm_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab.ne'] at hv
    by_cases hai : a = i
    · subst a; simp [hij.ne] at hv
    · by_cases haj : a = j
      · subst a; simp [hij.ne'] at hv
      · simp [hai, haj] at hv

private lemma diffHyp_eq_diffHyp_iff {m : ℕ} {a b i j : Fin m} (hab : a < b) (hij : i < j)
    {c₁ c₂ : ℤ} : diffHyp a b c₁ = diffHyp i j c₂ ↔ a = i ∧ b = j ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha; subst hb; subst hc; rfl⟩
  rw [diffHyp_def, diffHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, hc⟩ | ⟨hα, _⟩
  · have hva := LinearMap.congr_fun hα (Pi.single a (1 : ℤ))
    have hvb := LinearMap.congr_fun hα (Pi.single b (1 : ℤ))
    simp only [HyperplaneArrangement.braidForm_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne, Pi.single_eq_of_ne hab.ne'] at hva hvb
    have hai : a = i := by
      by_contra hne
      by_cases haj : a = j
      · subst a; simp [hij.ne'] at hva
      · simp [hne, haj] at hva
    have hbj : b = j := by
      by_contra hne
      by_cases hbi : b = i
      · subst b; simp [hij.ne] at hvb
      · simp [hne, hbi] at hvb
    exact ⟨hai, hbj, hc⟩
  · exfalso
    have hva := LinearMap.congr_fun hα (Pi.single a (1 : ℤ))
    have hvb := LinearMap.congr_fun hα (Pi.single b (1 : ℤ))
    simp only [HyperplaneArrangement.braidForm_apply, LinearMap.neg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne, Pi.single_eq_of_ne hab.ne'] at hva hvb
    have haj : a = j := by
      by_contra hne
      by_cases hai : a = i
      · subst a; simp [hij.ne] at hva
      · simp [hne, hai] at hva
    have hbi : b = i := by
      by_contra hne
      by_cases hbj : b = j
      · subst b; simp [hij.ne'] at hvb
      · simp [hne, hbj] at hvb
    subst haj; subst hbi; exact lt_asymm hab hij

/-- Injectivity of `sumHyp` on ordered index pairs `a < b` and `i < j`. -/
theorem shiPair_sumHyp_eq_sumHyp_iff {m : ℕ} {a b i j : Fin m} (hab : a < b) (hij : i < j)
    {c₁ c₂ : ℤ} : sumHyp a b c₁ = sumHyp i j c₂ ↔ a = i ∧ b = j ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha; subst hb; subst hc; rfl⟩
  rw [sumHyp_def, sumHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, hc⟩ | ⟨hα, _⟩
  · have hva := LinearMap.congr_fun hα (Pi.single a (1 : ℤ))
    have hvb := LinearMap.congr_fun hα (Pi.single b (1 : ℤ))
    simp only [LinearMap.add_apply, LinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne, Pi.single_eq_of_ne hab.ne'] at hva hvb
    have ha : a = i ∨ a = j := by
      by_contra hne; push Not at hne; simp [hne.1, hne.2] at hva
    have hb : b = i ∨ b = j := by
      by_contra hne; push Not at hne; simp [hne.1, hne.2] at hvb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab.ne rfl).elim
    · exact ⟨rfl, rfl, hc⟩
    · exact (lt_asymm hab hij).elim
    · exact (hab.ne rfl).elim
  · exfalso
    have hva := LinearMap.congr_fun hα (Pi.single a (1 : ℤ))
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne'] at hva
    by_cases hai : a = i
    · subst a; simp [hij.ne] at hva
    · by_cases haj : a = j
      · subst a; simp [hij.ne'] at hva
      · simp [hai, haj] at hva

/-- In `ZMod q` with `2 ≤ q`, `1 ≠ 0`. -/
theorem zmod_one_ne_zero_of_two_le {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨hq⟩; exact one_ne_zero

/-- Available box positions when avoiding the odd-`q` forbidden slot `(Fin.last K, false)`. -/
abbrev AllowedPairBox (q K : ℕ) :=
  {p : Fin (K + 1) × Bool // Odd q → p ≠ (Fin.last K, false)}

/-- Cardinality of `AllowedPairBox q ((q - 1) / 2 - m + 1)` is `q - 2 * m + 2`. -/
theorem card_allowedPairBox {q m : ℕ} (hm : 1 ≤ m) (hq : 2 * m + 1 ≤ q) :
    Fintype.card (AllowedPairBox q ((q - 1) / 2 - m + 1)) = q - 2 * m + 2 := by
  classical
  set K := (q - 1) / 2 - m + 1
  by_cases ho : Odd q
  · have heq : Fintype.card (AllowedPairBox q K) =
        Fintype.card {p : Fin (K + 1) × Bool // p ≠ (Fin.last K, false)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [ho])
    rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    rcases ho with ⟨k, rfl⟩; omega
  · have heq : Fintype.card (AllowedPairBox q K) = Fintype.card (Fin (K + 1) × Bool) :=
      Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun p ↦ ⟨p, fun h ↦ (ho h).elim⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rcases Nat.not_odd_iff_even.mp ho with ⟨k, rfl⟩; omega

private lemma card_subtype_ne_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Cardinality of `{x : α // x ≠ a ∧ x ≠ b}` for `a ≠ b` is `Fintype.card α - 2`. -/
theorem card_subtype_ne_two {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  have heq : Fintype.card {x : α // x ≠ a ∧ x ≠ b} =
      Fintype.card {x : α // x ∉ ({a, b} : Finset α)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
  rw [heq, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hab]

/-- Product over `{s : Fin m // s ≠ i ∧ s ≠ j}` split across `< i`, `(i, j)`, and `> j`. -/
theorem shiPair_prod_three_regions {m : ℕ} {i j : Fin m} (hij : i < j)
    (a b c : ℕ) (f : {s : Fin m // s ≠ i ∧ s ≠ j} → ℕ)
    (hlt : ∀ s, s.1 < i → f s = a)
    (hmid : ∀ s, i < s.1 → s.1 < j → f s = b)
    (hgt : ∀ s, j < s.1 → f s = c) :
    ∏ s : {s : Fin m // s ≠ i ∧ s ≠ j}, f s =
      a ^ i.1 * b ^ (j.1 - i.1 - 1) * c ^ (m - (j.1 + 1)) := by
  classical
  let S₁ := Finset.univ.filter fun s : {s : Fin m // s ≠ i ∧ s ≠ j} ↦ s.1 < i
  let S₂ := Finset.univ.filter fun s : {s : Fin m // s ≠ i ∧ s ≠ j} ↦ i < s.1 ∧ s.1 < j
  let S₃ := Finset.univ.filter fun s : {s : Fin m // s ≠ i ∧ s ≠ j} ↦ j < s.1
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ lt_asymm h1 h2.1
  have h13 : Disjoint S₁ S₃ :=
    Finset.disjoint_filter.mpr fun s _ h1 h3 ↦ lt_asymm (lt_trans h1 hij) h3
  have h23 : Disjoint S₂ S₃ := Finset.disjoint_filter.mpr fun s _ h2 h3 ↦ lt_asymm h2.2 h3
  have huniv : (Finset.univ : Finset {s : Fin m // s ≠ i ∧ s ≠ j}) = S₁ ∪ S₂ ∪ S₃ := by
    ext s
    simp only [S₁, S₂, S₃, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_or_gt_of_ne s.2.1 with hsi | his
    · exact Or.inl (Or.inl hsi)
    · rcases lt_or_gt_of_ne s.2.2 with hsj | hjs
      · exact Or.inl (Or.inr ⟨his, hsj⟩)
      · exact Or.inr hjs
  have hc1 : S₁.card = i.1 := by
    have hbij : S₁.card = (Finset.Ico 0 i.1).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.1) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
        (fun k hk ↦ ?_)
      · rw [Finset.mem_Ico]; exact ⟨Nat.zero_le _, (Finset.mem_filter.mp hs).2⟩
      · exact Subtype.ext (Fin.ext h)
      · rw [Finset.mem_Ico] at hk
        have hkm : k < m := lt_trans hk.2 i.2
        have hki : (⟨k, hkm⟩ : Fin m) < i := hk.2
        refine ⟨⟨⟨k, hkm⟩, hki.ne, (lt_trans hki hij).ne⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩
    rw [hbij, Nat.card_Ico]; omega
  have hc2 : S₂.card = j.1 - i.1 - 1 := by
    have hbij : S₂.card = (Finset.Ico (i.1 + 1) j.1).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.1) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
        (fun k hk ↦ ?_)
      · have h := (Finset.mem_filter.mp hs).2
        rw [Finset.mem_Ico]; exact ⟨h.1, h.2⟩
      · exact Subtype.ext (Fin.ext h)
      · rw [Finset.mem_Ico] at hk
        have hkm : k < m := lt_trans hk.2 j.2
        have hik : i < (⟨k, hkm⟩ : Fin m) := hk.1
        have hkj : (⟨k, hkm⟩ : Fin m) < j := hk.2
        refine ⟨⟨⟨k, hkm⟩, hik.ne', hkj.ne⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hkj⟩
    rw [hbij, Nat.card_Ico]; omega
  have hc3 : S₃.card = m - (j.1 + 1) := by
    have hbij : S₃.card = (Finset.Ico (j.1 + 1) m).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.1) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
        (fun k hk ↦ ?_)
      · have h := (Finset.mem_filter.mp hs).2
        rw [Finset.mem_Ico]; exact ⟨h, s.1.2⟩
      · exact Subtype.ext (Fin.ext h)
      · rw [Finset.mem_Ico] at hk
        have hjk : j < (⟨k, hk.2⟩ : Fin m) := hk.1
        refine ⟨⟨⟨k, hk.2⟩, (lt_trans hij hjk).ne', hjk.ne'⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
    rw [hbij, Nat.card_Ico]
  rw [huniv, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.prod_union h12,
    Finset.prod_congr rfl (fun s hs ↦ hlt s (Finset.mem_filter.mp hs).2),
    Finset.prod_congr rfl (fun s hs ↦ hmid s (Finset.mem_filter.mp hs).2.1
      (Finset.mem_filter.mp hs).2.2),
    Finset.prod_congr rfl (fun s hs ↦ hgt s (Finset.mem_filter.mp hs).2),
    Finset.prod_const, Finset.prod_const, Finset.prod_const, hc1, hc2, hc3]

/-- Avoiding column `(M - 1, false)` transfers to avoiding box `(Fin.last K, false)` under any
boundary correspondence satisfying `colBefore`. -/
theorem no_last_false_iff_of_boundary {ι : Type*} [Finite ι] [LinearOrder ι]
    {M K : ℕ} {f : ι → Fin M × Bool} {box : ι → Fin (K + 1) × Bool}
    (hside : ∀ r, (f r).2 = (box r).2)
    (hlast : ∀ r, (f r).1.1 = M - 1 ↔ (box r).1.1 = K ∧ ∀ r', ¬ colBefore box r r') :
    (∀ r, ¬ ((f r).1.1 = M - 1 ∧ (f r).2 = false)) ↔
      (∀ r, box r ≠ (Fin.last K, false)) := by
  have := Fintype.ofFinite ι
  refine ⟨fun hf r hr ↦ ?_, fun hbox r ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun s ↦ box s = (Fin.last K, false)) id
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hu : box u = (Fin.last K, false) := (Finset.mem_filter.mp huS).2
    refine hf u ⟨(hlast u).mpr ⟨by simp [hu, Fin.val_last], fun r' hcb ↦ ?_⟩, by
      rw [hside, hu]⟩
    rw [colBefore_def] at hcb
    rcases hcb with hlt | ⟨heq, hside'⟩
    · have := (box r').1.2; simp only [hu, Fin.lt_def, Fin.val_last] at hlt; omega
    · rcases hside' with ⟨ht, _⟩ | ⟨ht, _, _⟩ | ⟨_, hrf, hlt⟩
      · simp [hu] at ht
      · simp [hu] at ht
      · have hr' : box r' = (Fin.last K, false) :=
          Prod.ext (by rw [← heq, hu]) hrf
        exact not_le_of_gt hlt (hmin r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩))
  · exact hbox r (Prod.ext (Fin.ext (by simpa [Fin.val_last] using ((hlast r).mp h1).1))
      ((hside r).symm.trans h2))

/-- Column-level reformulation of `2 * circleVal q p ≠ 1` (`3 ≤ q`). -/
theorem two_mul_ne_one_iff_last_false {q : ℕ} (hq : 3 ≤ q)
    (p : Fin ((q - 1) / 2) × Bool) :
    2 * circleVal q p ≠ 1 ↔
      (Odd q → ¬ (p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = false)) := by
  rw [ne_eq, two_mul_circleVal_eq_one_iff (by omega)]
  have hpos : 0 < (q - 1) / 2 := by omega
  refine ⟨fun h ho ⟨h1, h2⟩ ↦ h ⟨ho, by omega, h2⟩, fun h ⟨ho, h1, h2⟩ ↦ h ho ⟨by omega, h2⟩⟩

/-- Extensionality for dependent pairs over a pointwise subtype family. -/
theorem sigma_pi_subtype_ext {A B C : Type*} {P : A → B → C → Prop}
    {a₁ a₂ : A} (ha : a₁ = a₂)
    {f₁ : (b : B) → {c : C // P a₁ b c}} {f₂ : (b : B) → {c : C // P a₂ b c}}
    (hf : ∀ b, (f₁ b).1 = (f₂ b).1) :
    (⟨a₁, f₁⟩ : Σ a, (b : B) → {c : C // P a b c}) = ⟨a₂, f₂⟩ := by
  subst ha
  congr 1
  funext b
  exact Subtype.ext (hf b)

/-- Avoiding `circleVal q (f s) - circleVal q (f i₀) = 1` over a convex range above `i₀`
is equivalent under `boxEquiv` to avoiding `box i₀` over that range. -/
theorem boxEquiv_sub_ne_one_iff {α : Type*} [Fintype α] [LinearOrder α]
    {q : ℕ} (hq2 : 2 ≤ q) (hL : Fintype.card α ≤ (q - 1) / 2)
    (box : α → Fin ((q - 1) / 2 - Fintype.card α + 1) × Bool)
    (i₀ : α) (P : α → Prop)
    (hgt : ∀ s, P s → i₀ < s)
    (hbetween : ∀ u c, P u → i₀ < c → c < u → P c) :
    (∀ s, P s →
      circleVal q ((boxEquiv hL box).1 s) - circleVal q ((boxEquiv hL box).1 i₀) ≠ 1) ↔
    (∀ s, P s → box s ≠ box i₀) := by
  classical
  have hvalid := (isValidColConfig_def _ _).mp (boxEquiv hL box).2
  refine ⟨fun hcol s hs heq ↦ ?_, fun hbox s hs h1 ↦ ?_⟩
  · let S := Finset.univ.filter fun u : α ↦ P u ∧ box u = box i₀
    obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S id
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, heq⟩⟩
    obtain ⟨hPu, hbu⟩ := (Finset.mem_filter.mp huS).2
    have hiu : i₀ < u := hgt u hPu
    have hcolne : ((boxEquiv hL box).1 u).1 ≠ ((boxEquiv hL box).1 i₀).1 := hvalid.1 u i₀ hiu.ne'
    refine hcol u hPu ((circleVal_sub_eq_one_iff_of_col_ne hq2 hcolne).mpr ?_)
    have hle_col : ∀ {a b : α}, colBefore box a b → (box a).1.1 ≤ (box b).1.1 := fun hcb ↦ by
      rw [colBefore_def] at hcb
      rcases hcb with hlt | ⟨heq', _⟩
      · exact Nat.le_of_lt hlt
      · exact Nat.le_of_eq (congrArg Fin.val heq')
    cases hi2 : (box i₀).2
    · refine Or.inr ⟨by rw [boxEquiv_side, hbu, hi2], by rw [boxEquiv_side, hi2], ?_⟩
      refine (boxEquiv_col_succ_iff hL box u i₀).mpr ⟨by rw [hbu], ?_, fun c ⟨huc, hci⟩ ↦ ?_⟩
      · rw [colBefore_def]
        exact Or.inr ⟨by rw [hbu], Or.inr (Or.inr ⟨by rw [hbu, hi2], hi2, hiu⟩)⟩
      · have hbc1 : (box c).1 = (box i₀).1 := by
          have h1 := hle_col huc; have h2 := hle_col hci; rw [hbu] at h1; exact Fin.ext (by omega)
        have hbc2 : (box c).2 = false := by
          cases hc2 : (box c).2
          · rfl
          · refine (colBefore_asymm box huc ?_).elim
            rw [colBefore_def]
            exact Or.inr ⟨hbc1.trans (congrArg Prod.fst hbu).symm, Or.inl ⟨hc2, by rw [hbu, hi2]⟩⟩
        rw [colBefore_def] at hci huc
        have hic : i₀ < c := by
          rcases hci with hlt | ⟨_, h2⟩
          · exact (lt_irrefl _ (hbc1 ▸ hlt)).elim
          · rcases h2 with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hlt⟩
            · exact Bool.noConfusion (hbc2.symm.trans h)
            · exact Bool.noConfusion (hbc2.symm.trans h)
            · exact hlt
        have hcu : c < u := by
          rcases huc with hlt | ⟨_, h2⟩
          · exact (lt_irrefl _ ((hbu ▸ hbc1) ▸ hlt)).elim
          · rcases h2 with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hlt⟩
            · exact Bool.noConfusion ((by rw [hbu, hi2] : (box u).2 = false).symm.trans h)
            · exact Bool.noConfusion ((by rw [hbu, hi2] : (box u).2 = false).symm.trans h)
            · exact hlt
        exact not_le_of_gt hcu (hmin c (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbetween u c hPu hic hcu, Prod.ext hbc1 (hbc2.trans hi2.symm)⟩))
    · refine Or.inl ⟨by rw [boxEquiv_side, hbu, hi2], by rw [boxEquiv_side, hi2], ?_⟩
      refine (boxEquiv_col_succ_iff hL box i₀ u).mpr ⟨by rw [hbu], ?_, fun c ⟨hic, hcu⟩ ↦ ?_⟩
      · rw [colBefore_def]
        exact Or.inr ⟨by rw [hbu], Or.inr (Or.inl ⟨hi2, by rw [hbu, hi2], hiu⟩)⟩
      · have hbc1 : (box c).1 = (box i₀).1 := by
          have h1 := hle_col hic; have h2 := hle_col hcu; rw [hbu] at h2; exact Fin.ext (by omega)
        have hbc2 : (box c).2 = true := by
          cases hc2 : (box c).2
          · refine (colBefore_asymm box hcu ?_).elim
            rw [colBefore_def]
            exact Or.inr ⟨(congrArg Prod.fst hbu).trans hbc1.symm, Or.inl ⟨by rw [hbu, hi2], hc2⟩⟩
          · rfl
        rw [colBefore_def] at hic hcu
        have hic' : i₀ < c := by
          rcases hic with hlt | ⟨_, h2⟩
          · exact (lt_irrefl _ (hbc1 ▸ hlt)).elim
          · rcases h2 with ⟨_, h⟩ | ⟨_, _, hlt⟩ | ⟨h, _, _⟩
            · exact Bool.noConfusion (hbc2.symm.trans h)
            · exact hlt
            · exact Bool.noConfusion (hi2.symm.trans h)
        have hcu' : c < u := by
          rcases hcu with hlt | ⟨_, h2⟩
          · exact (lt_irrefl _ ((hbu ▸ hbc1) ▸ hlt)).elim
          · rcases h2 with ⟨_, h⟩ | ⟨_, _, hlt⟩ | ⟨h, _, _⟩
            · exact Bool.noConfusion ((by rw [hbu, hi2] : (box u).2 = true).symm.trans h)
            · exact hlt
            · exact Bool.noConfusion (hbc2.symm.trans h)
        exact not_le_of_gt hcu' (hmin c (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hbetween u c hPu hic' hcu', Prod.ext hbc1 (hbc2.trans hi2.symm)⟩))
  · have his : i₀ < s := hgt s hs
    have hcolne : ((boxEquiv hL box).1 s).1 ≠ ((boxEquiv hL box).1 i₀).1 := hvalid.1 s i₀ his.ne'
    rw [circleVal_sub_eq_one_iff_of_col_ne hq2 hcolne] at h1
    rcases h1 with ⟨hs', hi, hsucc⟩ | ⟨hs', hi, hsucc⟩
    · have hblk := ((boxEquiv_col_succ_iff hL box i₀ s).mp hsucc).1
      rw [boxEquiv_side] at hs' hi
      exact hbox s hs (Prod.ext hblk.symm (hs'.trans hi.symm))
    · have hblk := ((boxEquiv_col_succ_iff hL box s i₀).mp hsucc).1
      rw [boxEquiv_side] at hs' hi
      exact hbox s hs (Prod.ext hblk (hs'.trans hi.symm))

/-! ### 2. Restriction on `{x_i - x_j = 0}` (Theorem 2.4) -/

private lemma mem_modHypRestrictionSet_shiTypeC_diffHyp_zero_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeC m) (diffHyp i j 0) q ↔
      x i = x j ∧
      (∀ s : Fin m, 2 * x s ≠ 0 ∧ 2 * x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        ((a ≠ i ∨ b ≠ j) → x a - x b ≠ 0) ∧
        x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  have hmem : diffHyp i j 0 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne)]
  simp only [mem_modHyperplaneSet_diffHyp, Int.cast_zero, sub_eq_zero]
  constructor
  · rintro ⟨hxij, hall⟩
    refine ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨fun hne ↦ ?_, ?_, ?_, ?_⟩⟩
    · simpa using hall (doubleCoordHyp s 0) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
        (doubleCoordHyp_ne_diffHyp s hij 0 0)
    · simpa using hall (doubleCoordHyp s 1) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
        (doubleCoordHyp_ne_diffHyp s hij 1 0)
    · have hne' : diffHyp a b 0 ≠ diffHyp i j 0 := by
        rw [ne_eq, diffHyp_eq_diffHyp_iff hab hij]; tauto
      simpa using hall (diffHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inl rfl⟩))) hne'
    · have hne' : diffHyp a b 1 ≠ diffHyp i j 0 := by
        rw [ne_eq, diffHyp_eq_diffHyp_iff hab hij]; simp
      simpa using hall (diffHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inr (Or.inl rfl)⟩)))
        hne'
    · simpa using hall (sumHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (shiPair_diffHyp_ne_sumHyp hij hab 0 0).symm
    · simpa using hall (sumHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inr rfl))⟩)))
        (shiPair_diffHyp_ne_sumHyp hij hab 0 1).symm
  · rintro ⟨hxij, h2, hpair⟩
    refine ⟨hxij, fun H' hH' hne ↦ ?_⟩
    rcases mem_shiTypeC_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD
    · simpa using (h2 s).1
    · simpa using (h2 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · have hne' : a ≠ i ∨ b ≠ j := by
          by_contra hc; push Not at hc; exact hne (by rw [hc.1, hc.2])
        simpa using (hpair a b hab).1 hne'
      · simpa using (hpair a b hab).2.1
      · simpa using (hpair a b hab).2.2.1
      · simpa using (hpair a b hab).2.2.2

/-- Characteristic quasi-polynomial of the type `C` Shi arrangement restricted to `{x_i - x_j = 0}`
for `i < j` and `q ≥ 2 m + 1` (Theorem 2.4). -/
theorem resCharQuasiPoly_shiTypeC_diffHyp_zero {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (diffHyp i j 0) q =
      (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ (m - j.1 + i.1) := by
  classical
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq5 : 5 ≤ q := by omega
  let α := {s : Fin m // s ≠ j}
  let i₀ : α := ⟨i, hij.ne⟩
  have hcardα : Fintype.card α = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let M := (q - 1) / 2
  have hL : Fintype.card α ≤ M := by rw [hcardα]; omega
  let K := M - m + 1
  have hKeq : M - Fintype.card α = K := by rw [hcardα]; omega
  let ColCond (f : {f : α → Fin M × Bool // IsValidColConfig M f}) : Prop :=
    (∀ a : α, Odd q → ¬ ((f.1 a).1.1 = M - 1 ∧ (f.1 a).2 = false)) ∧
    (∀ s : α, i < s.1 → s.1 < j →
      circleVal q (f.1 s) - circleVal q (f.1 i₀) ≠ 1)
  have e1 : modHypRestrictionSet (shiTypeC m) (diffHyp i j 0) q ≃
      {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} :=
    { toFun := fun x ↦ by
        have hx := (mem_modHypRestrictionSet_shiTypeC_diffHyp_zero_iff hij).mp x.2
        let f : α → Fin M × Bool :=
          fun a ↦ (circleEquiv q (by omega)).symm ⟨x.1 a.1, (hx.2.1 a.1).1⟩
        have hfval : ∀ a : α, circleVal q (f a) = x.1 a.1 := fun a ↦ by
          dsimp only [f]
          rw [← circleEquiv_apply q (by omega)]
          exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
            ⟨x.1 a.1, (hx.2.1 a.1).1⟩)
        have hvalid : IsValidColConfig M f := by
          rw [isValidColConfig_iff_circleVal (by omega)]
          refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
          · rw [hfval, hfval]
            rcases lt_or_gt_of_ne (fun h ↦ hab (Subtype.ext h)) with hlt | hlt
            · have hp := hx.2.2 a.1 b.1 hlt
              have hneij : a.1 ≠ i ∨ b.1 ≠ j := Or.inr b.2
              exact ⟨sub_ne_zero.mp (hp.1 hneij), hp.2.2.1, hp.2.2.2⟩
            · have hp := hx.2.2 b.1 a.1 hlt
              have hneij : b.1 ≠ i ∨ a.1 ≠ j := Or.inr a.2
              exact ⟨(sub_ne_zero.mp (hp.1 hneij)).symm, by rw [add_comm]; exact hp.2.2.1,
                by rw [add_comm]; exact hp.2.2.2⟩
          · rw [hfval, hfval]; exact (hx.2.2 a.1 b.1 hab).2.1
        refine ⟨⟨f, hvalid⟩, fun a ↦ ?_, fun s his hsj ↦ ?_⟩
        · exact (two_mul_ne_one_iff_last_false (by omega) (f a)).mp
            (by rw [hfval]; exact (hx.2.1 a.1).2)
        · rw [hfval, hfval, hx.1]; exact (hx.2.2 s.1 j hsj).2.1
      invFun := fun f ↦ by
        let x : Fin m → ZMod q := fun s ↦
          if h : s = j then circleVal q (f.1.1 i₀) else circleVal q (f.1.1 ⟨s, h⟩)
        have hxα : ∀ a : α, x a.1 = circleVal q (f.1.1 a) := fun a ↦ by simp [x, a.2]
        have hxj : x j = circleVal q (f.1.1 i₀) := by simp [x]
        have hxi : x i = x j := by rw [hxj]; exact hxα i₀
        have hv := (isValidColConfig_iff_circleVal (by omega) f.1.1).mp f.1.2
        refine ⟨x, (mem_modHypRestrictionSet_shiTypeC_diffHyp_zero_iff hij).mpr
          ⟨hxi, fun s ↦ ?_, fun a b hab ↦ ?_⟩⟩
        · by_cases hsj : s = j
          · subst s; rw [hxj]
            exact ⟨two_mul_circleVal_ne_zero (by omega) _,
              (two_mul_ne_one_iff_last_false (by omega) _).mpr (f.2.1 i₀)⟩
          · rw [hxα ⟨s, hsj⟩]
            exact ⟨two_mul_circleVal_ne_zero (by omega) _,
              (two_mul_ne_one_iff_last_false (by omega) _).mpr (f.2.1 ⟨s, hsj⟩)⟩
        · by_cases haj : a = j
          · subst a; have hbj : b ≠ j := hab.ne'
            have hbi : i₀ < (⟨b, hbj⟩ : α) := show i < b from lt_trans hij hab
            rw [hxj, hxα ⟨b, hbj⟩]
            have hp := hv.1 i₀ ⟨b, hbj⟩ hbi.ne
            exact ⟨fun _ ↦ sub_ne_zero.mpr hp.1, hv.2 i₀ ⟨b, hbj⟩ hbi, hp.2.1, hp.2.2⟩
          · by_cases hbj : b = j
            · subst b; rw [hxα ⟨a, haj⟩, hxj]
              by_cases hai : a = i
              · subst a
                have h2i := two_mul_circleVal_ne_zero (by omega) (f.1.1 i₀)
                have h2i1 := (two_mul_ne_one_iff_last_false (by omega) (f.1.1 i₀)).mpr (f.2.1 i₀)
                refine ⟨fun h ↦ (h.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim,
                  by rw [sub_self]; exact (zmod_one_ne_zero_of_two_le (by omega)).symm,
                  by rw [← two_mul]; exact h2i, by rw [← two_mul]; exact h2i1⟩
              · have hp := hv.1 ⟨a, haj⟩ i₀ (fun h ↦ hai (congrArg Subtype.val h))
                refine ⟨fun _ ↦ sub_ne_zero.mpr hp.1, ?_, hp.2.1, hp.2.2⟩
                rcases lt_or_gt_of_ne hai with hlt | hlt
                · exact hv.2 ⟨a, haj⟩ i₀ hlt
                · exact f.2.2 ⟨a, haj⟩ hlt hab
            · rw [hxα ⟨a, haj⟩, hxα ⟨b, hbj⟩]
              have hp := hv.1 ⟨a, haj⟩ ⟨b, hbj⟩ (fun h ↦ hab.ne (congrArg Subtype.val h))
              exact ⟨fun _ ↦ sub_ne_zero.mpr hp.1, hv.2 ⟨a, haj⟩ ⟨b, hbj⟩ hab, hp.2.1, hp.2.2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; funext s
        have hx := (mem_modHypRestrictionSet_shiTypeC_diffHyp_zero_iff hij).mp x.2
        by_cases hsj : s = j
        · subst s; simp only [↓reduceDIte]
          have h1 : circleVal q ((circleEquiv q (by omega)).symm ⟨x.1 i, (hx.2.1 i).1⟩) =
              x.1 i := by
            rw [← circleEquiv_apply q (by omega)]
            exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
              ⟨x.1 i, (hx.2.1 i).1⟩)
          exact h1.trans hx.1
        · simp only [hsj, ↓reduceDIte]
          rw [← circleEquiv_apply q (by omega)]
          exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
            ⟨x.1 s, (hx.2.1 s).1⟩)
      right_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext; funext a
        apply (circleEquiv q (by omega)).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (by simp [a.2, circleEquiv_apply]) }
  let BoxCond (box : α → Fin (K + 1) × Bool) : Prop :=
    (∀ a : α, Odd q → box a ≠ (Fin.last K, false)) ∧
    (∀ s : α, i < s.1 → s.1 < j → box s ≠ box i₀)
  let eBox : (α → Fin (K + 1) × Bool) ≃ {f : α → Fin M × Bool // IsValidColConfig M f} :=
    (Equiv.arrowCongr (Equiv.refl α)
      (Equiv.prodCongr (finCongr (by omega)).symm (Equiv.refl Bool))).trans (boxEquiv hL)
  have e2 : {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} ≃
      {box : α → Fin (K + 1) × Bool // BoxCond box} :=
    eBox.symm.subtypeEquiv fun f ↦ by
      set box := eBox.symm f
      have hfb : eBox box = f := eBox.apply_symm_apply f
      rw [← hfb]
      set box' : α → Fin (M - Fintype.card α + 1) × Bool :=
        fun a ↦ ((finCongr (by omega)).symm (box a).1, (box a).2)
      have hside : ∀ a : α, ((boxEquiv hL box').1 a).2 = (box a).2 :=
        fun a ↦ boxEquiv_side hL box' a
      have hlast : ∀ a : α, ((boxEquiv hL box').1 a).1.1 = M - 1 ↔
          (box a).1.1 = K ∧ ∀ a', ¬ colBefore box a a' := fun a ↦ by
        rw [boxEquiv_col_eq_last_iff hL (by omega) box' a]
        have hcb : ∀ u v, colBefore box' u v ↔ colBefore box u v := fun u v ↦ by
          rw [colBefore_def, colBefore_def]
          simp only [box', Fin.lt_def, Fin.ext_iff]; rfl
        simp only [box', hKeq, hcb]; rfl
      have hbd := no_last_false_iff_of_boundary hside hlast
      have hmid := boxEquiv_sub_ne_one_iff (by omega) hL box' i₀ (fun s : α ↦ i < s.1 ∧ s.1 < j)
        (fun s hs ↦ hs.1) (fun u c hu hic hcu ↦ ⟨hic, lt_trans hcu hu.2⟩)
      have hbox_eq : ∀ s : α, box' s ≠ box' i₀ ↔ box s ≠ box i₀ := fun s ↦ by
        simp only [box', ne_eq, Prod.ext_iff, Equiv.apply_eq_iff_eq]
      dsimp only [ColCond, BoxCond, eBox, Equiv.trans_apply, Equiv.arrowCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map]
      refine and_congr ?_ ?_
      · constructor
        · intro h a ho; exact (hbd.mp fun r ↦ h r ho) a
        · intro h a ho; exact hbd.mpr (fun r ↦ h r ho) a
      · constructor
        · intro h s his hsj
          exact (hbox_eq s).mp (hmid.mp (fun u hu ↦ h u hu.1 hu.2) s ⟨his, hsj⟩)
        · intro h s his hsj
          exact hmid.mpr (fun u hu ↦ (hbox_eq u).mpr (h u hu.1 hu.2)) s ⟨his, hsj⟩
  let β := {s : Fin m // s ≠ i ∧ s ≠ j}
  have e3 : {box : α → Fin (K + 1) × Bool // BoxCond box} ≃
      Σ u₀ : AllowedPairBox q K,
        (s : β) → {u : AllowedPairBox q K // i < s.1 → s.1 < j → u ≠ u₀} :=
    { toFun := fun ⟨box, h1, h2⟩ ↦
        ⟨⟨box i₀, h1 i₀⟩, fun s ↦
          ⟨⟨box ⟨s.1, s.2.2⟩, h1 ⟨s.1, s.2.2⟩⟩, fun his hsj heq ↦
            h2 ⟨s.1, s.2.2⟩ his hsj (congrArg Subtype.val heq)⟩⟩
      invFun := fun ⟨u₀, g⟩ ↦
        ⟨fun a ↦ if h : a.1 = i then u₀.1 else (g ⟨a.1, h, a.2⟩).1.1,
         fun a ho ↦ by
           by_cases h : a.1 = i
           · simp only [h, ↓reduceDIte]; exact u₀.2 ho
           · simp only [h, ↓reduceDIte]; exact (g ⟨a.1, h, a.2⟩).1.2 ho,
         fun s his hsj heq ↦ by
           have hne : s.1 ≠ i := his.ne'
           simp only [hne, ↓reduceDIte, i₀] at heq
           exact (g ⟨s.1, hne, s.2⟩).2 his hsj (Subtype.ext heq)⟩
      left_inv := fun ⟨box, _, _⟩ ↦ by
        apply Subtype.ext; funext a
        by_cases h : a.1 = i
        · simp only [h, ↓reduceDIte]; exact congrArg box (Subtype.ext h.symm)
        · simp only [h, ↓reduceDIte]; exact congrArg box (Subtype.ext rfl)
      right_inv := fun ⟨u₀, g⟩ ↦ by
        refine sigma_pi_subtype_ext (P := fun (u₀ : AllowedPairBox q K) (s : β)
            (u : AllowedPairBox q K) ↦ i < s.1 → s.1 < j → u ≠ u₀) ?_ fun s ↦ ?_
        · exact Subtype.ext (by simp [i₀])
        · apply Subtype.ext; dsimp only; simp only [s.2.1, ↓reduceDIte]
          exact congrArg (fun t : β ↦ (g t).1.1) (Subtype.ext rfl) }
  rw [resCharQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hU : Fintype.card (AllowedPairBox q K) = q - 2 * m + 2 := card_allowedPairBox (by omega) hq
  have hfiber : ∀ u₀ : AllowedPairBox q K,
      Fintype.card ((s : β) → {u : AllowedPairBox q K // i < s.1 → s.1 < j → u ≠ u₀}) =
        (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m + 2) ^ (m - (j.1 + 1)) := fun u₀ ↦ by
    rw [Fintype.card_pi]
    refine shiPair_prod_three_regions hij _ _ _ _ (fun s hsi ↦ ?_) (fun s his hsj ↦ ?_)
      (fun s hjs ↦ ?_)
    · have : Fintype.card {u : AllowedPairBox q K // i < s.1 → s.1 < j → u ≠ u₀} =
          Fintype.card (AllowedPairBox q K) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun u ↦ ⟨u, fun his _ ↦ (lt_asymm hsi his).elim⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [this, hU]
    · have : Fintype.card {u : AllowedPairBox q K // i < s.1 → s.1 < j → u ≠ u₀} =
          Fintype.card {u : AllowedPairBox q K // u ≠ u₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [his, hsj])
      rw [this, card_subtype_ne_one, hU]; omega
    · have : Fintype.card {u : AllowedPairBox q K // i < s.1 → s.1 < j → u ≠ u₀} =
          Fintype.card (AllowedPairBox q K) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun u ↦ ⟨u, fun _ hsj ↦ (lt_asymm hjs hsj).elim⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [this, hU]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, hU, smul_eq_mul]
  have hexp : 1 + i.1 + (m - (j.1 + 1)) = m - j.1 + i.1 := by have := hij; have := j.2; omega
  rw [← hexp, pow_add, pow_add, pow_one]; ring

/-- Characteristic quasi-polynomial of the deletion `C_m \ {x_i - x_j = 0}` for `i < j` and
`q ≥ 2 m + 1` (Theorem 2.4 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeC_erase_diffHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeC m).erase (diffHyp i j 0)) q =
      (q - 2 * m) ^ m +
        (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ (m - j.1 + i.1) := by
  have hmem : diffHyp i j 0 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩))
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne) hq0,
    charQuasiPoly_shiTypeC hq, resCharQuasiPoly_shiTypeC_diffHyp_zero i j hij hq]

/-! ### 3. Restriction on `{x_i - x_j = 1}` (Theorem 2.5) -/

private lemma mem_modHypRestrictionSet_shiTypeC_diffHyp_one_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeC m) (diffHyp i j 1) q ↔
      x i - x j = 1 ∧
      (∀ s : Fin m, 2 * x s ≠ 0 ∧ 2 * x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        x a - x b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → x a - x b ≠ 1) ∧
        x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  have hmem : diffHyp i j 1 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne)]
  simp only [mem_modHyperplaneSet_diffHyp, Int.cast_one]
  constructor
  · rintro ⟨hxij, hall⟩
    refine ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨?_, fun hne ↦ ?_, ?_, ?_⟩⟩
    · simpa using hall (doubleCoordHyp s 0) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
        (doubleCoordHyp_ne_diffHyp s hij 0 1)
    · simpa using hall (doubleCoordHyp s 1) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
        (doubleCoordHyp_ne_diffHyp s hij 1 1)
    · have hne' : diffHyp a b 0 ≠ diffHyp i j 1 := by
        rw [ne_eq, diffHyp_eq_diffHyp_iff hab hij]; simp
      simpa using hall (diffHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inl rfl⟩))) hne'
    · have hne' : diffHyp a b 1 ≠ diffHyp i j 1 := by
        rw [ne_eq, diffHyp_eq_diffHyp_iff hab hij]; tauto
      simpa using hall (diffHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inr (Or.inl rfl)⟩)))
        hne'
    · simpa using hall (sumHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inl rfl))⟩)))
        (shiPair_diffHyp_ne_sumHyp hij hab 1 0).symm
    · simpa using hall (sumHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inr rfl))⟩)))
        (shiPair_diffHyp_ne_sumHyp hij hab 1 1).symm
  · rintro ⟨hxij, h2, hpair⟩
    refine ⟨hxij, fun H' hH' hne ↦ ?_⟩
    rcases mem_shiTypeC_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD
    · simpa using (h2 s).1
    · simpa using (h2 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · simpa using (hpair a b hab).1
      · have hne' : a ≠ i ∨ b ≠ j := by
          by_contra hc; push Not at hc; exact hne (by rw [hc.1, hc.2])
        simpa using (hpair a b hab).2.1 hne'
      · simpa using (hpair a b hab).2.2.1
      · simpa using (hpair a b hab).2.2.2

/-- Characteristic quasi-polynomial of the type `C` Shi arrangement restricted to `{x_i - x_j = 1}`
for `i < j` and `q ≥ 2 m + 1` (Theorem 2.5). -/
theorem resCharQuasiPoly_shiTypeC_diffHyp_one {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (diffHyp i j 1) q =
      (q - 2 * m) ^ (m - j.1 + i.1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) := by
  classical
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq5 : 5 ≤ q := by omega
  let M := (q - 1) / 2
  have hmM : m ≤ M := by omega
  let K := M - m + 1
  have hK1 : 1 ≤ K := by omega
  have e1 : modHypRestrictionSet (shiTypeC m) (diffHyp i j 1) q ≃
      {f : {f : Fin m → Fin M × Bool // IsAdjDiffColConfig M i j f} //
        ∀ r : Fin m, Odd q → ¬ ((f.1 r).1.1 = M - 1 ∧ (f.1 r).2 = false)} :=
    { toFun := fun x ↦ by
        have hx := (mem_modHypRestrictionSet_shiTypeC_diffHyp_one_iff hij).mp x.2
        let f : Fin m → Fin M × Bool :=
          fun r ↦ (circleEquiv q (by omega)).symm ⟨x.1 r, (hx.2.1 r).1⟩
        have hfval : ∀ r : Fin m, circleVal q (f r) = x.1 r := fun r ↦ by
          dsimp only [f]
          rw [← circleEquiv_apply q (by omega)]
          exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
            ⟨x.1 r, (hx.2.1 r).1⟩)
        have hcolne : ∀ a b : Fin m, a ≠ b → (f a).1 ≠ (f b).1 := fun a b hab ↦ by
          rw [← circleVal_ne_and_add_ne_zero_iff (by omega), hfval, hfval]
          rcases lt_or_gt_of_ne hab with hlt | hlt
          · exact ⟨sub_ne_zero.mp (hx.2.2 a b hlt).1, (hx.2.2 a b hlt).2.2.1⟩
          · exact ⟨(sub_ne_zero.mp (hx.2.2 b a hlt).1).symm,
              by rw [add_comm]; exact (hx.2.2 b a hlt).2.2.1⟩
        have hadj : IsAdjDiffColConfig M i j f := by
          rw [isAdjDiffColConfig_def]
          refine ⟨hcolne, ?_, fun a b ha hb heq ↦ ?_, fun a b hab hne ha hb heq ↦ ?_,
            fun a b hab hne ha hb heq ↦ ?_⟩
          · exact (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne i j hij.ne)).mp
              (by rw [hfval, hfval]; exact hx.1)
          · have hab : a ≠ b := fun h ↦ by subst h; nomatch ha.symm.trans hb
            have h1 : x.1 a + x.1 b = 1 := by
              rw [← hfval, ← hfval]
              exact (circleVal_add_eq_one_iff_of_col_ne (by omega) (hcolne a b hab)).mpr
                (Or.inl ⟨ha, hb, heq⟩)
            rcases lt_or_gt_of_ne hab with hlt | hlt
            · exact (hx.2.2 a b hlt).2.2.2 h1
            · exact (hx.2.2 b a hlt).2.2.2 (by rw [add_comm]; exact h1)
          · have hne' : a ≠ i ∨ b ≠ j := by
              by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
            exact (hx.2.2 a b hab).2.1 hne' (by
              rw [← hfval, ← hfval]
              exact (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne a b hab.ne)).mpr
                (Or.inl ⟨ha, hb, heq⟩))
          · have hne' : a ≠ i ∨ b ≠ j := by
              by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
            exact (hx.2.2 a b hab).2.1 hne' (by
              rw [← hfval, ← hfval]
              exact (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne a b hab.ne)).mpr
                (Or.inr ⟨ha, hb, heq⟩))
        exact ⟨⟨f, hadj⟩, fun r ↦ (two_mul_ne_one_iff_last_false (by omega) (f r)).mp
          (by rw [hfval]; exact (hx.2.1 r).2)⟩
      invFun := fun f ↦ by
        let x : Fin m → ZMod q := fun r ↦ circleVal q (f.1.1 r)
        obtain ⟨h1, hpair, h2, h3, h4⟩ := (isAdjDiffColConfig_def M i j f.1.1).mp f.1.2
        refine ⟨x, (mem_modHypRestrictionSet_shiTypeC_diffHyp_one_iff hij).mpr
          ⟨(circleVal_sub_eq_one_iff_of_col_ne (by omega) (h1 i j hij.ne)).mpr hpair,
           fun r ↦ ⟨two_mul_circleVal_ne_zero (by omega) _,
             (two_mul_ne_one_iff_last_false (by omega) _).mpr (f.2 r)⟩,
           fun a b hab ↦ ?_⟩⟩
        obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff (by omega)).mpr (h1 a b hab.ne)
        refine ⟨sub_ne_zero.mpr hne, fun hneij hsub1 ↦ ?_, hadd0, fun hadd1 ↦ ?_⟩
        · rcases (circleVal_sub_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hsub1 with
            ⟨ha, hb, e⟩ | ⟨ha, hb, e⟩
          · exact h3 a b hab (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; tauto) ha hb e
          · exact h4 a b hab (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; tauto) ha hb e
        · rcases (circleVal_add_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hadd1 with
            ⟨ha, hb, e⟩ | ⟨hb, ha, e⟩
          · exact h2 a b ha hb e
          · exact h2 b a hb ha e
      left_inv := fun x ↦ by
        apply Subtype.ext; funext r; dsimp only
        have hx := (mem_modHypRestrictionSet_shiTypeC_diffHyp_one_iff hij).mp x.2
        rw [← circleEquiv_apply q (by omega)]
        exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
          ⟨x.1 r, (hx.2.1 r).1⟩)
      right_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext; funext r
        apply (circleEquiv q (by omega)).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (circleEquiv_apply q (by omega) _).symm }
  have e2 : {f : {f : Fin m → Fin M × Bool // IsAdjDiffColConfig M i j f} //
        ∀ r : Fin m, Odd q → ¬ ((f.1 r).1.1 = M - 1 ∧ (f.1 r).2 = false)} ≃
      {box : {box : Fin m → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
        ∀ r : Fin m, Odd q → box.1 r ≠ (Fin.last K, false)} :=
    (adjDiffBoxEquiv i j hij hmM).subtypeEquiv fun f ↦ by
      have hbd := no_last_false_iff_of_boundary
        (fun r ↦ (adjDiffBoxEquiv_side i j hij hmM f r).symm)
        (adjDiffBoxEquiv_col_eq_last_iff i j hij hmM f)
      constructor
      · intro h r ho; exact (hbd.mp fun s ↦ h s ho) r
      · intro h r ho; exact hbd.mpr (fun s ↦ h s ho) r
  let Param := {p : Fin K × Bool // Odd q → p.2 = false → p.1.1 + 1 < K}
  let forbid1 (p : Param) : AllowedPairBox q K :=
    if h : p.1.2 = true then
      ⟨(p.1.1.castSucc, false), fun _ heq ↦ by
        have := congrArg (fun x ↦ x.1.1) heq; simp only [Fin.val_castSucc, Fin.val_last] at this
        have := p.1.1.2; omega⟩
    else
      ⟨(p.1.1.succ, true), fun _ heq ↦ Bool.noConfusion (congrArg Prod.snd heq)⟩
  let forbidLT (p : Param) : AllowedPairBox q K :=
    if h : p.1.2 = true then
      ⟨(p.1.1.succ, true), fun _ heq ↦ Bool.noConfusion (congrArg Prod.snd heq)⟩
    else
      ⟨(p.1.1.castSucc, false), fun _ heq ↦ by
        have := congrArg (fun x ↦ x.1.1) heq; simp only [Fin.val_castSucc, Fin.val_last] at this
        have := p.1.1.2; omega⟩
  let forbidGT (p : Param) : AllowedPairBox q K :=
    if h : p.1.2 = true then
      ⟨(p.1.1.castSucc, true), fun _ heq ↦ Bool.noConfusion (congrArg Prod.snd heq)⟩
    else
      ⟨(p.1.1.succ, false), fun ho heq ↦ by
        have := congrArg (fun x ↦ x.1.1) heq; simp only [Fin.val_succ, Fin.val_last] at this
        have := p.2 ho (Bool.eq_false_iff.mpr h); omega⟩
  let β := {s : Fin m // s ≠ i ∧ s ≠ j}
  let FiberPred (p : Param) (s : β) (u : AllowedPairBox q K) : Prop :=
    u ≠ forbid1 p ∧ (s.1 < i → u ≠ forbidLT p) ∧ (j < s.1 → u ≠ forbidGT p)
  have e3 : {box : {box : Fin m → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
        ∀ r : Fin m, Odd q → box.1 r ≠ (Fin.last K, false)} ≃
      Σ p : Param, (s : β) → {u : AllowedPairBox q K // FiberPred p s u} :=
    { toFun := fun ⟨⟨box, hadj⟩, hno⟩ ↦ by
        obtain ⟨hside, hcond⟩ := (isAdjDiffBox_def i j box).mp hadj
        have hpcond : ∀ (hj : (box j).2 = true), (box j).1.1 < K := fun hj ↦ by
          simp only [hj, ↓reduceIte] at hcond
          have := (box i).1.2; omega
        have hpcondF : ∀ (hj : ¬ (box j).2 = true), (box i).1.1 < K := fun hj ↦ by
          have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
          simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond
          have := (box j).1.2; omega
        have hpoddF : ∀ (hj : ¬ (box j).2 = true),
            Odd q → false = false → (box i).1.1 + 1 < K := fun hj ho _ ↦ by
          have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
          simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond
          have hne := hno j ho
          have : (box j).1.1 ≠ K := fun hk ↦
            hne (Prod.ext (Fin.ext (by simpa [Fin.val_last] using hk)) hjf)
          have := (box j).1.2; omega
        let p : Param :=
          if hj : (box j).2 = true then
            ⟨(⟨(box j).1.1, hpcond hj⟩, true), fun _ h ↦ Bool.noConfusion h⟩
          else
            ⟨(⟨(box i).1.1, hpcondF hj⟩, false), hpoddF hj⟩
        refine ⟨p, fun s ↦ ⟨⟨box s.1, hno s.1⟩, ?_, ?_, ?_⟩⟩
        · by_cases hj : (box j).2 = true
          · simp only [hj, ↓reduceIte] at hcond
            intro heq; apply hcond.2.1 s.1
            have hv := congrArg Subtype.val heq
            simpa [forbid1, p, hj, Fin.ext_iff] using hv
          · have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
            simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond
            intro heq; apply hcond.2.1 s.1
            have hv := congrArg Subtype.val heq
            refine Prod.ext (Fin.ext ?_) (by simpa [forbid1, p, hj] using congrArg Prod.snd hv)
            have h1 := congrArg (fun x ↦ x.1.1) hv
            simp only [forbid1, p, hj, ↓reduceDIte, Bool.false_eq_true, Fin.val_succ] at h1
            dsimp only at *; omega
        · intro hsi heq
          have hv := congrArg Subtype.val heq
          by_cases hj : (box j).2 = true
          · simp only [hj, ↓reduceIte] at hcond
            have hbi : box s.1 = ((box i).1, true) := by
              refine Prod.ext (Fin.ext ?_)
                (by simpa [forbidLT, p, hj] using congrArg Prod.snd hv)
              have h1 := congrArg (fun x ↦ x.1.1) hv
              simp only [forbidLT, p, hj, ↓reduceDIte, Fin.val_succ] at h1
              dsimp only at *; omega
            exact not_le_of_gt hsi (hcond.2.2.2 s.1 hbi)
          · have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
            simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond
            have hbi : box s.1 = ((box i).1, false) := by
              refine Prod.ext (Fin.ext ?_)
                (by simpa [forbidLT, p, hj] using congrArg Prod.snd hv)
              simpa [forbidLT, p, hj] using congrArg (fun x ↦ x.1.1) hv
            exact not_le_of_gt hsi (hcond.2.2.1 s.1 hbi)
        · intro hjs heq
          have hv := congrArg Subtype.val heq
          by_cases hj : (box j).2 = true
          · simp only [hj, ↓reduceIte] at hcond
            have hbj : box s.1 = ((box j).1, true) := by
              refine Prod.ext (Fin.ext ?_)
                (by simpa [forbidGT, p, hj] using congrArg Prod.snd hv)
              simpa [forbidGT, p, hj] using congrArg (fun x ↦ x.1.1) hv
            exact not_le_of_gt hjs (hcond.2.2.1 s.1 hbj)
          · have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
            simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond
            have hbj : box s.1 = ((box j).1, false) := by
              refine Prod.ext (Fin.ext ?_)
                (by simpa [forbidGT, p, hj] using congrArg Prod.snd hv)
              have h1 := congrArg (fun x ↦ x.1.1) hv
              simp only [forbidGT, p, hj, ↓reduceDIte, Bool.false_eq_true, Fin.val_succ] at h1
              dsimp only at *; omega
            exact not_le_of_gt hjs (hcond.2.2.2 s.1 hbj)
      invFun := fun ⟨p, g⟩ ↦ by
        let box : Fin m → Fin (K + 1) × Bool := fun r ↦
          if hri : r = i then if p.1.2 then (p.1.1.succ, true) else (p.1.1.castSucc, false)
          else if hrj : r = j then if p.1.2 then (p.1.1.castSucc, true) else (p.1.1.succ, false)
          else (g ⟨r, hri, hrj⟩).1.1
        have hbi : box i = if p.1.2 then (p.1.1.succ, true) else (p.1.1.castSucc, false) := by
          simp [box]
        have hbj : box j = if p.1.2 then (p.1.1.castSucc, true) else (p.1.1.succ, false) := by
          simp [box, hij.ne']
        have hadj : IsAdjDiffBox i j box := by
          rw [isAdjDiffBox_def]
          cases hp2 : p.1.2
          · simp only [hbi, hbj, hp2, Bool.false_eq_true, ↓reduceIte, Fin.val_succ,
              Fin.val_castSucc, true_and]
            refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
            · by_cases hri : r = i
              · subst r; simp [hbi, hp2] at hr
              · by_cases hrj : r = j
                · subst r; simp [hbj, hp2] at hr
                · simp only [box, hri, hrj, ↓reduceDIte] at hr
                  exact (g ⟨r, hri, hrj⟩).2.1 (Subtype.ext (by simp [forbid1, hp2, hr]))
            · by_cases hri : r = i
              · subst r; exact le_rfl
              · by_cases hrj : r = j
                · subst r; exact hij.le
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  exact (g ⟨r, hri, hrj⟩).2.2.1 hlt (Subtype.ext (by simp [forbidLT, hp2, hr]))
            · by_cases hri : r = i
              · subst r; exact hij.le
              · by_cases hrj : r = j
                · subst r; exact le_rfl
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  exact (g ⟨r, hri, hrj⟩).2.2.2 hlt (Subtype.ext (by simp [forbidGT, hp2, hr]))
          · simp only [hbi, hbj, hp2, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, true_and]
            refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
            · by_cases hri : r = i
              · subst r; simp [hbi, hp2] at hr
              · by_cases hrj : r = j
                · subst r; simp [hbj, hp2] at hr
                · simp only [box, hri, hrj, ↓reduceDIte] at hr
                  exact (g ⟨r, hri, hrj⟩).2.1 (Subtype.ext (by simp [forbid1, hp2, hr]))
            · by_cases hri : r = i
              · subst r; exact hij.le
              · by_cases hrj : r = j
                · subst r; exact le_rfl
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  exact (g ⟨r, hri, hrj⟩).2.2.2 hlt (Subtype.ext (by simp [forbidGT, hp2, hr]))
            · by_cases hri : r = i
              · subst r; exact le_rfl
              · by_cases hrj : r = j
                · subst r; exact hij.le
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  exact (g ⟨r, hri, hrj⟩).2.2.1 hlt (Subtype.ext (by simp [forbidLT, hp2, hr]))
        have hno : ∀ r : Fin m, Odd q → box r ≠ (Fin.last K, false) := fun r ho ↦ by
          by_cases hri : r = i
          · subst r; rw [hbi]; cases hp2 : p.1.2
            · intro heq; have := congrArg (fun x ↦ x.1.1) heq
              simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, Fin.val_last] at this
              have := p.1.1.2; omega
            · simp
          · by_cases hrj : r = j
            · subst r; rw [hbj]; cases hp2 : p.1.2
              · intro heq; have := congrArg (fun x ↦ x.1.1) heq
                simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_last] at this
                have := p.2 ho hp2; omega
              · simp
            · simp only [box, hri, hrj, ↓reduceDIte]; exact (g ⟨r, hri, hrj⟩).1.2 ho
        exact ⟨⟨box, hadj⟩, hno⟩
      left_inv := fun ⟨⟨box, hadj⟩, hno⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; funext r
        obtain ⟨hside, hcond⟩ := (isAdjDiffBox_def i j box).mp hadj
        by_cases hj : (box j).2 = true
        · simp only [hj, ↓reduceIte] at hcond
          by_cases hri : r = i
          · subst r; dsimp only; simp only [dite_eq_left hj, ↓reduceDIte, ↓reduceIte]
            exact Prod.ext (Fin.ext hcond.1.symm) (hside.trans hj).symm
          · by_cases hrj : r = j
            · subst r; dsimp only; simp only [dite_eq_left hj, hij.ne', ↓reduceDIte, ↓reduceIte]
              exact Prod.ext (Fin.ext rfl) hj.symm
            · dsimp only; simp only [hri, hrj, ↓reduceDIte]
        · have hjf : (box j).2 = false := Bool.eq_false_iff.mpr hj
          simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond
          by_cases hri : r = i
          · subst r; dsimp only
            simp only [dite_eq_right hj, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            exact Prod.ext (Fin.ext rfl) (hside.trans hjf).symm
          · by_cases hrj : r = j
            · subst r; dsimp only
              simp only [dite_eq_right hj, hij.ne', Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              exact Prod.ext (Fin.ext hcond.1.symm) hjf.symm
            · dsimp only; simp only [hri, hrj, ↓reduceDIte]
      right_inv := fun ⟨p, g⟩ ↦ by
        rcases p with ⟨⟨p1, false | true⟩, hp⟩
        · refine sigma_pi_subtype_ext (P := FiberPred) ?_ fun s ↦ ?_
          · apply Subtype.ext; apply Prod.ext
            · apply Fin.ext; simp [hij.ne']
            · simp [hij.ne']
          · apply Subtype.ext; dsimp only
            simp only [s.2.1, s.2.2, ↓reduceDIte]
            exact congrArg (fun t : β ↦ (g t).1.1) (Subtype.ext rfl)
        · refine sigma_pi_subtype_ext (P := FiberPred) ?_ fun s ↦ ?_
          · apply Subtype.ext; apply Prod.ext
            · apply Fin.ext; simp [hij.ne']
            · simp [hij.ne']
          · apply Subtype.ext; dsimp only
            simp only [s.2.1, s.2.2, ↓reduceDIte]
            exact congrArg (fun t : β ↦ (g t).1.1) (Subtype.ext rfl) }
  rw [resCharQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hU : Fintype.card (AllowedPairBox q K) = q - 2 * m + 2 := card_allowedPairBox (by omega) hq
  have hP : Fintype.card Param = q - 2 * m := by
    by_cases ho : Odd q
    · have heq : Fintype.card Param =
          Fintype.card {p : Fin K × Bool // p ≠ (⟨K - 1, by omega⟩, false)} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by
          simp only [ho, true_implies, ne_eq, Prod.ext_iff, Fin.ext_iff]
          rcases p with ⟨p1, false | true⟩
          · simp; have := p1.2; omega
          · simp)
      rw [heq, card_subtype_ne_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rcases ho with ⟨k, rfl⟩; omega
    · have heq : Fintype.card Param = Fintype.card (Fin K × Bool) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun p ↦ ⟨p, fun h _ ↦ (ho h).elim⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rcases Nat.not_odd_iff_even.mp ho with ⟨k, rfl⟩; omega
  have hfiber : ∀ p : Param,
      Fintype.card ((s : β) → {u : AllowedPairBox q K // FiberPred p s u}) =
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m) ^ (m - (j.1 + 1)) := fun p ↦ by
    have hne1LT : forbid1 p ≠ forbidLT p := by
      intro h; have hv := congrArg (fun x ↦ x.1.2) h
      cases hp2 : p.1.2 <;> simp [forbid1, forbidLT, hp2] at hv
    have hne1GT : forbid1 p ≠ forbidGT p := by
      intro h; have hv := congrArg (fun x ↦ x.1.2) h
      cases hp2 : p.1.2 <;> simp [forbid1, forbidGT, hp2] at hv
    rw [Fintype.card_pi]
    refine shiPair_prod_three_regions hij _ _ _ _ (fun s hsi ↦ ?_) (fun s his hsj ↦ ?_)
      (fun s hjs ↦ ?_)
    · have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
          Fintype.card {u : AllowedPairBox q K // u ≠ forbid1 p ∧ u ≠ forbidLT p} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
          simp [FiberPred, hsi, not_lt.mpr (lt_trans hsi hij).le])
      rw [this, card_subtype_ne_two hne1LT, hU]; omega
    · have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
          Fintype.card {u : AllowedPairBox q K // u ≠ forbid1 p} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
          simp [FiberPred, not_lt.mpr his.le, not_lt.mpr hsj.le])
      rw [this, card_subtype_ne_one, hU]; omega
    · have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
          Fintype.card {u : AllowedPairBox q K // u ≠ forbid1 p ∧ u ≠ forbidGT p} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
          simp [FiberPred, hjs, not_lt.mpr (lt_trans hij hjs).le])
      rw [this, card_subtype_ne_two hne1GT, hU]; omega
  simp only [hfiber, Finset.sum_const, Finset.card_univ, hP, smul_eq_mul]
  have hexp : 1 + i.1 + (m - (j.1 + 1)) = m - j.1 + i.1 := by have := hij; have := j.2; omega
  rw [← hexp, pow_add, pow_add, pow_one]; ring

/-- Characteristic quasi-polynomial of the deletion `C_m \ {x_i - x_j = 1}` for `i < j` and
`q ≥ 2 m + 1` (Theorem 2.5 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeC_erase_diffHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeC m).erase (diffHyp i j 1)) q =
      (q - 2 * m) ^ m +
        (q - 2 * m) ^ (m - j.1 + i.1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) := by
  have hmem : diffHyp i j 1 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩))
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne) hq0,
    charQuasiPoly_shiTypeC hq, resCharQuasiPoly_shiTypeC_diffHyp_one i j hij hq]

end Papers.arxiv_2509_02043
