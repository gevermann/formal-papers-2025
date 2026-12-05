module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, Lihong Yang, "A Self-Conjugate
   Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts", arXiv:2503.00896,
   https://arxiv.org/abs/2503.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2503_00896.Characterization

/-!
# Structural Lemmas for Largest-Size Partitions in $\mathcal{DS}(t)$ (`arXiv:2503.00896`)

Lean 4 formalization of the five structural lemmas in Section 3 (`Lemma \ref{lle1}`,
`Lemma \ref{lle2}`, `Lemma \ref{llea}`, `Lemma \ref{lle3}`, and `Lemma \ref{lle4}`) of
Huan Xiong and Lihong Yang, *A Self-Conjugate Partition Analog of $(t, t + 1)$-Core Partitions
with Distinct Parts* (`main.tex`):

1. **Hook difference & extremality API**: `YoungDiagram.mainDiagDiff`, `betaDescElem` helpers,
   `Nat.Partition.hook_sum_dsLargestSize_iff_forall_le`, and `two_le_durfee_of_largest`.
2. **Endpoint exclusion (`Lemma \ref{lle1}`)**: `mem_and_notMem_of_largest_dsHookSets`.
3. **Consecutive difference bounds (`Lemma \ref{lle2}`)**: `diff_bounds_of_largest_dsHookSets`
   ($4 \le d_i \le 6$ for $t \ge 6$).
4. **Reflection & $6$-gap monotonicity (`Lemma \ref{llea}`, `Lemma \ref{lle3}`)**:
   `two_mul_add_four_sub_mem_of_largest` and `diff_eq_six_of_lt_of_largest`.
5. **Transition index bounds (`Lemma \ref{lle4}`)**: `YoungDiagram.IsMainDiagDiffSplit`,
   explicit hook formulas, `existsUnique_isMainDiagDiffSplit_of_largest`, and
   `largest_transition_bounds`.

## Main declarations

- `YoungDiagram.mainDiagDiff`, `YoungDiagram.mainDiagDiff_eq_betaDescElem_sub`,
  `Nat.Partition.two_le_durfee_of_largest`.
- `YoungDiagram.mem_and_notMem_of_largest_dsHookSets`,
  `Nat.Partition.mainDiagHooks_of_largest_ge_three` (`Lemma \ref{lle1}`).
- `YoungDiagram.diff_bounds_of_largest_dsHookSets`, `Nat.Partition.mainDiagDiff_bounds_of_largest`,
  `Nat.Partition.mainDiagDiff_eq_four_or_six_of_largest` (`Lemma \ref{lle2}`).
- `YoungDiagram.two_mul_add_four_sub_mem_of_largest`,
  `Nat.Partition.two_mul_add_four_sub_mem_of_largest` (`Lemma \ref{llea}`).
- `YoungDiagram.diff_eq_six_of_lt_of_largest`,
  `Nat.Partition.mainDiagDiff_eq_six_of_lt_of_largest` (`Lemma \ref{lle3}`).
- `YoungDiagram.IsMainDiagDiffSplit`, `YoungDiagram.mainDiagHook_of_lt_split`,
  `YoungDiagram.mainDiagHook_of_split_le`,
  `Nat.Partition.existsUnique_isMainDiagDiffSplit_of_largest`,
  `Nat.Partition.isMainDiagDiffSplit_of_transition_of_largest`,
  `Nat.Partition.largest_transition_bounds` (`Lemma \ref{lle4}`).

## Source correspondence

- `main.tex`:
  - `d_i` (lines 268–270): `YoungDiagram.mainDiagDiff`.
  - `Lemma \ref{lle1}` (624–640), `Lemma \ref{lle2}` (696–736), `Lemma \ref{llea}` (738–743),
    `Lemma \ref{lle3}` (813–819), `Lemma \ref{lle4}` (823–837).
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_00896

namespace YoungDiagram
open _root_.YoungDiagram

/-! ### Part 1: Hook Difference & Extremality Bridge API -/

/-- The `i`-th **main diagonal hook difference**
`d_i(μ) = μ.mainDiagHook i - μ.mainDiagHook (i + 1)` of a Young diagram `μ`. -/
def mainDiagDiff (μ : YoungDiagram) (i : ℕ) : ℕ :=
  μ.mainDiagHook i - μ.mainDiagHook (i + 1)

/-- Definitional formula for `YoungDiagram.mainDiagDiff`. -/
theorem mainDiagDiff_def (μ : YoungDiagram) (i : ℕ) :
    mainDiagDiff μ i = μ.mainDiagHook i - μ.mainDiagHook (i + 1) := rfl

/-- Evaluation formula for `YoungDiagram.mainDiagDiff`. -/
@[simp, grind =]
theorem mainDiagDiff_apply (μ : YoungDiagram) (i : ℕ) :
    mainDiagDiff μ i = μ.mainDiagHook i - μ.mainDiagHook (i + 1) := rfl

/-- Expresses `mainDiagDiff μ i` directly as the difference of consecutive entries of
`betaDescElem μ.mainDiagHooks`. -/
theorem mainDiagDiff_eq_betaDescElem_sub (μ : YoungDiagram) {i : ℕ} (hi : i + 1 < μ.durfee) :
    mainDiagDiff μ i =
      betaDescElem μ.mainDiagHooks ⟨i, μ.card_mainDiagHooks.symm ▸ Nat.lt_of_succ_lt hi⟩ -
        betaDescElem μ.mainDiagHooks ⟨i + 1, μ.card_mainDiagHooks.symm ▸ hi⟩ := by
  rw [mainDiagDiff_apply, betaDescElem_mainDiagHooks, betaDescElem_mainDiagHooks]

private theorem image_betaDescElem (S : Finset ℕ) :
    Finset.univ.image (betaDescElem S) = S :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact betaDescElem_mem S r)
    (by rw [Finset.card_image_of_injective _ (strictAnti_betaDescElem S).injective,
      Finset.card_fin])

/-- Every element of a finite set `S : Finset ℕ` occurs as `betaDescElem S r` for some
index `r : Fin S.card`. -/
theorem exists_betaDescElem_eq {S : Finset ℕ} {h : ℕ} (hh : h ∈ S) :
    ∃ r : Fin S.card, betaDescElem S r = h := by
  have him : h ∈ Finset.univ.image (betaDescElem S) := (image_betaDescElem S).symm ▸ hh
  rcases Finset.mem_image.mp him with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

/-- No element of `S` lies strictly between consecutive entries `betaDescElem S ⟨i + 1, hi⟩` and
`betaDescElem S ⟨i, _⟩`. -/
theorem not_mem_Ioo_betaDescElem {S : Finset ℕ} {i : ℕ} (hi : i + 1 < S.card)
    {x : ℕ} (hx : x ∈ S) :
    ¬ (betaDescElem S ⟨i + 1, hi⟩ < x ∧ x < betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  rintro ⟨hlt1, hlt2⟩
  obtain ⟨r, rfl⟩ := exists_betaDescElem_eq hx
  have hr1 : (r : ℕ) < i + 1 := by
    by_contra! hle
    have hle' : (⟨i + 1, hi⟩ : Fin S.card) ≤ r := Fin.le_iff_val_le_val.mpr hle
    exact (strictAnti_betaDescElem S).antitone hle' |>.not_gt hlt1
  have hr0 : i < (r : ℕ) := by
    by_contra! hle
    have hle' : r ≤ ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.le_iff_val_le_val.mpr hle
    exact (strictAnti_betaDescElem S).antitone hle' |>.not_gt hlt2
  omega

/-- If `h ∈ S` upper-bounds every member of `S`, then `betaDescElem S ⟨0, _⟩ = h`. -/
theorem betaDescElem_zero_eq_of_max {S : Finset ℕ} {h : ℕ} (hh : h ∈ S)
    (hmax : ∀ y ∈ S, y ≤ h) (hpos : 0 < S.card) :
    betaDescElem S ⟨0, hpos⟩ = h := by
  obtain ⟨r, rfl⟩ := exists_betaDescElem_eq hh
  have hle1 : betaDescElem S ⟨0, hpos⟩ ≤ betaDescElem S r :=
    hmax _ (betaDescElem_mem S ⟨0, hpos⟩)
  have hle2 : betaDescElem S r ≤ betaDescElem S ⟨0, hpos⟩ :=
    (strictAnti_betaDescElem S).antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  exact le_antisymm hle1 hle2

/-- In any hook set `S ∈ dsHookSets t`, consecutive `betaDescElem` entries have even difference. -/
theorem even_betaDescElem_sub_of_dsHookSets {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    {i : ℕ} (hi : i + 1 < S.card) :
    Even (betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩) := by
  obtain ⟨a, ha⟩ := odd_of_mem_dsHookSets hS (betaDescElem_mem S ⟨i, Nat.lt_of_succ_lt hi⟩)
  obtain ⟨b, hb⟩ := odd_of_mem_dsHookSets hS (betaDescElem_mem S ⟨i + 1, hi⟩)
  have hlt : betaDescElem S ⟨i + 1, hi⟩ < betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    strictAnti_betaDescElem S (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  exact ⟨a - b, by omega⟩

/-- In any hook set `S ∈ dsHookSets t`, consecutive `betaDescElem` entries differ by at least `4`.
-/
theorem four_le_betaDescElem_sub_of_dsHookSets {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    {i : ℕ} (hi : i + 1 < S.card) :
    4 ≤ betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ := by
  have hds := mem_dsHookSets_iff.mp hS
  have hlt : betaDescElem S ⟨i + 1, hi⟩ < betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    strictAnti_betaDescElem S (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  exact (isDSHookSet_iff.mp hds).2.1 _ (betaDescElem_mem S ⟨i, Nat.lt_of_succ_lt hi⟩)
    _ (betaDescElem_mem S ⟨i + 1, hi⟩) hlt

/-- If consecutive entries of `S ∈ dsHookSets t` do not differ by `≥ 8`, then their difference lies
in `[4, 6]`. -/
theorem betaDescElem_sub_le_six_of_not_eight_le {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    {i : ℕ} (hi : i + 1 < S.card)
    (hnot : ¬ 8 ≤ betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩) :
    4 ≤ betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ ∧
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ ≤ 6 := by
  have h4 := four_le_betaDescElem_sub_of_dsHookSets hS hi
  obtain ⟨k, hk⟩ := even_betaDescElem_sub_of_dsHookSets hS hi; omega

/-- If consecutive entries of `S ∈ dsHookSets t` differ by at most `6`, then their difference is
either `4` or `6`. -/
theorem betaDescElem_sub_eq_four_or_six {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    {i : ℕ} (hi : i + 1 < S.card)
    (hle : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ ≤ 6) :
    betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 4 ∨
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6 := by
  have h4 := four_le_betaDescElem_sub_of_dsHookSets hS hi
  obtain ⟨k, hk⟩ := even_betaDescElem_sub_of_dsHookSets hS hi; omega

private theorem exists_step_ge_and_le_of_betaDescElem {S : Finset ℕ} {a b : Fin S.card}
    (hab : a < b) {L U : ℕ} (hU : U ≤ betaDescElem S a) (hL : betaDescElem S b ≤ L)
    (hLU : L < U) (hgap : ∀ x ∈ S, ¬ (L < x ∧ x < U)) :
    ∃ r : ℕ, a.1 ≤ r ∧ r + 1 ≤ b.1 ∧ ∃ hr1 : r + 1 < S.card,
      U ≤ betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1⟩ ∧ betaDescElem S ⟨r + 1, hr1⟩ ≤ L := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < S.card, a.1 ≤ k ∧ betaDescElem S ⟨k, hk⟩ ≤ L :=
    ⟨b.1, b.2, hab.le, hL⟩
  let r₁ := Nat.find hex
  obtain ⟨hr₁, har₁, hleL⟩ := Nat.find_spec hex
  have ha_lt : a.1 < r₁ := by
    rcases eq_or_lt_of_le har₁ with heq | hlt
    · rw [show (⟨r₁, hr₁⟩ : Fin S.card) = a from Fin.ext heq.symm] at hleL; omega
    · exact hlt
  let r := r₁ - 1
  have hr_succ : r + 1 = r₁ := Nat.sub_add_cancel (by omega)
  have hr1 : r + 1 < S.card := hr_succ ▸ hr₁
  have hrb : r + 1 ≤ b.1 := hr_succ ▸ Nat.find_min' hex ⟨b.2, hab.le, hL⟩
  have hnot := Nat.find_min hex (by omega : r < r₁)
  have hLlt : L < betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1⟩ := by
    by_contra! hle; exact hnot ⟨Nat.lt_of_succ_lt hr1, by omega, hle⟩
  have hUle : U ≤ betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1⟩ := by
    by_contra! hlt; exact hgap _ (betaDescElem_mem S _) ⟨hLlt, hlt⟩
  exact ⟨r, by omega, hrb, hr1, hUle,
    by simpa only [show (⟨r + 1, hr1⟩ : Fin S.card) = ⟨r₁, hr₁⟩ from Fin.ext hr_succ] using hleL⟩

private theorem isDSHookSet_union_of_subset {t : ℕ} {S S₀ A : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hsub : S₀ ⊆ S) (hA : IsDSHookSet t A)
    (hcross : ∀ a ∈ A, ∀ y ∈ S₀,
      (y < a → 4 ≤ a - y) ∧ (a < y → 4 ≤ y - a) ∧ a + y ≠ 2 * t ∧ a + y ≠ 2 * t + 2) :
    IsDSHookSet t (A ∪ S₀) := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hAds := isDSHookSet_iff.mp hA
  rw [isDSHookSet_iff]
  refine ⟨Finset.union_subset hAds.1 (hsub.trans hds.1), fun x hx y hy hyx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rcases Finset.mem_union.mp hx with hxA | hxS <;> rcases Finset.mem_union.mp hy with hyA | hyS
    · exact hAds.2.1 x hxA y hyA hyx
    · exact (hcross x hxA y hyS).1 hyx
    · exact (hcross y hyA x hxS).2.1 hyx
    · exact hds.2.1 x (hsub hxS) y (hsub hyS) hyx
  · rcases Finset.mem_union.mp hx with hxA | hxS <;> rcases Finset.mem_union.mp hy with hyA | hyS
    · exact hAds.2.2 x hxA y hyA
    · exact (hcross x hxA y hyS).2.2
    · have hc := (hcross y hyA x hxS).2.2; exact ⟨by omega, by omega⟩
    · exact hds.2.2 x (hsub hxS) y (hsub hyS)

private theorem false_of_replace_dsHookSet {t : ℕ} {S A B : Finset ℕ}
    (hmax : ∀ U ∈ dsHookSets t, ∑ y ∈ U, y ≤ ∑ y ∈ S, y)
    (hS : S ∈ dsHookSets t) (hB : B ⊆ S) (hA : IsDSHookSet t A)
    (hcross : ∀ a ∈ A, ∀ y ∈ S \ B,
      (y < a → 4 ≤ a - y) ∧ (a < y → 4 ≤ y - a) ∧ a + y ≠ 2 * t ∧ a + y ≠ 2 * t + 2)
    (hdisj : Disjoint A (S \ B)) (hsum : ∑ b ∈ B, b < ∑ a ∈ A, a) : False := by
  have hT := isDSHookSet_union_of_subset hS Finset.sdiff_subset hA hcross
  have hle := hmax _ (mem_dsHookSets_iff.mpr hT)
  have hsum_union : ∑ x ∈ A ∪ (S \ B), x = (∑ a ∈ A, a) + ∑ y ∈ S \ B, y := Finset.sum_union hdisj
  have hsum_sdiff : (∑ b ∈ B, b) + ∑ y ∈ S \ B, y = ∑ y ∈ S, y := by
    rw [add_comm]; exact Finset.sum_sdiff hB
  omega

private theorem false_of_insert_singleton_dsHookSet {t a : ℕ} {S B : Finset ℕ}
    (hmax : ∀ U ∈ dsHookSets t, ∑ y ∈ U, y ≤ ∑ y ∈ S, y)
    (hS : S ∈ dsHookSets t) (hB : B ⊆ S) (haq : a ∈ qSet t) (ha_not : a ∉ S)
    (hcross : ∀ y ∈ S \ B,
      (y < a → 4 ≤ a - y) ∧ (a < y → 4 ≤ y - a) ∧ a + y ≠ 2 * t ∧ a + y ≠ 2 * t + 2)
    (hsum : ∑ b ∈ B, b < a) : False := by
  have ha' := mem_qSet_iff.mp haq
  refine false_of_replace_dsHookSet hmax hS hB (A := {a}) ?_ ?_ ?_ (by simpa)
  · rw [isDSHookSet_iff]
    refine ⟨Finset.singleton_subset_iff.mpr haq, fun u hu v hv _ ↦ ?_, fun u hu v hv ↦ ?_⟩ <;>
      rw [Finset.mem_singleton] at hu hv <;> subst hu hv <;> omega
  · intro u hu y hy; rw [Finset.mem_singleton.mp hu]; exact hcross y hy
  · exact Finset.disjoint_singleton_left.mpr fun hm ↦ ha_not (Finset.mem_sdiff.mp hm).1

private theorem false_of_replace_pair_dsHookSet {t a₁ a₂ : ℕ} {S B : Finset ℕ}
    (hmax : ∀ U ∈ dsHookSets t, ∑ y ∈ U, y ≤ ∑ y ∈ S, y)
    (hS : S ∈ dsHookSets t) (hB : B ⊆ S)
    (ha1q : a₁ ∈ qSet t) (ha2q : a₂ ∈ qSet t) (ha1_not : a₁ ∉ S) (ha2_not : a₂ ∉ S)
    (hgap12 : a₂ + 4 ≤ a₁) (hsum12 : a₁ + a₂ ≠ 2 * t ∧ a₁ + a₂ ≠ 2 * t + 2)
    (hcross1 : ∀ y ∈ S \ B,
      (y < a₁ → 4 ≤ a₁ - y) ∧ (a₁ < y → 4 ≤ y - a₁) ∧ a₁ + y ≠ 2 * t ∧ a₁ + y ≠ 2 * t + 2)
    (hcross2 : ∀ y ∈ S \ B,
      (y < a₂ → 4 ≤ a₂ - y) ∧ (a₂ < y → 4 ≤ y - a₂) ∧ a₂ + y ≠ 2 * t ∧ a₂ + y ≠ 2 * t + 2)
    (hsum : ∑ b ∈ B, b < a₁ + a₂) : False := by
  have hq1 := mem_qSet_iff.mp ha1q; have hq2 := mem_qSet_iff.mp ha2q
  refine false_of_replace_dsHookSet hmax hS hB (A := {a₁, a₂}) ?_ ?_ ?_ ?_
  · rw [isDSHookSet_iff]
    refine ⟨fun y hy ↦ ?_, fun u hu v hv _ ↦ ?_, fun u hu v hv ↦ ?_⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at *
    · rcases hy with rfl | rfl <;> assumption
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
  · intro u hu y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> [exact hcross1 y hy; exact hcross2 y hy]
  · refine Finset.disjoint_left.mpr fun u hu hy ↦ ?_
    have hyS := (Finset.mem_sdiff.mp hy).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> [exact ha1_not hyS; exact ha2_not hyS]
  · rwa [Finset.sum_pair (by omega)]

private theorem false_of_monotone_shift_dsHookSet {t : ℕ} {S : Finset ℕ}
    (hmax : ∀ U ∈ dsHookSets t, ∑ y ∈ U, y ≤ ∑ y ∈ S, y)
    (f : ℕ → ℕ) (hq : ∀ x ∈ S, f x ∈ qSet t)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → f x + 4 ≤ f y)
    (hsum2 : ∀ x ∈ S, ∀ y ∈ S, f x + f y ≠ 2 * t ∧ f x + f y ≠ 2 * t + 2)
    (hle : ∀ x ∈ S, x ≤ f x) (hx₀ : ∃ x₀ ∈ S, x₀ < f x₀) : False := by
  have hinj : Set.InjOn f (S : Set ℕ) := fun x hx y hy hxy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have := hmono x hx y hy hlt; omega
    · rfl
    · have := hmono y hy x hx hgt; omega
  have hT : IsDSHookSet t (S.image f) := by
    rw [isDSHookSet_iff]
    refine ⟨fun u hu ↦ ?_, fun u hu v hv hvu ↦ ?_, fun u hu v hv ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; exact hq x hx
    · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have := hmono x hx y hy hxy; omega
      · exact False.elim (hvu.ne rfl)
      · have := hmono y hy x hx hyx; omega
    · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩; exact hsum2 x hx y hy
  have hle' := hmax _ (mem_dsHookSets_iff.mpr hT)
  rw [Finset.sum_image hinj] at hle'
  obtain ⟨x₀, hx₀S, hx₀lt⟩ := hx₀
  have hsumlt := Finset.sum_lt_sum (fun x hx ↦ hle x hx) ⟨x₀, hx₀S, hx₀lt⟩
  omega

/-- For `6 ≤ t`, any maximal hook set `S ∈ dsHookSets t` has at least `2` elements. -/
theorem two_le_card_of_largest_dsHookSets {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y) :
    2 ≤ S.card := by
  by_contra! hlt
  have hle_sum : ∑ y ∈ S, y ≤ 2 * t - 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have ha : a ∈ qSet t := (isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)).1
        (Finset.mem_singleton_self a)
      have hlt2 := lt_two_mul_of_mem_qSet ha
      rw [Finset.sum_singleton]; omega
  rcases eq_or_lt_of_le ht with rfl | ht7
  · have hT : ({11, 5} : Finset ℕ) ∈ dsHookSets 6 := by
      rw [mem_dsHookSets_iff, isDSHookSet_iff]
      refine ⟨fun y hy ↦ ?_, fun a ha b hb _ ↦ ?_, fun a ha b hb ↦ ?_⟩ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at *
      · rcases hy with rfl | rfl <;> rw [mem_qSet_iff]
        · exact ⟨by omega, ⟨5, by omega⟩, by omega, by omega⟩
        · exact ⟨by omega, ⟨2, by omega⟩, by omega, by omega⟩
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    have hle := hmax {11, 5} hT
    have hsum : ∑ y ∈ ({11, 5} : Finset ℕ), y = 16 := by decide
    omega
  · let T : Finset ℕ := {2 * t - 1, 2 * t - 5}
    have hT : T ∈ dsHookSets t := by
      rw [mem_dsHookSets_iff, isDSHookSet_iff]
      refine ⟨fun y hy ↦ ?_, fun a ha b hb _ ↦ ?_, fun a ha b hb ↦ ?_⟩ <;>
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at *
      · rcases hy with rfl | rfl <;> rw [mem_qSet_iff]
        · exact ⟨by omega, ⟨t - 1, by omega⟩, by omega, by omega⟩
        · exact ⟨by omega, ⟨t - 3, by omega⟩, by omega, by omega⟩
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    have hle := hmax T hT
    have hsum : ∑ y ∈ T, y = 4 * t - 6 := by dsimp only [T]; rw [Finset.sum_pair (by omega)]; omega
    omega

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- For any graded partition `x : Σ n : ℕ, n.Partition`, the sum of its main diagonal hook
lengths equals `x.1`. -/
theorem sum_mainDiagHooks_eq_fst (x : Σ n : ℕ, n.Partition) :
    ∑ y ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks, y = x.1 := sum_mainDiagHooks_eq x.2

/-- A partition `x ∈ dsPartitionSet t` attains the largest size `dsLargestSize t` if and only if
its main diagonal hook set maximizes the element sum over `YoungDiagram.dsHookSets t`. -/
theorem hook_sum_dsLargestSize_iff_forall_le {t : ℕ} {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) :
    x.1 = dsLargestSize t ↔
      ∀ T ∈ YoungDiagram.dsHookSets t,
        ∑ y ∈ T, y ≤ ∑ y ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks, y := by
  rw [dsLargestSize_eq_max'_dsHookSets]
  conv_lhs => lhs; rw [← sum_mainDiagHooks_eq_fst x]
  have hS := mainDiagHooks_mem_dsHookSets hx
  constructor
  · intro heq T hT; rw [heq]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun U : Finset ℕ ↦ ∑ h ∈ U, h) hT)
  · intro hforall; refine le_antisymm
      (Finset.le_max' _ _ (Finset.mem_image_of_mem (fun U : Finset ℕ ↦ ∑ h ∈ U, h) hS))
      (Finset.max'_le _ _ _ fun s hs ↦ ?_)
    rcases Finset.mem_image.mp hs with ⟨T, hT, rfl⟩; exact hforall T hT

/-- If `x ∈ dsPartitionSet t` has largest size `dsLargestSize t`, then every hook set in
`YoungDiagram.dsHookSets t` has element sum at most that of `x`'s main diagonal hooks. -/
theorem forall_sum_le_of_dsLargestSize {t : ℕ} {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t) :
    ∀ T ∈ YoungDiagram.dsHookSets t,
      ∑ y ∈ T, y ≤ ∑ y ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks, y :=
  (hook_sum_dsLargestSize_iff_forall_le hx).mp hmax

/-- For `6 ≤ t`, any largest-size partition in $\mathcal{DS}(t)$ has Durfee square size at
least `2`. -/
theorem two_le_durfee_of_largest {t : ℕ} (ht : 6 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t) :
    2 ≤ (YoungDiagram.ofPartition x.2).durfee := by
  rw [← YoungDiagram.card_mainDiagHooks]
  exact YoungDiagram.two_le_card_of_largest_dsHookSets ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax)

end Nat.Partition

/-! ### Part 2: Endpoint Inclusion and Exclusions (`Lemma \ref{lle1}`) -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- For `3 ≤ t`, every maximal hook set `S ∈ dsHookSets t` contains `2 * t - 1` and excludes
`1`, `3`, and `2 * t - 3`. -/
theorem mem_and_notMem_of_largest_dsHookSets {t : ℕ} (ht : 3 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y) :
    2 * t - 1 ∈ S ∧ 1 ∉ S ∧ 3 ∉ S ∧ 2 * t - 3 ∉ S := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hmem : 2 * t - 1 ∈ S := by
    by_contra hnot
    let B : Finset ℕ := S ∩ {1, 3, 2 * t - 3}
    have hB_sub : B ⊆ S := Finset.inter_subset_left
    have hno3 : ¬ (3 ∈ B ∧ 2 * t - 3 ∈ B) := fun ⟨h3, h23⟩ ↦
      (hds.2.2 3 (Finset.mem_inter.mp h3).1 (2 * t - 3) (Finset.mem_inter.mp h23).1).1 (by omega)
    have hB_le : ∑ b ∈ B, b ≤ 1 + (2 * t - 3) := by
      have hsub : B ⊆ {1, 3, 2 * t - 3} := Finset.inter_subset_right
      by_cases h23 : 2 * t - 3 ∈ B
      · have h3n : 3 ∉ B := fun h3 ↦ hno3 ⟨h3, h23⟩
        have hsub2 : B ⊆ {1, 2 * t - 3} := fun x hx ↦ by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;>
            [exact Or.inl rfl; exact False.elim (h3n hx); exact Or.inr rfl]
        calc ∑ b ∈ B, b ≤ ∑ b ∈ ({1, 2 * t - 3} : Finset ℕ), b :=
            Finset.sum_le_sum_of_subset hsub2
          _ = 1 + (2 * t - 3) := Finset.sum_pair (by omega)
      · have hsub2 : B ⊆ ({1, 3} : Finset ℕ) := fun x hx ↦ by
          have := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;>
            [exact Or.inl rfl; exact Or.inr rfl; exact False.elim (h23 hx)]
        have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ ↦ x) hsub2
        rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)] at hle; omega
    refine false_of_insert_singleton_dsHookSet hmax hS hB_sub
        (mem_qSet_iff.mpr ⟨by omega, ⟨t - 1, by omega⟩, by omega, by omega⟩) hnot (fun y hy ↦ ?_)
        (by omega)
    rw [Finset.mem_sdiff, Finset.mem_inter] at hy; have hyS := hy.1
    have hynot : y ≠ 1 ∧ y ≠ 3 ∧ y ≠ 2 * t - 3 :=
      ⟨fun h1 ↦ by simp [h1] at hy, fun h1 ↦ by simp [h1] at hy, fun h1 ↦ by simp [h1] at hy⟩
    obtain ⟨hylt, ⟨k, hk⟩, _⟩ := mem_qSet_iff.mp (hds.1 hyS)
    have hyne : y ≠ 2 * t - 1 := fun heq ↦ hnot (heq ▸ hyS)
    exact ⟨fun _ ↦ by omega, fun _ ↦ False.elim (by omega), by omega, by omega⟩
  refine ⟨hmem, fun h1 ↦ (hds.2.2 1 h1 (2 * t - 1) hmem).1 (by omega),
    fun h3 ↦ (hds.2.2 3 h3 (2 * t - 1) hmem).2 (by omega), fun h23 ↦ ?_⟩
  have h4 := hds.2.1 (2 * t - 1) hmem (2 * t - 3) h23 (by omega); omega

/-- For `3 ≤ t`, in any maximal hook set `S ∈ dsHookSets t`, `betaDescElem S ⟨0, _⟩ = 2 * t - 1`. -/
theorem betaDescElem_zero_of_largest_dsHookSets {t : ℕ} (ht : 3 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    (hpos : 0 < S.card) :
    betaDescElem S ⟨0, hpos⟩ = 2 * t - 1 := by
  have hmem := (mem_and_notMem_of_largest_dsHookSets ht hS hmax).1
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  refine betaDescElem_zero_eq_of_max hmem (fun y hy ↦ ?_) hpos
  have := lt_two_mul_of_mem_qSet (hds.1 hy)
  omega

/-- For `3 ≤ t`, every element `x` of a maximal hook set `S ∈ dsHookSets t` satisfies
`5 ≤ x ∧ x ≤ 2 * t - 1`. -/
theorem five_le_of_mem_largest_dsHookSets {t : ℕ} (ht : 3 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {x : ℕ} (hx : x ∈ S) :
    5 ≤ x ∧ x ≤ 2 * t - 1 := by
  have h1 := mem_and_notMem_of_largest_dsHookSets ht hS hmax
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hq := mem_qSet_iff.mp (hds.1 hx)
  obtain ⟨k, rfl⟩ := hq.2.1
  have hne1 : 2 * k + 1 ≠ 1 := fun heq ↦ h1.2.1 (heq ▸ hx)
  have hne3 : 2 * k + 1 ≠ 3 := fun heq ↦ h1.2.2.1 (heq ▸ hx)
  omega

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- For `3 ≤ t`, the main diagonal hook set of any largest-size partition in $\mathcal{DS}(t)$
contains `2 * t - 1` and excludes `1`, `3`, and `2 * t - 3`. -/
theorem mainDiagHooks_of_largest_ge_three {t : ℕ} (ht : 3 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t) :
    2 * t - 1 ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks ∧
      1 ∉ (YoungDiagram.ofPartition x.2).mainDiagHooks ∧
      3 ∉ (YoungDiagram.ofPartition x.2).mainDiagHooks ∧
      2 * t - 3 ∉ (YoungDiagram.ofPartition x.2).mainDiagHooks :=
  YoungDiagram.mem_and_notMem_of_largest_dsHookSets ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax)

end Nat.Partition

/-! ### Part 3: Consecutive Hook Difference Bounds (`Lemma \ref{lle2}`) -/

namespace YoungDiagram
open _root_.YoungDiagram

private theorem lle2_case1 {t : ℕ} {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {h₀ h₁ : ℕ} (hdiff : 8 ≤ h₀ - h₁) (hno : ∀ x ∈ S, ¬ (h₁ < x ∧ x < h₀))
    (hl0 : h₀ ∈ qLeft t) (hl1 : h₁ ∈ qLeft t) : False := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hq0 := mem_qLeft_iff.mp hl0
  have hq1 := mem_qLeft_iff.mp hl1
  obtain ⟨k₀, hk₀⟩ := hq0.2.2
  let x := h₀ - 4
  have hx_not : x ∉ S := fun hxS ↦ hno x hxS ⟨by omega, by omega⟩
  let B : Finset ℕ := S ∩ {2 * t + 4 - h₀, 2 * t + 6 - h₀}
  have hB_sub : B ⊆ S := Finset.inter_subset_left
  have hB_sum : ∑ b ∈ B, b ≤ 2 * t + 6 - h₀ := by
    have hsub : B ⊆ {2 * t + 4 - h₀, 2 * t + 6 - h₀} := Finset.inter_subset_right
    have hnot2 : ¬ (2 * t + 4 - h₀ ∈ B ∧ 2 * t + 6 - h₀ ∈ B) := by
      rintro ⟨ha, hb⟩
      have h4 := hds.2.1 _ (Finset.mem_inter.mp hb).1 _ (Finset.mem_inter.mp ha).1 (by omega)
      omega
    by_cases h6 : 2 * t + 6 - h₀ ∈ B
    · have h4n : 2 * t + 4 - h₀ ∉ B := fun h4 ↦ hnot2 ⟨h4, h6⟩
      have hsub1 : B ⊆ {2 * t + 6 - h₀} := fun y hy ↦ by
        rcases Finset.mem_insert.mp (hsub hy) with rfl | hy'
        · exact False.elim (h4n hy)
        · exact hy'
      simpa using Finset.sum_le_sum_of_subset hsub1
    · have hsub1 : B ⊆ {2 * t + 4 - h₀} := fun y hy ↦ by
        rcases Finset.mem_insert.mp (hsub hy) with rfl | hy'
        · exact Finset.mem_singleton_self _
        · exact False.elim (h6 (Finset.mem_singleton.mp hy' ▸ hy))
      have hle : ∑ b ∈ B, b ≤ 2 * t + 4 - h₀ := by simpa using Finset.sum_le_sum_of_subset hsub1
      omega
  refine false_of_insert_singleton_dsHookSet hmax hS hB_sub
      (mem_qSet_iff.mpr ⟨by omega, ⟨k₀ - 2, by omega⟩, by omega, by omega⟩) hx_not
      (fun y hy ↦ ?_) (by omega)
  rw [Finset.mem_sdiff, Finset.mem_inter] at hy; have hyS := hy.1
  have hynot : y ≠ 2 * t + 4 - h₀ ∧ y ≠ 2 * t + 6 - h₀ :=
    ⟨fun h1 ↦ by simp [h1] at hy, fun h1 ↦ by simp [h1] at hy⟩
  have hnoy := hno y hyS
  exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega, by omega⟩

private theorem lle2_shift_aux {t : ℕ} (h₀ h₁ v L : ℕ) {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    (hh₁ : h₁ ∈ S) (h5 : 5 ≤ h₁) (hh1t : h₁ ≤ t) (hh10 : h₁ + 8 ≤ h₀)
    (htL : t ≤ L) (hh₀L : h₀ ≤ L) (hL_top : L ≤ 2 * t + 4 - h₁)
    (hpart : ∀ z ∈ S, z ≤ h₁ - 4 ∨ z = h₁ ∨ (h₀ ≤ z ∧ z < L) ∨
      (L ≤ z ∧ z ≤ 2 * t - 2 - h₁) ∨ 2 * t + 4 - h₁ ≤ z)
    (hvq : v ∈ qSet t) (hv_gt : h₁ < v) (hv_above : ∀ z ∈ S, z < h₁ → v + z < 2 * t)
    (hv_mid : ∀ z ∈ S, h₀ ≤ z → z < L →
      v + 4 ≤ z ∧ v + z ≠ 2 * t ∧ v + z ≠ 2 * t + 2)
    (hv_L : v + 4 ≤ L + 2 ∧ 2 * t + 2 < v + (L + 2))
    (hv_top : ∀ z ∈ S, 2 * t + 4 - h₁ ≤ z → v + 4 ≤ z ∧ 2 * t + 2 < v + z)
    (hmid_top : ∀ z ∈ S, h₀ ≤ z → z < L → 2 * t + 2 < z + (L + 2)) : False := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  let M := 2 * t - 2 - h₁
  let f : ℕ → ℕ := fun x ↦ if x = h₁ then v else if L ≤ x ∧ x ≤ M then x + 2 else x
  have hval : ∀ z ∈ S,
      (z ≤ h₁ - 4 ∧ f z = z) ∨ (z = h₁ ∧ f z = v) ∨ (h₀ ≤ z ∧ z < L ∧ f z = z) ∨
      (L ≤ z ∧ z ≤ M ∧ f z = z + 2) ∨ (2 * t + 4 - h₁ ≤ z ∧ f z = z) := fun z hz ↦ by
    dsimp only [f]
    rcases hpart z hz with h1 | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    · exact Or.inr (Or.inl ⟨rfl, ite_eq_left rfl⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨h1, h2, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h1, h2, by rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h1, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩)))
  have hfh1 : f h₁ = v := by dsimp only [f]; rw [ite_eq_left rfl]
  refine false_of_monotone_shift_dsHookSet hmax f (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      (fun x hx y hy ↦ ?_) (fun x hx ↦ ?_) ⟨h₁, hh₁, by rw [hfh1]; exact hv_gt⟩
  · rcases hval x hx with ⟨_, hfx⟩ | ⟨_, hfx⟩ | ⟨_, _, hfx⟩ | ⟨_, _, hfx⟩ | ⟨_, hfx⟩
    · rw [hfx]; exact hds.1 hx
    · rw [hfx]; exact hvq
    · rw [hfx]; exact hds.1 hx
    · rw [hfx]; obtain ⟨kx, _⟩ := odd_of_mem_dsHookSets hS hx
      rw [mem_qSet_iff]; exact ⟨by omega, ⟨kx + 1, by omega⟩, by omega, by omega⟩
    · rw [hfx]; exact hds.1 hx
  · have h4 := hds.2.1 y hy x hx hxy
    rcases hval x hx with
        ⟨_, hfx⟩ | ⟨_, hfx⟩ | ⟨_, _, hfx⟩ | ⟨_, _, hfx⟩ | ⟨_, hfx⟩ <;>
      rcases hval y hy with
        ⟨_, hfy⟩ | ⟨_, hfy⟩ | ⟨hy1, hy2, hfy⟩ | ⟨_, _, hfy⟩ | ⟨hy1, hfy⟩
    all_goals
      rw [hfx]; rw [hfy]
      try have := (hv_mid y hy hy1 hy2).1
      try have := (hv_top y hy hy1).1
      omega
  · have hxy2 := hds.2.2 x hx y hy; have hvq' := mem_qSet_iff.mp hvq
    rcases hval x hx with
        ⟨_, hfx⟩ | ⟨_, hfx⟩ | ⟨hx1, hx2, hfx⟩ | ⟨_, _, hfx⟩ | ⟨hx1, hfx⟩ <;>
      rcases hval y hy with
        ⟨_, hfy⟩ | ⟨_, hfy⟩ | ⟨hy1, hy2, hfy⟩ | ⟨_, _, hfy⟩ | ⟨hy1, hfy⟩
    all_goals
      rw [hfx]; rw [hfy]
      first
      | exact hxy2
      | (have := hv_above x hx (by omega); omega)
      | (have := hv_above y hy (by omega); omega)
      | (have := (hv_mid y hy hy1 hy2).2; omega)
      | (have := (hv_mid x hx hx1 hx2).2; omega)
      | (have := (hv_top y hy hy1).2; omega)
      | (have := (hv_top x hx hx1).2; omega)
      | (have := hmid_top x hx hx1 hx2; omega)
      | (have := hmid_top y hy hy1 hy2; omega)
      | omega
  · rcases hval x hx with ⟨_, hfx⟩ | ⟨_, hfx⟩ | ⟨_, _, hfx⟩ | ⟨_, _, hfx⟩ | ⟨_, hfx⟩ <;>
      rw [hfx] <;> omega

private theorem lle2_case2_even {t : ℕ} (ht : 6 ≤ t) (heven : Even t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {h₀ h₁ : ℕ} (hh₀ : h₀ ∈ S) (hh₁ : h₁ ∈ S) (hdiff : 8 ≤ h₀ - h₁)
    (hno : ∀ x ∈ S, ¬ (h₁ < x ∧ x < h₀)) (hl0 : h₀ ∈ qLeft t) (hr1 : h₁ ∈ qRight t) : False := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hq0 := mem_qLeft_iff.mp hl0
  have hq1 := mem_qRight_iff.mp hr1
  have h5 := five_le_of_mem_largest_dsHookSets (by omega) hS hmax hh₁
  obtain ⟨m, hm⟩ := heven; obtain ⟨k₀, _⟩ := hq0.2.2; obtain ⟨k₁, _⟩ := hq1.2
  have hnot2t : 2 * t - h₁ ∉ S := fun hm' ↦ (hds.2.2 _ hm' _ hh₁).1 (by omega)
  have hnot2t2 : 2 * t + 2 - h₁ ∉ S := fun hm' ↦ (hds.2.2 _ hm' _ hh₁).2 (by omega)
  by_cases hbase : h₀ = t + 3
  · refine lle2_shift_aux h₀ h₁ (t - 1) h₀ hS hmax hh₁ h5.1 (by omega) (by omega)
        (by omega) le_rfl (by omega) (fun z hz ↦ ?_) ?_ (by omega) (fun z hz _ ↦ by omega)
        (fun _ _ _ _ ↦ False.elim (by omega)) ⟨by omega, by omega⟩
        (fun z hz _ ↦ by have := mem_qSet_iff.mp (hds.1 hz); omega)
        (fun _ _ _ _ ↦ False.elim (by omega))
    · obtain ⟨kz, _⟩ := odd_of_mem_dsHookSets hS hz
      have hne1 : z ≠ 2 * t - h₁ := fun h ↦ hnot2t (h ▸ hz)
      have hne2 : z ≠ 2 * t + 2 - h₁ := fun h ↦ hnot2t2 (h ▸ hz)
      have hnoz := hno z hz; have h4 := hds.2.1 h₁ hh₁ z hz; omega
    · exact mem_qSet_iff.mpr ⟨by omega, ⟨m - 1, by omega⟩, by omega, by omega⟩
  · have hh₀_ge : t + 5 ≤ h₀ := by omega
    by_cases hr_small : h₁ ≤ t - 5
    · refine false_of_insert_singleton_dsHookSet hmax hS (Finset.empty_subset S)
          (mem_qSet_iff.mpr ⟨by omega, ⟨m - 1, by omega⟩, by omega, by omega⟩)
          (fun hm' ↦ hno (t - 1) hm' ⟨by omega, by omega⟩) (fun y hy ↦ ?_) (by simp; omega)
      have hyS := (Finset.mem_sdiff.mp hy).1; have hnoy := hno y hyS
      obtain ⟨ky, _⟩ := (mem_qSet_iff.mp (hds.1 hyS)).2.1
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega, by omega⟩
    · have hh₀_7 : t + 7 ≤ h₀ := by have := hds.2.2 h₀ hh₀ h₁ hh₁; omega
      refine false_of_insert_singleton_dsHookSet hmax hS (Finset.singleton_subset_iff.mpr hh₁)
          (mem_qSet_iff.mpr ⟨by omega, ⟨m + 1, by omega⟩, by omega, by omega⟩)
          (fun hm' ↦ hno (t + 3) hm' ⟨by omega, by omega⟩) (fun y hy ↦ ?_) (by simp; omega)
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
      have h4 := hds.2.1 h₁ hh₁ y hy.1; have hnoy := hno y hy.1
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega, by omega⟩

private theorem lle2_case2_odd {t : ℕ} (ht : 6 ≤ t) (hodd : Odd t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {h₀ h₁ : ℕ} (hh₀ : h₀ ∈ S) (hh₁ : h₁ ∈ S) (hdiff : 8 ≤ h₀ - h₁)
    (hno : ∀ x ∈ S, ¬ (h₁ < x ∧ x < h₀)) (hl0 : h₀ ∈ qLeft t) (hr1 : h₁ ∈ qRight t) : False := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hq0 := mem_qLeft_iff.mp hl0; have hq1 := mem_qRight_iff.mp hr1
  have h5 := five_le_of_mem_largest_dsHookSets (by omega) hS hmax hh₁
  obtain ⟨m, hm⟩ := hodd; obtain ⟨k₀, _⟩ := hq0.2.2; obtain ⟨k₁, _⟩ := hq1.2
  have hnot2t : 2 * t - h₁ ∉ S := fun hm' ↦ (hds.2.2 _ hm' _ hh₁).1 (by omega)
  have hnot2t2 : 2 * t + 2 - h₁ ∉ S := fun hm' ↦ (hds.2.2 _ hm' _ hh₁).2 (by omega)
  by_cases hbase : h₀ = t + 2
  · refine lle2_shift_aux h₀ h₁ (t - 4) (h₀ + 4) hS hmax hh₁ h5.1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (fun z hz ↦ ?_) ?_ (by omega) (fun _ _ _ ↦ by omega)
        (fun z hz _ _ ↦ ?_) ⟨by omega, by omega⟩
        (fun z hz _ ↦ by have := mem_qSet_iff.mp (hds.1 hz); omega) (fun _ _ _ _ ↦ by omega)
    · obtain ⟨kz, _⟩ := odd_of_mem_dsHookSets hS hz
      have hne1 : z ≠ 2 * t - h₁ := fun h ↦ hnot2t (h ▸ hz)
      have hne2 : z ≠ 2 * t + 2 - h₁ := fun h ↦ hnot2t2 (h ▸ hz)
      have hnoz := hno z hz; have h4 := hds.2.1 h₁ hh₁ z hz
      have h4' := hds.2.1 z hz h₀ hh₀; omega
    · exact mem_qSet_iff.mpr ⟨by omega, ⟨m - 2, by omega⟩, by omega, by omega⟩
    · obtain ⟨kz, _⟩ := odd_of_mem_dsHookSets hS hz
      have h4' := hds.2.1 z hz h₀ hh₀; exact ⟨by omega, by omega, by omega⟩
  · have hh₀_ge : t + 4 ≤ h₀ := by omega
    by_cases hlt_upper : h₀ < 2 * t - h₁
    · refine lle2_shift_aux h₀ h₁ (t + 2) h₀ hS hmax hh₁ h5.1 (by omega) (by omega)
          (by omega) le_rfl (by omega) (fun z hz ↦ ?_) ?_ (by omega) (fun _ _ _ ↦ by omega)
          (fun _ _ _ _ ↦ False.elim (by omega)) ⟨by omega, by omega⟩
          (fun z hz _ ↦ by have := mem_qSet_iff.mp (hds.1 hz); omega)
          (fun _ _ _ _ ↦ False.elim (by omega))
      · obtain ⟨kz, _⟩ := odd_of_mem_dsHookSets hS hz
        have hne1 : z ≠ 2 * t - h₁ := fun h ↦ hnot2t (h ▸ hz)
        have hne2 : z ≠ 2 * t + 2 - h₁ := fun h ↦ hnot2t2 (h ▸ hz)
        have hnoz := hno z hz; have h4 := hds.2.1 h₁ hh₁ z hz; omega
      · exact mem_qSet_iff.mpr ⟨by omega, ⟨m + 1, by omega⟩, by omega, by omega⟩
    · have hh₀_above : 2 * t + 4 - h₁ ≤ h₀ := by have := hds.2.2 h₀ hh₀ h₁ hh₁; omega
      refine false_of_insert_singleton_dsHookSet hmax hS (Finset.singleton_subset_iff.mpr hh₁)
          (mem_qSet_iff.mpr ⟨by omega, ⟨m + 1, by omega⟩, by omega, by omega⟩)
          (fun hm' ↦ hno (t + 2) hm' ⟨by omega, by omega⟩) (fun y hy ↦ ?_) (by simp; omega)
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
      have hnoy := hno y hy.1
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega, by omega⟩

private theorem lle2_case3_replace {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {h₀ h₁ : ℕ} (hh₁ : h₁ ∈ S) (hdiff : 8 ≤ h₀ - h₁) (hno : ∀ x ∈ S, ¬ (h₁ < x ∧ x < h₀))
    (hr0 : h₀ ∈ qRight t) (hr1 : h₁ ∈ qRight t)
    (hd_mem : 2 * t - 2 - h₁ ∈ S) (ha_mem : 2 * t + 4 - h₁ ∈ S) : False := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hq0 := mem_qRight_iff.mp hr0; have hq1 := mem_qRight_iff.mp hr1
  have h5 := five_le_of_mem_largest_dsHookSets (by omega) hS hmax hh₁
  obtain ⟨k₁, hk₁⟩ := hq1.2; let d := 2 * t - 2 - h₁; let a := 2 * t + 4 - h₁
  have hnot2t : 2 * t - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hh₁).1 (by omega)
  have hnot2t2 : 2 * t + 2 - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hh₁).2 (by omega)
  have h14_not : h₁ + 4 ∉ S := fun hm ↦ (hds.2.2 d hd_mem (h₁ + 4) hm).2 (by omega)
  let B : Finset ℕ := {d, h₁}
  have hB : B ⊆ S := fun y hy ↦ by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  refine false_of_replace_pair_dsHookSet hmax hS hB
      (mem_qSet_iff.mpr ⟨by omega, ⟨t - k₁ - 1, by omega⟩, by omega, by omega⟩)
      (mem_qSet_iff.mpr ⟨by omega, ⟨k₁ + 2, by omega⟩, by omega, by omega⟩)
      hnot2t h14_not (by omega) ⟨by omega, by omega⟩ (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      (by dsimp only [B]; rw [Finset.sum_pair (by omega)]; omega)
  all_goals
    rw [Finset.mem_sdiff] at hy; have hyS := hy.1; have hyB := hy.2
    have hyd : y ≠ d := fun h ↦ hyB (h ▸ Finset.mem_insert_self d _)
    have hy1 : y ≠ h₁ := fun h ↦ hyB (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self h₁))
    have hy_above_d : d < y → a ≤ y := fun _ ↦ by
      by_contra!; obtain ⟨ky, _⟩ := odd_of_mem_dsHookSets hS hyS
      have hne1 : y ≠ 2 * t - h₁ := fun h ↦ hnot2t (h ▸ hyS)
      have hne2 : y ≠ 2 * t + 2 - h₁ := fun h ↦ hnot2t2 (h ▸ hyS); omega
    have hy_below_d : y < d → y ≤ d - 4 := fun h ↦ by have := hds.2.1 d hd_mem y hyS h; omega
    have hy_above_h1 : h₁ < y → h₀ ≤ y := fun h ↦ by by_contra!; exact hno y hyS ⟨h, by omega⟩
    have hy_below_h1 : y < h₁ → y ≤ h₁ - 4 := fun h ↦ by have := hds.2.1 h₁ hh₁ y hyS h; omega
    have hy_not_a2 : y ≠ h₁ + 2 := fun h ↦ hno y hyS ⟨by omega, by omega⟩
    have hy_not_d2 : y ≠ d - 2 := fun h ↦ by have := hds.2.1 d hd_mem y hyS (by omega); omega
  · exact ⟨fun _ ↦ by have := hy_below_d (by omega); omega,
      fun _ ↦ by have := hy_above_d (by omega); omega, by omega, by omega⟩
  · exact ⟨fun _ ↦ by have := hy_below_h1 (by omega); omega,
      fun _ ↦ by have := hy_above_h1 (by omega); omega, by omega, by omega⟩

private theorem lle2_case3 {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ} (hS : S ∈ dsHookSets t)
    (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y) {j : ℕ} (hj1 : j + 1 < S.card)
    (hdiff : 8 ≤ betaDescElem S ⟨j, Nat.lt_of_succ_lt hj1⟩ - betaDescElem S ⟨j + 1, hj1⟩)
    (hmin : ∀ r < j, ∀ hr1 : r + 1 < S.card,
      ¬ 8 ≤ betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1⟩ - betaDescElem S ⟨r + 1, hr1⟩)
    (hr0 : betaDescElem S ⟨j, Nat.lt_of_succ_lt hj1⟩ ∈ qRight t)
    (hr1 : betaDescElem S ⟨j + 1, hj1⟩ ∈ qRight t) : False := by
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hq0 := mem_qRight_iff.mp hr0; have hq1 := mem_qRight_iff.mp hr1
  obtain ⟨k₁, _⟩ := hq1.2
  have hmem1 : betaDescElem S ⟨j + 1, hj1⟩ ∈ S := betaDescElem_mem S ⟨j + 1, hj1⟩
  have h5 := five_le_of_mem_largest_dsHookSets (by omega) hS hmax hmem1
  let h₁ := betaDescElem S ⟨j + 1, hj1⟩; let d := 2 * t - 2 - h₁; let a := 2 * t + 4 - h₁
  have hnot2t : 2 * t - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem1).1 (by omega)
  have hnot2t2 : 2 * t + 2 - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem1).2 (by omega)
  have h0_pos : 0 < S.card := Nat.zero_lt_of_lt hj1
  have htop : betaDescElem S ⟨0, h0_pos⟩ = 2 * t - 1 :=
    betaDescElem_zero_of_largest_dsHookSets (by omega) hS hmax h0_pos
  have hj_pos : 0 < j := by
    by_contra! hj0
    rw [show (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin S.card) = ⟨0, h0_pos⟩ from
      Fin.ext (Nat.eq_zero_of_le_zero hj0)] at hq0
    have := hq0.1; omega
  have hgap : ∀ x ∈ S, ¬ (d < x ∧ x < a) := fun x hx ⟨_, _⟩ ↦ by
    obtain ⟨kx, _⟩ := odd_of_mem_dsHookSets hS hx
    have hne1 : x ≠ 2 * t - h₁ := fun h ↦ hnot2t (h ▸ hx)
    have hne2 : x ≠ 2 * t + 2 - h₁ := fun h ↦ hnot2t2 (h ▸ hx); omega
  have hU0 : a ≤ betaDescElem S ⟨0, h0_pos⟩ := by rw [htop]; omega
  have hLj : betaDescElem S ⟨j, Nat.lt_of_succ_lt hj1⟩ ≤ d := by have := hq0.1; omega
  obtain ⟨r, -, hrj, hr1_lt, hU, hL⟩ := exists_step_ge_and_le_of_betaDescElem
    (Fin.mk_lt_mk.mpr hj_pos : (⟨0, h0_pos⟩ : Fin S.card) < ⟨j, Nat.lt_of_succ_lt hj1⟩)
    hU0 hLj (by omega) hgap
  change r + 1 ≤ j at hrj
  have hstep_le := (betaDescElem_sub_le_six_of_not_eight_le hS hr1_lt (hmin r (by omega) hr1_lt)).2
  have ha_eq : betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1_lt⟩ = a := by omega
  have hd_eq : betaDescElem S ⟨r + 1, hr1_lt⟩ = d := by omega
  have hd_mem : d ∈ S := hd_eq ▸ betaDescElem_mem S _
  have ha_mem : a ∈ S := ha_eq ▸ betaDescElem_mem S _
  exact lle2_case3_replace ht hS hmax hmem1 hdiff (fun x hx ↦ not_mem_Ioo_betaDescElem hj1 hx)
    hr0 hr1 hd_mem ha_mem

/-- For `6 ≤ t` and any maximal hook set `S ∈ dsHookSets t`, consecutive entries of
`betaDescElem S` differ by at least `4` and at most `6`. -/
theorem diff_bounds_of_largest_dsHookSets {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {i : ℕ} (hi : i + 1 < S.card) :
    4 ≤ betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ ∧
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ ≤ 6 := by
  by_contra hbad
  have h4 := four_le_betaDescElem_sub_of_dsHookSets hS hi
  have hnot_le6 : ¬ betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ ≤ 6 :=
    fun hle6 ↦ hbad ⟨h4, hle6⟩
  obtain ⟨k, hk⟩ := even_betaDescElem_sub_of_dsHookSets hS hi
  have hex : ∃ r : ℕ, ∃ hr1 : r + 1 < S.card,
      8 ≤ betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1⟩ - betaDescElem S ⟨r + 1, hr1⟩ :=
    ⟨i, hi, by omega⟩
  classical
  let j := Nat.find hex
  obtain ⟨hj1, hdiff⟩ := Nat.find_spec hex
  have hmin : ∀ r < j, ∀ hr1 : r + 1 < S.card,
      ¬ 8 ≤ betaDescElem S ⟨r, Nat.lt_of_succ_lt hr1⟩ - betaDescElem S ⟨r + 1, hr1⟩ :=
    fun r hrj hr1 h8 ↦ Nat.find_min hex hrj ⟨hr1, h8⟩
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hmem0 : betaDescElem S ⟨j, Nat.lt_of_succ_lt hj1⟩ ∈ qSet t :=
    hds.1 (betaDescElem_mem S ⟨j, Nat.lt_of_succ_lt hj1⟩)
  have hmem1 : betaDescElem S ⟨j + 1, hj1⟩ ∈ qSet t :=
    hds.1 (betaDescElem_mem S ⟨j + 1, hj1⟩)
  rw [qSet_eq_qLeft_union_qRight, Finset.mem_union] at hmem0 hmem1
  rcases hmem0 with hl0 | hr0 <;> rcases hmem1 with hl1 | hr1
  · exact lle2_case1 hS hmax hdiff (fun x hx ↦ not_mem_Ioo_betaDescElem hj1 hx) hl0 hl1
  · rcases Nat.even_or_odd t with heven | hodd
    · exact lle2_case2_even ht heven hS hmax (betaDescElem_mem S _) (betaDescElem_mem S _)
        hdiff (fun x hx ↦ not_mem_Ioo_betaDescElem hj1 hx) hl0 hr1
    · exact lle2_case2_odd ht hodd hS hmax (betaDescElem_mem S _) (betaDescElem_mem S _)
        hdiff (fun x hx ↦ not_mem_Ioo_betaDescElem hj1 hx) hl0 hr1
  · have hlt : betaDescElem S ⟨j + 1, hj1⟩ < betaDescElem S ⟨j, Nat.lt_of_succ_lt hj1⟩ :=
      strictAnti_betaDescElem S
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j) :
          (⟨j, Nat.lt_of_succ_lt hj1⟩ : Fin S.card) < ⟨j + 1, hj1⟩)
    have h0q := mem_qRight_iff.mp hr0
    have h1q := mem_qLeft_iff.mp hl1
    omega
  · exact lle2_case3 ht hS hmax hj1 hdiff hmin hr0 hr1

/-- For `6 ≤ t` and any maximal hook set `S ∈ dsHookSets t`, consecutive entries of
`betaDescElem S` differ by `4` or `6`. -/
theorem diff_eq_four_or_six_of_largest_dsHookSets {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {i : ℕ} (hi : i + 1 < S.card) :
    betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 4 ∨
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6 :=
  betaDescElem_sub_eq_four_or_six hS hi
    (diff_bounds_of_largest_dsHookSets ht hS hmax hi).2

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- For `6 ≤ t`, consecutive main diagonal hook differences `mainDiagDiff i` of any largest-size
partition in $\mathcal{DS}(t)$ satisfy `4 ≤ mainDiagDiff i ≤ 6`. -/
theorem mainDiagDiff_bounds_of_largest {t : ℕ} (ht : 6 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    {i : ℕ} (hi : i + 1 < (YoungDiagram.ofPartition x.2).durfee) :
    4 ≤ YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i ∧
      YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i ≤ 6 := by
  rw [YoungDiagram.mainDiagDiff_eq_betaDescElem_sub _ hi]
  exact YoungDiagram.diff_bounds_of_largest_dsHookSets ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax) ((YoungDiagram.card_mainDiagHooks _).symm ▸ hi)

/-- For `6 ≤ t`, consecutive main diagonal hook differences `mainDiagDiff i` of any largest-size
partition in $\mathcal{DS}(t)$ equal `4` or `6`. -/
theorem mainDiagDiff_eq_four_or_six_of_largest {t : ℕ} (ht : 6 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    {i : ℕ} (hi : i + 1 < (YoungDiagram.ofPartition x.2).durfee) :
    YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 4 ∨
      YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 6 := by
  rw [YoungDiagram.mainDiagDiff_eq_betaDescElem_sub _ hi]
  exact YoungDiagram.diff_eq_four_or_six_of_largest_dsHookSets ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax) ((YoungDiagram.card_mainDiagHooks _).symm ▸ hi)

end Nat.Partition

/-! ### Part 4: Upper-Half Reflection and $6$-Gap Monotonicity -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- If consecutive entries `h_i` and `h_{i+1}` of a maximal hook set `S ∈ dsHookSets t` (`6 ≤ t`)
both lie in `qLeft t` and satisfy `h_i - h_{i+1} = 6`, then `2 * t + 4 - h_i ∈ S`. -/
theorem two_mul_add_four_sub_mem_of_largest {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {i : ℕ} (hi : i + 1 < S.card)
    (hleft0 : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ qLeft t)
    (hleft1 : betaDescElem S ⟨i + 1, hi⟩ ∈ qLeft t)
    (hdiff : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6) :
    2 * t + 4 - betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ S := by
  by_contra hnot
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hmem0 : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ S := betaDescElem_mem S _
  have hmem1 : betaDescElem S ⟨i + 1, hi⟩ ∈ S := betaDescElem_mem S _
  have hq0 := mem_qLeft_iff.mp hleft0
  have hq1 := mem_qLeft_iff.mp hleft1
  obtain ⟨k₁, hk₁⟩ := hq1.2.2
  let h₀ := betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩; let h₁ := betaDescElem S ⟨i + 1, hi⟩
  have h01 : h₀ = h₁ + 6 := by omega
  have h0_le : h₀ ≤ 2 * t - 1 := by have := hq0.2.1; omega
  have h1_ge : t + 2 ≤ h₁ := hq1.1
  have hnot2t1 : 2 * t - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem1).1 (by omega)
  refine false_of_insert_singleton_dsHookSet hmax hS (Finset.singleton_subset_iff.mpr hmem1)
      (a := h₀ - 4)
      (mem_qSet_iff.mpr ⟨by omega, ⟨k₁ + 1, by omega⟩, by omega, by omega⟩)
      (fun hm ↦ not_mem_Ioo_betaDescElem hi hm ⟨by omega, by omega⟩)
      (fun y hy ↦ ?_) (by rw [Finset.sum_singleton]; omega)
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
  have hyS := hy.1; have hyne := hy.2; have hnoy := not_mem_Ioo_betaDescElem hi hyS
  have h4 := hds.2.1 h₁ hmem1 y hyS
  have hne_24 : y ≠ 2 * t + 4 - h₀ := fun h ↦ hnot (h ▸ hyS)
  have hne_26 : y ≠ 2 * t - h₁ := fun h ↦ hnot2t1 (h ▸ hyS)
  exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, by omega, by omega⟩

private theorem mem_qLeft_of_diff_eq_four_of_largest {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {i : ℕ} (hi : i + 1 < S.card)
    (hdiff : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 4) :
    betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ qLeft t := by
  by_contra hnot
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hmem0 := betaDescElem_mem S ⟨i, Nat.lt_of_succ_lt hi⟩
  have hmem1 := betaDescElem_mem S ⟨i + 1, hi⟩
  have hq0_set := hds.1 hmem0
  rw [qSet_eq_qLeft_union_qRight, Finset.mem_union] at hq0_set
  have hq0 := mem_qRight_iff.mp (hq0_set.resolve_left hnot)
  obtain ⟨k₀, _⟩ := hq0.2
  have h5 := five_le_of_mem_largest_dsHookSets (by omega) hS hmax hmem1
  have h0_pos : 0 < S.card := Nat.zero_lt_of_lt hi
  have htop := betaDescElem_zero_of_largest_dsHookSets (by omega) hS hmax h0_pos
  have hi_pos : 0 < i := by
    by_contra! hi0
    rw [show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin S.card) = ⟨0, h0_pos⟩ from
      Fin.ext (Nat.eq_zero_of_le_zero hi0)] at hq0
    have := hq0.1; omega
  let h₀ := betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩
  let L := 2 * t - 2 - h₀; let U := 2 * t + 8 - h₀
  have hgap : ∀ y ∈ S, ¬ (L < y ∧ y < U) := fun y hy ⟨_, _⟩ ↦ by
    obtain ⟨ky, _⟩ := odd_of_mem_dsHookSets hS hy
    have hs0 := hds.2.2 y hy _ hmem0; have hs1 := hds.2.2 y hy _ hmem1; omega
  have hU0 : U ≤ betaDescElem S ⟨0, h0_pos⟩ := by rw [htop]; omega
  have hLi : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ L := by have := hq0.1; omega
  obtain ⟨r, -, -, hr1_lt, hU, hL⟩ := exists_step_ge_and_le_of_betaDescElem
    (Fin.mk_lt_mk.mpr hi_pos : (⟨0, h0_pos⟩ : Fin S.card) < ⟨i, Nat.lt_of_succ_lt hi⟩)
    hU0 hLi (by omega) hgap
  have hle6 := (diff_bounds_of_largest_dsHookSets ht hS hmax hr1_lt).2
  omega

private theorem diff_succ_eq_six_of_diff_eq_six {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {i : ℕ} (hi2 : i + 2 < S.card)
    (hdiff : betaDescElem S ⟨i, Nat.lt_trans (Nat.lt_succ_self i)
      (Nat.lt_of_succ_lt hi2)⟩ - betaDescElem S ⟨i + 1, Nat.lt_of_succ_lt hi2⟩ = 6) :
    betaDescElem S ⟨i + 1, Nat.lt_of_succ_lt hi2⟩ - betaDescElem S ⟨i + 2, hi2⟩ = 6 := by
  by_contra hne6
  have hi1 : i + 1 < S.card := Nat.lt_of_succ_lt hi2
  have hi0 : i < S.card := Nat.lt_of_succ_lt hi1
  have hdiff' : betaDescElem S ⟨i, hi0⟩ - betaDescElem S ⟨i + 1, hi1⟩ = 6 := hdiff
  have hdiff1 : betaDescElem S ⟨i + 1, hi1⟩ - betaDescElem S ⟨i + 2, hi2⟩ = 4 :=
    (diff_eq_four_or_six_of_largest_dsHookSets ht hS hmax hi2).resolve_right hne6
  have hleft1 := mem_qLeft_of_diff_eq_four_of_largest ht hS hmax hi2 hdiff1
  have hq1 := mem_qLeft_iff.mp hleft1; obtain ⟨k₁, hk₁⟩ := hq1.2.2
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have hmem0 := betaDescElem_mem S ⟨i, hi0⟩
  have hmem1 := betaDescElem_mem S ⟨i + 1, hi1⟩
  have hmem2 := betaDescElem_mem S ⟨i + 2, hi2⟩
  have h0_le := (five_le_of_mem_largest_dsHookSets (by omega) hS hmax hmem0).2
  have h1_ge : t + 4 ≤ betaDescElem S ⟨i + 1, hi1⟩ := by
    have := hds.2.2 _ hmem1 _ hmem2; have := hq1.1; omega
  have hleft0 : betaDescElem S ⟨i, hi0⟩ ∈ qLeft t :=
    mem_qLeft_iff.mpr ⟨by omega, by omega, ⟨k₁ + 3, by omega⟩⟩
  have hd_mem : 2 * t - 2 - betaDescElem S ⟨i + 1, hi1⟩ ∈ S := by
    have h24 := two_mul_add_four_sub_mem_of_largest ht hS hmax hi1 hleft0 hleft1 hdiff
    rwa [show 2 * t + 4 - betaDescElem S ⟨i, hi0⟩ =
      2 * t - 2 - betaDescElem S ⟨i + 1, hi1⟩ by omega] at h24
  let h₁ := betaDescElem S ⟨i + 1, hi1⟩; let d := 2 * t - 2 - h₁
  have hnot_h12 : h₁ + 2 ∉ S := fun hm ↦ not_mem_Ioo_betaDescElem hi1 hm ⟨by omega, by omega⟩
  have hnot_2t_h1 : 2 * t - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem1).1 (by omega)
  have hnot_2t2_h1 : 2 * t + 2 - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem1).2 (by omega)
  have hnot_2t4_h1 : 2 * t + 4 - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem2).1 (by omega)
  have hnot_2t6_h1 : 2 * t + 6 - h₁ ∉ S := fun hm ↦ (hds.2.2 _ hm _ hmem2).2 (by omega)
  let B : Finset ℕ := {h₁, d}
  have hB : B ⊆ S := fun y hy ↦ by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  refine false_of_replace_pair_dsHookSet hmax hS hB
      (mem_qSet_iff.mpr ⟨by omega, ⟨k₁ + 1, by omega⟩, by omega, by omega⟩)
      (mem_qSet_iff.mpr ⟨by omega, ⟨t - k₁, by omega⟩, by omega, by omega⟩)
      hnot_h12 hnot_2t2_h1 (by omega) ⟨by omega, by omega⟩ (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      (by dsimp only [B]; rw [Finset.sum_pair (by omega)]; omega)
  all_goals
    rw [Finset.mem_sdiff] at hy; have hyS := hy.1; have hyB := hy.2
    have hy_h1 : y ≠ h₁ := fun h ↦ hyB (h ▸ Finset.mem_insert_self h₁ _)
    have hy_d : y ≠ d := fun h ↦ hyB (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    have hy_above_h1 : h₁ < y → betaDescElem S ⟨i, hi0⟩ ≤ y := fun h ↦ by
      by_contra!; exact not_mem_Ioo_betaDescElem hi1 hyS ⟨h, by omega⟩
    have hy_below_h1 : y < h₁ → y ≤ betaDescElem S ⟨i + 2, hi2⟩ := fun h ↦ by
      by_contra!; exact not_mem_Ioo_betaDescElem hi2 hyS ⟨by omega, h⟩
    have hy_above_d : d < y → 2 * t + 8 - h₁ ≤ y := fun _ ↦ by
      obtain ⟨ky, _⟩ := odd_of_mem_dsHookSets hS hyS
      have hne1 : y ≠ 2 * t - h₁ := fun h ↦ hnot_2t_h1 (h ▸ hyS)
      have hne2 : y ≠ 2 * t + 2 - h₁ := fun h ↦ hnot_2t2_h1 (h ▸ hyS)
      have hne3 : y ≠ 2 * t + 4 - h₁ := fun h ↦ hnot_2t4_h1 (h ▸ hyS)
      have hne4 : y ≠ 2 * t + 6 - h₁ := fun h ↦ hnot_2t6_h1 (h ▸ hyS); omega
    have hy_below_d : y < d → y ≤ d - 4 := fun h ↦ by have := hds.2.1 d hd_mem y hyS h; omega
    have hy_not_h12' : y ≠ h₁ - 2 := fun _ ↦ not_mem_Ioo_betaDescElem hi2 hyS ⟨by omega, by omega⟩
  · refine ⟨fun _ ↦ by have := hy_below_h1 (by omega); omega,
      fun _ ↦ by have := hy_above_h1 (by omega); omega, by omega, by omega⟩
  · refine ⟨fun _ ↦ by have := hy_below_d (by omega); omega,
      fun _ ↦ by have := hy_above_d (by omega); omega, by omega, by omega⟩

/-- For `6 ≤ t` and any maximal hook set `S ∈ dsHookSets t`, once `betaDescElem S` has a
difference of `6` at index `i`, every subsequent consecutive difference `j > i` also equals `6`.
-/
theorem diff_eq_six_of_lt_of_largest {t : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    {i : ℕ} (hi : i + 1 < S.card)
    (hdiff : betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6)
    {j : ℕ} (hij : i < j) (hj : j + 1 < S.card) :
    betaDescElem S ⟨j, Nat.lt_of_succ_lt hj⟩ - betaDescElem S ⟨j + 1, hj⟩ = 6 := by
  have hstep : ∀ d : ℕ, 1 ≤ d → ∀ (hi' : i + d + 1 < S.card),
      betaDescElem S ⟨i + d, Nat.lt_of_succ_lt hi'⟩ - betaDescElem S ⟨i + d + 1, hi'⟩ = 6 := by
    intro d hd; induction d with
    | zero => omega
    | succ k ih =>
      intro hi'; rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact diff_succ_eq_six_of_diff_eq_six ht hS hmax hi' hdiff
      · exact diff_succ_eq_six_of_diff_eq_six ht hS hmax hi' (ih hk (Nat.lt_of_succ_lt hi'))
  have hj_eq : i + (j - i) = j := by omega
  have hj' : i + (j - i) + 1 < S.card := by omega
  simpa only [hj_eq] using hstep (j - i) (by omega) hj'

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- If consecutive main diagonal hooks `h_i` and `h_{i+1}` of a largest-size partition in
$\mathcal{DS}(t)$ (`6 ≤ t`) both lie in `YoungDiagram.qLeft t` and satisfy `mainDiagDiff i = 6`,
then `2 * t + 4 - h_i` also belongs to its main diagonal hook set. -/
theorem two_mul_add_four_sub_mem_of_largest {t : ℕ} (ht : 6 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    {i : ℕ} (hi : i + 1 < (YoungDiagram.ofPartition x.2).durfee)
    (hleft0 : (YoungDiagram.ofPartition x.2).mainDiagHook i ∈ YoungDiagram.qLeft t)
    (hleft1 : (YoungDiagram.ofPartition x.2).mainDiagHook (i + 1) ∈ YoungDiagram.qLeft t)
    (hdiff : YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 6) :
    2 * t + 4 - (YoungDiagram.ofPartition x.2).mainDiagHook i ∈
      (YoungDiagram.ofPartition x.2).mainDiagHooks := by
  have hi' : i + 1 < (YoungDiagram.ofPartition x.2).mainDiagHooks.card :=
    (YoungDiagram.card_mainDiagHooks _).symm ▸ hi
  rw [← YoungDiagram.betaDescElem_mainDiagHooks (Nat.lt_of_succ_lt hi')]
  exact YoungDiagram.two_mul_add_four_sub_mem_of_largest ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax) hi'
    (by rwa [YoungDiagram.betaDescElem_mainDiagHooks])
    (by rwa [YoungDiagram.betaDescElem_mainDiagHooks])
    (by rwa [← YoungDiagram.mainDiagDiff_eq_betaDescElem_sub _ hi])

/-- For `6 ≤ t` and any largest-size partition in $\mathcal{DS}(t)$, if `mainDiagDiff i = 6`,
then `mainDiagDiff j = 6` for every `j > i` with `j + 1 < durfee`. -/
theorem mainDiagDiff_eq_six_of_lt_of_largest {t : ℕ} (ht : 6 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    {i : ℕ} (hi : i + 1 < (YoungDiagram.ofPartition x.2).durfee)
    (hdiff : YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 6)
    {j : ℕ} (hij : i < j) (hj : j + 1 < (YoungDiagram.ofPartition x.2).durfee) :
    YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) j = 6 := by
  rw [YoungDiagram.mainDiagDiff_eq_betaDescElem_sub _ hj]
  exact YoungDiagram.diff_eq_six_of_lt_of_largest ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax) ((YoungDiagram.card_mainDiagHooks _).symm ▸ hi)
    (by rwa [← YoungDiagram.mainDiagDiff_eq_betaDescElem_sub _ hi]) hij
    ((YoungDiagram.card_mainDiagHooks _).symm ▸ hj)

end Nat.Partition

/-! ### Part 5: Transition Index Bounds (`Lemma \ref{lle4}`) -/

namespace YoungDiagram
open _root_.YoungDiagram

/-- Predicate asserting that `1 ≤ ℓ ≤ μ.durfee` is the transition index of `μ`'s main diagonal
hook differences: `mainDiagDiff μ i = 4` for `i + 1 < ℓ` and `mainDiagDiff μ i = 6` for
`ℓ - 1 ≤ i` with `i + 1 < μ.durfee`. -/
def IsMainDiagDiffSplit (μ : YoungDiagram) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ ℓ ≤ μ.durfee ∧
    (∀ i, i + 1 < ℓ → mainDiagDiff μ i = 4) ∧
    (∀ i, ℓ - 1 ≤ i → i + 1 < μ.durfee → mainDiagDiff μ i = 6)

/-- Definitional characterization of `YoungDiagram.IsMainDiagDiffSplit`. -/
theorem isMainDiagDiffSplit_def (μ : YoungDiagram) (ℓ : ℕ) :
    IsMainDiagDiffSplit μ ℓ ↔
      1 ≤ ℓ ∧ ℓ ≤ μ.durfee ∧
        (∀ i, i + 1 < ℓ → mainDiagDiff μ i = 4) ∧
        (∀ i, ℓ - 1 ≤ i → i + 1 < μ.durfee → mainDiagDiff μ i = 6) := Iff.rfl

/-- Characterization of `YoungDiagram.IsMainDiagDiffSplit`. -/
@[simp, grind =]
theorem isMainDiagDiffSplit_iff {μ : YoungDiagram} {ℓ : ℕ} :
    IsMainDiagDiffSplit μ ℓ ↔
      1 ≤ ℓ ∧ ℓ ≤ μ.durfee ∧
        (∀ i, i + 1 < ℓ → mainDiagDiff μ i = 4) ∧
        (∀ i, ℓ - 1 ≤ i → i + 1 < μ.durfee → mainDiagDiff μ i = 6) := Iff.rfl

/-- Explicit `betaDescElem` formula on the `4`-step prefix `i < ℓ` when consecutive differences
equal `4` and `betaDescElem S ⟨0, _⟩ = 2 * t - 1`. -/
theorem betaDescElem_of_lt_split {t ℓ : ℕ} {S : Finset ℕ} (hℓ1 : 1 ≤ ℓ) (hℓS : ℓ ≤ S.card)
    (h0 : betaDescElem S ⟨0, Nat.lt_of_lt_of_le hℓ1 hℓS⟩ = 2 * t - 1)
    (h4 : ∀ i, ∀ hi : i + 1 < ℓ,
      betaDescElem S ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hℓS⟩ -
        betaDescElem S ⟨i + 1, Nat.lt_of_lt_of_le hi hℓS⟩ = 4)
    {i : ℕ} (hi : i < ℓ) :
    betaDescElem S ⟨i, Nat.lt_of_lt_of_le hi hℓS⟩ = 2 * t + 3 - 4 * (i + 1) := by
  induction i with
  | zero => rw [h0]; omega
  | succ k ih => have := ih (Nat.lt_of_succ_lt hi); have := h4 k hi; omega

/-- Explicit `betaDescElem` formula on the `6`-step suffix `ℓ ≤ i < S.card` when consecutive
differences are `4` for `i + 1 < ℓ` and `6` for `ℓ - 1 ≤ i`. -/
theorem betaDescElem_of_split_le {t ℓ : ℕ} {S : Finset ℕ} (hℓ1 : 1 ≤ ℓ) (hℓS : ℓ ≤ S.card)
    (h0 : betaDescElem S ⟨0, Nat.lt_of_lt_of_le hℓ1 hℓS⟩ = 2 * t - 1)
    (h4 : ∀ i, ∀ hi : i + 1 < ℓ,
      betaDescElem S ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hℓS⟩ -
        betaDescElem S ⟨i + 1, Nat.lt_of_lt_of_le hi hℓS⟩ = 4)
    (h6 : ∀ i, ℓ - 1 ≤ i → ∀ hi : i + 1 < S.card,
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6)
    {i : ℕ} (hli : ℓ ≤ i) (hi : i < S.card) :
    betaDescElem S ⟨i, hi⟩ = 2 * t + 3 - 4 * ℓ - 6 * (i + 1 - ℓ) := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hli with heq | hlt
    · have hprev := betaDescElem_of_lt_split hℓ1 hℓS h0 h4 (show k < ℓ by omega)
      have hd := h6 k (by omega) hi
      have hdiff_eq : betaDescElem S ⟨k, Nat.lt_of_lt_of_le (by omega) hℓS⟩ =
          2 * t + 3 - 4 * ℓ := by rw [hprev]; omega
      omega
    · have ih' := ih (by omega) (Nat.lt_of_succ_lt hi); have hd := h6 k (by omega) hi; omega

/-- Explicit main diagonal hook formula on the `4`-step prefix `i < ℓ` of a Young diagram
satisfying `IsMainDiagDiffSplit μ ℓ`. -/
theorem mainDiagHook_of_lt_split {t ℓ : ℕ} {μ : YoungDiagram}
    (hsplit : IsMainDiagDiffSplit μ ℓ) (h0 : μ.mainDiagHook 0 = 2 * t - 1)
    {i : ℕ} (hi : i < ℓ) : μ.mainDiagHook i = 2 * t + 3 - 4 * (i + 1) := by
  have hℓS : ℓ ≤ μ.mainDiagHooks.card := (card_mainDiagHooks μ).symm ▸ hsplit.2.1
  rw [← betaDescElem_mainDiagHooks (Nat.lt_of_lt_of_le hi hℓS)]
  refine betaDescElem_of_lt_split hsplit.1 hℓS
    (by rwa [betaDescElem_mainDiagHooks]) (fun k hk ↦ ?_) hi
  rw [betaDescElem_mainDiagHooks, betaDescElem_mainDiagHooks, ← mainDiagDiff_apply]
  exact hsplit.2.2.1 k hk

/-- Explicit main diagonal hook formula on the `6`-step suffix `ℓ ≤ i < μ.durfee` of a Young
diagram satisfying `IsMainDiagDiffSplit μ ℓ`. -/
theorem mainDiagHook_of_split_le {t ℓ : ℕ} {μ : YoungDiagram}
    (hsplit : IsMainDiagDiffSplit μ ℓ) (h0 : μ.mainDiagHook 0 = 2 * t - 1)
    {i : ℕ} (hli : ℓ ≤ i) (hi : i < μ.durfee) :
    μ.mainDiagHook i = 2 * t + 3 - 4 * ℓ - 6 * (i + 1 - ℓ) := by
  have hℓS : ℓ ≤ μ.mainDiagHooks.card := (card_mainDiagHooks μ).symm ▸ hsplit.2.1
  have hiS : i < μ.mainDiagHooks.card := (card_mainDiagHooks μ).symm ▸ hi
  rw [← betaDescElem_mainDiagHooks hiS]
  refine betaDescElem_of_split_le hsplit.1 hℓS (by rwa [betaDescElem_mainDiagHooks])
    (fun k hk ↦ ?_) (fun k hlk hk ↦ ?_) hli hiS
  · rw [betaDescElem_mainDiagHooks, betaDescElem_mainDiagHooks, ← mainDiagDiff_apply]
    exact hsplit.2.2.1 k hk
  · rw [betaDescElem_mainDiagHooks, betaDescElem_mainDiagHooks, ← mainDiagDiff_apply]
    exact hsplit.2.2.2 k hlk ((card_mainDiagHooks μ) ▸ hk)

/-- Explicit `betaDescElem μ.mainDiagHooks` formula on the `4`-step prefix `i < ℓ` of a Young
diagram satisfying `IsMainDiagDiffSplit μ ℓ`. -/
theorem betaDescElem_mainDiagHooks_of_lt_split {t ℓ : ℕ} {μ : YoungDiagram}
    (hsplit : IsMainDiagDiffSplit μ ℓ) (h0 : μ.mainDiagHook 0 = 2 * t - 1)
    {i : ℕ} (hi : i < μ.mainDiagHooks.card) (hil : i < ℓ) :
    betaDescElem μ.mainDiagHooks ⟨i, hi⟩ = 2 * t + 3 - 4 * (i + 1) := by
  rw [betaDescElem_mainDiagHooks]; exact mainDiagHook_of_lt_split hsplit h0 hil

/-- Explicit `betaDescElem μ.mainDiagHooks` formula on the `6`-step suffix `ℓ ≤ i` of a Young
diagram satisfying `IsMainDiagDiffSplit μ ℓ`. -/
theorem betaDescElem_mainDiagHooks_of_split_le {t ℓ : ℕ} {μ : YoungDiagram}
    (hsplit : IsMainDiagDiffSplit μ ℓ) (h0 : μ.mainDiagHook 0 = 2 * t - 1)
    {i : ℕ} (hi : i < μ.mainDiagHooks.card) (hli : ℓ ≤ i) :
    betaDescElem μ.mainDiagHooks ⟨i, hi⟩ = 2 * t + 3 - 4 * ℓ - 6 * (i + 1 - ℓ) := by
  rw [betaDescElem_mainDiagHooks]
  exact mainDiagHook_of_split_le hsplit h0 hli ((card_mainDiagHooks μ) ▸ hi)

private theorem diff_split_lower_bound {t ℓ : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    (hℓ1 : 1 ≤ ℓ) (hℓS : ℓ ≤ S.card)
    (h4 : ∀ i, ∀ hi : i + 1 < ℓ,
      betaDescElem S ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hℓS⟩ -
        betaDescElem S ⟨i + 1, Nat.lt_of_lt_of_le hi hℓS⟩ = 4)
    (h6 : ∀ i, ℓ - 1 ≤ i → ∀ hi : i + 1 < S.card,
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6) :
    (2 * t + 1) / 12 ≤ ℓ := by
  by_contra! hlt
  have h12 : 12 * ℓ ≤ 2 * t - 12 := by omega
  have ht12 : 12 ≤ t := by omega
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have htop := betaDescElem_zero_of_largest_dsHookSets (by omega) hS hmax
    (Nat.lt_of_lt_of_le hℓ1 hℓS)
  have hprev : betaDescElem S ⟨ℓ - 1, Nat.lt_of_lt_of_le (by omega) hℓS⟩ =
      2 * t + 3 - 4 * ℓ := by
    rw [betaDescElem_of_lt_split hℓ1 hℓS htop h4 (i := ℓ - 1) (by omega)]; omega
  rcases eq_or_lt_of_le hℓS with hcard_eq | hℓ_lt
  · let x := 2 * t - 1 - 4 * ℓ
    have hx_not : x ∉ S := fun hxS ↦ by
      obtain ⟨r, hr⟩ := exists_betaDescElem_eq hxS; have hrl := r.isLt
      have hle : betaDescElem S ⟨ℓ - 1, Nat.lt_of_lt_of_le (by omega) hℓS⟩ ≤
          betaDescElem S r :=
        (strictAnti_betaDescElem S).antitone (Fin.le_iff_val_le_val.mpr (show r.1 ≤ ℓ - 1 by omega))
      rw [hr, hprev] at hle; omega
    refine false_of_insert_singleton_dsHookSet hmax hS (Finset.empty_subset S)
        (mem_qSet_iff.mpr ⟨by omega, ⟨t - 1 - 2 * ℓ, by omega⟩, by omega, by omega⟩) hx_not
        (fun y hy ↦ ?_) (by simp; omega)
    have hyS := (Finset.mem_sdiff.mp hy).1
    obtain ⟨r, hr⟩ := exists_betaDescElem_eq hyS; have hrl := r.isLt
    have hle : betaDescElem S ⟨ℓ - 1, Nat.lt_of_lt_of_le (by omega) hℓS⟩ ≤ betaDescElem S r :=
      (strictAnti_betaDescElem S).antitone (Fin.le_iff_val_le_val.mpr (show r.1 ≤ ℓ - 1 by omega))
    rw [hr, hprev] at hle
    exact ⟨fun _ ↦ False.elim (by omega), fun _ ↦ by omega, by omega, by omega⟩
  · have hℓ_sub : ℓ - 1 + 1 < S.card := by omega
    have hq_mem : betaDescElem S ⟨ℓ, hℓ_lt⟩ ∈ S := betaDescElem_mem S _
    have hp_eq : betaDescElem S ⟨ℓ - 1, Nat.lt_of_succ_lt hℓ_sub⟩ = 2 * t + 3 - 4 * ℓ := hprev
    have hdiff_pq := h6 (ℓ - 1) le_rfl hℓ_sub
    have hidx_eq : (⟨ℓ - 1 + 1, hℓ_sub⟩ : Fin S.card) = ⟨ℓ, hℓ_lt⟩ :=
      Fin.ext (Nat.sub_add_cancel hℓ1)
    rw [hidx_eq, hp_eq] at hdiff_pq
    have hq_eq : betaDescElem S ⟨ℓ, hℓ_lt⟩ = 2 * t - 3 - 4 * ℓ := by omega
    have hleft_p : betaDescElem S ⟨ℓ - 1, Nat.lt_of_succ_lt hℓ_sub⟩ ∈ qLeft t := by
      rw [mem_qLeft_iff, hp_eq]; exact ⟨by omega, by omega, ⟨t + 1 - 2 * ℓ, by omega⟩⟩
    have hleft_q : betaDescElem S ⟨ℓ - 1 + 1, hℓ_sub⟩ ∈ qLeft t := by
      rw [mem_qLeft_iff, hidx_eq, hq_eq]; exact ⟨by omega, by omega, ⟨t - 2 - 2 * ℓ, by omega⟩⟩
    have hd1_mem : 4 * ℓ + 1 ∈ S := by
      have h24 := two_mul_add_four_sub_mem_of_largest ht hS hmax hℓ_sub hleft_p hleft_q
        (by rw [hidx_eq, hp_eq, hq_eq]; omega)
      rwa [hp_eq, show 2 * t + 4 - (2 * t + 3 - 4 * ℓ) = 4 * ℓ + 1 by omega] at h24
    obtain ⟨s, hs⟩ := exists_betaDescElem_eq hd1_mem
    have hlt_s : (⟨ℓ, hℓ_lt⟩ : Fin S.card) < s :=
      (strictAnti_betaDescElem S).lt_iff_gt.mp (by rw [hs, hq_eq]; omega)
    change ℓ < s.1 at hlt_s
    have hs_pos : 0 < s.1 := by omega
    have hs_sub : s.1 - 1 + 1 < S.card := by have := s.isLt; omega
    have hs_diff := h6 (s.1 - 1) (by omega) hs_sub
    have hs_idx : (⟨s.1 - 1 + 1, hs_sub⟩ : Fin S.card) = s := Fin.ext (Nat.sub_add_cancel hs_pos)
    rw [hs_idx, hs] at hs_diff
    have hs_prev_eq : betaDescElem S ⟨s.1 - 1, Nat.lt_of_succ_lt hs_sub⟩ = 4 * ℓ + 7 := by omega
    have hd2_mem : 4 * ℓ + 7 ∈ S := hs_prev_eq ▸ betaDescElem_mem S _
    have h_l1_lt : ℓ + 1 < S.card := by
      have hlt' : (⟨ℓ, hℓ_lt⟩ : Fin S.card) < ⟨s.1 - 1, Nat.lt_of_succ_lt hs_sub⟩ :=
        (strictAnti_betaDescElem S).lt_iff_gt.mp (by rw [hs_prev_eq, hq_eq]; omega)
      change ℓ < s.1 - 1 at hlt'; omega
    have hidx2 : (⟨ℓ, Nat.lt_of_succ_lt h_l1_lt⟩ : Fin S.card) = ⟨ℓ, hℓ_lt⟩ := rfl
    have hq1_eq : betaDescElem S ⟨ℓ + 1, h_l1_lt⟩ = 2 * t - 9 - 4 * ℓ := by
      have := h6 ℓ (by omega) h_l1_lt; rw [hidx2, hq_eq] at this; omega
    let hq := 2 * t - 3 - 4 * ℓ
    have hnot_hq2 : hq + 2 ∉ S := fun hm ↦
      not_mem_Ioo_betaDescElem hℓ_sub hm ⟨by rw [hidx_eq, hq_eq]; omega, by rw [hp_eq]; omega⟩
    have hnot_hqm2 : hq - 2 ∉ S := fun hm ↦
      not_mem_Ioo_betaDescElem h_l1_lt hm ⟨by rw [hq1_eq]; omega, by rw [hidx2, hq_eq]; omega⟩
    have hnot_mid1 : 4 * ℓ + 3 ∉ S := fun hm ↦
      not_mem_Ioo_betaDescElem hs_sub hm ⟨by rw [hs_idx, hs]; omega, by rw [hs_prev_eq]; omega⟩
    have hnot_mid2 : 4 * ℓ + 5 ∉ S := fun hm ↦
      not_mem_Ioo_betaDescElem hs_sub hm ⟨by rw [hs_idx, hs]; omega, by rw [hs_prev_eq]; omega⟩
    have hq_mem' : hq ∈ S := by dsimp only [hq]; exact hq_eq ▸ hq_mem
    let B : Finset ℕ := {hq, 4 * ℓ + 7, 4 * ℓ + 1}
    have hB : B ⊆ S := fun y hy ↦ by
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> [exact hq_mem'; exact hd2_mem; exact hd1_mem]
    have hB_sum : ∑ b ∈ B, b = hq + (4 * ℓ + 7) + (4 * ℓ + 1) := by
      dsimp only [B]; rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; omega
    refine false_of_replace_pair_dsHookSet hmax hS hB
        (mem_qSet_iff.mpr ⟨by omega, ⟨t - 1 - 2 * ℓ, by omega⟩, by omega, by omega⟩)
        (mem_qSet_iff.mpr ⟨by omega, ⟨t - 3 - 2 * ℓ, by omega⟩, by omega, by omega⟩)
        hnot_hq2 hnot_hqm2 (by omega) ⟨by omega, by omega⟩ (fun y hy ↦ ?_) (fun y hy ↦ ?_)
        (by omega)
    all_goals
      rw [Finset.mem_sdiff] at hy; have hyS := hy.1; have hyB := hy.2
      have hy_ne_hq : y ≠ hq := fun h ↦ hyB (h ▸ Finset.mem_insert_self hq _)
      have hy_ne_d2 : y ≠ 4 * ℓ + 7 := fun h ↦
        hyB (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hy_ne_d1 : y ≠ 4 * ℓ + 1 := fun h ↦
        hyB (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hy_above : hq < y → hq + 6 ≤ y := fun _ ↦ by
        by_contra!; exact not_mem_Ioo_betaDescElem hℓ_sub hyS
          ⟨by rw [hidx_eq, hq_eq]; omega, by rw [hp_eq]; omega⟩
      have hy_below : y < hq → y ≤ hq - 6 := fun _ ↦ by
        by_contra!; exact not_mem_Ioo_betaDescElem h_l1_lt hyS
          ⟨by rw [hq1_eq]; omega, by rw [hidx2, hq_eq]; omega⟩
      have hy_ne1 : y ≠ 4 * ℓ + 3 := fun h ↦ hnot_mid1 (h ▸ hyS)
      have hy_ne2 : y ≠ 4 * ℓ + 5 := fun h ↦ hnot_mid2 (h ▸ hyS)
    · refine ⟨fun _ ↦ by have := hy_below (by omega); omega,
        fun _ ↦ by have := hy_above (by omega); omega, by omega, by omega⟩
    · refine ⟨fun _ ↦ by have := hy_below (by omega); omega,
        fun _ ↦ by have := hy_above (by omega); omega, by omega, by omega⟩

private theorem diff_split_upper_bound {t ℓ : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    (hℓ1 : 1 ≤ ℓ) (hℓS : ℓ ≤ S.card)
    (h4 : ∀ i, ∀ hi : i + 1 < ℓ,
      betaDescElem S ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hℓS⟩ -
        betaDescElem S ⟨i + 1, Nat.lt_of_lt_of_le hi hℓS⟩ = 4) :
    ℓ ≤ (2 * t + 1) / 12 + 2 := by
  by_contra! hgt
  have hℓ4 : 4 ≤ ℓ := by omega
  have hds := isDSHookSet_iff.mp (mem_dsHookSets_iff.mp hS)
  have htop : betaDescElem S ⟨0, Nat.lt_of_lt_of_le hℓ1 hℓS⟩ = 2 * t - 1 :=
    betaDescElem_zero_of_largest_dsHookSets (by omega) hS hmax _
  have hlow_all : ∀ y ∈ S, 4 * ℓ + 1 ≤ y := fun y hy ↦ by
    by_contra! hylt
    obtain ⟨ky, hky⟩ := odd_of_mem_dsHookSets hS hy
    let r := ky / 2; have hr_lt : r < ℓ := by omega
    have hr_mem : betaDescElem S ⟨r, Nat.lt_of_lt_of_le hr_lt hℓS⟩ ∈ S := betaDescElem_mem S _
    have hr_pos := pos_of_mem_qSet (hds.1 hr_mem)
    have hr_eq := betaDescElem_of_lt_split hℓ1 hℓS htop h4 hr_lt
    have := hds.2.2 y hy _ hr_mem; omega
  let i := ℓ - 3
  have hi2 : i + 2 < S.card := by omega
  have hi1 : i + 1 < S.card := Nat.lt_of_succ_lt hi2
  have hi0 : i < S.card := Nat.lt_of_succ_lt hi1
  have hi_mem := betaDescElem_mem S ⟨i, hi0⟩; have hi1_mem := betaDescElem_mem S ⟨i + 1, hi1⟩
  have hi2_mem := betaDescElem_mem S ⟨i + 2, hi2⟩
  have hi_eq : betaDescElem S ⟨i, hi0⟩ = 2 * t + 11 - 4 * ℓ := by
    rw [betaDescElem_of_lt_split hℓ1 hℓS htop h4 (i := i) (by omega)]; omega
  have hi1_eq : betaDescElem S ⟨i + 1, hi1⟩ = 2 * t + 7 - 4 * ℓ := by
    rw [betaDescElem_of_lt_split hℓ1 hℓS htop h4 (i := i + 1) (by omega)]; omega
  have hi2_eq : betaDescElem S ⟨i + 2, hi2⟩ = 2 * t + 3 - 4 * ℓ := by
    rw [betaDescElem_of_lt_split hℓ1 hℓS htop h4 (i := i + 2) (by omega)]; omega
  have hidx0 : (⟨i, Nat.lt_of_succ_lt hi1⟩ : Fin S.card) = ⟨i, hi0⟩ := rfl
  have hidx1 : (⟨i + 1, Nat.lt_of_succ_lt hi2⟩ : Fin S.card) = ⟨i + 1, hi1⟩ := rfl
  have hi_ge_t10 : t + 10 ≤ 2 * t + 11 - 4 * ℓ := by
    have hleft_i := mem_qLeft_of_diff_eq_four_of_largest ht hS hmax hi1 (h4 i (by omega))
    have hge2 := (mem_qLeft_iff.mp hleft_i).1; have hq2 := mem_qSet_iff.mp (hds.1 hi2_mem)
    obtain ⟨ki, hki⟩ := odd_of_mem_dsHookSets hS hi_mem
    have hs01 := hds.2.2 _ hi_mem _ hi1_mem; have hs02 := hds.2.2 _ hi_mem _ hi2_mem
    have hs12 := hds.2.2 _ hi1_mem _ hi2_mem
    rw [hi_eq] at hge2 hki; rw [hi2_eq] at hq2
    rw [hi_eq, hi1_eq] at hs01; rw [hi_eq, hi2_eq] at hs02; rw [hi1_eq, hi2_eq] at hs12; omega
  let hₚ := 2 * t + 11 - 4 * ℓ
  let u₁ := hₚ - 2; let u₂ := 4 * ℓ - 5; let u₃ := 4 * ℓ - 11
  have hnot_u1 : u₁ ∉ S := fun hm ↦
    not_mem_Ioo_betaDescElem hi1 hm ⟨by rw [hi1_eq]; omega, by rw [hidx0, hi_eq]; omega⟩
  have hnot_u2 : u₂ ∉ S := fun hm ↦ by have := hlow_all u₂ hm; omega
  have hnot_u3 : u₃ ∉ S := fun hm ↦ by have := hlow_all u₃ hm; omega
  have hnot_hp2 : hₚ + 2 ∉ S := fun hm ↦ by
    have h4' := hds.2.1 _ hm _ hi_mem (by rw [hi_eq]; omega); rw [hi_eq] at h4'; omega
  have hnot_hpm6 : hₚ - 6 ∉ S := fun hm ↦
    not_mem_Ioo_betaDescElem hi2 hm ⟨by rw [hi2_eq]; omega, by rw [hidx1, hi1_eq]; omega⟩
  let A : Finset ℕ := {u₁, u₂, u₃}; let B : Finset ℕ := {hₚ, hₚ - 4}
  have hA : IsDSHookSet t A := by
    rw [isDSHookSet_iff]
    refine ⟨fun y hy ↦ ?_, fun u hu v hv _ ↦ ?_, fun u hu v hv ↦ ?_⟩ <;>
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at *
    · rcases hy with rfl | rfl | rfl <;> rw [mem_qSet_iff]
      · exact ⟨by omega, ⟨t + 4 - 2 * ℓ, by omega⟩, by omega, by omega⟩
      · exact ⟨by omega, ⟨2 * ℓ - 3, by omega⟩, by omega, by omega⟩
      · exact ⟨by omega, ⟨2 * ℓ - 6, by omega⟩, by omega, by omega⟩
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
  have hp_mem' : hₚ ∈ S := by dsimp only [hₚ]; exact hi_eq ▸ hi_mem
  have hB : B ⊆ S := fun y hy ↦ by
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hp_mem'
    · exact (by rw [hi1_eq]; omega : hₚ - 4 = betaDescElem S ⟨i + 1, hi1⟩) ▸ hi1_mem
  have hA_sum : ∑ a ∈ A, a = u₁ + u₂ + u₃ := by
    dsimp only [A]; rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; omega
  have hB_sum : ∑ b ∈ B, b = hₚ + (hₚ - 4) := by dsimp only [B]; rw [Finset.sum_pair (by omega)]
  refine false_of_replace_dsHookSet hmax hS hB hA (fun u hu y hy ↦ ?_) ?_ (by omega)
  · rw [Finset.mem_sdiff] at hy; have hyS := hy.1; have hyB := hy.2
    have hy_low := hlow_all y hyS
    have hy_ne0 : y ≠ hₚ := fun h ↦ hyB (h ▸ Finset.mem_insert_self _ _)
    have hy_ne1 : y ≠ hₚ - 4 := fun h ↦
      hyB (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hy_above : hₚ < y → hₚ + 4 ≤ y := fun _ ↦ by
      have h4' := hds.2.1 y hyS _ hi_mem (by rw [hi_eq]; omega); rw [hi_eq] at h4'; omega
    have hy_below : y < hₚ → y ≤ hₚ - 8 := fun _ ↦ by
      by_contra!
      have hno1 := not_mem_Ioo_betaDescElem hi1 hyS
      have hno2 := not_mem_Ioo_betaDescElem hi2 hyS
      rw [hidx0, hi_eq, hi1_eq] at hno1; rw [hidx1, hi1_eq, hi2_eq] at hno2; omega
    have hy_ne_hp2 : y ≠ hₚ + 2 := fun h ↦ hnot_hp2 (h ▸ hyS)
    have hy_ne_hpm6 : y ≠ hₚ - 6 := fun h ↦ hnot_hpm6 (h ▸ hyS)
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨fun _ ↦ by have := hy_below (by omega); omega,
        fun _ ↦ by have := hy_above (by omega); omega, by omega, by omega⟩
    · exact ⟨fun _ ↦ False.elim (by omega), fun _ ↦ by omega, by omega, by omega⟩
    · exact ⟨fun _ ↦ False.elim (by omega), fun _ ↦ by omega, by omega, by omega⟩
  · refine Finset.disjoint_left.mpr fun u hu hy ↦ ?_
    have hyS := (Finset.mem_sdiff.mp hy).1
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> [exact hnot_u1 hyS; exact hnot_u2 hyS; exact hnot_u3 hyS]

/-- For `6 ≤ t` and any maximal hook set `S ∈ dsHookSets t`, if `1 ≤ ℓ ≤ S.card` splits the
consecutive differences of `betaDescElem S` into a `4`-prefix and `6`-suffix, then
`(2 * t + 1) / 12 ≤ ℓ ≤ (2 * t + 1) / 12 + 2`. -/
theorem diff_split_bounds_of_largest_dsHookSets {t ℓ : ℕ} (ht : 6 ≤ t) {S : Finset ℕ}
    (hS : S ∈ dsHookSets t) (hmax : ∀ T ∈ dsHookSets t, ∑ y ∈ T, y ≤ ∑ y ∈ S, y)
    (hℓ1 : 1 ≤ ℓ) (hℓS : ℓ ≤ S.card)
    (h4 : ∀ i, ∀ hi : i + 1 < ℓ,
      betaDescElem S ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hi) hℓS⟩ -
        betaDescElem S ⟨i + 1, Nat.lt_of_lt_of_le hi hℓS⟩ = 4)
    (h6 : ∀ i, ℓ - 1 ≤ i → ∀ hi : i + 1 < S.card,
      betaDescElem S ⟨i, Nat.lt_of_succ_lt hi⟩ - betaDescElem S ⟨i + 1, hi⟩ = 6) :
    (2 * t + 1) / 12 ≤ ℓ ∧ ℓ ≤ (2 * t + 1) / 12 + 2 :=
  ⟨diff_split_lower_bound ht hS hmax hℓ1 hℓS h4 h6,
    diff_split_upper_bound ht hS hmax hℓ1 hℓS h4⟩

end YoungDiagram

namespace Nat.Partition
open _root_.Nat.Partition

/-- For `6 ≤ t`, every largest-size partition in $\mathcal{DS}(t)$ admits a unique main diagonal
difference transition index `ℓ : ℕ` satisfying `IsMainDiagDiffSplit`. -/
theorem existsUnique_isMainDiagDiffSplit_of_largest {t : ℕ} (ht : 6 ≤ t)
    {x : Σ n : ℕ, n.Partition} (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t) :
    ∃! ℓ : ℕ, YoungDiagram.IsMainDiagDiffSplit (YoungDiagram.ofPartition x.2) ℓ := by
  set μ := YoungDiagram.ofPartition x.2
  have hk2 : 2 ≤ μ.durfee := two_le_durfee_of_largest ht hx hmax
  have hex : ∃ ℓ : ℕ, YoungDiagram.IsMainDiagDiffSplit μ ℓ := by
    by_cases hall4 : ∀ i, i + 1 < μ.durfee → YoungDiagram.mainDiagDiff μ i = 4
    · exact ⟨μ.durfee, by omega, le_rfl, fun i hi ↦ hall4 i (by omega),
        fun _ _ _ ↦ False.elim (by omega)⟩
    · push Not at hall4
      have hex6 : ∃ i : ℕ, i + 1 < μ.durfee ∧ YoungDiagram.mainDiagDiff μ i = 6 := by
        obtain ⟨i, hi, hne4⟩ := hall4
        exact ⟨i, hi, (mainDiagDiff_eq_four_or_six_of_largest ht hx hmax hi).resolve_left hne4⟩
      classical
      let j := Nat.find hex6; obtain ⟨hj1, hj6⟩ := Nat.find_spec hex6
      refine ⟨j + 1, by omega, by omega, fun i hi ↦ ?_, fun i hli hi ↦ ?_⟩
      · have hi_dur : i + 1 < μ.durfee := by omega
        have hnot6 : YoungDiagram.mainDiagDiff μ i ≠ 6 :=
          fun h6 ↦ Nat.find_min hex6 (by omega) ⟨hi_dur, h6⟩
        exact (mainDiagDiff_eq_four_or_six_of_largest ht hx hmax hi_dur).resolve_right hnot6
      · rcases eq_or_lt_of_le (show j ≤ i from by omega) with rfl | hlt
        · exact hj6
        · exact mainDiagDiff_eq_six_of_lt_of_largest ht hx hmax hj1 hj6 hlt hi
  obtain ⟨ℓ, hℓ⟩ := hex; refine ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ ?_⟩
  have h1 := hℓ.1; have h2 := hℓ.2.1; have h1' := hℓ'.1; have h2' := hℓ'.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hℓ.2.2.1 (ℓ' - 1) (by omega); have := hℓ'.2.2.2 (ℓ' - 1) le_rfl (by omega); omega
  · have := hℓ'.2.2.1 (ℓ - 1) (by omega); have := hℓ.2.2.2 (ℓ - 1) le_rfl (by omega); omega

/-- Bridges the paper's `(ℓ = 1 ∧ all 6) ∨ (ℓ = k ∧ all 4) ∨ (1 < ℓ < k ∧ d_{ℓ-2}=4 ∧ d_{ℓ-1}=6)`
transition condition on a largest-size partition in $\mathcal{DS}(t)$ (`6 ≤ t`) to
`YoungDiagram.IsMainDiagDiffSplit`. -/
theorem isMainDiagDiffSplit_of_transition_of_largest {t ℓ : ℕ} (ht : 6 ≤ t)
    {x : Σ n : ℕ, n.Partition} (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ (YoungDiagram.ofPartition x.2).durfee)
    (htrans :
      (ℓ = 1 ∧ ∀ i, i + 1 < (YoungDiagram.ofPartition x.2).durfee →
        YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 6) ∨
      (ℓ = (YoungDiagram.ofPartition x.2).durfee ∧
        ∀ i, i + 1 < (YoungDiagram.ofPartition x.2).durfee →
          YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 4) ∨
      (1 < ℓ ∧ ℓ < (YoungDiagram.ofPartition x.2).durfee ∧
        YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) (ℓ - 2) = 4 ∧
        YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) (ℓ - 1) = 6)) :
    YoungDiagram.IsMainDiagDiffSplit (YoungDiagram.ofPartition x.2) ℓ := by
  refine ⟨hℓ1, hℓk, fun i hi ↦ ?_, fun i hli hi ↦ ?_⟩
  · rcases htrans with ⟨rfl, _⟩ | ⟨rfl, hall4⟩ | ⟨_, _, h4prev, _⟩
    · omega
    · exact hall4 i (by omega)
    · by_contra hne4
      have h6 := (mainDiagDiff_eq_four_or_six_of_largest ht hx hmax (by omega)).resolve_left hne4
      rcases eq_or_lt_of_le (show i ≤ ℓ - 2 by omega) with heq | hlt
      · rw [heq] at h6; omega
      · have := mainDiagDiff_eq_six_of_lt_of_largest ht hx hmax (by omega) h6 hlt (by omega); omega
  · rcases htrans with ⟨rfl, hall6⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h6cur⟩
    · exact hall6 i hi
    · omega
    · rcases eq_or_lt_of_le hli with heq | hlt
      · rw [← heq]; exact h6cur
      · exact mainDiagDiff_eq_six_of_lt_of_largest ht hx hmax (by omega) h6cur hlt hi

/-- For `6 ≤ t` and any largest-size partition in $\mathcal{DS}(t)$ whose main diagonal hook
differences split at `ℓ`, we have `(2 * t + 1) / 12 ≤ ℓ ≤ (2 * t + 1) / 12 + 2`. -/
theorem isMainDiagDiffSplit_bounds_of_largest {t ℓ : ℕ} (ht : 6 ≤ t)
    {x : Σ n : ℕ, n.Partition} (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    (hsplit : YoungDiagram.IsMainDiagDiffSplit (YoungDiagram.ofPartition x.2) ℓ) :
    (2 * t + 1) / 12 ≤ ℓ ∧ ℓ ≤ (2 * t + 1) / 12 + 2 := by
  let μ := YoungDiagram.ofPartition x.2
  have hcard := YoungDiagram.card_mainDiagHooks μ
  refine YoungDiagram.diff_split_bounds_of_largest_dsHookSets ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax) hsplit.1 (hcard.symm ▸ hsplit.2.1)
    (fun i hi ↦ by
      rw [YoungDiagram.betaDescElem_mainDiagHooks, YoungDiagram.betaDescElem_mainDiagHooks,
        ← YoungDiagram.mainDiagDiff_apply]; exact hsplit.2.2.1 i hi)
    (fun i hli hi ↦ by
      rw [YoungDiagram.betaDescElem_mainDiagHooks, YoungDiagram.betaDescElem_mainDiagHooks,
        ← YoungDiagram.mainDiagDiff_apply]; exact hsplit.2.2.2 i hli (hcard ▸ hi))

private theorem floor_nat_div_twelve (n : ℕ) :
    Int.floor (((n : ℕ) : ℚ) / 12) = ((n / 12 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have h1 : (12 : ℚ) * ((n / 12 : ℕ) : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast (by omega : 12 * (n / 12) ≤ n)
  have h2 : (n : ℚ) < (12 : ℚ) * (((n / 12 : ℕ) : ℚ) + 1) := by
    exact_mod_cast (by omega : n < 12 * (n / 12 + 1))
  constructor
  · exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
  · exact (div_lt_iff₀ (by norm_num)).mpr (by linarith)

/-- For `6 ≤ t` and any largest-size partition in $\mathcal{DS}(t)$, if `1 ≤ ℓ ≤ durfee` is a
transition index satisfying the source transition condition, then
$\lfloor (2t + 1) / 12 \rfloor \le \ell \le \lfloor (2t + 1) / 12 \rfloor + 2$. -/
theorem largest_transition_bounds {t ℓ : ℕ} (ht : 6 ≤ t) {x : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ (YoungDiagram.ofPartition x.2).durfee)
    (htrans :
      (ℓ = 1 ∧ ∀ i, i + 1 < (YoungDiagram.ofPartition x.2).durfee →
        YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 6) ∨
      (ℓ = (YoungDiagram.ofPartition x.2).durfee ∧
        ∀ i, i + 1 < (YoungDiagram.ofPartition x.2).durfee →
          YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) i = 4) ∨
      (1 < ℓ ∧ ℓ < (YoungDiagram.ofPartition x.2).durfee ∧
        YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) (ℓ - 2) = 4 ∧
        YoungDiagram.mainDiagDiff (YoungDiagram.ofPartition x.2) (ℓ - 1) = 6)) :
    ((2 * t + 1) / 12 ≤ ℓ ∧ ℓ ≤ (2 * t + 1) / 12 + 2) ∧
      (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) ≤ (ℓ : ℤ) ∧
        (ℓ : ℤ) ≤ Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) + 2) := by
  have hnat := isMainDiagDiffSplit_bounds_of_largest ht hx hmax
    (isMainDiagDiffSplit_of_transition_of_largest ht hx hmax hℓ1 hℓk htrans)
  refine ⟨hnat, ?_⟩
  rw [floor_nat_div_twelve]; omega

end Nat.Partition

end Papers.arxiv_2503_00896

end
