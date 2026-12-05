module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Ferreri, Pamela E. Harris, Lucy
   Martinez, Eric Swartz, "Enumerating Vector Parking Functions and their Outcomes Based on
   Specified Lucky Cars", arXiv:2508.13917, https://arxiv.org/abs/2508.13917. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13917.VectorOutcomes
public import Papers.arxiv_2508_13917.ClassicalOutcomes
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Vector Parking Outcomes with Spot `1` Unavailable

This module formalizes single-forbidden-spot vector setup and outcome enumeration when spot `1` is
the unique unavailable spot (`u = (2, 3, …, n + 1)`) from Ferreri–Harris–Martinez–Swartz
(`arXiv:2508.13917`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.forbiddenSpotVector`,
  `Papers.arxiv_2508_13917.forbiddenSpotVector_def`,
  `Papers.arxiv_2508_13917.forbiddenSpotVector_apply`,
  `Papers.arxiv_2508_13917.forbiddenSpotVector_one_apply`,
  `Papers.arxiv_2508_13917.forbiddenSpotVector_pos`,
  `Papers.arxiv_2508_13917.strictMono_forbiddenSpotVector`,
  `Papers.arxiv_2508_13917.monotone_forbiddenSpotVector`,
  `Papers.arxiv_2508_13917.spotCapacity_forbiddenSpotVector`:
  strictly increasing vector `(1, …, s - 1, s + 1, …, n + 1)` of `n` available spots avoiding a
  single unavailable spot `s ∈ [1, n + 1]`.
* `Papers.arxiv_2508_13917.forbiddenPermSet`,
  `Papers.arxiv_2508_13917.forbiddenPermSet_def`,
  `Papers.arxiv_2508_13917.mem_forbiddenPermSet`,
  `Papers.arxiv_2508_13917.card_uOutcomeSet_eq_card_forbiddenPermSet`:
  bijective encoding of outcomes `uOutcomeSet (forbiddenSpotVector n s _ _) _ _ I` as permutations
  `π : Equiv.Perm (Fin n)` whose consecutive available-spot descents (and spot `1` when `1 < s`)
  belong to `I`.
* `Papers.arxiv_2508_13917.card_uOutcomeSet_forbiddenSpotOne`,
  `Papers.arxiv_2508_13917.card_uOutcomeSet_forbiddenSpotOne_pow`:
  product formula and ordered-gap power formula for `|O_u(I)|` when `u = (2, 3, …, n + 1)`.
* `Papers.arxiv_2508_13917.card_uOutcomeSet_forbiddenSpotOne_mul_succ_eq_classical`:
  relation `(I.card + 1) * |O_u(I)| = |classicalOutcomeSet (n + 1) I'|` for
  `I' = insert 0 (I.map (Fin.succEmb n))`, viewing spot-`1`-forbidden outcomes as the
  `1 / (k + 1)` fraction of classical `(n + 1)`-car outcomes with lucky set `I'` in which car `1`
  parks in spot `1`.
* `Papers.arxiv_2508_13917.card_uOutcomeSet_forbiddenSpotOne_Iio`:
  prefix lucky-set specialization `|O_u({1, …, k})| = k! * (k + 1) ^ (n - k)`.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 3.2 (`L753–756`) and Section 3.2.1 (`L757–817`):
    - Setup (`L753–760`): `forbiddenSpotVector`, `forbiddenPermSet`,
      `card_uOutcomeSet_eq_card_forbiddenPermSet`.
    - Theorem 3.11 (`\label{thm:count for outcomes with forbidden spot one}`, `L762–796`):
      `card_uOutcomeSet_forbiddenSpotOne`, `card_uOutcomeSet_forbiddenSpotOne_pow`.
    - Remark (`L799–802`): `card_uOutcomeSet_forbiddenSpotOne_mul_succ_eq_classical`.
    - Corollary 3.11.1 (`\label{cor:first k forbidden spot one}`, `L806–816`):
      `card_uOutcomeSet_forbiddenSpotOne_Iio`.
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Single-forbidden-spot vectors and permutation representation of outcomes -/

section ForbiddenVectorAndPerms

private lemma mem_image_singleton_fin1 (s t : ℕ) :
    t ∈ Finset.univ.image (![s] : Fin 1 → ℕ) ↔ t = s := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; simpa using hj.symm, fun h ↦ ⟨0, h.symm⟩⟩

private lemma bounds_singleton_fin1 {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) :
    ∀ j : Fin 1, 1 ≤ (![s] : Fin 1 → ℕ) j ∧ (![s] : Fin 1 → ℕ) j ≤ n + 1 :=
  Fin.cases ⟨hs1, hsn⟩ fun k ↦ k.elim0

/-- The strictly increasing vector `(1, 2, …, s - 1, s + 1, …, n + 1)` of `n` available spots on
`[1, n + 1]` when spot `s ∈ [1, n + 1]` is unavailable. -/
def forbiddenSpotVector (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) : Fin n → ℕ :=
  availableVector (n := n) (m := 1) ![s]
    (Subsingleton.strictMono (![s] : Fin 1 → ℕ)) (bounds_singleton_fin1 hs1 hsn)

/-- Definitional unfolding of `forbiddenSpotVector`. -/
theorem forbiddenSpotVector_def (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) :
    forbiddenSpotVector n s hs1 hsn =
      availableVector (n := n) (m := 1) ![s]
        (Subsingleton.strictMono (![s] : Fin 1 → ℕ))
        (Fin.cases ⟨hs1, hsn⟩ fun k ↦ k.elim0) := by rfl

/-- Explicit coordinate formula for `forbiddenSpotVector`: indices with `i.1 + 1 < s` map to
`i.1 + 1`, and indices with `s ≤ i.1 + 1` map to `i.1 + 2`. -/
@[simp, grind =]
theorem forbiddenSpotVector_apply (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) (i : Fin n) :
    forbiddenSpotVector n s hs1 hsn i = if i.1 + 1 < s then i.1 + 1 else i.1 + 2 := by
  have hemb := Finset.orderEmbOfFin_unique
    (card_availableSpots (n := n) (m := 1) ![s]
      (Subsingleton.strictMono (![s] : Fin 1 → ℕ)) (bounds_singleton_fin1 hs1 hsn))
    (f := fun k : Fin n ↦ if k.1 + 1 < s then k.1 + 1 else k.1 + 2)
    (fun k ↦ by
      rw [mem_availableSpots, mem_image_singleton_fin1]
      split_ifs <;> refine ⟨by omega, by omega, by omega⟩)
    (fun a b hab ↦ by rw [Fin.lt_def] at hab; dsimp only; split_ifs <;> omega)
  rw [forbiddenSpotVector, availableVector_def]; dsimp only
  exact (Finset.coe_orderIsoOfFin_apply _ _ i).trans (congrFun hemb i).symm

/-- When spot `1` is unavailable, `forbiddenSpotVector n 1` equals `(2, 3, …, n + 1)`. -/
@[grind =]
theorem forbiddenSpotVector_one_apply (n : ℕ) (i : Fin n) :
    forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n) i = i.1 + 2 := by
  rw [forbiddenSpotVector_apply]; simp

/-- Every entry of `forbiddenSpotVector` is at least `1`. -/
theorem forbiddenSpotVector_pos (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) (i : Fin n) :
    1 ≤ forbiddenSpotVector n s hs1 hsn i := availableVector_pos _ _ _ i

/-- `forbiddenSpotVector` is strictly increasing. -/
theorem strictMono_forbiddenSpotVector (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) :
    StrictMono (forbiddenSpotVector n s hs1 hsn) := strictMono_availableVector _ _ _

/-- `forbiddenSpotVector` is monotone. -/
theorem monotone_forbiddenSpotVector (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) :
    Monotone (forbiddenSpotVector n s hs1 hsn) := monotone_availableVector _ _ _

/-- Spot capacity for `forbiddenSpotVector n s` is `1` on `[1, n + 1] \ {s}` and `0` elsewhere. -/
@[simp, grind =]
theorem spotCapacity_forbiddenSpotVector (n s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) (t : ℕ) :
    spotCapacity (forbiddenSpotVector n s hs1 hsn) t =
      if 1 ≤ t ∧ t ≤ n + 1 ∧ t ≠ s then 1 else 0 := by
  rw [forbiddenSpotVector, spotCapacity_availableVector]; simp only [mem_image_singleton_fin1]

private lemma forbiddenSpotVector_bounds {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n + 1) (r : Fin n) :
    1 ≤ forbiddenSpotVector n s hs1 hsn r ∧ forbiddenSpotVector n s hs1 hsn r ≤ n + 1 ∧
      forbiddenSpotVector n s hs1 hsn r ≠ s := by
  have h := availableVector_mem (n := n) (m := 1) ![s]
    (Subsingleton.strictMono (![s] : Fin 1 → ℕ)) (bounds_singleton_fin1 hs1 hsn) r
  rwa [← forbiddenSpotVector_def, mem_availableSpots, mem_image_singleton_fin1] at h

/-- The finset of permutations `π : Equiv.Perm (Fin n)` encoding outcomes in
`uOutcomeSet (forbiddenSpotVector n s _ _) _ _ I`: car `π 0` lies in `I` whenever `1 < s` (so spot
`1` is available), and every descent `π (r + 1) < π r` across adjacent available spots (`r + 2 ≠ s`)
places `π (r + 1)` in `I`. -/
def forbiddenPermSet (s n : ℕ) (I : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
    (∀ hn : 0 < n, 1 < s → π ⟨0, hn⟩ ∈ I) ∧
      ∀ (r : Fin n) (hr : r.1 + 1 < n),
        r.1 + 2 ≠ s → π ⟨r.1 + 1, hr⟩ < π r → π ⟨r.1 + 1, hr⟩ ∈ I

/-- Definitional unfolding of `forbiddenPermSet`. -/
theorem forbiddenPermSet_def (s n : ℕ) (I : Finset (Fin n)) :
    forbiddenPermSet s n I =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (∀ hn : 0 < n, 1 < s → π ⟨0, hn⟩ ∈ I) ∧
          ∀ (r : Fin n) (hr : r.1 + 1 < n),
            r.1 + 2 ≠ s → π ⟨r.1 + 1, hr⟩ < π r → π ⟨r.1 + 1, hr⟩ ∈ I := by rfl

/-- Membership characterization for `forbiddenPermSet`. -/
@[simp, grind =]
theorem mem_forbiddenPermSet {s n : ℕ} {I : Finset (Fin n)} {π : Equiv.Perm (Fin n)} :
    π ∈ forbiddenPermSet s n I ↔
      (∀ hn : 0 < n, 1 < s → π ⟨0, hn⟩ ∈ I) ∧
        ∀ (r : Fin n) (hr : r.1 + 1 < n),
          r.1 + 2 ≠ s → π ⟨r.1 + 1, hr⟩ < π r → π ⟨r.1 + 1, hr⟩ ∈ I := by
  simp [forbiddenPermSet_def]

private def permToForbiddenOutcome {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n + 1)
    (π : Equiv.Perm (Fin n)) :
    Fin (maxSpot (forbiddenSpotVector n s hs1 hsn)) → Finset (Fin n) :=
  fun x ↦ Finset.univ.filter fun c : Fin n ↦
    ∃ r : Fin n, forbiddenSpotVector n s hs1 hsn r = x.1 + 1 ∧ π r = c

private lemma forbiddenSpotVector_consec_iff {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n + 1)
    (r₁ r₂ : Fin n) :
    forbiddenSpotVector n s hs1 hsn r₁ + 1 = forbiddenSpotVector n s hs1 hsn r₂ ↔
      r₂.1 = r₁.1 + 1 ∧ r₁.1 + 2 ≠ s := by
  simp only [forbiddenSpotVector_apply]; split_ifs <;> omega

/-- The cardinality of `uOutcomeSet (forbiddenSpotVector n s hs1 hsn) _ _ I` equals the cardinality
of `forbiddenPermSet s n I`. -/
theorem card_uOutcomeSet_eq_card_forbiddenPermSet (n s : ℕ) (hs1 : 1 ≤ s)
    (hsn : s ≤ n + 1) (I : Finset (Fin n)) :
    (uOutcomeSet (forbiddenSpotVector n s hs1 hsn)
      (forbiddenSpotVector_pos n s hs1 hsn)
      (monotone_forbiddenSpotVector n s hs1 hsn) I).card =
      (forbiddenPermSet s n I).card := by
  classical
  let u := forbiddenSpotVector n s hs1 hsn
  let hu_pos := forbiddenSpotVector_pos n s hs1 hsn
  let hu_mono := monotone_forbiddenSpotVector n s hs1 hsn
  let hu_strict := strictMono_forbiddenSpotVector n s hs1 hsn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Finset.eq_empty_of_isEmpty I with rfl
    have hperm : (forbiddenPermSet s 0 ∅).card = 1 := by
      have huniv : forbiddenPermSet s 0 ∅ = Finset.univ := by ext π; simp [forbiddenPermSet_def]
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]
    have ha : IsUParkingFunction u Fin.elim0 :=
      isUParkingFunction_iff.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    have hl : uLuckySet hu_pos hu_mono ha = ∅ := by ext i; exact i.elim0
    have hmem : uOutcome hu_pos hu_mono ha ∈ uOutcomeSet u hu_pos hu_mono ∅ :=
      (mem_uOutcomeSet hu_pos hu_mono ∅ _).mpr ⟨Fin.elim0, ha, hl, rfl⟩
    have hout : (uOutcomeSet u hu_pos hu_mono ∅).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨uOutcome hu_pos hu_mono ha, ?_⟩
      ext B; simp only [Finset.mem_singleton]
      exact ⟨fun _ ↦ by funext x; ext i; exact i.elim0, fun h ↦ h ▸ hmem⟩
    rw [hout, hperm]
  · symm
    refine Finset.card_bij (fun π _ ↦ permToForbiddenOutcome hs1 hsn π) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπ0, hπd⟩ := mem_forbiddenPermSet.mp hπ
      rw [mem_uOutcomeSet_iff hn hu_pos hu_mono I]; refine ⟨?_, ?_, ?_⟩
      · rw [mem_uOutcomeSpace_iff hu_pos hu_mono]; refine ⟨fun x ↦ ?_, fun c ↦ ?_⟩
        · by_cases hx : ∃ r : Fin n, u r = x.1 + 1
          · obtain ⟨r, hr⟩ := hx
            have hcap : spotCapacity u (x.1 + 1) = 1 := by
              have hmem := forbiddenSpotVector_bounds hs1 hsn r
              dsimp only [u] at hr ⊢; rw [spotCapacity_forbiddenSpotVector]
              split_ifs with hc
              · rfl
              · exact absurd ⟨by omega, by omega, fun hxs ↦ hmem.2.2 (hr.trans hxs)⟩ hc
            rw [hcap, Finset.card_eq_one]; refine ⟨π r, ?_⟩; ext c
            simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            exact ⟨fun ⟨r', hr', hc'⟩ ↦ hc' ▸ congrArg π (hu_strict.injective (hr'.trans hr.symm)),
              fun hc' ↦ ⟨r, hr, hc'.symm⟩⟩
          · push Not at hx
            rw [(spotCapacity_eq_zero_iff u _).mpr hx, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro c hc
            simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            obtain ⟨r, hr, _⟩ := hc; exact hx r hr
        · let r := π.symm c
          have hr_le : u r ≤ maxSpot u := le_maxSpot u r
          have hr_pos : 1 ≤ u r := hu_pos r
          let x : Fin (maxSpot u) := ⟨u r - 1, by omega⟩
          refine ⟨x, ?_, fun x' hx' ↦ ?_⟩
          · simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨r, by dsimp only [u, x] at hr_pos ⊢; omega, π.apply_symm_apply c⟩
          · simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
            obtain ⟨r', hr', hc'⟩ := hx'
            have hrr' : r' = r := π.injective (hc'.trans (π.apply_symm_apply c).symm)
            subst hrr'; exact Fin.ext (by dsimp only [u, x] at hr_pos hr' ⊢; omega)
      · intro b hb
        simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and,
          zero_add] at hb
        obtain ⟨r, hr, rfl⟩ := hb
        have hs_gt : 1 < s ∧ r = ⟨0, hn⟩ := by
          rw [forbiddenSpotVector_apply] at hr; split_ifs at hr with hlt
          · exact ⟨by omega, Fin.ext (by dsimp only; omega)⟩
          · omega
        rw [hs_gt.2]; exact hπ0 hn hs_gt.1
      · intro x hx b₁ hb₁ b₂ hb₂ hlt
        simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        obtain ⟨r₁, hr₁, rfl⟩ := hb₁; obtain ⟨r₂, hr₂, rfl⟩ := hb₂
        obtain ⟨hr12, hne_s⟩ := (forbiddenSpotVector_consec_iff hs1 hsn r₁ r₂).mp (by omega)
        have hr1_lt : r₁.1 + 1 < n := hr12 ▸ r₂.2
        have hr2_eq : r₂ = ⟨r₁.1 + 1, hr1_lt⟩ := Fin.ext hr12
        rw [hr2_eq] at hlt ⊢; exact hπd r₁ hr1_lt hne_s hlt
    · intro π₁ _ π₂ _ heq; ext r
      have hr_le : u r ≤ maxSpot u := le_maxSpot u r
      have hr_pos : 1 ≤ u r := hu_pos r
      let x : Fin (maxSpot u) := ⟨u r - 1, by omega⟩
      have hm1 : π₁ r ∈ permToForbiddenOutcome hs1 hsn π₁ x := by
        simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨r, by dsimp only [u, x] at hr_pos ⊢; omega, rfl⟩
      rw [heq] at hm1
      simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      obtain ⟨r', hr', hc'⟩ := hm1
      have hrr' : r' = r := hu_strict.injective (by dsimp only [u, x] at hr_pos hr' ⊢; omega)
      subst hrr'; exact congrArg Fin.val hc'.symm
    · intro B hB
      obtain ⟨hBsp, hB0, hBd⟩ := (mem_uOutcomeSet_iff hn hu_pos hu_mono I B).mp hB
      obtain ⟨hBcap, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp
      have hur_lt : ∀ r : Fin n, u r - 1 < maxSpot (forbiddenSpotVector n s hs1 hsn) := fun r ↦ by
        have := le_maxSpot (forbiddenSpotVector n s hs1 hsn) r
        have := hu_pos r; dsimp only [u, hu_pos] at *; omega
      have hex_r : ∀ r : Fin n, ∃ c : Fin n, B ⟨u r - 1, hur_lt r⟩ = {c} := fun r ↦ by
        have hr_pos := hu_pos r
        have hmem := forbiddenSpotVector_bounds hs1 hsn r
        have hcap1 : spotCapacity u (u r) = 1 := by
          dsimp only [u]; rw [spotCapacity_forbiddenSpotVector]; exact ite_eq_left hmem
        have hcard1 : (B ⟨u r - 1, hur_lt r⟩).card = 1 := by
          rw [hBcap]; dsimp only; rw [Nat.sub_add_cancel hr_pos, hcap1]
        exact Finset.card_eq_one.mp hcard1
      let f : Fin n → Fin n := fun r ↦ Classical.choose (hex_r r)
      have hf_mem : ∀ r : Fin n, f r ∈ B ⟨u r - 1, hur_lt r⟩ := fun r ↦ by
        rw [Classical.choose_spec (hex_r r)]; exact Finset.mem_singleton_self _
      have hf_inj : Function.Injective f := fun r₁ r₂ hfeq ↦ by
        have hu_eq := (hBuniq (f r₁)).unique (hf_mem r₁) (hfeq ▸ hf_mem r₂)
        have hval := congrArg Fin.val hu_eq; have h1 := hu_pos r₁; have h2 := hu_pos r₂
        dsimp only [u] at hval h1 h2; exact hu_strict.injective (by omega)
      let π : Equiv.Perm (Fin n) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      have hπ_f : ∀ r : Fin n, π r = f r := fun _ ↦ rfl
      have hB_eq : permToForbiddenOutcome hs1 hsn π = B := by
        funext x; ext c
        simp only [permToForbiddenOutcome, Finset.mem_filter, Finset.mem_univ, true_and, hπ_f]
        constructor
        · rintro ⟨r, hr, rfl⟩
          have hx_eq : (⟨u r - 1, hur_lt r⟩ : Fin (maxSpot (forbiddenSpotVector n s hs1 hsn))) =
              x := Fin.ext (by dsimp only [u]; omega)
          exact hx_eq ▸ hf_mem r
        · intro hcx
          obtain ⟨r, hr⟩ := (spotCapacity_pos_iff u (x.1 + 1)).mp
            (by rw [← hBcap x]; exact Finset.card_pos.mpr ⟨c, hcx⟩)
          have hx_eq : (⟨u r - 1, hur_lt r⟩ : Fin (maxSpot (forbiddenSpotVector n s hs1 hsn))) =
              x := Fin.ext (by dsimp only [u] at hr ⊢; omega)
          have hcx' : c ∈ B ⟨u r - 1, hur_lt r⟩ := hx_eq.symm ▸ hcx
          rw [Classical.choose_spec (hex_r r), Finset.mem_singleton] at hcx'
          exact ⟨r, hr, hcx'.symm⟩
      refine ⟨π, mem_forbiddenPermSet.mpr ⟨fun _ hs_gt ↦ ?_, fun r hr hne_s hlt ↦ ?_⟩, hB_eq⟩
      · have hu0 : u ⟨0, hn⟩ = 1 := by
          dsimp only [u]; rw [forbiddenSpotVector_apply]; dsimp only
          split_ifs with h
          · rfl
          · omega
        have hm0 : π ⟨0, hn⟩ ∈ B ⟨0, one_le_maxSpot hn hu_pos⟩ := by
          rw [hπ_f]; convert hf_mem ⟨0, hn⟩ using 2; ext; dsimp only; omega
        exact hB0 _ hm0
      · let r₂ : Fin n := ⟨r.1 + 1, hr⟩
        have hconsec : u r + 1 = u r₂ :=
          (forbiddenSpotVector_consec_iff hs1 hsn r r₂).mpr ⟨rfl, hne_s⟩
        have hur₂ : u r₂ ≤ maxSpot (forbiddenSpotVector n s hs1 hsn) :=
          le_maxSpot (forbiddenSpotVector n s hs1 hsn) r₂
        have hur₁ : 1 ≤ u r := hu_pos r
        have hlt_M : (u r - 1) + 1 < maxSpot (forbiddenSpotVector n s hs1 hsn) := by omega
        have hm₁ : π r ∈ B ⟨u r - 1, Nat.lt_of_succ_lt hlt_M⟩ := hπ_f r ▸ hf_mem r
        have hm₂ : π r₂ ∈ B ⟨(u r - 1) + 1, hlt_M⟩ := by
          rw [hπ_f]; convert hf_mem r₂ using 2; ext; dsimp only; omega
        exact hBd (u r - 1) hlt_M (π r) hm₁ (π r₂) hm₂ hlt

end ForbiddenVectorAndPerms

/-! ### Unavailable spot `1`: closed product, power, classical comparison, and prefix formulas -/

section ForbiddenSpotOne

private lemma card_perm_filter_mem {n : ℕ} (I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun s : Fin n ↦ π s ∈ I).card = I.card :=
  Finset.card_bij (fun s _ ↦ π s) (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun x hx ↦ ⟨π.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩)

private lemma mono_on_nonLucky_interval {n : ℕ} {I : Finset (Fin n)} {π : Equiv.Perm (Fin n)}
    (hd : ∀ (r : Fin n) (hr : r.1 + 1 < n), π ⟨r.1 + 1, hr⟩ < π r → π ⟨r.1 + 1, hr⟩ ∈ I)
    {a b : Fin n} (hab : a ≤ b) (hnot : ∀ t : Fin n, a < t → t ≤ b → π t ∉ I) :
    π a ≤ π b := by
  have hstep : ∀ (m : ℕ) (hm : a.1 + m ≤ b.1),
      π a ≤ π ⟨a.1 + m, lt_of_le_of_lt hm b.2⟩ := fun m ↦ by
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have hlt_n : (a.1 + m) + 1 < n := lt_of_le_of_lt hm b.2
      let t1 : Fin n := ⟨a.1 + m + 1, hlt_n⟩
      have ht1_not : π t1 ∉ I :=
        hnot t1 (Fin.lt_def.mpr (by dsimp only [t1]; omega)) (Fin.le_def.mpr hm)
      exact (ih (Nat.le_of_succ_le hm)).trans
        (not_lt.mp fun hlt ↦ ht1_not (hd ⟨a.1 + m, Nat.lt_of_succ_lt hlt_n⟩ hlt_n hlt))
  have hbeq : (⟨a.1 + (b.1 - a.1), lt_of_le_of_lt (by omega) b.2⟩ : Fin n) = b :=
    Fin.ext (by dsimp only; omega)
  exact hbeq ▸ hstep (b.1 - a.1) (by omega)

private def spotOneRunRank {n k : ℕ} (I : Finset (Fin n)) (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)})
    (x : Fin n) : Fin (k + 1) :=
  if hx : x ∈ I then (σ.symm ⟨x, hx⟩).succ
  else match f ⟨x, hx⟩ with
    | none => 0
    | some y => (σ.symm ⟨y.1, (Finset.mem_filter.mp y.2).1⟩).succ

private def spotOneLexEmb {n k : ℕ} (I : Finset (Fin n)) (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)})
    (x : Fin n) : Fin (k + 1) ×ₗ Fin n :=
  toLex (spotOneRunRank I σ f x, x)

private lemma spotOneLexEmb_injective {n k : ℕ} (I : Finset (Fin n))
    (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :
    Function.Injective (spotOneLexEmb I σ f) :=
  fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h

private lemma card_image_spotOneLexEmb {n k : ℕ} (I : Finset (Fin n))
    (σ : Fin k ≃ {x : Fin n // x ∈ I})
    (f : ∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :
    ((Finset.univ : Finset (Fin n)).image (spotOneLexEmb I σ f)).card = n := by
  rw [Finset.card_image_of_injective _ (spotOneLexEmb_injective I σ f), Finset.card_univ,
    Fintype.card_fin]

private noncomputable def spotOneToFun (n : ℕ) (I : Finset (Fin n))
    (x : {π : Equiv.Perm (Fin n) // π ∈ forbiddenPermSet 1 n I}) :
    (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
      (∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :=
  let π := x.1
  let hd : ∀ (r : Fin n) (hr : r.1 + 1 < n), π ⟨r.1 + 1, hr⟩ < π r → π ⟨r.1 + 1, hr⟩ ∈ I :=
    fun r hr hlt ↦ (mem_forbiddenPermSet.mp x.2).2 r hr (by omega) hlt
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ π s ∈ I
  let eS : Fin I.card ≃o S := S.orderIsoOfFin (card_perm_filter_mem I π)
  let σ : Fin I.card ≃ {x : Fin n // x ∈ I} :=
    { toFun := fun r ↦ ⟨π (eS r).1, (Finset.mem_filter.mp (eS r).2).2⟩
      invFun := fun y ↦ eS.symm ⟨π.symm y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun r ↦ by simp
      right_inv := fun y ↦ by simp }
  let f : ∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)} := fun j ↦
    let p := π.symm j.1
    let A : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ s < p ∧ π s ∈ I
    if hAne : A.Nonempty then
      let s_j := A.max' hAne
      have hs_mem : s_j ∈ A := Finset.max'_mem A hAne
      have hnot : ∀ t : Fin n, s_j < t → t ≤ p → π t ∉ I := fun t hst htp htI ↦ by
        rcases eq_or_lt_of_le htp with rfl | htp_lt
        · exact j.2 (by simpa [p] using htI)
        · exact not_le_of_gt hst (Finset.le_max' A t
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp_lt, htI⟩))
      have hle_j : π s_j ≤ j.1 := by
        simpa [p] using mono_on_nonLucky_interval hd (Finset.mem_filter.mp hs_mem).2.1.le hnot
      some ⟨π s_j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs_mem).2.2, hle_j⟩⟩
    else none
  (σ, f)

private noncomputable def spotOneInvFun (n : ℕ) (I : Finset (Fin n))
    (p : (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
      (∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)})) :
    {π : Equiv.Perm (Fin n) // π ∈ forbiddenPermSet 1 n I} := by
  classical
  let σ := p.1; let f := p.2
  let emb := spotOneLexEmb I σ f
  let S_lex := (Finset.univ : Finset (Fin n)).image emb
  let e_lex : Fin n ≃o S_lex := S_lex.orderIsoOfFin (card_image_spotOneLexEmb I σ f)
  have hemb_ofLex : ∀ q : S_lex, emb (ofLex q.1).2 = q.1 := fun ⟨q, hq⟩ ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq; rfl
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun s ↦ (ofLex (e_lex s).1).2
      invFun := fun x ↦ e_lex.symm ⟨emb x, Finset.mem_image_of_mem emb (Finset.mem_univ x)⟩
      left_inv := fun s ↦ by
        dsimp only
        have h : (⟨emb (ofLex (e_lex s).1).2,
            Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ : S_lex) = e_lex s :=
          Subtype.ext (hemb_ofLex (e_lex s))
        rw [h, e_lex.symm_apply_apply]
      right_inv := fun x ↦ by dsimp only; simp [emb, spotOneLexEmb] }
  have hlt_iff : ∀ s t : Fin n, s < t ↔ emb (π s) < emb (π t) := fun s t ↦ by
    have hs : e_lex s = ⟨emb (π s), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb_ofLex (e_lex s)).symm
    have ht : e_lex t = ⟨emb (π t), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb_ofLex (e_lex t)).symm
    rw [← e_lex.lt_iff_lt, hs, ht, Subtype.mk_lt_mk]
  refine ⟨π, mem_forbiddenPermSet.mpr ⟨fun _ hs1 ↦ absurd hs1 (lt_irrefl 1), fun s hs _ hlt ↦ ?_⟩⟩
  by_contra hnot
  have hlt_s1 : emb (π s) < emb (π ⟨s.1 + 1, hs⟩) :=
    (hlt_iff s ⟨s.1 + 1, hs⟩).mp (Fin.lt_def.mpr (Nat.lt_succ_self s.1))
  cases hfx : f ⟨π ⟨s.1 + 1, hs⟩, hnot⟩ with
  | none =>
    have hr0 : spotOneRunRank I σ f (π ⟨s.1 + 1, hs⟩) = 0 := by simp [spotOneRunRank, hnot, hfx]
    have hle : spotOneRunRank I σ f (π s) ≤ 0 := hr0 ▸ Prod.Lex.monotone_fst _ _ hlt_s1.le
    have hreq : spotOneRunRank I σ f (π s) = spotOneRunRank I σ f (π ⟨s.1 + 1, hs⟩) :=
      (le_antisymm hle (Fin.zero_le _)).trans hr0.symm
    rcases Prod.Lex.toLex_lt_toLex.mp hlt_s1 with hfst | ⟨_, hsnd⟩
    · exact absurd hfst (not_lt_of_ge hreq.ge)
    · exact absurd hlt (not_lt_of_gt hsnd)
  | some y =>
    have hyI : y.1 ∈ I := (Finset.mem_filter.mp y.2).1
    have hy_lt : y.1 < π ⟨s.1 + 1, hs⟩ :=
      lt_of_le_of_ne (Finset.mem_filter.mp y.2).2 fun h ↦ hnot (h ▸ hyI)
    have hrank : spotOneRunRank I σ f y.1 = spotOneRunRank I σ f (π ⟨s.1 + 1, hs⟩) := by
      simp [spotOneRunRank, hyI, hnot, hfx]
    have hemb_lt : emb y.1 < emb (π ⟨s.1 + 1, hs⟩) :=
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hrank, hy_lt⟩)
    have hpos_le : π.symm y.1 ≤ s := by
      have h1 : π.symm y.1 < ⟨s.1 + 1, hs⟩ :=
        (hlt_iff (π.symm y.1) ⟨s.1 + 1, hs⟩).mpr (by rwa [π.apply_symm_apply])
      exact Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp h1))
    have hle_s : emb y.1 ≤ emb (π s) := by
      rcases eq_or_lt_of_le hpos_le with heq | hlt_s
      · have hps : π (π.symm y.1) = π s := congrArg π heq
        rw [π.apply_symm_apply] at hps; exact (congrArg emb hps).le
      · have h1 := (hlt_iff (π.symm y.1) s).mp hlt_s
        rw [π.apply_symm_apply] at h1; exact h1.le
    have hrf1 : spotOneRunRank I σ f y.1 ≤ spotOneRunRank I σ f (π s) :=
      Prod.Lex.monotone_fst _ _ hle_s
    have hrf2 : spotOneRunRank I σ f (π s) ≤ spotOneRunRank I σ f (π ⟨s.1 + 1, hs⟩) :=
      Prod.Lex.monotone_fst _ _ hlt_s1.le
    have hreq : spotOneRunRank I σ f (π s) = spotOneRunRank I σ f (π ⟨s.1 + 1, hs⟩) :=
      le_antisymm hrf2 (hrank ▸ hrf1)
    rcases Prod.Lex.toLex_lt_toLex.mp hlt_s1 with hfst | ⟨_, hsnd⟩
    · exact absurd hfst (not_lt_of_ge hreq.ge)
    · exact absurd hlt (not_lt_of_gt hsnd)

private lemma spotOne_left_inv (n : ℕ) (I : Finset (Fin n))
    (x : {π : Equiv.Perm (Fin n) // π ∈ forbiddenPermSet 1 n I}) :
    spotOneInvFun n I (spotOneToFun n I x) = x := by
  classical
  ext1; apply Equiv.ext
  let π := x.1
  have hd : ∀ (r : Fin n) (hr : r.1 + 1 < n), π ⟨r.1 + 1, hr⟩ < π r → π ⟨r.1 + 1, hr⟩ ∈ I :=
    fun r hr hlt ↦ (mem_forbiddenPermSet.mp x.2).2 r hr (by omega) hlt
  let pair := spotOneToFun n I x; let σ := pair.1; let f := pair.2
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ π s ∈ I
  let eS : Fin I.card ≃o S := S.orderIsoOfFin (card_perm_filter_mem I π)
  let emb := spotOneLexEmb I σ f
  have hrank_prop : ∀ s : Fin n,
      (spotOneRunRank I σ f (π s) = 0 ∧ ∀ t : Fin n, t ≤ s → π t ∉ I) ∨
        ∃ r : Fin I.card, spotOneRunRank I σ f (π s) = r.succ ∧ (eS r).1 ≤ s ∧
          ∀ t : Fin n, (eS r).1 < t → t ≤ s → π t ∉ I := fun s ↦ by
    by_cases hsI : π s ∈ I
    · right
      let r := eS.symm ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsI⟩⟩
      refine ⟨r, ?_, by simp [r], fun t h1 h2 ↦ ?_⟩
      · dsimp only [spotOneRunRank, σ, pair, spotOneToFun, r, π, eS, S] at hsI ⊢; simp [hsI]
      · simp only [r, OrderIso.apply_symm_apply] at h1
        exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    · let A : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ t < π.symm (π s) ∧ π t ∈ I
      by_cases hAne : A.Nonempty
      · right
        let s_j := A.max' hAne
        have hsj_mem : s_j ∈ A := Finset.max'_mem A hAne
        let r := eS.symm ⟨s_j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsj_mem).2.2⟩⟩
        have hlt_s : s_j < s := by simpa using (Finset.mem_filter.mp hsj_mem).2.1
        refine ⟨r, ?_, by simp [r, hlt_s.le], fun t h1 h2 htI ↦ ?_⟩
        · dsimp only [spotOneRunRank, σ, f, pair, spotOneToFun, r, s_j, A, π, eS, S] at hsI ⊢
          simp only [hsI, ↓reduceDIte]; split_ifs with h
          · simp
          · exact absurd hAne h
        · simp only [r, OrderIso.apply_symm_apply] at h1
          rcases eq_or_lt_of_le h2 with rfl | hlt2
          · exact hsI htI
          · exact not_le_of_gt h1 (Finset.le_max' A t
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt2, htI⟩))
      · left
        have hfv : f ⟨π s, hsI⟩ = none := by
          dsimp only [f, pair, spotOneToFun, A, π]; split_ifs with h
          · exact absurd h hAne
          · rfl
        refine ⟨by simp [spotOneRunRank, hsI, hfv], fun t hts htI ↦ ?_⟩
        rcases eq_or_lt_of_le hts with rfl | hlt_s
        · exact hsI htI
        · exact hAne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt_s, htI⟩⟩
  have hmono_emb : StrictMono (fun s : Fin n ↦ emb (π s)) := fun s₁ s₂ h12 ↦ by
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases hrank_prop s₁ with ⟨hr1, hnot1⟩ | ⟨r₁, hr1, hle1, _⟩
    · rcases hrank_prop s₂ with ⟨hr2, hnot2⟩ | ⟨r₂, hr2, _, _⟩
      · exact Or.inr ⟨hr1.trans hr2.symm, lt_of_le_of_ne
          (mono_on_nonLucky_interval hd h12.le fun t _ ht2 ↦ hnot2 t ht2)
          (π.injective.ne h12.ne)⟩
      · left; rw [hr1, hr2]; exact Fin.succ_pos r₂
    · rcases hrank_prop s₂ with ⟨_, hnot2⟩ | ⟨r₂, hr2, _, hnot2⟩
      · exact absurd ((Finset.mem_filter.mp (eS r₁).2).2) (hnot2 (eS r₁).1 (hle1.trans h12.le))
      · have hr_le : r₁ ≤ r₂ := by
          by_contra hgt; push Not at hgt
          exact hnot2 (eS r₁).1 (eS.lt_iff_lt.mpr hgt) (hle1.trans h12.le)
            (Finset.mem_filter.mp (eS r₁).2).2
        rcases eq_or_lt_of_le hr_le with rfl | hlt_r
        · exact Or.inr ⟨hr1.trans hr2.symm, lt_of_le_of_ne
            (mono_on_nonLucky_interval hd h12.le fun t ht1 ht2 ↦
              hnot2 t (hle1.trans_lt ht1) ht2)
            (π.injective.ne h12.ne)⟩
        · left; rw [hr1, hr2]; exact Fin.succ_lt_succ_iff.mpr hlt_r
  have hemb_eq := Finset.orderEmbOfFin_unique (card_image_spotOneLexEmb I σ f)
    (fun s ↦ Finset.mem_image_of_mem emb (Finset.mem_univ (π s))) hmono_emb
  exact fun s ↦ (congrArg (fun q ↦ (ofLex q).2) (congrFun hemb_eq s)).symm

private lemma spotOne_right_inv (n : ℕ) (I : Finset (Fin n))
    (p : (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
      (∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)})) :
    spotOneToFun n I (spotOneInvFun n I p) = p := by
  classical
  rcases p with ⟨σ, f⟩
  let x := spotOneInvFun n I (σ, f); let π := x.1; let emb := spotOneLexEmb I σ f
  let S_lex := (Finset.univ : Finset (Fin n)).image emb
  let e_lex : Fin n ≃o S_lex := S_lex.orderIsoOfFin (card_image_spotOneLexEmb I σ f)
  have hlt_iff : ∀ s t : Fin n, s < t ↔ emb (π s) < emb (π t) := fun s t ↦ by
    have hemb : ∀ q : S_lex, emb (ofLex q.1).2 = q.1 := fun ⟨q, hq⟩ ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq; rfl
    have hs : e_lex s = ⟨emb (π s), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb (e_lex s)).symm
    have ht : e_lex t = ⟨emb (π t), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ :=
      Subtype.ext (hemb (e_lex t)).symm
    rw [← e_lex.lt_iff_lt, hs, ht, Subtype.mk_lt_mk]
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ π s ∈ I
  let eS : Fin I.card ≃o S := S.orderIsoOfFin (card_perm_filter_mem I π)
  have hpos_mono : StrictMono (fun r : Fin I.card ↦ π.symm (σ r).1) := fun r₁ r₂ h12 ↦ by
    rw [hlt_iff, π.apply_symm_apply, π.apply_symm_apply]
    exact Prod.Lex.toLex_lt_toLex.mpr
      (Or.inl (by simp [spotOneRunRank, (σ r₁).2, (σ r₂).2, h12]))
  have heS_eq : (fun r : Fin I.card ↦ (eS r).1) = fun r ↦ π.symm (σ r).1 :=
    (Finset.orderEmbOfFin_unique (card_perm_filter_mem I π)
      (fun r ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hpos_mono).symm
  have hσ_eq : (spotOneToFun n I x).1 = σ := by
    apply Equiv.ext; intro r; apply Subtype.ext
    change π (eS r).1 = (σ r).1; rw [congrFun heS_eq r, π.apply_symm_apply]
  have hf_eq : (spotOneToFun n I x).2 = f := by
    funext j
    let A : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ s < π.symm j.1 ∧ π s ∈ I
    cases hfj : f j with
    | none =>
      have hA_emp : ¬ A.Nonempty := by
        rintro ⟨t, ht⟩
        obtain ⟨htp, htI⟩ := (Finset.mem_filter.mp ht).2
        have hemb_lt : emb (π t) < emb j.1 := by
          rw [← π.apply_symm_apply j.1, ← hlt_iff]; exact htp
        have hr_le : spotOneRunRank I σ f (π t) ≤ spotOneRunRank I σ f j.1 :=
          Prod.Lex.monotone_fst _ _ hemb_lt.le
        have hr_j : spotOneRunRank I σ f j.1 = 0 := by simp [spotOneRunRank, j.2, hfj]
        have hr_t : 0 < spotOneRunRank I σ f (π t) := by
          simp only [spotOneRunRank, htI, ↓reduceDIte]; exact Fin.succ_pos _
        exact absurd (hr_t.trans_le (hr_le.trans_eq hr_j)) (lt_irrefl 0)
      dsimp only [spotOneToFun]; split_ifs with hAne
      · exact absurd hAne hA_emp
      · rfl
    | some y =>
      have hyI : y.1 ∈ I := (Finset.mem_filter.mp y.2).1
      have hy_lt : y.1 < j.1 :=
        lt_of_le_of_ne (Finset.mem_filter.mp y.2).2 fun h ↦ j.2 (h ▸ hyI)
      have hrank : spotOneRunRank I σ f y.1 = spotOneRunRank I σ f j.1 := by
        simp [spotOneRunRank, hyI, j.2, hfj]
      have hlt_p : π.symm y.1 < π.symm j.1 := by
        rw [hlt_iff, π.apply_symm_apply, π.apply_symm_apply]
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨hrank, hy_lt⟩)
      have hy_mem_A : π.symm y.1 ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_p, by rw [π.apply_symm_apply]; exact hyI⟩
      have hAne : A.Nonempty := ⟨π.symm y.1, hy_mem_A⟩
      have hmax_eq : A.max' hAne = π.symm y.1 := by
        apply le_antisymm _ (Finset.le_max' A _ hy_mem_A); apply Finset.max'_le; intro t ht
        obtain ⟨htp, htI⟩ := (Finset.mem_filter.mp ht).2
        by_contra hlt_q; push Not at hlt_q
        have h1 : emb y.1 < emb (π t) := by
          rw [← π.apply_symm_apply y.1, ← hlt_iff]; exact hlt_q
        have h2 : emb (π t) < emb j.1 := by
          rw [← π.apply_symm_apply j.1, ← hlt_iff]; exact htp
        have hreq : spotOneRunRank I σ f (π t) = spotOneRunRank I σ f y.1 :=
          le_antisymm (hrank ▸ Prod.Lex.monotone_fst _ _ h2.le) (Prod.Lex.monotone_fst _ _ h1.le)
        simp only [spotOneRunRank, htI, hyI, ↓reduceDIte, Fin.succ_inj] at hreq
        have heq : π t = y.1 := congrArg Subtype.val (σ.symm.injective hreq)
        exact hlt_q.ne' (by rw [← heq, π.symm_apply_apply])
      dsimp only [spotOneToFun]; split_ifs with h
      · congr 1; apply Subtype.ext; change π (A.max' hAne) = y.1
        rw [hmax_eq, π.apply_symm_apply]
      · exact absurd hAne h
  exact Prod.ext hσ_eq hf_eq

private noncomputable def spotOneEquiv (n : ℕ) (I : Finset (Fin n)) :
    {π : Equiv.Perm (Fin n) // π ∈ forbiddenPermSet 1 n I} ≃
      (Fin I.card ≃ {x : Fin n // x ∈ I}) ×
        (∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)}) :=
  ⟨spotOneToFun n I, spotOneInvFun n I, spotOne_left_inv n I, spotOne_right_inv n I⟩

private lemma card_forbiddenPermSet_one (n : ℕ) (I : Finset (Fin n)) :
    (forbiddenPermSet 1 n I).card =
      I.card.factorial * ∏ j ∈ Finset.univ \ I, ((I.filter (· ≤ j)).card + 1) := by
  classical
  have hcard := Fintype.card_congr (spotOneEquiv n I)
  rw [Fintype.card_coe, Fintype.card_prod] at hcard
  have hperm : Fintype.card (Fin I.card ≃ {x : Fin n // x ∈ I}) = I.card.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (I.orderIsoOfFin rfl).symm.toEquiv),
      Fintype.card_perm, Fintype.card_fin]
  have hpi : Fintype.card
        (∀ j : {j : Fin n // j ∉ I}, Option {x : Fin n // x ∈ I.filter (· ≤ j.1)}) =
      ∏ j ∈ Finset.univ \ I, ((I.filter (· ≤ j)).card + 1) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_option, Fintype.card_coe]
    let eJ : {j : Fin n // j ∉ I} ≃ ↥(Finset.univ \ I) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
       fun j ↦ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Equiv.prod_comp eJ (fun j : ↥(Finset.univ \ I) ↦ (I.filter (· ≤ j.1)).card + 1)).trans
      (Finset.prod_coe_sort (Finset.univ \ I) fun j ↦ (I.filter (· ≤ j)).card + 1)
  rw [hcard, hperm, hpi]

/-- For `u = (2, 3, …, n + 1)` (spot `1` unavailable) and any lucky car set `I : Finset (Fin n)`,
the number of outcomes in `uOutcomeSet u _ _ I` equals
`I.card ! * ∏ j ∈ Finset.univ \ I, ((I.filter (· ≤ j)).card + 1)`. -/
theorem card_uOutcomeSet_forbiddenSpotOne (n : ℕ) (I : Finset (Fin n)) :
    (uOutcomeSet (forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n))
      (forbiddenSpotVector_pos n 1 le_rfl (Nat.le_add_left 1 n))
      (monotone_forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n)) I).card =
      I.card.factorial * ∏ j ∈ Finset.univ \ I, ((I.filter (· ≤ j)).card + 1) := by
  rw [card_uOutcomeSet_eq_card_forbiddenPermSet, card_forbiddenPermSet_one]

private lemma factorial_succ_eq_prod_add_two (m : ℕ) :
    (m + 1).factorial = ∏ r : Fin m, (r.1 + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih, Nat.factorial_succ]
    exact mul_comm _ _

/-- For `u = (2, 3, …, n + 1)` and a nonempty lucky set `I : Finset (Fin n)` (`1 ≤ I.card`) with
ordered `1`-indexed elements `i_1 < ⋯ < i_k`, the number of outcomes in `uOutcomeSet u _ _ I`
equals `(∏ r : Fin (k - 1), (r.1 + 2) ^ (i_{r+2} - i_{r+1})) * (k + 1) ^ (n - i_k)`. -/
theorem card_uOutcomeSet_forbiddenSpotOne_pow {n : ℕ} {I : Finset (Fin n)} (hI : 1 ≤ I.card) :
    let k := I.card
    let i_ord : Fin k → ℕ := fun r ↦ (I.orderIsoOfFin rfl r).1 + 1
    (uOutcomeSet (forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n))
      (forbiddenSpotVector_pos n 1 le_rfl (Nat.le_add_left 1 n))
      (monotone_forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n)) I).card =
      (∏ r : Fin (k - 1),
          (r.1 + 2) ^ (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
            i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩)) *
        (k + 1) ^ (n - i_ord ⟨k - 1, Nat.sub_lt hI Nat.one_pos⟩) := by
  extract_lets k i_ord₀
  rw [card_uOutcomeSet_forbiddenSpotOne]
  have hk_pos : 0 < I.card := hI
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  let e : Fin (m + 1) ≃o I := I.orderIsoOfFin hm
  have he_eq : ∀ (r : Fin (m + 1)) (hr : r.1 < k), i_ord₀ ⟨r.1, hr⟩ = (e r).1.1 + 1 := by
    have hmono : StrictMono (fun r : Fin (m + 1) ↦ (I.orderIsoOfFin rfl ⟨r.1, by omega⟩).1) :=
      fun a b hab ↦ (I.orderIsoOfFin rfl).lt_iff_lt.mpr (Fin.lt_def.mpr hab)
    have huniq := Finset.orderEmbOfFin_unique hm
      (fun r ↦ (I.orderIsoOfFin rfl ⟨r.1, by omega⟩).2) hmono
    intro r hr; have hfin : (⟨r.1, hr⟩ : Fin k) = ⟨r.1, by omega⟩ := rfl
    dsimp only [i_ord₀]; rw [hfin]
    exact congrArg (· + 1) (congrArg Fin.val ((congrFun huniq r).trans
      (I.coe_orderIsoOfFin_apply hm r).symm))
  let i_ord : Fin (m + 1) → ℕ := fun r ↦ (e r).1.1 + 1
  let S_zero : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < (e 0).1
  let S_r : Fin m → Finset (Fin n) := fun r ↦
    Finset.univ.filter fun j : Fin n ↦ (e r.castSucc).1 < j ∧ j < (e r.succ).1
  let S_last : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (e (Fin.last m)).1 < j
  have hpart : Finset.univ \ I = S_zero ∪ ((Finset.univ.biUnion S_r) ∪ S_last) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_filter, S_zero, S_r, S_last]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_cases hj0 : j < (e 0).1
      · exact Or.inl hj0
      · right
        have hj0_gt : (e 0).1 < j := lt_of_le_of_ne (not_lt.mp hj0) fun h ↦ hj (h ▸ (e 0).2)
        let T : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ (e r).1 < j
        have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_gt⟩⟩
        let r := T.max' hTne
        have hr_lt : (e r).1 < j := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
        by_cases hlast : r = Fin.last m
        · exact Or.inr (hlast ▸ hr_lt)
        · let r' : Fin m := ⟨r.1, lt_of_le_of_ne (Nat.le_sub_one_of_lt r.2)
            fun hv ↦ hlast (Fin.ext hv)⟩
          refine Or.inl ⟨r', hr_lt, ?_⟩
          have hnot : r'.succ ∉ T := fun hm' ↦ by
            have := Finset.le_max' T r'.succ hm'
            rw [Fin.le_def] at this; dsimp only [r', Fin.val_succ] at this; omega
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact lt_of_le_of_ne hnot fun h ↦ hj (h ▸ (e r'.succ).2)
    · rintro (h0 | ⟨r, h1, h2⟩ | h1) hj
      · have hs0 : e.symm ⟨j, hj⟩ < 0 :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h0)
        exact absurd hs0 (Fin.not_lt_zero _)
      · have hs1 : r.castSucc < e.symm ⟨j, hj⟩ :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h1)
        have hs2 : e.symm ⟨j, hj⟩ < r.succ :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h2)
        rw [Fin.lt_def] at hs1 hs2; simp at hs1 hs2; omega
      · have hs1 : Fin.last m < e.symm ⟨j, hj⟩ :=
          e.lt_iff_lt.mp (by rw [OrderIso.apply_symm_apply]; exact h1)
        exact absurd hs1 (not_lt_of_ge (Fin.le_last _))
  have hdisj_zero : Disjoint S_zero ((Finset.univ.biUnion S_r) ∪ S_last) := by
    rw [Finset.disjoint_left]; intro j hj0 hrest
    simp only [S_zero, Finset.mem_filter, Finset.mem_univ, true_and] at hj0
    rcases Finset.mem_union.mp hrest with hjr | hjl
    · obtain ⟨r, _, hjr⟩ := Finset.mem_biUnion.mp hjr
      simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and] at hjr
      have hle : (e 0).1 ≤ (e r.castSucc).1 := e.le_iff_le.mpr (Fin.zero_le _)
      exact absurd (hle.trans_lt (hjr.1.trans hj0)) (lt_irrefl _)
    · simp only [S_last, Finset.mem_filter, Finset.mem_univ, true_and] at hjl
      have hle : (e 0).1 ≤ (e (Fin.last m)).1 := e.le_iff_le.mpr (Fin.zero_le _)
      exact absurd (hle.trans_lt (hjl.trans hj0)) (lt_irrefl _)
  have hdisj_r : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S_r :=
    fun r₁ hr₁ r₂ hr₂ hne ↦ by
      change Disjoint (S_r r₁) (S_r r₂); rw [Finset.disjoint_left]; intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r] at hj₁ hj₂
      wlog h12 : r₁ < r₂ generalizing r₁ r₂
      · exact this r₂ hr₂ r₁ hr₁ hne.symm hj₂ hj₁ (lt_of_le_of_ne (not_lt.mp h12) hne.symm)
      have hle : (e r₁.succ).1 ≤ (e r₂.castSucc).1 :=
        e.le_iff_le.mpr (Fin.succ_le_castSucc_iff.mpr h12)
      exact absurd (hj₁.2.trans_le (hle.trans hj₂.1.le)) (lt_irrefl _)
  have hdisj_last : Disjoint (Finset.univ.biUnion S_r) S_last := by
    rw [Finset.disjoint_left]; intro j hj₁ hj₂
    obtain ⟨r, _, hjr⟩ := Finset.mem_biUnion.mp hj₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r, S_last] at hjr hj₂
    have hle : (e r.succ).1 ≤ (e (Fin.last m)).1 := e.le_iff_le.mpr (Fin.le_last r.succ)
    exact absurd (hjr.2.trans_le (hle.trans hj₂.le)) (lt_irrefl _)
  have hcount_zero : ∀ j ∈ S_zero, (I.filter (· ≤ j)).card + 1 = 1 := fun j hj ↦ by
    simp only [S_zero, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hemp : I.filter (· ≤ j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx hxj
      have h0le : (e 0).1 ≤ (e (e.symm ⟨x, hx⟩)).1 := e.le_iff_le.mpr (Fin.zero_le _)
      simp only [OrderIso.apply_symm_apply] at h0le
      exact absurd (h0le.trans hxj) (not_le_of_gt hj)
    rw [hemp]; rfl
  have hcount_r : ∀ (r : Fin m) (j : Fin n), j ∈ S_r r → (I.filter (· ≤ j)).card + 1 = r.1 + 2 :=
    fun r j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_r] at hj
      suffices h : (I.filter (· ≤ j)).card = r.1 + 1 by omega
      rw [← Finset.card_fin (r.1 + 1)]
      refine Finset.card_bij (fun x hx ↦ ⟨(e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).1, ?_⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective (Fin.ext (Fin.mk.inj h))))
        (fun s _ ↦ ⟨(e ⟨s.1, by omega⟩).1, Finset.mem_filter.mpr ⟨(e _).2, ?_⟩, by simp⟩)
      · by_contra hge; push Not at hge
        have hle : (e r.succ).1 ≤ (e (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩)).1 :=
          e.le_iff_le.mpr (Fin.le_def.mpr hge)
        simp only [OrderIso.apply_symm_apply] at hle
        exact absurd (hle.trans (Finset.mem_filter.mp hx).2) (not_le_of_gt hj.2)
      · have hle : (e ⟨s.1, by omega⟩).1 ≤ (e r.castSucc).1 :=
          e.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ s.2))
        exact hle.trans hj.1.le
  have hcount_last : ∀ j ∈ S_last, (I.filter (· ≤ j)).card + 1 = m + 2 := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_last] at hj
    have hfull : I.filter (· ≤ j) = I := Finset.filter_eq_self.mpr fun x hx ↦ by
      have hle : (e (e.symm ⟨x, hx⟩)).1 ≤ (e (Fin.last m)).1 := e.le_iff_le.mpr (Fin.le_last _)
      simp only [OrderIso.apply_symm_apply] at hle; exact hle.trans hj.le
    rw [hfull, hm]
  have hcard_Sr : ∀ r : Fin m, (S_r r).card = i_ord r.succ - i_ord r.castSucc - 1 := fun r ↦ by
    rw [show i_ord r.succ - i_ord r.castSucc - 1 =
        (Finset.Ioo (e r.castSucc).1.1 (e r.succ).1.1).card by
      rw [Nat.card_Ioo]; dsimp only [i_ord]; omega]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ioo.mpr (by simpa [S_r] using hj)) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_Ioo.mp ha).2.trans (e r.succ).1.2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioo.mp ha).1,
          Fin.lt_def.mpr (Finset.mem_Ioo.mp ha).2⟩, rfl⟩)
  have hcard_Slast : S_last.card = n - i_ord (Fin.last m) := by
    rw [show n - i_ord (Fin.last m) = (Finset.Ioo (e (Fin.last m)).1.1 n).card by
      rw [Nat.card_Ioo]; dsimp only [i_ord]; omega]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ioo.mpr ⟨by simpa [S_last] using hj, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_Ioo.mp ha).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_Ioo.mp ha).1⟩, rfl⟩)
  have hprod : ∏ j ∈ Finset.univ \ I, ((I.filter (· ≤ j)).card + 1) =
      (∏ r : Fin m, (r.1 + 2) ^ (i_ord r.succ - i_ord r.castSucc - 1)) *
        (m + 2) ^ (n - i_ord (Fin.last m)) := by
    rw [hpart, Finset.prod_union hdisj_zero,
      Finset.prod_congr rfl hcount_zero, Finset.prod_const_one, one_mul,
      Finset.prod_union hdisj_last, Finset.prod_biUnion hdisj_r]; congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_congr rfl (fun j hj ↦ hcount_r r j hj), Finset.prod_const, hcard_Sr r]
    · rw [Finset.prod_congr rfl (fun j hj ↦ hcount_last j hj), Finset.prod_const, hcard_Slast]
  have hfact : I.card.factorial = ∏ r : Fin m, (r.1 + 2) := by
    rw [hm, factorial_succ_eq_prod_add_two]
  rw [hprod, hfact, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hpow : (∏ r : Fin m, (r.1 + 2) * (r.1 + 2) ^ (i_ord r.succ - i_ord r.castSucc - 1)) =
      ∏ r : Fin m, (r.1 + 2) ^ (i_ord r.succ - i_ord r.castSucc) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hlt := Fin.lt_def.mp (e.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := r)))
    rw [← pow_succ']; congr 1; dsimp only [i_ord]; omega
  rw [hpow]; congr 1
  · refine Finset.prod_bij (fun r _ ↦ ⟨r.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun s _ ↦ ⟨⟨s.1, by omega⟩, Finset.mem_univ _, rfl⟩) fun r _ ↦ ?_
    dsimp only [i_ord]
    have h1 := he_eq r.succ (by dsimp; omega); have h2 := he_eq r.castSucc (by dsimp; omega)
    dsimp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; rw [← h1, ← h2]
  · have hm' : m + 2 = k + 1 := by omega
    rw [hm']; congr 2
    have hlast_eq := he_eq (Fin.last m) (by dsimp [Fin.last]; omega)
    dsimp only [Fin.val_last] at hlast_eq
    have hfin : (⟨m, by omega⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hlast_eq; exact hlast_eq.symm

/-- Relating single-forbidden-spot-`1` outcomes for `I : Finset (Fin n)` to classical parking
outcomes of length `n + 1` with lucky car set `I' = insert 0 (I.map (Fin.succEmb n))`:
multiplying the spot-`1`-forbidden outcome count by `I.card + 1` yields
`(classicalOutcomeSet (n + 1) I').card`. -/
theorem card_uOutcomeSet_forbiddenSpotOne_mul_succ_eq_classical (n : ℕ) (I : Finset (Fin n)) :
    (I.card + 1) *
      (uOutcomeSet (forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n))
        (forbiddenSpotVector_pos n 1 le_rfl (Nat.le_add_left 1 n))
        (monotone_forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n)) I).card =
      (classicalOutcomeSet (n + 1) (insert 0 (I.map (Fin.succEmb n)))).card := by
  let I' : Finset (Fin (n + 1)) := insert 0 (I.map (Fin.succEmb n))
  have h0_not : (0 : Fin (n + 1)) ∉ I.map (Fin.succEmb n) := by
    simp [Fin.succ_ne_zero]
  have hI'_card : I'.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]
  have hsdiff : Finset.univ \ I' = (Finset.univ \ I).map (Fin.succEmb n) := by
    ext x
    refine Fin.cases ?_ (fun j ↦ ?_) x
    · simp [I', Fin.succ_ne_zero]
    · simp [I', Fin.succ_ne_zero]
  have hfilter : ∀ j : Fin n, (I'.filter (· ≤ j.succ)).card = (I.filter (· ≤ j)).card + 1 :=
    fun j ↦ by
      have heq : I'.filter (· ≤ j.succ) = insert 0 ((I.filter (· ≤ j)).map (Fin.succEmb n)) := by
        ext x
        refine Fin.cases ?_ (fun i ↦ ?_) x
        · simp [I']
        · simp [I', Fin.succ_ne_zero, Fin.succ_le_succ_iff]
      have h0_not' : (0 : Fin (n + 1)) ∉ (I.filter (· ≤ j)).map (Fin.succEmb n) :=
        fun h ↦ h0_not (Finset.map_subset_map.mpr (Finset.filter_subset _ _) h)
      rw [heq, Finset.card_insert_of_notMem h0_not', Finset.card_map]
  change (I.card + 1) * _ = (classicalOutcomeSet (n + 1) I').card
  rw [card_uOutcomeSet_forbiddenSpotOne, card_classicalOutcomeSet (Nat.succ_pos n) I',
    hI'_card, Nat.factorial_succ, mul_assoc, hsdiff, Finset.prod_map]
  congr 2; exact Finset.prod_congr rfl fun j _ ↦ by rw [Fin.coe_succEmb, hfilter]

/-- For `u = (2, 3, …, n + 1)` and the prefix lucky set `I = {j : Fin n | j.1 < k}` (`k ≤ n`),
the number of outcomes in `uOutcomeSet u _ _ I` equals `k ! * (k + 1) ^ (n - k)`. -/
theorem card_uOutcomeSet_forbiddenSpotOne_Iio {n k : ℕ} (hk : k ≤ n) :
    (uOutcomeSet (forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n))
      (forbiddenSpotVector_pos n 1 le_rfl (Nat.le_add_left 1 n))
      (monotone_forbiddenSpotVector n 1 le_rfl (Nat.le_add_left 1 n))
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k)).card =
      k.factorial * (k + 1) ^ (n - k) := by
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hI_card : I.card = k := by
    rw [← Finset.card_range k]
    exact Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  have hsdiff_card : (Finset.univ \ I).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hI_card]
  have hfilter_eq : ∀ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card + 1 = k + 1 := fun j hj ↦ by
    have hkj : k ≤ j.1 := by
      have hnot := (Finset.mem_sdiff.mp hj).2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    have hsub : I.filter (· ≤ j) = I := Finset.filter_eq_self.mpr fun i hi ↦
      Fin.le_def.mpr (Nat.le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hkj))
    rw [hsub, hI_card]
  change (uOutcomeSet _ _ _ I).card = k.factorial * (k + 1) ^ (n - k)
  rw [card_uOutcomeSet_forbiddenSpotOne, hI_card, Finset.prod_congr rfl hfilter_eq,
    Finset.prod_const, hsdiff_card]

end ForbiddenSpotOne

end Papers.arxiv_2508_13917
