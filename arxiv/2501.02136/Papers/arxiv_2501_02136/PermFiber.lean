module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Permutation-Fiber Counting for Adjacency-List Probes

This auxiliary module provides `PartialBlack m c`, representing a partial injection of already
revealed "black" values `< m - c` in `Equiv.Perm (Fin m)`, together with exact factorial fiber
cardinalities (`PartialBlack.card_fiber_eq_factorial`, `PartialBlack.card_fiber_colored_at`).
It is used by `Papers.arxiv_2501_02136.LowerBound` to bound the probability that adaptive
adjacency-list probes hit a colored edge in the hard random forest distribution.
-/

public section

namespace Papers.arxiv_2501_02136

/-- A partial injection specifying already-revealed black values `< m - c` in `Equiv.Perm (Fin m)`.
-/
structure PartialBlack (m c : ℕ) where
  /-- Already-revealed value at index `i`, or `none` if unprobed. -/
  val : Fin m → Option (Fin m)
  /-- Every revealed value lies in the black range `< m - c`. -/
  lt_black : ∀ i y, val i = some y → y.1 < m - c
  /-- Distinct revealed indices map to distinct black values. -/
  inj : ∀ i j y, val i = some y → val j = some y → i = j

/-- The set of already-probed indices of `f`. -/
def PartialBlack.dom {m c : ℕ} (f : PartialBlack m c) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ (f.val i).isSome

/-- The set of already-revealed black values in the image of `f`. -/
def PartialBlack.img {m c : ℕ} (f : PartialBlack m c) : Finset (Fin m) :=
  Finset.univ.filter fun y ↦ ∃ i, f.val i = some y

/-- Membership characterization for `PartialBlack.img`. -/
theorem PartialBlack.mem_img_iff {m c : ℕ} {f : PartialBlack m c} {y : Fin m} :
    y ∈ f.img ↔ ∃ i, f.val i = some y := by
  simp [PartialBlack.img]

/-- The image and domain of a partial black assignment have equal cardinality. -/
theorem PartialBlack.card_img {m c : ℕ} (f : PartialBlack m c) :
    f.img.card = f.dom.card := by
  refine Finset.card_bij (fun y hy ↦ (Finset.mem_filter.mp hy).2.choose) ?_ ?_ ?_
  · intro y hy
    have hspec := (Finset.mem_filter.mp hy).2.choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hspec]⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := (Finset.mem_filter.mp hy₁).2.choose_spec
    have h2 := (Finset.mem_filter.mp hy₂).2.choose_spec
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · intro i hi
    have his : (f.val i).isSome := (Finset.mem_filter.mp hi).2
    let y := Option.get _ his
    have hy_eq : f.val i = some y := (Option.some_get his).symm
    have hy_mem : y ∈ f.img := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hy_eq⟩⟩
    exact ⟨y, hy_mem, f.inj _ i y (Finset.mem_filter.mp hy_mem).2.choose_spec hy_eq⟩

/-- The empty partial assignment (no indices probed yet). -/
def PartialBlack.empty (m c : ℕ) : PartialBlack m c where
  val _ := none
  lt_black _ _ h := by simp at h
  inj _ _ _ h := by simp at h

/-- The empty partial assignment has empty domain. -/
@[simp]
theorem PartialBlack.dom_empty (m c : ℕ) : (PartialBlack.empty m c).dom = ∅ := by
  ext i; simp [PartialBlack.dom, PartialBlack.empty]

/-- All permutations of `Fin m` agreeing with the partial black assignment `f`. -/
def PartialBlack.fiber {m c : ℕ} (f : PartialBlack m c) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun π ↦ ∀ i y, f.val i = some y → π i = y

/-- Characterization of membership in `f.fiber`. -/
theorem PartialBlack.mem_fiber_iff {m c : ℕ} {f : PartialBlack m c} {π : Equiv.Perm (Fin m)} :
    π ∈ f.fiber ↔ ∀ i y, f.val i = some y → π i = y := by
  simp [PartialBlack.fiber]

/-- The empty partial assignment has the full symmetric group as its fiber. -/
@[simp]
theorem PartialBlack.fiber_empty (m c : ℕ) :
    (PartialBlack.empty m c).fiber = Finset.univ := by
  ext π; simp [PartialBlack.fiber, PartialBlack.empty]

/-- Extend `f` by assigning an unprobed index `j` to a fresh black value `y < m - c`. -/
def PartialBlack.extend {m c : ℕ} (f : PartialBlack m c) (j y : Fin m)
    (_hj : f.val j = none) (hy_black : y.1 < m - c) (hy_fresh : y ∉ f.img) :
    PartialBlack m c where
  val i := if i = j then some y else f.val i
  lt_black i z h := by
    split_ifs at h with hij
    · cases Option.some.inj h; exact hy_black
    · exact f.lt_black i z h
  inj i₁ i₂ z h₁ h₂ := by
    split_ifs at h₁ h₂ with hi₁ hi₂
    · exact hi₁.trans hi₂.symm
    · cases Option.some.inj h₁
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₂, h₂⟩⟩) hy_fresh
    · cases Option.some.inj h₂
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₁, h₁⟩⟩) hy_fresh
    · exact f.inj i₁ i₂ z h₁ h₂

/-- Evaluation of an extended partial black assignment. -/
@[simp]
theorem PartialBlack.val_extend {m c : ℕ} (f : PartialBlack m c) (j y : Fin m)
    (hj : f.val j = none) (hy_black : y.1 < m - c) (hy_fresh : y ∉ f.img) (i : Fin m) :
    (f.extend j y hj hy_black hy_fresh).val i = if i = j then some y else f.val i := by rfl

/-- Extending at an unprobed index increases the domain size by `1`. -/
@[simp]
theorem PartialBlack.card_dom_extend {m c : ℕ} (f : PartialBlack m c) (j y : Fin m)
    (hj : f.val j = none) (hy_black : y.1 < m - c) (hy_fresh : y ∉ f.img) :
    (f.extend j y hj hy_black hy_fresh).dom.card = f.dom.card + 1 := by
  have hdom : (f.extend j y hj hy_black hy_fresh).dom = insert j f.dom := by
    ext i
    rw [PartialBlack.dom, PartialBlack.dom, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_filter]
    dsimp only [PartialBlack.extend]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdom, Finset.card_insert_of_notMem]
  simp [PartialBlack.dom, hj]

/-- Exact factorial cardinality of a `PartialBlack` fiber. -/
theorem PartialBlack.card_fiber_eq_factorial {m c : ℕ} (f : PartialBlack m c) :
    f.fiber.card = (m - f.dom.card).factorial := by
  classical
  have hcard_compl : Fintype.card {i : Fin m // i ∉ f.dom} =
      Fintype.card {y : Fin m // y ∉ f.img} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, f.card_img]
  have hcard_dom : Fintype.card {i : Fin m // i ∉ f.dom} = m - f.dom.card := by
    simp [Fintype.card_subtype_compl]
  let e : {i : Fin m // i ∉ f.dom} ≃ {y : Fin m // y ∉ f.img} :=
    Fintype.equivOfCardEq hcard_compl
  let toFun : f.fiber → Equiv.Perm {i : Fin m // i ∉ f.dom} := fun ⟨π, hπ⟩ ↦
    have hπmem : ∀ i y, f.val i = some y → π i = y := (Finset.mem_filter.mp hπ).2
    have hmap : ∀ i : Fin m, i ∉ f.dom → π i ∉ f.img := by
      intro i hi hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨i', hi'⟩
      have hii' : i' = i := π.injective (hπmem i' (π i) hi')
      subst hii'
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi']⟩)
    let g : {i : Fin m // i ∉ f.dom} → {i : Fin m // i ∉ f.dom} :=
      fun x ↦ e.symm ⟨π x.1, hmap x.1 x.2⟩
    have hg_inj : Function.Injective g := fun x₁ x₂ hx ↦
      Subtype.ext (π.injective (congrArg Subtype.val (e.symm.injective hx)))
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  let invFun : Equiv.Perm {i : Fin m // i ∉ f.dom} → f.fiber := fun σ ↦
    let fn : Fin m → Fin m := fun i ↦
      if hi : i ∈ f.dom then Option.get _ (Finset.mem_filter.mp hi).2
      else (e (σ ⟨i, hi⟩)).1
    have hfn_inj : Function.Injective fn := by
      intro i₁ i₂ hEq
      dsimp only [fn] at hEq
      by_cases h1 : i₁ ∈ f.dom <;> by_cases h2 : i₂ ∈ f.dom <;>
        simp only [h1, h2, ↓reduceDIte] at hEq
      · exact f.inj i₁ i₂ _ (Option.some_get (Finset.mem_filter.mp h1).2).symm
          (hEq ▸ (Option.some_get (Finset.mem_filter.mp h2).2).symm)
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨i₁, hEq ▸ (Option.some_get (Finset.mem_filter.mp h1).2).symm⟩⟩) (e (σ ⟨i₂, h2⟩)).2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨i₂, hEq.symm ▸ (Option.some_get (Finset.mem_filter.mp h2).2).symm⟩⟩) (e (σ ⟨i₁, h1⟩)).2
      · exact congrArg Subtype.val (σ.injective (e.injective (Subtype.ext hEq)))
    let π := Equiv.ofBijective fn
      ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
    ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i y hy ↦ by
      have hi : i ∈ f.dom := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy]⟩
      change fn i = y
      simp only [fn, hi, ↓reduceDIte]
      exact Option.some.inj ((Option.some_get _).trans hy)⟩⟩
  have hcard_eq : Fintype.card f.fiber = Fintype.card (Equiv.Perm {i : Fin m // i ∉ f.dom}) := by
    refine Fintype.card_congr ⟨toFun, invFun, ?_, ?_⟩
    · rintro ⟨π, hπ⟩
      apply Subtype.ext; apply Equiv.ext; intro i
      change (if hi : i ∈ f.dom then Option.get _ (Finset.mem_filter.mp hi).2
        else (e (e.symm ⟨π i, _⟩)).1) = π i
      split_ifs with hi
      · exact ((Finset.mem_filter.mp hπ).2 i _ (Option.some_get _).symm).symm
      · simp
    · intro σ
      apply Equiv.ext; intro x; apply Subtype.ext
      have hx : x.1 ∉ f.dom := x.2
      change (e.symm ⟨(if hi : x.1 ∈ f.dom then _ else (e (σ ⟨x.1, hi⟩)).1), _⟩).1 = (σ x).1
      simp [hx]
  rw [← Fintype.card_coe, hcard_eq, Fintype.card_perm, hcard_dom]

/-- At an unprobed index `j`, exactly a `c / (m - f.dom.card)` fraction of permutations in
`f.fiber` assign `j` a colored value `≥ m - c`. -/
theorem PartialBlack.card_fiber_colored_at {m c : ℕ} (hc : c ≤ m)
    (f : PartialBlack m c) {j : Fin m} (hj : f.val j = none) :
    (m - f.dom.card) * (f.fiber.filter fun π ↦ m - c ≤ (π j).1).card = c * f.fiber.card := by
  classical
  have hj_ndom : j ∉ f.dom := by simp [PartialBlack.dom, hj]
  have hdom_lt : f.dom.card < m := by
    have hne : f.dom ≠ Finset.univ := fun h ↦ hj_ndom (by rw [h]; exact Finset.mem_univ j)
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hval_card : ∀ y : Fin m, y ∉ f.img →
      (f.fiber.filter fun π ↦ π j = y).card = (m - f.dom.card - 1).factorial := by
    intro y hy
    let f0 : PartialBlack m 0 := { val := f.val, lt_black := fun _ _ _ ↦ by simp, inj := f.inj }
    let f' := f0.extend j y hj (by simp) hy
    have hfiber_eq : f'.fiber = f.fiber.filter fun π ↦ π j = y := by
      ext π
      simp only [PartialBlack.mem_fiber_iff, Finset.mem_filter, f', PartialBlack.extend, f0]
      constructor
      · intro h
        refine ⟨fun i z hz ↦ ?_, h j y (by simp)⟩
        have hij : i ≠ j := fun heq ↦ by subst heq; rw [hj] at hz; simp at hz
        exact h i z (by simp [hij, hz])
      · rintro ⟨h1, h2⟩ i z hz
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, Option.some.injEq] at hz; exact hz ▸ h2
        · simp only [hij, ↓reduceIte] at hz; exact h1 i z hz
    have hdom_eq : f'.dom.card = f.dom.card + 1 := f0.card_dom_extend j y hj (by simp) hy
    rw [← hfiber_eq, f'.card_fiber_eq_factorial, hdom_eq, Nat.sub_add_eq]
  let colVals : Finset (Fin m) := Finset.univ.filter fun y ↦ m - c ≤ y.1
  have hcol_card : colVals.card = c := by
    have heq : colVals = (Finset.Ico (m - c) m).attach.map
        ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩, fun _ _ h ↦
          Subtype.ext (congrArg Fin.val h)⟩ := by
      ext y
      simp only [colVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun hy ↦ ⟨y.1, Finset.mem_Ico.mpr ⟨hy, y.2⟩, rfl⟩,
        fun ⟨_, hk, hEq⟩ ↦ hEq ▸ (Finset.mem_Ico.mp hk).1⟩
    rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega
  have hcol_not_img : ∀ y ∈ colVals, y ∉ f.img := by
    intro y hy hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨i, hi⟩
    have hlt := f.lt_black i y hi
    have hge := (Finset.mem_filter.mp hy).2
    omega
  have hpart : (f.fiber.filter fun π ↦ m - c ≤ (π j).1).card =
      ∑ y ∈ colVals, (f.fiber.filter fun π ↦ π j = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext π
      simp only [Finset.mem_filter, Finset.mem_biUnion, colVals, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hπ, hge⟩ ↦ ⟨π j, hge, hπ, rfl⟩, fun ⟨_, hge, hπ, hEq⟩ ↦ ⟨hπ, hEq ▸ hge⟩⟩
    · intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun π h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  have hsum : ∑ y ∈ colVals, (f.fiber.filter fun π ↦ π j = y).card =
      c * (m - f.dom.card - 1).factorial := by
    rw [Finset.sum_congr rfl fun y hy ↦ hval_card y (hcol_not_img y hy), Finset.sum_const,
      hcol_card, Nat.nsmul_eq_mul]
  rw [hsum, f.card_fiber_eq_factorial]
  have hfact : (m - f.dom.card) * (m - f.dom.card - 1).factorial = (m - f.dom.card).factorial := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m - f.dom.card ≠ 0 by omega)
    rw [hk, Nat.succ_sub_one, Nat.factorial_succ]
  calc (m - f.dom.card) * (c * (m - f.dom.card - 1).factorial)
      = c * ((m - f.dom.card) * (m - f.dom.card - 1).factorial) := by ring
    _ = c * (m - f.dom.card).factorial := by rw [hfact]

end Papers.arxiv_2501_02136
