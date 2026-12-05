module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating-Sign Label Parity and Kuhn Boundary Simplices

This internal module provides the alternating-sign label parity lemma (`odd_card_posAlt_facets`)
and the centrally symmetric Kuhn boundary triangulation carrier (`BdrySimplex`) on `∂[0, 2N]^{n+1}`
used to prove Ky Fan's Lemma and Tucker's Lemma in `KyFanTriangulation.lean`.
-/

public section

namespace Papers.arxiv_2504_05861

/-! ### 1. Alternating-Sign Label Sets and Parity Lemma -/

section AlternatingLabels

/-- A finite set `S : Finset ℤ` is **non-complementary** if it contains neither `0` nor any
opposite pair `{a, -a}`. -/
@[expose] def IsNonComp (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, a ≠ 0 ∧ -a ∉ S

/-- Key of an integer for sorting by strictly increasing absolute value. -/
private def absKey (a : ℤ) : ℕ := a.natAbs

/-- A finite set `S : Finset ℤ` of size `k` is **alternating** with starting sign `sgn : Bool`
(`true` = positive, `false` = negative) if it is non-complementary, has cardinality `k`, and its
elements ordered by increasing `natAbs` strictly alternate in sign starting with `sgn`. -/
@[expose] def IsAltSet (k : ℕ) (sgn : Bool) (S : Finset ℤ) : Prop :=
  S.card = k ∧ IsNonComp S ∧
    ∃ f : Fin k → ℤ,
      StrictMono (fun i ↦ (f i).natAbs) ∧
      (∀ i : Fin k, (0 < f i) ↔ (if i.1 % 2 = 0 then sgn = true else sgn = false)) ∧
      S = Finset.univ.image f

lemma isNonComp_subset {S T : Finset ℤ} (hT : IsNonComp T) (hST : S ⊆ T) :
    IsNonComp S :=
  fun a ha ↦ ⟨(hT a (hST ha)).1, fun hna ↦ (hT a (hST ha)).2 (hST hna)⟩

lemma isNonComp_natAbs_injOn {S : Finset ℤ} (hS : IsNonComp S) :
    Set.InjOn Int.natAbs (S : Set ℤ) := by
  intro a ha b hb hab
  have heq := Int.natAbs_eq_natAbs_iff.mp hab
  rcases heq with rfl | rfl
  · rfl
  · exact ((hS b hb).2 (by simpa using ha)).elim

private lemma exists_absSorted {S : Finset ℤ} (hS : IsNonComp S) :
    ∃ f : Fin S.card → ℤ,
      StrictMono (fun i ↦ (f i).natAbs) ∧ S = Finset.univ.image f := by
  classical
  let A : Finset ℕ := S.image Int.natAbs
  have hAcard : A.card = S.card := Finset.card_image_of_injOn (isNonComp_natAbs_injOn hS)
  let g : Fin S.card ≃o A := A.orderIsoOfFin hAcard
  have hmem : ∀ i : Fin S.card, ∃ x ∈ S, x.natAbs = (g i).1 := fun i ↦
    Finset.mem_image.mp (g i).2
  choose f hfS hfabs using hmem
  refine ⟨f, fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    rw [hfabs i, hfabs j]
    exact g.strictMono hij
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hxA : x.natAbs ∈ A := Finset.mem_image_of_mem Int.natAbs hx
      let i : Fin S.card := g.symm ⟨x.natAbs, hxA⟩
      refine ⟨i, isNonComp_natAbs_injOn hS (hfS i) hx ?_⟩
      rw [hfabs i]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨x.natAbs, hxA⟩)
    · rintro ⟨i, rfl⟩
      exact hfS i

/-- Helper: parity of the number of elements `i : Fin (n + 1)` whose deletion from a sign vector
`σ : Fin (n + 1) → Bool` leaves a strictly alternating vector starting with `true`. -/
private lemma odd_card_posAlt_delete {n : ℕ} (σ : Fin (n + 1) → Bool) :
    Odd (Finset.univ.filter fun k : Fin (n + 1) ↦
        ∀ j : Fin n, σ (k.succAbove j) = decide (j.1 % 2 = 0)).card ↔
      ((∀ i : Fin (n + 1), σ i = decide (i.1 % 2 = 0)) ∨
       (∀ i : Fin (n + 1), σ i = decide (i.1 % 2 ≠ 0))) := by
  classical
  -- Count `bad(σ) := #{i : Fin n | σ i.castSucc = σ i.succ}` (number of adjacent equalities).
  let P : Fin (n + 1) → Prop := fun k ↦
    ∀ j : Fin n, σ (k.succAbove j) = decide (j.1 % 2 = 0)
  -- Direct case split on whether `σ` is alternating (`+` or `-`) or has a first adjacent equal.
  by_cases halt : (∀ i : Fin (n + 1), σ i = decide (i.1 % 2 = 0)) ∨
      (∀ i : Fin (n + 1), σ i = decide (i.1 % 2 ≠ 0))
  · rw [iff_true_right halt]
    rcases halt with hpos | hneg
    · -- `σ = (+, -, +, - ...)`: ONLY `k = Fin.last n` satisfies `P k`!
      have hset : (Finset.univ.filter P) = {Fin.last n} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          have hlt : k.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
            (fun h ↦ hne (Fin.ext h))
          have h1 := hk ⟨k.1, hlt⟩
          have hsucc : k.succAbove ⟨k.1, hlt⟩ = ⟨k.1 + 1, by omega⟩ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]
            rfl
          rw [hsucc, hpos] at h1
          have : (k.1 + 1) % 2 = 0 ↔ k.1 % 2 ≠ 0 := by omega
          by_cases he : k.1 % 2 = 0 <;> simp_all [Nat.add_mod]
        · rintro rfl j
          rw [Fin.succAbove_last, hpos]
          simp
      rw [hset, Finset.card_singleton]
      exact odd_one
    · -- `σ = (-, +, -, + ...)`: ONLY `k = 0` satisfies `P k`!
      have hset : (Finset.univ.filter P) = {0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
          have hn : 0 < n := by omega
          have h1 := hk ⟨0, hn⟩
          have h0 : k.succAbove ⟨0, hn⟩ = 0 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hkpos])]
            rfl
          rw [h0, hneg] at h1
          simp at h1
        · rintro rfl j
          rw [Fin.succAbove_zero, hneg]
          simp [Nat.add_mod]
          omega
      rw [hset, Finset.card_singleton]
      exact odd_one
  · rw [iff_false_right halt]
    rw [not_or] at halt
    -- Not alternating ⇒ there exists `i : Fin n` with `σ i.castSucc = σ i.succ`!
    have hex_eq : ∃ i : Fin n, σ i.castSucc = σ i.succ := by
      by_contra hnone
      push Not at hnone
      rcases h0 : σ 0 with _ | _
      · apply halt.2
        intro i
        induction i using Fin.inductionOn with
        | zero => simp [h0]
        | succ i ih =>
          have hne := hnone i
          rcases hc : σ i.succ with _ | _ <;> by_cases he : i.1 % 2 = 0 <;>
            simp_all [Nat.add_mod]
      · apply halt.1
        intro i
        induction i using Fin.inductionOn with
        | zero => simp [h0]
        | succ i ih =>
          have hne := hnone i
          rcases hc : σ i.succ with _ | _ <;> by_cases he : i.1 % 2 = 0 <;>
            simp_all [Nat.add_mod]
    obtain ⟨i₀, hi₀⟩ := hex_eq
    -- Every `k` satisfying `P k` must be `i₀.castSucc` or `i₀.succ` (otherwise deleting `k`
    -- keeps both `i₀.castSucc` and `i₀.succ` adjacent with equal signs!).
    -- Moreover, `P i₀.castSucc ↔ P i₀.succ` because deleting either removes one of the equal
    -- pair `(i₀, i₀ + 1)` and leaves the exact same sequence of values!
    have hiff : P i₀.castSucc ↔ P i₀.succ := by
      have hseq : ∀ j : Fin n, σ (i₀.castSucc.succAbove j) = σ (i₀.succ.succAbove j) := by
        intro j
        by_cases hlt : j < i₀
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
              Fin.succAbove_of_castSucc_lt _ _
                ((Fin.castSucc_lt_castSucc_iff.mpr hlt).trans Fin.castSucc_lt_succ)]
        · by_cases heq : j = i₀
          · subst heq
            rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
                Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
            exact hi₀.symm
          · have hgt : i₀ < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
                Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]
      simp only [P, hseq]
    have hsub : Finset.univ.filter P ⊆ {i₀.castSucc, i₀.succ} := by
      intro k hk
      have hPk : P k := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hneither
      push Not at hneither
      rcases lt_or_gt_of_ne hneither.1 with hlt | hgt
      · -- `k < i₀.castSucc`: `i₀ - 1` and `i₀` in `Fin n` map to `i₀.castSucc` and `i₀.succ`
        have hkl : k.1 < i₀.1 := hlt
        let j1 : Fin n := ⟨i₀.1 - 1, by omega⟩
        let j2 : Fin n := i₀
        have hj1 : k.succAbove j1 = i₀.castSucc := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j1]; omega)]
          ext; dsimp [j1]; omega
        have hj2 : k.succAbove j2 = i₀.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, j2]; omega)
        have h1 := hPk j1
        have h2 := hPk j2
        rw [hj1] at h1; rw [hj2, ← hi₀] at h2
        have : j1.1 % 2 = 0 ↔ j2.1 % 2 ≠ 0 := by dsimp [j1, j2]; omega
        rw [h1] at h2
        by_cases he : j1.1 % 2 = 0 <;> simp_all
      · -- `i₀.succ < k`: indices `i₀` and `i₀ + 1` in `Fin n` map to `i₀.castSucc` and `i₀.succ`
        have hkgt : i₀.1 + 1 < k.1 := lt_of_le_of_ne (Nat.succ_le_of_lt hgt)
          (fun h ↦ hneither.2 (Fin.ext h.symm))
        let j1 : Fin n := i₀
        let j2 : Fin n := ⟨i₀.1 + 1, by omega⟩
        have hj1 : k.succAbove j1 = i₀.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j1]; omega)]
        have hj2 : k.succAbove j2 = i₀.succ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j2]; omega)]
          rfl
        have h1 := hPk j1
        have h2 := hPk j2
        rw [hj1] at h1; rw [hj2, ← hi₀] at h2
        have : j2.1 % 2 = 0 ↔ j1.1 % 2 ≠ 0 := by dsimp [j1, j2]; omega
        rw [h1] at h2
        by_cases he : j1.1 % 2 = 0 <;> simp_all
    by_cases hp : P i₀.castSucc
    · have hEq : Finset.univ.filter P = {i₀.castSucc, i₀.succ} := by
        refine Finset.Subset.antisymm hsub fun k hk ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mp hp⟩
      rw [hEq, Finset.card_pair (Fin.castSucc_lt_succ (i := i₀)).ne]
      decide
    · have hEq : Finset.univ.filter P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have hmem := hsub hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hp (Finset.mem_filter.mp hk).2
        · exact hp (hiff.mpr (Finset.mem_filter.mp hk).2)
      rw [hEq, Finset.card_empty]
      decide

/-- **Simplex Door-Parity Lemma**: given `n + 1` non-complementary integer labels
`v : Fin (n + 1) → ℤ`, the number of `k : Fin (n + 1)` whose opposite facet image
`{v j | j ≠ k}` is `IsAltSet n true` is odd if and only if the full label image is
`IsAltSet (n + 1) true` or `IsAltSet (n + 1) false`. -/
lemma odd_card_posAlt_facets {n : ℕ} (v : Fin (n + 1) → ℤ)
    (hnc : IsNonComp (Finset.univ.image v)) :
    Odd (@Finset.filter _ (fun k : Fin (n + 1) ↦
        IsAltSet n true ((Finset.univ.erase k).image v))
        (Classical.decPred _) Finset.univ).card ↔
      (IsAltSet (n + 1) true (Finset.univ.image v) ∨
       IsAltSet (n + 1) false (Finset.univ.image v)) := by
  classical
  let S := Finset.univ.image v
  by_cases hinj : Function.Injective v
  · -- All `n + 1` labels are distinct (hence have strictly distinct `natAbs`).
    have hScard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨f, hf_mono, hf_img⟩ := exists_absSorted hnc
    let e : Fin (n + 1) ≃ Fin S.card := finCongr hScard.symm
    let g : Fin (n + 1) → ℤ := f ∘ e
    have hg_mono : StrictMono (fun i ↦ (g i).natAbs) := fun i j hij ↦
      hf_mono (by simpa [e] using hij)
    have hg_inj : Function.Injective g := fun i j h ↦ hg_mono.injective (congrArg Int.natAbs h)
    have hg_img : S = Finset.univ.image g := by
      dsimp only [S]; rw [hf_img]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, g, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩
    -- Permutation `π` such that `v (π i) = g i`.
    have hbij_mem : ∀ i : Fin (n + 1), ∃ j : Fin (n + 1), v j = g i := fun i ↦ by
      have : g i ∈ S := hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp this
      exact ⟨j, hj⟩
    choose π_fn hπ_fn using hbij_mem
    have hπ_inj : Function.Injective π_fn := fun i₁ i₂ h ↦
      hg_inj ((hπ_fn i₁).symm.trans (congrArg v h |>.trans (hπ_fn i₂)))
    let π : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective π_fn
      ((Fintype.bijective_iff_injective_and_card π_fn).mpr ⟨hπ_inj, rfl⟩)
    let σ : Fin (n + 1) → Bool := fun i ↦ decide (0 < g i)
    -- `IsAltSet (n + 1) sgn S` iff `σ` matches the alternating sign pattern for `sgn`.
    have hfull_iff : ∀ sgn : Bool, IsAltSet (n + 1) sgn S ↔
        ∀ i : Fin (n + 1), σ i = if i.1 % 2 = 0 then sgn else !sgn := by
      intro sgn
      constructor
      · rintro ⟨_, _, h, hh_mono, hh_sgn, hh_img⟩ i
        have hheq : h = g := by
          have habs_eq : (fun r ↦ (h r).natAbs) = (fun r ↦ (g r).natAbs) := by
            have hset_eq : Finset.univ.image (fun r ↦ (h r).natAbs) =
                Finset.univ.image (fun r ↦ (g r).natAbs) := by
              have h1 : S.image Int.natAbs = Finset.univ.image (fun r ↦ (h r).natAbs) := by
                rw [hh_img, Finset.image_image]; rfl
              have h2 : S.image Int.natAbs = Finset.univ.image (fun r ↦ (g r).natAbs) := by
                rw [hg_img, Finset.image_image]; rfl
              exact h1.symm.trans h2
            -- Two strict-mono functions `Fin (n+1) → ℕ` with the same image are equal!
            let oh : Fin (n + 1) ↪o ℕ := OrderEmbedding.ofStrictMono _ hh_mono
            let og : Fin (n + 1) ↪o ℕ := OrderEmbedding.ofStrictMono _ hg_mono
            have hrange : Set.range oh = Set.range og := by
              ext y; simpa [oh, og, Finset.ext_iff] using Finset.ext_iff.mp hset_eq y
            ext r
            have hlt_count : ∀ (φ : Fin (n + 1) → ℕ), StrictMono φ → ∀ r : Fin (n + 1),
                ((Finset.univ.image φ).filter (· < φ r)).card = r.1 := fun φ hφ r ↦ by
              have hf : (Finset.univ.image φ).filter (· < φ r) =
                  (Finset.univ.filter (· < r)).image φ := by
                ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨a, rfl⟩, hlt⟩; exact ⟨a, hφ.lt_iff_lt.mp hlt, rfl⟩
                · rintro ⟨a, hlt, rfl⟩; exact ⟨⟨a, rfl⟩, hφ hlt⟩
              rw [hf, Finset.card_image_of_injective _ hφ.injective]
              have hfin : (Finset.univ.filter fun a : Fin (n + 1) ↦ a < r) =
                  Finset.univ.filter fun a : Fin (n + 1) ↦ a.1 < r.1 := rfl
              have hcard_lt : (Finset.univ.filter fun a : Fin (n + 1) ↦ a.1 < r.1).card = r.1 := by
                have hbij : (Finset.univ.filter fun a : Fin (n + 1) ↦ a.1 < r.1).card =
                    (Finset.range r.1).card :=
                  Finset.card_nbij Fin.val
                    (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                    (fun a₁ _ a₂ _ h ↦ Fin.ext h)
                    (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
                simpa using hbij
              exact hcard_lt
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsub : (Finset.univ.image (fun a ↦ (h a).natAbs)).filter (· < (h r).natAbs) ⊂
                  (Finset.univ.image (fun a ↦ (g a).natAbs)).filter (· < (g r).natAbs) := by
                rw [hset_eq, Finset.ssubset_iff_of_subset
                  (fun y hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                    (Finset.mem_filter.mp hy).2.trans hlt⟩)]
                refine ⟨(h r).natAbs, Finset.mem_filter.mpr ⟨?_, hlt⟩, by simp⟩
                rw [← hset_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
              have := Finset.card_lt_card hsub
              rw [hlt_count _ hh_mono r, hlt_count _ hg_mono r] at this
              omega
            · have hsub : (Finset.univ.image (fun a ↦ (g a).natAbs)).filter (· < (g r).natAbs) ⊂
                  (Finset.univ.image (fun a ↦ (h a).natAbs)).filter (· < (h r).natAbs) := by
                rw [← hset_eq, Finset.ssubset_iff_of_subset
                  (fun y hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                    (Finset.mem_filter.mp hy).2.trans hgt⟩)]
                refine ⟨(g r).natAbs, Finset.mem_filter.mpr ⟨?_, hgt⟩, by simp⟩
                rw [hset_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
              have := Finset.card_lt_card hsub
              rw [hlt_count _ hg_mono r, hlt_count _ hh_mono r] at this
              omega
          ext r
          have hhr : h r ∈ S := hh_img ▸ Finset.mem_image_of_mem h (Finset.mem_univ r)
          have hgr : g r ∈ S := hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ r)
          exact isNonComp_natAbs_injOn hnc hhr hgr (congrFun habs_eq r)
        subst hheq
        have hs := hh_sgn i
        dsimp only [σ]
        by_cases he : i.1 % 2 = 0 <;> cases sgn <;> simp_all
      · intro hσ
        refine ⟨hScard, hnc, g, hg_mono, fun i ↦ ?_, hg_img⟩
        have := hσ i
        dsimp only [σ] at this
        by_cases he : i.1 % 2 = 0 <;> cases sgn <;> simp_all
    -- Similarly, deleting `π i` gives `IsAltSet n true` iff
    -- `∀ j, σ (i.succAbove j) = decide (j % 2 = 0)`.
    have hfac_iff : ∀ i : Fin (n + 1),
        IsAltSet n true ((Finset.univ.erase (π i)).image v) ↔
          ∀ j : Fin n, σ (i.succAbove j) = decide (j.1 % 2 = 0) := by
      intro i
      let gi : Fin n → ℤ := fun j ↦ g (i.succAbove j)
      have hgi_mono : StrictMono (fun j ↦ (gi j).natAbs) :=
        hg_mono.comp (Fin.strictMono_succAbove i)
      have hgi_img : (Finset.univ.erase (π i)).image v = Finset.univ.image gi := by
        ext x
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and, gi]
        constructor
        · rintro ⟨a, hne, rfl⟩
          have hne' : π.symm a ≠ i := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne'
          refine ⟨j, ?_⟩
          rw [hj, ← hπ_fn (π.symm a)]
          exact congrArg v (Equiv.apply_symm_apply π a)
        · rintro ⟨j, rfl⟩
          refine ⟨π (i.succAbove j), fun h ↦ Fin.succAbove_ne i j (π.injective h), hπ_fn _⟩
      have hgi_card : ((Finset.univ.erase (π i)).image v).card = n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      have hnc_i : IsNonComp ((Finset.univ.erase (π i)).image v) :=
        isNonComp_subset hnc (Finset.image_subset_image (Finset.erase_subset _ _))
      constructor
      · rintro ⟨_, _, h, hh_mono, hh_sgn, hh_img⟩ j
        have hheq : h = gi := by
          have hset_eq : Finset.univ.image (fun r ↦ (h r).natAbs) =
              Finset.univ.image (fun r ↦ (gi r).natAbs) := by
            have h1 : ((Finset.univ.erase (π i)).image v).image Int.natAbs =
                Finset.univ.image (fun r ↦ (h r).natAbs) := by
              rw [hh_img, Finset.image_image]; rfl
            have h2 : ((Finset.univ.erase (π i)).image v).image Int.natAbs =
                Finset.univ.image (fun r ↦ (gi r).natAbs) := by
              rw [hgi_img, Finset.image_image]; rfl
            exact h1.symm.trans h2
          have hlt_count : ∀ (φ : Fin n → ℕ), StrictMono φ → ∀ r : Fin n,
              ((Finset.univ.image φ).filter (· < φ r)).card = r.1 := fun φ hφ r ↦ by
            have hf : (Finset.univ.image φ).filter (· < φ r) =
                (Finset.univ.filter (· < r)).image φ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨a, rfl⟩, hlt⟩; exact ⟨a, hφ.lt_iff_lt.mp hlt, rfl⟩
              · rintro ⟨a, hlt, rfl⟩; exact ⟨⟨a, rfl⟩, hφ hlt⟩
            rw [hf, Finset.card_image_of_injective _ hφ.injective]
            have hbij : (Finset.univ.filter fun a : Fin n ↦ a < r).card =
                (Finset.range r.1).card :=
              Finset.card_nbij Fin.val (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                (fun a₁ _ a₂ _ h ↦ Fin.ext h)
                (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            simpa using hbij
          have habs_eq : ∀ r : Fin n, (h r).natAbs = (gi r).natAbs := fun r ↦ by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsub : (Finset.univ.image (fun a ↦ (h a).natAbs)).filter (· < (h r).natAbs) ⊂
                  (Finset.univ.image (fun a ↦ (gi a).natAbs)).filter (· < (gi r).natAbs) := by
                rw [hset_eq, Finset.ssubset_iff_of_subset
                  (fun y hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                    (Finset.mem_filter.mp hy).2.trans hlt⟩)]
                refine ⟨(h r).natAbs, Finset.mem_filter.mpr ⟨?_, hlt⟩, by simp⟩
                rw [← hset_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
              have := Finset.card_lt_card hsub
              rw [hlt_count _ hh_mono r, hlt_count _ hgi_mono r] at this; omega
            · have hsub : (Finset.univ.image (fun a ↦ (gi a).natAbs)).filter (· < (gi r).natAbs) ⊂
                  (Finset.univ.image (fun a ↦ (h a).natAbs)).filter (· < (h r).natAbs) := by
                rw [← hset_eq, Finset.ssubset_iff_of_subset
                  (fun y hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
                    (Finset.mem_filter.mp hy).2.trans hgt⟩)]
                refine ⟨(gi r).natAbs, Finset.mem_filter.mpr ⟨?_, hgt⟩, by simp⟩
                rw [hset_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
              have := Finset.card_lt_card hsub
              rw [hlt_count _ hgi_mono r, hlt_count _ hh_mono r] at this; omega
          ext r
          exact isNonComp_natAbs_injOn hnc_i
            (hh_img ▸ Finset.mem_image_of_mem h (Finset.mem_univ r))
            (hgi_img ▸ Finset.mem_image_of_mem gi (Finset.mem_univ r))
            (habs_eq r)
        subst hheq
        have hs := hh_sgn j
        dsimp only [σ, gi] at hs ⊢
        by_cases he : j.1 % 2 = 0 <;> simp_all
      · intro hσ
        refine ⟨hgi_card, hnc_i, gi, hgi_mono, fun j ↦ ?_, hgi_img⟩
        have := hσ j
        dsimp only [σ, gi] at this ⊢
        by_cases he : j.1 % 2 = 0 <;> simp_all
    have hcard_eq : (Finset.univ.filter fun k : Fin (n + 1) ↦
          IsAltSet n true ((Finset.univ.erase k).image v)).card =
        (Finset.univ.filter fun i : Fin (n + 1) ↦
          ∀ j : Fin n, σ (i.succAbove j) = decide (j.1 % 2 = 0)).card :=
      Finset.card_nbij π.symm (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hk).2
          rw [← Equiv.apply_symm_apply π k] at this
          exact (hfac_iff (π.symm k)).mp this⟩)
        (fun _ _ _ _ h ↦ π.symm.injective h)
        (fun i hi ↦ ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hfac_iff i).mpr (Finset.mem_filter.mp hi).2⟩, Equiv.symm_apply_apply π i⟩)
    rw [hcard_eq, odd_card_posAlt_delete σ, hfull_iff true, hfull_iff false]
    have hiff_t : (∀ i : Fin (n + 1), σ i = decide (i.1 % 2 = 0)) ↔
        ∀ i : Fin (n + 1), σ i = if i.1 % 2 = 0 then true else false := by
      refine forall_congr' fun i ↦ ?_; by_cases h : i.1 % 2 = 0 <;> simp [h]
    have hiff_f : (∀ i : Fin (n + 1), σ i = decide (i.1 % 2 ≠ 0)) ↔
        ∀ i : Fin (n + 1), σ i = if i.1 % 2 = 0 then false else true := by
      refine forall_congr' fun i ↦ ?_; by_cases h : i.1 % 2 = 0 <;> simp [h]
    rw [hiff_t, hiff_f]
    simp only [Bool.not_true, Bool.not_false]
  · -- Not injective ⇒ `|S| ≤ n`, so RHS is False and LHS has `0` or `2` facets (even)!
    have hScard_lt : S.card < n + 1 := by
      by_contra hge
      have heq : S.card = n + 1 := le_antisymm
        (Finset.card_image_le.trans (by simp)) (not_lt.mp hge)
      have hbij := (Finset.card_image_iff (f := v) (s := Finset.univ)).mp
        (by simpa [S] using heq)
      exact hinj fun a b h ↦ hbij (Finset.mem_univ a) (Finset.mem_univ b) h
    have hrhs : ¬ (IsAltSet (n + 1) true S ∨ IsAltSet (n + 1) false S) := by
      rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> omega
    rw [iff_false_right hrhs]
    by_cases hSn : S.card = n
    · -- Exactly one duplicate pair `{a, b}` (`a ≠ b`, `v a = v b`), and all other images distinct!
      obtain ⟨a, b, hab, hvab⟩ : ∃ a b : Fin (n + 1), a ≠ b ∧ v a = v b := by
        by_contra hnone; push Not at hnone
        exact hinj fun x y h ↦ by by_contra hne; exact hnone x y hne h
      have hsub : (Finset.univ.filter fun k : Fin (n + 1) ↦
          IsAltSet n true ((Finset.univ.erase k).image v)) ⊆ {a, b} := by
        intro k hk
        have hkc : ((Finset.univ.erase k).image v).card = n := (Finset.mem_filter.mp hk).2.1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hneither; push Not at hneither
        -- `a, b ∈ univ.erase k` with `v a = v b`, so `(univ.erase k).image v` has card `≤ n - 1`!
        have ha_mem : a ∈ Finset.univ.erase k :=
          Finset.mem_erase.mpr ⟨Ne.symm hneither.1, Finset.mem_univ _⟩
        have hb_mem : b ∈ (Finset.univ.erase k).erase a :=
          Finset.mem_erase.mpr
            ⟨Ne.symm hab, Finset.mem_erase.mpr ⟨Ne.symm hneither.2, Finset.mem_univ _⟩⟩
        have himg_eq : (Finset.univ.erase k).image v = ((Finset.univ.erase k).erase a).image v := by
          ext y; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨x, hxk, rfl⟩
            by_cases hxa : x = a
            · subst hxa; exact ⟨b, ⟨Ne.symm hab, Ne.symm hneither.2⟩, hvab.symm⟩
            · exact ⟨x, ⟨hxa, hxk⟩, rfl⟩
          · rintro ⟨x, ⟨_, hxk⟩, rfl⟩; exact ⟨x, hxk, rfl⟩
        have hle : ((Finset.univ.erase k).image v).card ≤ n - 1 := by
          rw [himg_eq]
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ, Fintype.card_fin]
          omega
        omega
      have himg_a : (Finset.univ.erase a).image v = S := by
        ext y
        simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩
          by_cases hxa : x = a
          · subst hxa; exact ⟨b, Ne.symm hab, hvab.symm⟩
          · exact ⟨x, hxa, rfl⟩
      have himg_b : (Finset.univ.erase b).image v = S := by
        ext y
        simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩
          by_cases hxb : x = b
          · subst hxb; exact ⟨a, hab, hvab⟩
          · exact ⟨x, hxb, rfl⟩
      by_cases hSalt : IsAltSet n true S
      · have hEq : (Finset.univ.filter fun k : Fin (n + 1) ↦
            IsAltSet n true ((Finset.univ.erase k).image v)) = {a, b} := by
          refine Finset.Subset.antisymm hsub fun k hk ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg_a ▸ hSalt⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himg_b ▸ hSalt⟩
        rw [hEq, Finset.card_pair hab]
        decide
      · have hEq : (Finset.univ.filter fun k : Fin (n + 1) ↦
            IsAltSet n true ((Finset.univ.erase k).image v)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          have hmem := hsub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hSalt (himg_a ▸ (Finset.mem_filter.mp hk).2)
          · exact hSalt (himg_b ▸ (Finset.mem_filter.mp hk).2)
        rw [hEq, Finset.card_empty]
        decide
    · -- `|S| < n`, so every facet image has card `≤ |S| < n` ⇒ `0` alternating facets!
      have hEq : (Finset.univ.filter fun k : Fin (n + 1) ↦
          IsAltSet n true ((Finset.univ.erase k).image v)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have h1 : ((Finset.univ.erase k).image v).card = n := (Finset.mem_filter.mp hk).2.1
        have h2 : ((Finset.univ.erase k).image v).card ≤ S.card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
        omega
      rw [hEq, Finset.card_empty]
      decide

/-- Negating all elements of `S` swaps `IsAltSet k true` and `IsAltSet k false`. -/
lemma isAltSet_image_neg {k : ℕ} {sgn : Bool} {S : Finset ℤ} :
    IsAltSet k (!sgn) (S.image Neg.neg) ↔ IsAltSet k sgn S := by
  have hneg : ∀ (sgn' : Bool) (T : Finset ℤ), IsAltSet k sgn' T →
      IsAltSet k (!sgn') (T.image Neg.neg) := by
    rintro sgn' T ⟨hcard, hnc, f, hf_mono, hf_sgn, hf_img⟩
    refine ⟨by rw [Finset.card_image_of_injective _ neg_injective, hcard], ?_,
      fun i ↦ -f i, fun i j hij ↦ by simpa using hf_mono hij, fun i ↦ ?_, ?_⟩
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨neg_ne_zero.mpr (hnc x hx).1, fun h ↦ ?_⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
      have : y = -x := by linarith
      exact (hnc x hx).2 (this ▸ hy)
    · have hne0 : f i ≠ 0 := (hnc (f i) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))).1
      have hs := hf_sgn i
      have hneg_iff : 0 < -f i ↔ ¬ (0 < f i) := by omega
      rw [hneg_iff, hs]
      by_cases he : i.1 % 2 = 0 <;> cases sgn' <;> simp [he]
    · rw [hf_img, Finset.image_image]; rfl
  refine ⟨fun h ↦ ?_, hneg sgn S⟩
  have h2 := hneg (!sgn) (S.image Neg.neg) h
  have hss : (S.image Neg.neg).image Neg.neg = S := by
    rw [Finset.image_image]; simp
  simpa [hss] using h2

end AlternatingLabels

/-! ### 2. Boundary Triangulation of `[0, 2N]^{n+1}` and Ky Fan's Lemma -/

section KyFan

/-- An `n`-simplex of the centrally symmetric Kuhn triangulation of `∂[0, 2N]^{n+1}` (`N ≥ 1`):
`axis : Fin (n + 1)` is the coordinate fixed on the boundary (`0` if `hi = false`, `2 * N` if
`hi = true`), `base` gives the lower corner of the unit `n`-cube in the remaining coordinates, and
`perm` is a permutation of `Fin (n + 1)` with `perm axis = Fin.last n`. -/
structure BdrySimplex (n N : ℕ) where
  /-- Coordinate fixed on the boundary of `[0, 2N]^{n+1}`. -/
  axis : Fin (n + 1)
  /-- Boundary side flag (`true` for `2N`, `false` for `0`). -/
  hi : Bool
  /-- Lower corner of the unit `n`-cube containing the simplex. -/
  base : Fin (n + 1) → ℕ
  /-- Coordinate ordering permutation sending `axis` to `Fin.last n`. -/
  perm : Equiv.Perm (Fin (n + 1))
  haxis_base : base axis = if hi then 2 * N else 0
  hbase_lt : ∀ a, a ≠ axis → base a < 2 * N
  hperm_axis : perm axis = Fin.last n

lemma bdrySimplex_ext {n N : ℕ} {s t : BdrySimplex n N}
    (h1 : s.axis = t.axis) (h2 : s.hi = t.hi) (h3 : s.base = t.base) (h4 : s.perm = t.perm) :
    s = t := by
  cases s; cases t; cases h1; cases h2; cases h3; cases h4; rfl

noncomputable instance instFintypeBdrySimplex (n N : ℕ) : Fintype (BdrySimplex n N) := by
  classical
  let toSub : BdrySimplex n N →
      {q : Fin (n + 1) × Bool × (Fin (n + 1) → Fin (2 * N + 1)) × Equiv.Perm (Fin (n + 1)) //
        (q.2.2.1 q.1).1 = (if q.2.1 then 2 * N else 0) ∧
        (∀ a, a ≠ q.1 → (q.2.2.1 a).1 < 2 * N) ∧ q.2.2.2 q.1 = Fin.last n} :=
    fun s ↦ ⟨(s.axis, s.hi, fun a ↦ ⟨s.base a, by
        by_cases ha : a = s.axis
        · rw [ha, s.haxis_base]; split_ifs <;> omega
        · have := s.hbase_lt a ha; omega⟩, s.perm),
      s.haxis_base, s.hbase_lt, s.hperm_axis⟩
  have hinj : Function.Injective toSub := by
    intro s t h
    have h1 : s.axis = t.axis := congrArg (fun x ↦ x.1.1) h
    have h2 : s.hi = t.hi := congrArg (fun x ↦ x.1.2.1) h
    have h3 : s.base = t.base := funext fun a ↦ by
      have := congrFun (congrArg (fun x ↦ x.1.2.2.1) h) a
      exact congrArg Fin.val this
    have h4 : s.perm = t.perm := congrArg (fun x ↦ x.1.2.2.2) h
    exact bdrySimplex_ext h1 h2 h3 h4
  exact Fintype.ofInjective toSub hinj

/-- Vertex `k : Fin (n + 1)` of a boundary `n`-simplex in `[0, 2N]^{n+1}`. -/
@[expose] def BdrySimplex.vertex {n N : ℕ} (s : BdrySimplex n N) (k : Fin (n + 1))
    (a : Fin (n + 1)) : ℕ :=
  if a = s.axis then (if s.hi then 2 * N else 0)
  else s.base a + if k.1 ≤ (s.perm a).1 then 1 else 0

lemma BdrySimplex.vertex_le {n N : ℕ} (s : BdrySimplex n N) (k a : Fin (n + 1)) :
    s.vertex k a ≤ 2 * N := by
  dsimp only [BdrySimplex.vertex]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have := s.hbase_lt a h1; omega
  · have := s.hbase_lt a h1; omega

lemma BdrySimplex.vertex_on_bdry {n N : ℕ} (s : BdrySimplex n N) (k : Fin (n + 1)) :
    ∃ a : Fin (n + 1), s.vertex k a = 0 ∨ s.vertex k a = 2 * N := by
  refine ⟨s.axis, ?_⟩
  simp only [BdrySimplex.vertex, ↓reduceIte]
  cases s.hi <;> simp

lemma BdrySimplex.vertex_lInf_le_one {n N : ℕ} (s : BdrySimplex n N)
    (k₁ k₂ a : Fin (n + 1)) :
    |(s.vertex k₁ a : ℤ) - (s.vertex k₂ a : ℤ)| ≤ 1 := by
  rw [abs_le]
  dsimp only [BdrySimplex.vertex]
  split_ifs <;> constructor <;> omega

/-- Antipodal reflection on `[0, 2N]^{n+1}`. -/
@[expose] def gridNeg {d : ℕ} (N : ℕ) (p : Fin d → ℕ) : Fin d → ℕ :=
  fun a ↦ 2 * N - p a

/-- Permutation reversing `{0, ..., n - 1}` while fixing `Fin.last n`. -/
@[expose] def revInitPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  { toFun := fun x ↦ if hx : x.1 < n then ⟨n - 1 - x.1, by omega⟩ else Fin.last n
    invFun := fun x ↦ if hx : x.1 < n then ⟨n - 1 - x.1, by omega⟩ else Fin.last n
    left_inv := fun x ↦ by
      by_cases hx : x.1 < n
      · have h2 : n - 1 - x.1 < n := by omega
        simp only [hx, h2, ↓reduceDIte]
        ext; dsimp; omega
      · have hnot : ¬ (Fin.last n).1 < n := by simp
        simp only [hx, hnot, ↓reduceDIte]
        ext; dsimp; omega
    right_inv := fun x ↦ by
      by_cases hx : x.1 < n
      · have h2 : n - 1 - x.1 < n := by omega
        simp only [hx, h2, ↓reduceDIte]
        ext; dsimp; omega
      · have hnot : ¬ (Fin.last n).1 < n := by simp
        simp only [hx, hnot, ↓reduceDIte]
        ext; dsimp; omega }

/-- Antipodal simplex of `s : BdrySimplex n N` (`N ≥ 1`). -/
@[expose] def BdrySimplex.neg {n N : ℕ} (_hN : 1 ≤ N) (s : BdrySimplex n N) : BdrySimplex n N where
  axis := s.axis
  hi := !s.hi
  base := fun a ↦ if a = s.axis then (if !s.hi then 2 * N else 0) else 2 * N - 1 - s.base a
  perm := s.perm.trans (revInitPerm n)
  haxis_base := by simp
  hbase_lt := fun a ha ↦ by
    simp only [ha, ↓reduceIte]
    have := s.hbase_lt a ha
    omega
  hperm_axis := by simp [s.hperm_axis, revInitPerm]

lemma BdrySimplex.neg_neg {n N : ℕ} (hN : 1 ≤ N) (s : BdrySimplex n N) :
    (s.neg hN).neg hN = s := by
  refine bdrySimplex_ext rfl (Bool.not_not s.hi) ?_ ?_
  · ext a
    dsimp only [BdrySimplex.neg]
    by_cases ha : a = s.axis
    · subst ha; simp [s.haxis_base]
    · simp only [ha, ↓reduceIte]
      have := s.hbase_lt a ha; omega
  · ext a
    simp only [BdrySimplex.neg, Equiv.trans_apply]
    exact congrArg Fin.val ((revInitPerm n).left_inv (s.perm a))

lemma BdrySimplex.vertex_neg {n N : ℕ} (hN : 1 ≤ N) (s : BdrySimplex n N)
    (k : Fin (n + 1)) :
    (s.neg hN).vertex (Fin.rev k) = gridNeg N (s.vertex k) := by
  ext a
  dsimp only [BdrySimplex.vertex, BdrySimplex.neg, gridNeg]
  by_cases ha : a = s.axis
  · subst ha; simp only [↓reduceIte]; by_cases hhi : s.hi = true <;> simp [hhi]
  · simp only [ha, ↓reduceIte, Equiv.trans_apply]
    have hlt : (s.perm a).1 < n := by
      have hne : s.perm a ≠ Fin.last n := by
        rw [← s.hperm_axis]; exact fun h ↦ ha (s.perm.injective h)
      have hlt' := (s.perm a).2
      have : (s.perm a).1 ≠ n := fun h ↦ hne (Fin.ext h)
      omega
    have hrevP : ((revInitPerm n) (s.perm a)).1 = n - 1 - (s.perm a).1 := by
      dsimp only [revInitPerm, Equiv.coe_fn_mk]
      simp only [hlt, ↓reduceDIte]
    have hb := s.hbase_lt a ha
    have hk := k.2
    have hrev : (Fin.rev k).1 = n - k.1 := by simp [Fin.val_rev]
    simp only [hrevP, hrev]
    split_ifs <;> omega

/-- Upper hemisphere predicate on `BdrySimplex (n + 1) N`: either on the top face `x_last = 2N`
or on a side face with `N ≤ base (Fin.last (n + 1))`. -/
@[expose] def BdrySimplex.inUpper {n N : ℕ} (s : BdrySimplex (n + 1) N) : Prop :=
  if s.axis = Fin.last (n + 1) then s.hi = true else N ≤ s.base (Fin.last (n + 1))

lemma BdrySimplex.inUpper_neg_iff {n N : ℕ} (hN : 1 ≤ N) (s : BdrySimplex (n + 1) N) :
    (s.neg hN).inUpper ↔ ¬ s.inUpper := by
  dsimp only [BdrySimplex.inUpper, BdrySimplex.neg]
  by_cases ha : s.axis = Fin.last (n + 1)
  · simp [ha]
  · have hne : Fin.last (n + 1) ≠ s.axis := Ne.symm ha
    have hb := s.hbase_lt (Fin.last (n + 1)) hne
    simp only [ha, hne, ↓reduceIte]
    omega

/-- Rotate `{0, ..., n}` down by 1 while fixing `Fin.last (n + 1)`. -/
@[expose] def rotDownInit (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  { toFun := fun x ↦
      if hx : x.1 < n + 1 then
        if x.1 = 0 then ⟨n, by omega⟩ else ⟨x.1 - 1, by omega⟩
      else Fin.last (n + 1)
    invFun := fun x ↦
      if hx : x.1 < n + 1 then
        if x.1 = n then ⟨0, by omega⟩ else ⟨x.1 + 1, by omega⟩
      else Fin.last (n + 1)
    left_inv := fun x ↦ by
      apply Fin.ext
      dsimp only
      by_cases hx : x.1 < n + 1
      · simp only [hx, ↓reduceDIte]
        by_cases h0 : x.1 = 0
        · simp only [h0, ↓reduceIte, show n < n + 1 by omega, ↓reduceDIte]
        · have hne : x.1 - 1 ≠ n := by omega
          simp only [h0, ↓reduceIte, show x.1 - 1 < n + 1 by omega, ↓reduceDIte, hne]
          omega
      · have hnot : ¬ (n + 1 < n + 1) := Nat.lt_irrefl _
        simp only [hx, ↓reduceDIte, Fin.val_last, hnot]
        omega
    right_inv := fun x ↦ by
      apply Fin.ext
      dsimp only
      by_cases hx : x.1 < n + 1
      · simp only [hx, ↓reduceDIte]
        by_cases hn : x.1 = n
        · simp only [hn, ↓reduceIte, show 0 < n + 1 by omega, ↓reduceDIte]
        · have hne : x.1 + 1 ≠ 0 := by omega
          simp only [hn, ↓reduceIte, show x.1 + 1 < n + 1 by omega, ↓reduceDIte, hne]
          omega
      · have hnot : ¬ (n + 1 < n + 1) := Nat.lt_irrefl _
        simp only [hx, ↓reduceDIte, Fin.val_last, hnot]
        omega }

lemma perm_lt_of_ne_axis {n N : ℕ} (s : BdrySimplex (n + 1) N) {a : Fin (n + 2)}
    (ha : a ≠ s.axis) : (s.perm a).1 < n + 1 := by
  have hne : s.perm a ≠ Fin.last (n + 1) := by
    rw [← s.hperm_axis]; exact fun h ↦ ha (s.perm.injective h)
  have h1 := (s.perm a).2
  have h2 : (s.perm a).1 ≠ n + 1 := fun h ↦ hne (Fin.ext h)
  omega

/-- A facet `(s, k)` of `s ∈ H_+` lies on the equator `x_last = N` iff `s.axis ≠ last`, `k = 0`,
`s.perm last = 0`, and `s.base last = N`. -/
@[expose] def IsEquatorFacet {n N : ℕ} (s : BdrySimplex (n + 1) N) (k : Fin (n + 2)) : Prop :=
  s.axis ≠ Fin.last (n + 1) ∧ k = 0 ∧ s.perm (Fin.last (n + 1)) = 0 ∧
    s.base (Fin.last (n + 1)) = N

lemma BdrySimplex.vertex_coord {n N : ℕ} (s : BdrySimplex n N) (k a : Fin (n + 1)) :
    s.vertex k a =
      if a = s.axis then (if s.hi then 2 * N else 0)
      else s.base a + if k.1 ≤ (s.perm a).1 then 1 else 0 := rfl

lemma gridNeg_coord {d : ℕ} (N : ℕ) (p : Fin d → ℕ) (a : Fin d) :
    gridNeg N p a = 2 * N - p a := rfl

lemma BdrySimplex.inUpper_iff {n N : ℕ} (s : BdrySimplex (n + 1) N) :
    s.inUpper ↔
      if s.axis = Fin.last (n + 1) then s.hi = true else N ≤ s.base (Fin.last (n + 1)) :=
  Iff.rfl

lemma rotDownInit_apply_eq (n : ℕ) (x : Fin (n + 2)) :
    rotDownInit n x =
      if hx : x.1 < n + 1 then
        if x.1 = 0 then ⟨n, by omega⟩ else ⟨x.1 - 1, by omega⟩
      else Fin.last (n + 1) := rfl

lemma rotDownInit_symm_apply_eq (n : ℕ) (x : Fin (n + 2)) :
    (rotDownInit n).symm x =
      if hx : x.1 < n + 1 then
        if x.1 = n then ⟨0, by omega⟩ else ⟨x.1 + 1, by omega⟩
      else Fin.last (n + 1) := rfl

lemma rotDownInit_last (n : ℕ) : rotDownInit n (Fin.last (n + 1)) = Fin.last (n + 1) := by
  simp [rotDownInit]

lemma rotDownInit_symm_last (n : ℕ) :
    (rotDownInit n).symm (Fin.last (n + 1)) = Fin.last (n + 1) := by
  simp [rotDownInit]

lemma rotDownInit_zero (n : ℕ) : rotDownInit n 0 = ⟨n, by omega⟩ := by
  simp [rotDownInit]

lemma rotDownInit_symm_lastInit (n : ℕ) : (rotDownInit n).symm ⟨n, by omega⟩ = 0 := by
  simp [rotDownInit]

lemma isEquatorFacet_iff {n N : ℕ} (s : BdrySimplex (n + 1) N) (k : Fin (n + 2)) :
    IsEquatorFacet s k ↔
      s.axis ≠ Fin.last (n + 1) ∧ k = 0 ∧ s.perm (Fin.last (n + 1)) = 0 ∧
        s.base (Fin.last (n + 1)) = N := Iff.rfl

end KyFan

end Papers.arxiv_2504_05861
