module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.CyclicMinion
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Nth

/-!
# Undecidability of Cyclic Polymorphism Meta-Problems

This module completes Section 6.5 of Larrauri (`arXiv:2504.04639`, `main.tex:2618-2841`), proving
internality of `cyclicGridInterp` and `cyclicTriInterp` at arity `5` with respect to `cyclicDesc`
(Claims 2–10) and **Theorem `th:minor_identities_main` (1)(i)–(iv)**: undecidability of deciding,
for finite templates `(A, B)` with `|A| ≤ 3` (specifically `A = K_3^5`), whether `Pol(A, B)`
contains cyclic polymorphisms of (i) all prime arities, (ii) some arity `≥ 2` (equivalently some
prime arity), (iii) all but finitely many prime arities, or (iv) infinitely many prime arities.
-/

public section

namespace Papers.arxiv_2504_04639

section CyclicUndecidability

/-! ### Internality at Arity 5 w.r.t. `cyclicDesc` (Claims 2–10, `main.tex:2618-2836`) -/

private theorem cyclicPart_mem_minor {p : ℕ} [NeZero p] {n m : ℕ+} (ω : CyclicPart p n)
    (π : Fin n → Fin m) (z : ZMod p) (j : Fin m) :
    z ∈ (ω.minor π).part j ↔ π (ω.indexOf z) = j :=
  (CyclicPart.mem_part_iff _ z j).trans (by rw [CyclicPart.indexOf_minor])

private theorem cyclic_quot_exact {n : ℕ+} {a b : allCyclicMinion.Elem n}
    (h : (Quotient.mk (descSetoid cyclicDesc n) a : (quotMinion cyclicDesc).Elem n) =
      Quotient.mk _ b) : descEquiv cyclicDesc a b :=
  Quotient.exact h

private theorem cyclic_partialHom_eq_of_eq11 (F : PartialMinionHom allCyclicMinion
    (quotMinion cyclicDesc) 5) (q : PrimeIdx) (m : ZMod q.val) (hm : m ≠ 0) :
    let x := mkAllCyclic q (fun z : ZMod q.val =>
      if z = 0 then (⟨0, by decide⟩ : Fin (3 : ℕ+))
      else if z = m then ⟨1, by decide⟩ else ⟨2, by decide⟩)
    ∃ r : allCyclicMinion.Elem 3, F.toFun (by decide) x = Quotient.mk _ r ∧
      allCyclicCard r ⟨0, by decide⟩ = allCyclicCard r ⟨1, by decide⟩ := by
  intro x
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 5) x)
  refine ⟨r, hr.symm, ?_⟩
  by_cases hp2 : q.val = 2
  · -- Claim 4 & 5 for `p = 2`: `x^{(1,0,2)} = x`
    let swap : Fin (3 : ℕ+) → Fin (3 : ℕ+)
      | ⟨0, _⟩ => ⟨1, by decide⟩
      | ⟨1, _⟩ => ⟨0, by decide⟩
      | ⟨2, _⟩ => ⟨2, by decide⟩
    have hsw : allCyclicMinion.minor x swap = x := by
      rw [mkAllCyclic_minor]
      apply mkAllCyclic_eq_of_shift q _ _ m
      intro z
      have h2m : m + m = 0 := by
        have hchar : ((2 : ℕ) : ZMod q.val) = 0 := by rw [← hp2]; exact ZMod.natCast_self q.val
        calc m + m = ((2 : ℕ) : ZMod q.val) * m := by push_cast; ring
          _ = 0 := by rw [hchar, zero_mul]
      have htwo : ∀ a : ZMod q.val, a = 0 ∨ a = m := by
        intro a
        have hm1 : m = 1 := by
          have hv : m.val < 2 := hp2 ▸ ZMod.val_lt m
          have hnz : m.val ≠ 0 := fun h0 => hm ((ZMod.val_eq_zero m).mp h0)
          have : m.val = 1 := by omega
          rw [← ZMod.natCast_zmod_val m, this]; simp
        have ha : a.val < 2 := hp2 ▸ ZMod.val_lt a
        rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
        · exact .inl ((ZMod.val_eq_zero a).mp h0)
        · exact .inr (by rw [hm1, ← ZMod.natCast_zmod_val a, h1]; simp)
      rcases htwo z with rfl | rfl
      · dsimp only [Function.comp_apply, swap]; simp [hm]
      · dsimp only [Function.comp_apply, swap]; simp [h2m, hm]
    have hFsw : (quotMinion cyclicDesc).minor (F.toFun (by decide) x) swap =
        F.toFun (by decide) x := by
      rw [← F.map_minor (by decide) (by decide), hsw]
    rw [← hr] at hFsw
    have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor r swap) r :=
      cyclic_quot_exact hFsw
    have hcard0 : allCyclicCard (allCyclicMinion.minor r swap) ⟨0, by decide⟩ =
        allCyclicCard r ⟨1, by decide⟩ := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [swap]
    have hcard1 : allCyclicCard (allCyclicMinion.minor r swap) ⟨1, by decide⟩ =
        allCyclicCard r ⟨0, by decide⟩ := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [swap]
    have hlt := descEquiv_cyclic_card_lt hdeq
      (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
    rw [hcard0, hcard1] at hlt
    omega
  · -- Claim 4 & 5 for `p ≥ 3`: chain `y_0, ..., y_{p-3}` and `z_0, ..., z_{p-4}`
    have hp3 : 3 ≤ q.val := by have := q.prop.two_le; omega
    let fY (i : ℕ) : ZMod q.val → Fin (4 : ℕ+) := fun z =>
      if z = 0 then ⟨0, by decide⟩
      else if z = m then ⟨1, by decide⟩
      else if z = ((i + 2 : ℕ) : ZMod q.val) * m then ⟨2, by decide⟩
      else ⟨3, by decide⟩
    let fZ (i : ℕ) : ZMod q.val → Fin (5 : ℕ+) := fun z =>
      if z = 0 then ⟨0, by decide⟩
      else if z = m then ⟨1, by decide⟩
      else if z = ((i + 2 : ℕ) : ZMod q.val) * m then ⟨2, by decide⟩
      else if z = ((i + 3 : ℕ) : ZMod q.val) * m then ⟨3, by decide⟩
      else ⟨4, by decide⟩
    let Y (i : ℕ) : allCyclicMinion.Elem 4 := mkAllCyclic q (fY i)
    let Z (i : ℕ) : allCyclicMinion.Elem 5 := mkAllCyclic q (fZ i)
    have hmul_ne : ∀ a b : ℕ, a < q.val → b < q.val → a ≠ b →
        ((a : ZMod q.val) * m) ≠ ((b : ZMod q.val) * m) := by
      intro a b ha hb hab heq
      have : Fact (Nat.Prime q.val) := ⟨q.prop⟩
      have hcast : (a : ZMod q.val) = (b : ZMod q.val) := mul_right_cancel₀ hm heq
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
      exact hab hval
    let π1233 : Fin (4 : ℕ+) → Fin (3 : ℕ+)
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
    let π3123 : Fin (4 : ℕ+) → Fin (3 : ℕ+)
      | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩
      | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
    let π2313 : Fin (4 : ℕ+) → Fin (3 : ℕ+)
      | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
    let σ12333 : Fin (5 : ℕ+) → Fin (3 : ℕ+)
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩
    let σ33123 : Fin (5 : ℕ+) → Fin (3 : ℕ+)
      | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩
    let τ12344 : Fin (5 : ℕ+) → Fin (4 : ℕ+)
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩
    let τ12434 : Fin (5 : ℕ+) → Fin (4 : ℕ+)
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩
    have hY0_a : allCyclicMinion.minor (Y 0) π1233 = x := by
      rw [mkAllCyclic_minor]
      exact congrArg (mkAllCyclic q) (funext fun z => by
        dsimp only [Function.comp_apply, fY, π1233]; split_ifs <;> rfl)
    have hY0_b : allCyclicMinion.minor (Y 0) π3123 = x := by
      rw [mkAllCyclic_minor]
      apply mkAllCyclic_eq_of_shift q _ _ m
      intro z; dsimp only [Function.comp_apply, fY, π3123]
      have h2m : ((0 + 2 : ℕ) : ZMod q.val) * m = m + m := by push_cast; ring
      rw [h2m]
      by_cases hz0 : z = 0
      · subst z; simp [hm]
      · by_cases hzm : z = m
        · subst z
          have hne0 : m + m ≠ 0 := by
            have := hmul_ne 2 0 (by omega) (by omega) (by omega)
            simpa [two_mul] using this
          have hnem : m + m ≠ m := by
            have := hmul_ne 2 1 (by omega) (by omega) (by omega)
            simpa [two_mul] using this
          simp [hne0, hnem, hm]
        · have h1 : z + m ≠ m := fun h => hz0 (add_right_cancel (h.trans (zero_add m).symm))
          have h2 : z + m ≠ m + m := fun h => hzm (add_right_cancel h)
          by_cases h0' : z + m = 0 <;> simp [hz0, hzm, h0', h1, h2]
    have hYend : allCyclicMinion.minor (Y (q.val - 3)) π2313 = x := by
      rw [mkAllCyclic_minor]
      apply mkAllCyclic_eq_of_shift q _ _ (((q.val - 1 : ℕ) : ZMod q.val) * m)
      intro z; dsimp only [Function.comp_apply, fY, π2313]
      have hqm1 : ((q.val - 1 : ℕ) : ZMod q.val) = -1 := by
        have hq0 : (q.val : ZMod q.val) = 0 := ZMod.natCast_self q.val
        have hadd : ((q.val - 1 : ℕ) : ZMod q.val) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod q.val), ← Nat.cast_add, Nat.sub_add_cancel (by omega), hq0]
        exact eq_neg_of_add_eq_zero_left hadd
      have hshift : ((q.val - 1 : ℕ) : ZMod q.val) * m = -m := by rw [hqm1]; ring
      have heq2 : ((q.val - 3 + 2 : ℕ) : ZMod q.val) * m = -m := by
        have : q.val - 3 + 2 = q.val - 1 := by omega
        rw [this, hshift]
      rw [hshift, heq2]
      by_cases hz0 : z = 0
      · subst z
        have hne0 : -m ≠ 0 := neg_ne_zero.mpr hm
        have hnem : -m ≠ m := by
          intro h
          have h2 : ((2 : ℕ) : ZMod q.val) * m = 0 := by
            push_cast; linear_combination -h
          exact hmul_ne 2 0 (by omega) (by omega) (by omega) (by simpa using h2)
        simp [hne0, hnem]
      · by_cases hzm : z = m
        · subst z; simp [hm]
        · have h1 : z + -m ≠ 0 :=
            fun h => hzm (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h))
          have h2 : z + -m ≠ -m := fun h => hz0 (add_right_cancel (h.trans (zero_add (-m)).symm))
          by_cases h3 : z + -m = m <;> simp [hz0, hzm, h1, h2, h3, hm]
    have hZ_eq : ∀ i, i + 3 < q.val →
        allCyclicMinion.minor (Z i) σ12333 = allCyclicMinion.minor (Z i) σ33123 := by
      intro i hi
      rw [mkAllCyclic_minor, mkAllCyclic_minor]
      apply mkAllCyclic_eq_of_shift q _ _ (-(((i + 2 : ℕ) : ZMod q.val) * m))
      intro z; dsimp only [Function.comp_apply, fZ, σ12333, σ33123]
      set a := ((i + 2 : ℕ) : ZMod q.val) * m
      have ha3 : ((i + 3 : ℕ) : ZMod q.val) * m = a + m := by
        dsimp only [a]; push_cast; ring
      have hne1 : a ≠ 0 := by simpa [a] using hmul_ne (i + 2) 0 (by omega) (by omega) (by omega)
      have hne2 : a ≠ m := by simpa [a] using hmul_ne (i + 2) 1 (by omega) (by omega) (by omega)
      have hne3 : a + m ≠ 0 := by
        rw [← ha3]; simpa using hmul_ne (i + 3) 0 (by omega) (by omega) (by omega)
      have hne4 : a + m ≠ m := by
        rw [← ha3]; simpa using hmul_ne (i + 3) 1 (by omega) (by omega) (by omega)
      have hne5 : a + m ≠ a := fun h => hm (add_left_cancel (h.trans (add_zero a).symm))
      rw [ha3]
      by_cases hz0 : z = 0
      · subst z
        have h1 : -a ≠ 0 := neg_ne_zero.mpr hne1
        have h2 : -a ≠ m := fun h => by
          have : a + m = 0 := by linear_combination -h
          exact hne3 this
        simp only [zero_add, ↓reduceIte, h1, h2]; split_ifs <;> rfl
      · by_cases hzm : z = m
        · subst z
          have h1 : m + -a ≠ 0 := fun h => hne2 (eq_of_sub_eq_zero (by linear_combination -h))
          have h2 : m + -a ≠ m := fun h => hne1 (by linear_combination -h)
          simp only [hm, ↓reduceIte, h1, h2]; split_ifs <;> rfl
        · by_cases hza : z = a
          · subst z; simp [hne1, hne2]
          · by_cases hza1 : z = a + m
            · subst z
              have hsimp : a + m + -a = m := by ring
              simp [hsimp, hm, hne3, hne4, hne5]
            · have h1 : z + -a ≠ 0 := fun h => hza (by linear_combination h)
              have h2 : z + -a ≠ m := fun h => hza1 (by linear_combination h)
              simp only [hz0, hzm, hza, hza1, ↓reduceIte, h1, h2]; split_ifs <;> rfl
    have hZ_l : ∀ i, allCyclicMinion.minor (Z i) τ12344 = Y i := by
      intro i; rw [mkAllCyclic_minor]
      exact congrArg (mkAllCyclic q) (funext fun z => by
        dsimp only [Function.comp_apply, fZ, fY, τ12344]; split_ifs <;> rfl)
    have hZ_r : ∀ i, i + 3 < q.val → allCyclicMinion.minor (Z i) τ12434 = Y (i + 1) := by
      intro i hi; rw [mkAllCyclic_minor]
      refine congrArg (mkAllCyclic q) (funext fun z => ?_)
      dsimp only [Function.comp_apply, fZ, fY, τ12434]
      have hne : ((i + 2 : ℕ) : ZMod q.val) * m ≠ ((i + 3 : ℕ) : ZMod q.val) * m :=
        hmul_ne (i + 2) (i + 3) (by omega) (by omega) (by omega)
      have heq3 : (i + 1 + 2 : ℕ) = i + 3 := by omega
      rw [heq3]
      by_cases h0 : z = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : z = m
        · simp only [h1, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : z = ((i + 2 : ℕ) : ZMod q.val) * m
          · have h3 : z ≠ ((i + 3 : ℕ) : ZMod q.val) * m := h2.symm ▸ hne
            simp only [h3, ↓reduceIte]
            simp only [h2, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : z = ((i + 3 : ℕ) : ZMod q.val) * m <;>
              simp only [h3, ↓reduceIte]
    -- Now prove the Claim 4 contradiction for both `<` and `>` symmetrically
    have hnoLt : ∀ (rY : ℕ → allCyclicMinion.Elem 4)
        (hrY : ∀ i, i ≤ q.val - 3 → F.toFun (by decide) (Y i) = Quotient.mk _ (rY i)),
        ¬ (allCyclicCard r ⟨0, by decide⟩ < allCyclicCard r ⟨1, by decide⟩) ∧
        ¬ (allCyclicCard r ⟨1, by decide⟩ < allCyclicCard r ⟨0, by decide⟩) := by
      intro rY hrY
      have hstep : ∀ (dir : Bool),
          let cmp (a b : ℕ) : Prop := if dir then a < b else b < a
          cmp (allCyclicCard r ⟨0, by decide⟩) (allCyclicCard r ⟨1, by decide⟩) → False := by
        intro dir cmp hinit
        have hind : ∀ i, i ≤ q.val - 3 →
            cmp (allCyclicCard (rY i) ⟨0, by decide⟩) (allCyclicCard (rY i) ⟨1, by decide⟩) ∧
            cmp (allCyclicCard (rY i) ⟨1, by decide⟩) (allCyclicCard (rY i) ⟨2, by decide⟩) := by
          intro i; induction i with
          | zero =>
            intro _
            have h1 : descEquiv cyclicDesc (allCyclicMinion.minor (rY 0) π1233) r := by
              apply cyclic_quot_exact
              have := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) (Y 0) π1233
              rw [hY0_a, ← hr, hrY 0 (Nat.zero_le _)] at this
              exact this.symm
            have h2 : descEquiv cyclicDesc (allCyclicMinion.minor (rY 0) π3123) r := by
              apply cyclic_quot_exact
              have := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) (Y 0) π3123
              rw [hY0_b, ← hr, hrY 0 (Nat.zero_le _)] at this
              exact this.symm
            have hc1a : allCyclicCard (allCyclicMinion.minor (rY 0) π1233) ⟨0, by decide⟩ =
                allCyclicCard (rY 0) ⟨0, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π1233]
            have hc1b : allCyclicCard (allCyclicMinion.minor (rY 0) π1233) ⟨1, by decide⟩ =
                allCyclicCard (rY 0) ⟨1, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π1233]
            have hc2a : allCyclicCard (allCyclicMinion.minor (rY 0) π3123) ⟨0, by decide⟩ =
                allCyclicCard (rY 0) ⟨1, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π3123]
            have hc2b : allCyclicCard (allCyclicMinion.minor (rY 0) π3123) ⟨1, by decide⟩ =
                allCyclicCard (rY 0) ⟨2, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π3123]
            have hlt1 := descEquiv_cyclic_card_lt h1
              (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hgt1 := descEquiv_cyclic_card_lt h1
              (by decide : (⟨1, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨0, by decide⟩)
            have hlt2 := descEquiv_cyclic_card_lt h2
              (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hgt2 := descEquiv_cyclic_card_lt h2
              (by decide : (⟨1, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨0, by decide⟩)
            rw [hc1a, hc1b] at hlt1 hgt1; rw [hc2a, hc2b] at hlt2 hgt2
            cases dir <;> simp only [cmp, ↓reduceIte, Bool.false_eq_true] at hinit ⊢
            · exact ⟨hgt1.mpr hinit, hgt2.mpr hinit⟩
            · exact ⟨hlt1.mpr hinit, hlt2.mpr hinit⟩
          | succ i ih =>
            intro hi
            have ⟨hi01, hi12⟩ := ih (by omega)
            obtain ⟨rZ, hrZ⟩ := Quotient.exists_rep (F.toFun (by decide : (5 : ℕ+) ≤ 5) (Z i))
            have hl : descEquiv cyclicDesc (allCyclicMinion.minor rZ τ12344) (rY i) := by
              apply cyclic_quot_exact
              have := F.map_minor (by decide : (5 : ℕ+) ≤ 5) (by decide : (4 : ℕ+) ≤ 5) (Z i) τ12344
              rw [hZ_l i, hrY i (by omega), ← hrZ] at this; exact this.symm
            have hrr : descEquiv cyclicDesc (allCyclicMinion.minor rZ τ12434) (rY (i + 1)) := by
              apply cyclic_quot_exact
              have := F.map_minor (by decide : (5 : ℕ+) ≤ 5) (by decide : (4 : ℕ+) ≤ 5) (Z i) τ12434
              rw [hZ_r i (by omega), hrY (i + 1) hi, ← hrZ] at this; exact this.symm
            have hzeq : descEquiv cyclicDesc (allCyclicMinion.minor rZ σ12333)
                (allCyclicMinion.minor rZ σ33123) := by
              apply cyclic_quot_exact
              have h1 := F.map_minor (by decide : (5 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5)
                (Z i) σ12333
              have h2 := F.map_minor (by decide : (5 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5)
                (Z i) σ33123
              rw [hZ_eq i (by omega)] at h1; rw [← hrZ] at h1 h2; exact h1.symm.trans h2
            have hza0 : allCyclicCard (allCyclicMinion.minor rZ τ12344) ⟨0, by decide⟩ =
                allCyclicCard rZ ⟨0, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [τ12344]
            have hza1 : allCyclicCard (allCyclicMinion.minor rZ τ12344) ⟨1, by decide⟩ =
                allCyclicCard rZ ⟨1, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [τ12344]
            have hza2 : allCyclicCard (allCyclicMinion.minor rZ τ12344) ⟨2, by decide⟩ =
                allCyclicCard rZ ⟨2, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [τ12344]
            have hzb0 : allCyclicCard (allCyclicMinion.minor rZ τ12434) ⟨0, by decide⟩ =
                allCyclicCard rZ ⟨0, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [τ12434]
            have hzb1 : allCyclicCard (allCyclicMinion.minor rZ τ12434) ⟨1, by decide⟩ =
                allCyclicCard rZ ⟨1, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [τ12434]
            have hzb2 : allCyclicCard (allCyclicMinion.minor rZ τ12434) ⟨2, by decide⟩ =
                allCyclicCard rZ ⟨3, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [τ12434]
            have hzc0 : allCyclicCard (allCyclicMinion.minor rZ σ12333) ⟨0, by decide⟩ =
                allCyclicCard rZ ⟨0, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [σ12333]
            have hzc1 : allCyclicCard (allCyclicMinion.minor rZ σ12333) ⟨1, by decide⟩ =
                allCyclicCard rZ ⟨1, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [σ12333]
            have hzd0 : allCyclicCard (allCyclicMinion.minor rZ σ33123) ⟨0, by decide⟩ =
                allCyclicCard rZ ⟨2, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [σ33123]
            have hzd1 : allCyclicCard (allCyclicMinion.minor rZ σ33123) ⟨1, by decide⟩ =
                allCyclicCard rZ ⟨3, by decide⟩ := by
              rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat5]; simp [σ33123]
            have hl01 := descEquiv_cyclic_card_lt hl
              (by decide : (⟨0, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hl10 := descEquiv_cyclic_card_lt hl
              (by decide : (⟨1, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨0, by decide⟩)
            have hl12 := descEquiv_cyclic_card_lt hl
              (by decide : (⟨1, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨2, by decide⟩)
            have hl21 := descEquiv_cyclic_card_lt hl
              (by decide : (⟨2, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hrr01 := descEquiv_cyclic_card_lt hrr
              (by decide : (⟨0, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hrr10 := descEquiv_cyclic_card_lt hrr
              (by decide : (⟨1, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨0, by decide⟩)
            have hrr12 := descEquiv_cyclic_card_lt hrr
              (by decide : (⟨1, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨2, by decide⟩)
            have hrr21 := descEquiv_cyclic_card_lt hrr
              (by decide : (⟨2, by decide⟩ : Fin (4 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hze01 := descEquiv_cyclic_card_lt hzeq
              (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
            have hze10 := descEquiv_cyclic_card_lt hzeq
              (by decide : (⟨1, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨0, by decide⟩)
            rw [hza0, hza1] at hl01 hl10; rw [hza1, hza2] at hl12 hl21
            rw [hzb0, hzb1] at hrr01 hrr10; rw [hzb1, hzb2] at hrr12 hrr21
            rw [hzc0, hzc1, hzd0, hzd1] at hze01 hze10
            cases dir <;> simp only [cmp, ↓reduceIte, Bool.false_eq_true] at hi01 hi12 ⊢
            · have hz01 := hl10.mpr hi01; have hz12 := hl21.mpr hi12
              have hz23 := hze10.mp hz01
              exact ⟨hrr10.mp hz01, hrr21.mp (lt_trans hz23 hz12)⟩
            · have hz01 := hl01.mpr hi01; have hz12 := hl12.mpr hi12
              have hz23 := hze01.mp hz01
              exact ⟨hrr01.mp hz01, hrr12.mp (lt_trans hz12 hz23)⟩
        have ⟨he01, he12⟩ := hind (q.val - 3) le_rfl
        have hend : descEquiv cyclicDesc (allCyclicMinion.minor (rY (q.val - 3)) π2313) r := by
          apply cyclic_quot_exact
          have := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5)
            (Y (q.val - 3)) π2313
          rw [hYend, ← hr, hrY (q.val - 3) le_rfl] at this; exact this.symm
        have hce0 : allCyclicCard (allCyclicMinion.minor (rY (q.val - 3)) π2313) ⟨0, by decide⟩ =
            allCyclicCard (rY (q.val - 3)) ⟨2, by decide⟩ := by
          rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π2313]
        have hce1 : allCyclicCard (allCyclicMinion.minor (rY (q.val - 3)) π2313) ⟨1, by decide⟩ =
            allCyclicCard (rY (q.val - 3)) ⟨0, by decide⟩ := by
          rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π2313]
        have hlt := descEquiv_cyclic_card_lt hend
          (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
        have hgt := descEquiv_cyclic_card_lt hend
          (by decide : (⟨1, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨0, by decide⟩)
        rw [hce0, hce1] at hlt hgt
        cases dir <;> simp only [cmp, ↓reduceIte, Bool.false_eq_true] at hinit he01 he12
        · have := hgt.mpr hinit; omega
        · have := hlt.mpr hinit; omega
      exact ⟨hstep true, hstep false⟩
    let rY (i : ℕ) : allCyclicMinion.Elem 4 :=
      Quotient.out (F.toFun (by decide : (4 : ℕ+) ≤ 5) (Y i))
    have ⟨h1, h2⟩ := hnoLt rY (fun i _ => (Quotient.out_eq _).symm)
    omega

private theorem cyclic_partialHom_card_one (F : PartialMinionHom allCyclicMinion
    (quotMinion cyclicDesc) 5) (x : allCyclicMinion.Elem 2)
    (hx : allCyclicCard x ⟨0, by decide⟩ = 1) :
    ∃ r : allCyclicMinion.Elem 2, F.toFun (by decide) x = Quotient.mk _ r ∧
      allCyclicCard r ⟨0, by decide⟩ = 1 := by
  -- Reduce `x` to `({0}, ZMod p \ {0})` via shift equivalence
  rcases x with ⟨q, e⟩
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  obtain ⟨ω, rfl⟩ := Quotient.exists_rep e
  have hcard1 : (ω.part ⟨0, by decide⟩).card = 1 := hx
  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hcard1
  let xCan : allCyclicMinion.Elem 2 := mkAllCyclic q fun z : ZMod q.val =>
    if z = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hxEq : (⟨q, Quotient.mk (cyclicShiftSetoid q.val 2) ω⟩ : allCyclicMinion.Elem 2) = xCan := by
    refine Sigma.ext rfl (heq_of_eq (Quotient.sound (s := cyclicShiftSetoid q.val 2)
      (cyclicShiftEquiv_iff_indexOf.mpr ⟨z0, fun z => ?_⟩)))
    rw [CyclicPart.indexOf_ofFun]
    by_cases h0 : z = 0
    · subst h0; simp only [zero_add, ↓reduceIte]; rw [← ω.mem_part_iff, hz0]; simp
    · have hne : z + z0 ≠ z0 := fun h => h0 (add_right_cancel (h.trans (zero_add z0).symm))
      have hnot : z + z0 ∉ ω.part ⟨0, by decide⟩ := by rw [hz0]; simp [hne]
      have hneq : ω.indexOf (z + z0) ≠ ⟨0, by decide⟩ := fun h => hnot ((ω.mem_part_iff _ _).mpr h)
      have hfin : ω.indexOf (z + z0) = ⟨1, by decide⟩ := by
        have hlt : (ω.indexOf (z + z0)).val < 2 := (ω.indexOf (z + z0)).isLt
        apply Fin.ext
        change (ω.indexOf (z + z0)).val = 1
        by_contra hc
        exact hneq (Fin.ext (by change (ω.indexOf (z + z0)).val = 0; omega))
      simp [h0, hfin]
  rw [hxEq]
  -- Claim 6 & 7: chain `ω_{q, m}` for `0 ≤ m ≤ q.val - 1`
  let ωP (m : ℕ) : allCyclicMinion.Elem 3 := mkAllCyclic q fun z : ZMod q.val =>
    if z.val = 0 then ⟨0, by decide⟩ else if z.val ≤ m then ⟨1, by decide⟩ else ⟨2, by decide⟩
  let zP (i : ℕ) : allCyclicMinion.Elem 4 := mkAllCyclic q fun z : ZMod q.val =>
    if z.val = 0 then ⟨0, by decide⟩
    else if z.val ≤ i then ⟨1, by decide⟩
    else if z.val = i + 1 then ⟨2, by decide⟩
    else ⟨3, by decide⟩
  have hind : ∀ m ≤ q.val - 1, ∃ ry : allCyclicMinion.Elem 3,
      F.toFun (by decide) (ωP m) = Quotient.mk _ ry ∧
      allCyclicCard ry ⟨0, by decide⟩ ∣ allCyclicCard ry ⟨1, by decide⟩ ∧
      (0 < m → allCyclicCard ry ⟨1, by decide⟩ = 0 → allCyclicCard ry ⟨0, by decide⟩ = 0) := by
    intro m; induction m with
    | zero =>
      intro _
      obtain ⟨ry, hry⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 5) (ωP 0))
      refine ⟨ry, hry.symm, ?_, fun h => (Nat.lt_irrefl 0 h).elim⟩
      let π222 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := fun _ => ⟨1, by decide⟩
      let π212 : Fin (3 : ℕ+) → Fin (2 : ℕ+)
        | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
      have heq0 : allCyclicMinion.minor (ωP 0) π222 = allCyclicMinion.minor (ωP 0) π212 := by
        rw [mkAllCyclic_minor, mkAllCyclic_minor]
        refine congrArg (mkAllCyclic q) (funext fun z => ?_)
        dsimp only [Function.comp_apply, π222, π212]
        by_cases hz : z.val = 0
        · simp [hz]
        · simp [hz, show ¬ z.val ≤ 0 by omega]
      have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor ry π222)
          (allCyclicMinion.minor ry π212) := by
        apply cyclic_quot_exact
        have h1 := F.map_minor (by decide : (3 : ℕ+) ≤ 5) (by decide : (2 : ℕ+) ≤ 5) (ωP 0) π222
        have h2 := F.map_minor (by decide : (3 : ℕ+) ≤ 5) (by decide : (2 : ℕ+) ≤ 5) (ωP 0) π212
        rw [heq0] at h1; rw [← hry] at h1 h2; exact h1.symm.trans h2
      have h0 := descEquiv_cyclic_card_zero hdeq ⟨0, by decide⟩
      have hl : allCyclicCard (allCyclicMinion.minor ry π222) ⟨0, by decide⟩ = 0 := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [π222]
      have hr' : allCyclicCard (allCyclicMinion.minor ry π212) ⟨0, by decide⟩ =
          allCyclicCard ry ⟨1, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [π212]
      rw [hl, hr'] at h0
      have hzero : allCyclicCard ry ⟨1, by decide⟩ = 0 := h0.mp rfl
      rw [hzero]; exact dvd_zero _
    | succ i ih =>
      intro hi
      obtain ⟨ry, hry, hdvd, _⟩ := ih (by omega)
      obtain ⟨rz, hrz⟩ := Quotient.exists_rep (F.toFun (by decide : (4 : ℕ+) ≤ 5) (zP i))
      obtain ⟨ry', hry'⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 5) (ωP (i + 1)))
      let τ1 : Fin (4 : ℕ+) → Fin (3 : ℕ+)
        | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
        | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
      let τ2 : Fin (4 : ℕ+) → Fin (3 : ℕ+)
        | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
        | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
      let τ3 : Fin (4 : ℕ+) → Fin (3 : ℕ+)
        | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩
        | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩
      have hz1 : allCyclicMinion.minor (zP i) τ1 = ωP i := by
        rw [mkAllCyclic_minor]
        exact congrArg (mkAllCyclic q) (funext fun z => by
          dsimp only [Function.comp_apply, τ1]; split_ifs <;> rfl)
      have hz2 : allCyclicMinion.minor (zP i) τ2 = ωP (i + 1) := by
        rw [mkAllCyclic_minor]
        refine congrArg (mkAllCyclic q) (funext fun z => ?_)
        dsimp only [Function.comp_apply, τ2]
        split_ifs <;> first | rfl | omega
      let mval : ZMod q.val := ((i + 1 : ℕ) : ZMod q.val)
      have hmne : mval ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
      have hz3 : allCyclicMinion.minor (zP i) τ3 = mkAllCyclic q (fun z : ZMod q.val =>
          if z = 0 then (⟨0, by decide⟩ : Fin (3 : ℕ+)) else if z = mval then ⟨1, by decide⟩
          else ⟨2, by decide⟩) := by
        rw [mkAllCyclic_minor]
        refine congrArg (mkAllCyclic q) (funext fun z => ?_)
        dsimp only [Function.comp_apply, τ3]
        have hz0 : (z.val = 0) ↔ (z = 0) := ZMod.val_eq_zero z
        have hzm : (z.val = i + 1) ↔ (z = mval) := by
          constructor
          · intro h; rw [← ZMod.natCast_zmod_val z, h]
          · rintro rfl; exact ZMod.val_natCast_of_lt (by omega)
        split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 <;>
          first | rfl | exact (h1 (hz0.mpr ‹_›)).elim | exact (‹¬ z = 0› (hz0.mp h1)).elim |
            exact (‹¬ z = mval› (hzm.mp ‹_›)).elim |
            (have := hzm.mpr ‹z = mval›; omega)
      obtain ⟨r3, hr3, h3eq⟩ := cyclic_partialHom_eq_of_eq11 F q mval hmne
      have hdeq3 : descEquiv cyclicDesc (allCyclicMinion.minor rz τ3) r3 := by
        apply cyclic_quot_exact
        have h := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) (zP i) τ3
        rw [hz3, hr3, ← hrz] at h; exact h.symm
      have hc3a : allCyclicCard (allCyclicMinion.minor rz τ3) ⟨0, by decide⟩ =
          allCyclicCard rz ⟨0, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [τ3]
      have hc3b : allCyclicCard (allCyclicMinion.minor rz τ3) ⟨1, by decide⟩ =
          allCyclicCard rz ⟨2, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [τ3]
      have hrz02 : allCyclicCard rz ⟨0, by decide⟩ = allCyclicCard rz ⟨2, by decide⟩ := by
        have := descEquiv_cyclic_card_eq hdeq3
          (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
        rw [hc3a, hc3b] at this; exact this.mpr h3eq
      have hdeq1 : descEquiv cyclicDesc (allCyclicMinion.minor rz τ1) ry := by
        apply cyclic_quot_exact
        have h := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) (zP i) τ1
        rw [hz1, hry, ← hrz] at h; exact h.symm
      have hdeq2 : descEquiv cyclicDesc (allCyclicMinion.minor rz τ2) ry' := by
        apply cyclic_quot_exact
        have h := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) (zP i) τ2
        rw [hz2, ← hry', ← hrz] at h; exact h.symm
      have hc1a : allCyclicCard (allCyclicMinion.minor rz τ1) ⟨0, by decide⟩ =
          allCyclicCard rz ⟨0, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [τ1]
      have hc1b : allCyclicCard (allCyclicMinion.minor rz τ1) ⟨1, by decide⟩ =
          allCyclicCard rz ⟨1, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [τ1]
      have hc2a : allCyclicCard (allCyclicMinion.minor rz τ2) ⟨0, by decide⟩ =
          allCyclicCard rz ⟨0, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [τ2]
      have hc2b : allCyclicCard (allCyclicMinion.minor rz τ2) ⟨1, by decide⟩ =
          allCyclicCard rz ⟨1, by decide⟩ + allCyclicCard rz ⟨2, by decide⟩ := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [τ2]
      have hzdvd : allCyclicCard rz ⟨0, by decide⟩ ∣ allCyclicCard rz ⟨1, by decide⟩ := by
        have := descEquiv_cyclic_card_dvd hdeq1
          (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
        rw [hc1a, hc1b] at this; exact this.mpr hdvd
      have hzdvd' : allCyclicCard rz ⟨0, by decide⟩ ∣
          (allCyclicCard rz ⟨1, by decide⟩ + allCyclicCard rz ⟨2, by decide⟩) :=
        dvd_add hzdvd (hrz02 ▸ dvd_refl _)
      refine ⟨ry', hry'.symm, ?_, fun _ hry'1 => ?_⟩
      · have := descEquiv_cyclic_card_dvd hdeq2
          (by decide : (⟨0, by decide⟩ : Fin (3 : ℕ+)) ≠ ⟨1, by decide⟩)
        rw [hc2a, hc2b] at this; exact this.mp hzdvd'
      · have hz12 : allCyclicCard rz ⟨1, by decide⟩ + allCyclicCard rz ⟨2, by decide⟩ = 0 := by
          have := descEquiv_cyclic_card_zero hdeq2 ⟨1, by decide⟩
          rw [hc2b] at this; exact this.mpr hry'1
        have hz0 : allCyclicCard rz ⟨0, by decide⟩ = 0 := by omega
        have := descEquiv_cyclic_card_zero hdeq2 ⟨0, by decide⟩
        rw [hc2a] at this; exact this.mp hz0
  -- Claim 8: link `xCan` to `ωP (q.val - 1)` via `ι : Fin 2 → Fin 3` (`0 ↦ 0, 1 ↦ 1`)
  obtain ⟨ry, hry, hdvd, hnz⟩ := hind (q.val - 1) le_rfl
  obtain ⟨rx, hrx⟩ := Quotient.exists_rep (F.toFun (by decide : (2 : ℕ+) ≤ 5) xCan)
  let ι : Fin (2 : ℕ+) → Fin (3 : ℕ+)
    | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
  have hlink : allCyclicMinion.minor xCan ι = ωP (q.val - 1) := by
    rw [mkAllCyclic_minor]
    refine congrArg (mkAllCyclic q) (funext fun z => ?_)
    dsimp only [Function.comp_apply, ι]
    have hz0 : (z = 0) ↔ (z.val = 0) := (ZMod.val_eq_zero z).symm
    have hle : z.val ≤ q.val - 1 := by have := ZMod.val_lt z; omega
    split_ifs <;> first | rfl | omega | exact (‹¬ z.val = 0› (hz0.mp ‹_›)).elim |
      exact (‹¬ z = 0› (hz0.mpr ‹_›)).elim
  have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor rx ι) ry := by
    apply cyclic_quot_exact
    have h := F.map_minor (by decide : (2 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) xCan ι
    rw [hlink, hry, ← hrx] at h; exact h.symm
  have hrx0 : allCyclicCard (allCyclicMinion.minor rx ι) ⟨0, by decide⟩ =
      allCyclicCard rx ⟨0, by decide⟩ := by
    rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat2]; simp [ ι]
  have hrx2 : allCyclicCard (allCyclicMinion.minor rx ι) ⟨2, by decide⟩ = 0 := by
    rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat2]; simp [ ι]
  have hry2 : allCyclicCard ry ⟨2, by decide⟩ = 0 := by
    have := descEquiv_cyclic_card_zero hdeq ⟨2, by decide⟩
    rw [hrx2] at this; exact this.mp rfl
  have hsum : allCyclicCard ry ⟨0, by decide⟩ + allCyclicCard ry ⟨1, by decide⟩ = ry.1.val := by
    have h := allCyclicCard_sum ry
    rw [sum_fin_pnat3] at h; omega
  have hqpos : 0 < q.val - 1 := by have := q.prop.two_le; omega
  have hry1pos : 0 < allCyclicCard ry ⟨1, by decide⟩ := by
    by_contra h0
    have h1 : allCyclicCard ry ⟨1, by decide⟩ = 0 := by omega
    have h0' := hnz hqpos h1
    have := ry.1.prop.two_le
    omega
  have hdvdP : allCyclicCard ry ⟨0, by decide⟩ ∣ ry.1.val := by
    rw [← hsum]; exact dvd_add (dvd_refl _) hdvd
  have hry0 : allCyclicCard ry ⟨0, by decide⟩ = 1 := by
    rcases ry.1.prop.eq_one_or_self_of_dvd _ hdvdP with h1 | hp
    · exact h1
    · omega
  refine ⟨rx, hrx.symm, ?_⟩
  have := descEquiv_cyclic_card_one hdeq ⟨0, by decide⟩
  rw [hrx0] at this; exact this.mpr hry0

/-- Claims 2, 3, 9, 10 (§6.5.1): `cyclicGridInterp` is internal at arity `5` w.r.t.
`cyclicDesc`. -/
theorem cyclicGridInterp_isInternal : cyclicGridInterp.IsInternal cyclicDesc 5 := by
  refine ⟨⟨by decide, fun _ _ => trivial, fun F x _ _ => by
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) x)
      exact ⟨r, trivial, hr⟩⟩, fun R => ?_⟩
  cases R with
  | O =>
    change (3 : ℕ+) ≤ 5 ∧
      (∀ {x y : allCyclicMinion.Elem 3}, descEquiv cyclicDesc x y →
        (allCyclicCard x ⟨0, by decide⟩ = 0 ∧ allCyclicCard x ⟨1, by decide⟩ = 0) →
        (allCyclicCard y ⟨0, by decide⟩ = 0 ∧ allCyclicCard y ⟨1, by decide⟩ = 0)) ∧
      (∀ (F : PartialMinionHom allCyclicMinion (quotMinion cyclicDesc) 5)
        (x : allCyclicMinion.Elem 3), (3 : ℕ+) ≤ 5 →
        (allCyclicCard x ⟨0, by decide⟩ = 0 ∧ allCyclicCard x ⟨1, by decide⟩ = 0) →
        ∃ r : allCyclicMinion.Elem 3,
          (allCyclicCard r ⟨0, by decide⟩ = 0 ∧ allCyclicCard r ⟨1, by decide⟩ = 0) ∧
          Quotient.mk _ r = F.toFun (by decide) x)
    refine ⟨by decide, fun h ⟨h0, h1⟩ =>
        ⟨(descEquiv_cyclic_card_zero h ⟨0, by decide⟩).mp h0,
         (descEquiv_cyclic_card_zero h ⟨1, by decide⟩).mp h1⟩, fun F x _ ⟨hx0, hx1⟩ => ?_⟩
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 5) x)
    let π333 : Fin (3 : ℕ+) → Fin (3 : ℕ+) := fun _ => ⟨2, by decide⟩
    have hxEq : allCyclicMinion.minor x π333 = x := by
      rcases x with ⟨q, e⟩
      have : NeZero q.val := ⟨q.prop.ne_zero⟩
      refine Quotient.inductionOn e (fun ω => ?_) hx0 hx1
      intro h0 h1
      refine Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) ?_))
      ext i z
      rw [cyclicPart_mem_minor]
      have h0e : ω.part ⟨0, by decide⟩ = ∅ := Finset.card_eq_zero.mp h0
      have h1e : ω.part ⟨1, by decide⟩ = ∅ := Finset.card_eq_zero.mp h1
      rcases i with ⟨i, hi⟩
      have hi3 : i < 3 := hi
      interval_cases i
      · simp only [π333, Fin.mk.injEq, OfNat.ofNat_ne_zero, false_iff]
        rw [show (⟨0, hi⟩ : Fin (3 : ℕ+)) = ⟨0, by decide⟩ from rfl, h0e]
        exact Finset.notMem_empty z
      · simp only [π333, Fin.mk.injEq, Nat.reduceEqDiff, false_iff]
        rw [show (⟨1, hi⟩ : Fin (3 : ℕ+)) = ⟨1, by decide⟩ from rfl, h1e]
        exact Finset.notMem_empty z
      · have hmem : z ∈ ω.part ⟨2, by decide⟩ := by
          obtain ⟨⟨j, hjlt⟩, hj⟩ := ω.cover z
          have hj3 : j < 3 := hjlt
          interval_cases j
          · rw [h0e] at hj; exact absurd hj (Finset.notMem_empty z)
          · rw [h1e] at hj; exact absurd hj (Finset.notMem_empty z)
          · exact hj
        exact iff_of_true rfl hmem
    have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor r π333) r := by
      apply cyclic_quot_exact
      have h := F.map_minor (by decide : (3 : ℕ+) ≤ 5) (by decide : (3 : ℕ+) ≤ 5) x π333
      rw [hxEq, ← hr] at h; exact h.symm
    have hr0 : allCyclicCard r ⟨0, by decide⟩ = 0 := by
      have h := descEquiv_cyclic_card_zero hdeq ⟨0, by decide⟩
      have hl : allCyclicCard (allCyclicMinion.minor r π333) ⟨0, by decide⟩ = 0 := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [π333]
      rw [hl] at h; exact h.mp rfl
    have hr1 : allCyclicCard r ⟨1, by decide⟩ = 0 := by
      have h := descEquiv_cyclic_card_zero hdeq ⟨1, by decide⟩
      have hl : allCyclicCard (allCyclicMinion.minor r π333) ⟨1, by decide⟩ = 0 := by
        rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [π333]
      rw [hl] at h; exact h.mp rfl
    exact ⟨r, ⟨hr0, hr1⟩, hr⟩
  | E1 =>
    dsimp only [cyclicGridInterp_rel_E1]
    refine ⟨by decide, fun h hx => (descEquiv_cyclic_card_one h ⟨2, by decide⟩).mp hx,
      fun F x _ hx => ?_⟩
    let π : Fin (4 : ℕ+) → Fin (2 : ℕ+)
      | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
    have hx' : allCyclicCard (allCyclicMinion.minor x π) ⟨0, by decide⟩ = 1 := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]
      simp only [π, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add]
      exact hx
    obtain ⟨r2, hr2, hr2_1⟩ := cyclic_partialHom_card_one F (allCyclicMinion.minor x π) hx'
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (4 : ℕ+) ≤ 5) x)
    have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor r π) r2 := by
      apply cyclic_quot_exact
      have h := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (2 : ℕ+) ≤ 5) x π
      rw [hr2, ← hr] at h; exact h.symm
    have hrc : allCyclicCard (allCyclicMinion.minor r π) ⟨0, by decide⟩ =
        allCyclicCard r ⟨2, by decide⟩ := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π]
    have hr1 : allCyclicCard r ⟨2, by decide⟩ = 1 := by
      have := descEquiv_cyclic_card_one hdeq ⟨0, by decide⟩
      rw [hrc] at this; exact this.mpr hr2_1
    exact ⟨r, hr1, hr⟩
  | E2 =>
    dsimp only [cyclicGridInterp_rel_E2]
    refine ⟨by decide, fun h hx => (descEquiv_cyclic_card_one h ⟨2, by decide⟩).mp hx,
      fun F x _ hx => ?_⟩
    let π : Fin (4 : ℕ+) → Fin (2 : ℕ+)
      | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩
      | ⟨2, _⟩ => ⟨0, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩
    have hx' : allCyclicCard (allCyclicMinion.minor x π) ⟨0, by decide⟩ = 1 := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]
      simp only [π, Fin.mk.injEq, one_ne_zero, ↓reduceIte, add_zero, zero_add]
      exact hx
    obtain ⟨r2, hr2, hr2_1⟩ := cyclic_partialHom_card_one F (allCyclicMinion.minor x π) hx'
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (4 : ℕ+) ≤ 5) x)
    have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor r π) r2 := by
      apply cyclic_quot_exact
      have h := F.map_minor (by decide : (4 : ℕ+) ≤ 5) (by decide : (2 : ℕ+) ≤ 5) x π
      rw [hr2, ← hr] at h; exact h.symm
    have hrc : allCyclicCard (allCyclicMinion.minor r π) ⟨0, by decide⟩ =
        allCyclicCard r ⟨2, by decide⟩ := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [π]
    have hr1 : allCyclicCard r ⟨2, by decide⟩ = 1 := by
      have := descEquiv_cyclic_card_one hdeq ⟨0, by decide⟩
      rw [hrc] at this; exact this.mpr hr2_1
    exact ⟨r, hr1, hr⟩

/-- Claim 2 (§6.5.2): `cyclicTriInterp` is internal at arity `5` w.r.t. `cyclicDesc`. -/
theorem cyclicTriInterp_isInternal : cyclicTriInterp.IsInternal cyclicDesc 5 := by
  have hgrid := cyclicGridInterp_isInternal
  refine ⟨hgrid.1, fun R => ?_⟩
  cases R with
  | O => exact hgrid.2 .O
  | E1 => exact hgrid.2 .E1
  | E2 => exact hgrid.2 .E2
  | W =>
    dsimp only [cyclicTriInterp_rel_W]
    refine ⟨by decide, fun h hx => (descEquiv_cyclic_card_zero h ⟨2, by decide⟩).mp hx,
      fun F x _ hx => ?_⟩
    obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide : (3 : ℕ+) ≤ 5) x)
    let π112 : Fin (3 : ℕ+) → Fin (2 : ℕ+)
      | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩
    let π111 : Fin (3 : ℕ+) → Fin (2 : ℕ+) := fun _ => ⟨0, by decide⟩
    have hxEq : allCyclicMinion.minor x π112 = allCyclicMinion.minor x π111 := by
      rcases x with ⟨q, e⟩
      have : NeZero q.val := ⟨q.prop.ne_zero⟩
      refine Quotient.inductionOn e (fun ω => ?_) hx
      intro h2
      have he2 : ω.part ⟨2, by decide⟩ = ∅ := Finset.card_eq_zero.mp h2
      refine Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) ?_))
      ext i z
      rw [cyclicPart_mem_minor, cyclicPart_mem_minor]
      have hne2 : ω.indexOf z ≠ ⟨2, by decide⟩ := fun h => by
        have hm := (ω.mem_part_iff z ⟨2, by decide⟩).mpr h
        rw [he2] at hm; simp at hm
      generalize hj : ω.indexOf z = j at hne2 ⊢
      fin_cases j <;> simp [π112, π111] at hne2 ⊢
    have hdeq : descEquiv cyclicDesc (allCyclicMinion.minor r π112)
        (allCyclicMinion.minor r π111) := by
      apply cyclic_quot_exact
      have h1 := F.map_minor (by decide : (3 : ℕ+) ≤ 5) (by decide : (2 : ℕ+) ≤ 5) x π112
      have h2 := F.map_minor (by decide : (3 : ℕ+) ≤ 5) (by decide : (2 : ℕ+) ≤ 5) x π111
      rw [hxEq] at h1; rw [← hr] at h1 h2; exact h1.symm.trans h2
    have h0 := descEquiv_cyclic_card_zero hdeq ⟨1, by decide⟩
    have hl : allCyclicCard (allCyclicMinion.minor r π112) ⟨1, by decide⟩ =
        allCyclicCard r ⟨2, by decide⟩ := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [π112]
    have hr' : allCyclicCard (allCyclicMinion.minor r π111) ⟨1, by decide⟩ = 0 := by
      rw [allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat3]; simp [π111]
    rw [hl, hr'] at h0
    exact ⟨r, h0.mpr rfl, hr⟩

/-! ### Theorem `th:minor_identities_main` (1)(i)–(iv) (`main.tex:494-513, 2803-2841`) -/

private noncomputable def nthPrimeIdx (n : ℕ) : PrimeIdx :=
  ⟨Nat.nth Nat.Prime n, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n⟩

private theorem nthPrimeIdx_bijective : Function.Bijective nthPrimeIdx := by
  constructor
  · intro a b hab
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val hab)
  · rintro ⟨p, hp⟩
    exact ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count hp)⟩

private theorem strictMono_nthPrime_add_two :
    StrictMono (fun n : ℕ => (⟨(nthPrimeIdx n).val + 2, by omega⟩ : ℕ+)) := by
  intro a b hab
  have hlt : Nat.nth Nat.Prime a < Nat.nth Nat.Prime b :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime hab
  exact Nat.add_lt_add_right hlt 2

/-- **Theorem `th:minor_identities_main` (1)(i)** (`main.tex:496, 2803-2809`):
Deciding whether `Pol(K_3^5, B)` (hence valid templates `(A, B)` with `|A| ≤ 3`) contains cyclic
polymorphisms of every prime arity is undecidable. -/
theorem undecidable_cyclic_all_primes :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 5) =>
      HasHom (completeStruct 3 5).toRelStruct B.toRelStruct ∧
      ∀ (p : ℕ) (hp : Nat.Prime p),
        ∃ f : (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).Elem ⟨p, hp.pos⟩,
          (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).IsCyclic f) := by
  have hM1 : Nonempty (allCyclicMinion.Elem 1) :=
    ⟨mkAllCyclic ⟨2, Nat.prime_two⟩ (fun _ => ⟨0, by decide⟩)⟩
  have hUndec := undecidable_validTemplate_minionHom_of_interpretation hM1 cyclicDesc_isFinite
    not_computablePred_homSet_grid cyclicGridInterp_isInternal
    cyclicGridInterp_finitelyEquivalent (by decide : (3 : ℕ+) ≤ 5) cyclicDesc_ar_le_three
    (by decide : cyclicGridInterp.dom.ar ≤ 3)
  intro hDec
  apply hUndec
  exact hDec.of_eq fun B =>
    and_congr_right fun _ => (hasMinionHom_allCyclicMinion_iff _).symm

/-- Helper linking `Hom(∇_{p_n + 2}, T)` to `Pol(K_3^5, B(T))` having a `p_n`-ary cyclic
polymorphism. -/
private theorem cyclic_tri_reduction :
    ∃ f : FinRelStruct triangleSig → FinRelStruct (completeSig 3 5),
      Primrec f ∧
      ∀ (T : FinRelStruct triangleSig) (p : ℕ) (hp : Nat.Prime p),
        HasHom (triangleStruct ⟨p + 2, by omega⟩) T.toRelStruct ↔
          ∃ g : (polMinion (completeStruct 3 5).toRelStruct (f T).toRelStruct).Elem ⟨p, hp.pos⟩,
            (polMinion (completeStruct 3 5).toRelStruct (f T).toRelStruct).IsCyclic g := by
  have hred := reduction_undecidability_disjointUnion (G := fun q : PrimeIdx =>
      triangleStruct ⟨q.val + 2, by omega⟩)
    cyclicDesc_isFinite cyclicTriInterp_isInternal (by decide : (3 : ℕ+) ≤ 5)
    (fun q => by
      obtain ⟨h1, h2⟩ := cyclicTriInterp_summand_homEquiv q
      intro J
      exact ⟨fun h => ⟨h1.some.comp h.some⟩, fun h => ⟨h2.some.comp h.some⟩⟩)
    cyclicDesc_ar_le_three (by decide : cyclicTriInterp.dom.ar ≤ 3)
  refine ⟨freeExpCompleteFinStruct cyclicDesc_isFinite cyclicTriInterp 3 5, hred.1,
    fun T p hp => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (hred.2 T ⟨p, hp⟩).trans (hasMinionHom_cyclicMinion_iff _ p hp.pos)

/-- **Theorem `th:minor_identities_main` (1)(ii)** (`main.tex:498-501, 2838-2841`):
Deciding whether `Pol(K_3^5, B)` contains a cyclic polymorphism of some arity `≥ 2` (equivalently,
of some prime arity) is undecidable. -/
theorem undecidable_cyclic_exists :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 5) =>
      ∃ (n : ℕ+), 2 ≤ (n : ℕ) ∧
        ∃ g : (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).Elem n,
          (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).IsCyclic g) := by
  obtain ⟨f, hfPrim, hfSpec⟩ := cyclic_tri_reduction
  intro hDec
  apply not_computablePred_triangles_hom
    (fun n => ⟨(nthPrimeIdx n).val + 2, by omega⟩)
    strictMono_nthPrime_add_two
    (fun n => by have := (nthPrimeIdx n).prop.two_le; change 2 ≤ (nthPrimeIdx n).val + 2; omega)
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hfPrim.to_comp, fun T => ?_⟩ hDec
  rw [exists_cyclic_ge_two_iff_prime]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(nthPrimeIdx n).val, (nthPrimeIdx n).prop,
      (hfSpec T (nthPrimeIdx n).val (nthPrimeIdx n).prop).mp hn⟩
  · rintro ⟨p, hp, hg⟩
    obtain ⟨n, hn⟩ := nthPrimeIdx_bijective.2 ⟨p, hp⟩
    refine ⟨n, ?_⟩
    have hval : (nthPrimeIdx n).val = p := congrArg Subtype.val hn
    have hst : (⟨(nthPrimeIdx n).val + 2, by omega⟩ : ℕ+) = ⟨p + 2, by omega⟩ :=
      PNat.eq (by change (nthPrimeIdx n).val + 2 = p + 2; omega)
    dsimp only; rw [hst]
    exact (hfSpec T p hp).mpr hg

/-- **Theorem `th:minor_identities_main` (1)(iii)** (`main.tex:502, 2838-2841`):
Deciding whether `Pol(K_3^5, B)` contains cyclic polymorphisms of all but finitely many prime
arities is undecidable. -/
theorem undecidable_cyclic_all_but_finitely_many_primes :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 5) =>
      ∃ N : ℕ, ∀ (p : ℕ) (hp : Nat.Prime p), N ≤ p →
        ∃ g : (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).Elem ⟨p, hp.pos⟩,
          (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).IsCyclic g) := by
  obtain ⟨f, hfPrim, hfSpec⟩ := cyclic_tri_reduction
  intro hDec
  apply not_computablePred_triangles_homEg
    (fun n => ⟨(nthPrimeIdx n).val + 2, by omega⟩) strictMono_nthPrime_add_two
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hfPrim.to_comp, fun T => ?_⟩ hDec
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨(nthPrimeIdx M).val, fun p hp hge => ?_⟩
    obtain ⟨n, hn⟩ := nthPrimeIdx_bijective.2 ⟨p, hp⟩
    have hval : (nthPrimeIdx n).val = p := congrArg Subtype.val hn
    have hMn : M ≤ n := by
      by_contra hlt
      have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : n < M)
      change (nthPrimeIdx n).val < (nthPrimeIdx M).val at this
      omega
    have hst : (⟨(nthPrimeIdx n).val + 2, by omega⟩ : ℕ+) = ⟨p + 2, by omega⟩ :=
      PNat.eq (by change (nthPrimeIdx n).val + 2 = p + 2; omega)
    exact (hfSpec T p hp).mp (hst ▸ hM n hMn)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hge : N ≤ (nthPrimeIdx n).val :=
      le_trans hn (StrictMono.id_le (Nat.nth_strictMono Nat.infinite_setOfPred_prime) n)
    exact (hfSpec T _ (nthPrimeIdx n).prop).mpr (hN _ (nthPrimeIdx n).prop hge)

/-- **Theorem `th:minor_identities_main` (1)(iv)** (`main.tex:503, 2838-2841`):
Deciding whether `Pol(K_3^5, B)` contains cyclic polymorphisms of infinitely many prime arities is
undecidable. -/
theorem undecidable_cyclic_infinitely_many_primes :
    ¬ ComputablePred (fun B : FinRelStruct (completeSig 3 5) =>
      ∀ N : ℕ, ∃ (p : ℕ) (hp : Nat.Prime p), N ≤ p ∧
        ∃ g : (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).Elem ⟨p, hp.pos⟩,
          (polMinion (completeStruct 3 5).toRelStruct B.toRelStruct).IsCyclic g) := by
  obtain ⟨f, hfPrim, hfSpec⟩ := cyclic_tri_reduction
  intro hDec
  apply not_computablePred_triangles_homIo
    (fun n => ⟨(nthPrimeIdx n).val + 2, by omega⟩) strictMono_nthPrime_add_two
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hfPrim.to_comp, fun T => ?_⟩ hDec
  constructor
  · intro hIo N
    obtain ⟨n, hnGe, hn⟩ := hIo N
    have hge : N ≤ (nthPrimeIdx n).val :=
      le_trans hnGe (StrictMono.id_le (Nat.nth_strictMono Nat.infinite_setOfPred_prime) n)
    exact ⟨(nthPrimeIdx n).val, (nthPrimeIdx n).prop, hge,
      (hfSpec T _ (nthPrimeIdx n).prop).mp hn⟩
  · intro hInf M
    obtain ⟨p, hp, hge, hg⟩ := hInf (nthPrimeIdx M).val
    obtain ⟨n, hn⟩ := nthPrimeIdx_bijective.2 ⟨p, hp⟩
    have hval : (nthPrimeIdx n).val = p := congrArg Subtype.val hn
    have hMn : M ≤ n := by
      by_contra hlt
      have := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : n < M)
      change (nthPrimeIdx n).val < (nthPrimeIdx M).val at this
      omega
    refine ⟨n, hMn, ?_⟩
    have hst : (⟨(nthPrimeIdx n).val + 2, by omega⟩ : ℕ+) = ⟨p + 2, by omega⟩ :=
      PNat.eq (by change (nthPrimeIdx n).val + 2 = p + 2; omega)
    dsimp only; rw [hst]
    exact (hfSpec T p hp).mpr hg

end CyclicUndecidability

end Papers.arxiv_2504_04639
