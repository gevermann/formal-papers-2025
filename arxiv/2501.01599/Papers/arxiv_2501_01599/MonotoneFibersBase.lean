module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.Defs
public import Papers.arxiv_2501_01599.CycleStepHelpers
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Base: Wind-0 Isomorphism and Selection-Function Bijection

This helper module for `MonotoneFibers.lean` proves:
- `dvd_homIncrease` (`n ∣ homIncrease φ`), `constHom`, `monZeroSubgraph`, and
  `fact_3_1_mon_zero_iso` (`main.tex:502-509`),
- `homOfSelection` / `selectionOfHom` bijection between wind-`w` (`w ≥ 1`) increasing
  homomorphisms with `φ 0 = i` and `SelectionSubword x y w i`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Divisibility of `homIncrease` and `Fact 3.1`: `Mon_0(C, D) ≃g D` -/

/-- For any homomorphism `φ : reflexiveCycle m x → reflexiveCycle n y` with `3 ≤ n`, `n` divides
`homIncrease φ`. -/
theorem dvd_homIncrease {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    (n : ℤ) ∣ homIncrease φ := by
  have hsum_zmod : (homIncrease φ : ZMod n) = 0 := by
    have hcast_sum : (homIncrease φ : ZMod n) =
        ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
      rw [homIncrease_def, Int.cast_sum]
    have hterm : ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) =
        ∑ i : ZMod m, (φ (i + 1) - φ i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs := cycleStepSign_hom_step hn φ k
      calc (cycleStepSign (φ k) (φ (k + 1)) : ZMod n)
          = (φ k + (cycleStepSign (φ k) (φ (k + 1)) : ZMod n)) - φ k := by ring
        _ = φ (k + 1) - φ k := by rw [← hs]
    have hshift : ∑ k : ZMod m, φ (k + 1) = ∑ k : ZMod m, φ k :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ
    rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mp hsum_zmod

/-- If `3 ≤ n` and `homWind φ = w`, then `homIncrease φ = w * n`. -/
theorem homIncrease_eq_homWind_mul {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homIncrease φ = homWind φ * (n : ℤ) := by
  obtain ⟨q, hq⟩ := dvd_homIncrease hn φ
  have hq' : homWind φ = q := by
    rw [homWind_def, hq]
    exact Int.mul_ediv_cancel_left q (by omega)
  rw [hq', hq, mul_comm]

/-- Constant homomorphism mapping every vertex of `reflexiveCycle m x` to `d : ZMod n`. -/
def constHom {m n : ℕ} (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (d : ZMod n) : (reflexiveCycle m x).Hom (reflexiveCycle n y) where
  toFun _ := d
  map_rel' _ := reflexiveCycle_isReflexive n y d

@[simp] theorem constHom_apply {m n : ℕ} (x : ZMod m → OrientationSym)
    (y : ZMod n → OrientationSym) (d : ZMod n) (u : ZMod m) :
    constHom x y d u = d := rfl

theorem homIncrease_constHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (d : ZMod n) :
    homIncrease (constHom x y d) = 0 := by
  rw [homIncrease_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [cycleStepSign_self hn]

theorem homWind_constHom {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (d : ZMod n) :
    homWind (constHom x y d) = 0 := by
  rw [homWind_def, homIncrease_constHom hn]; simp

/-- A wind-`0` homomorphism with no decreasing edges is constant. -/
theorem eq_constHom_of_homWind_zero_no_dec {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hw : homWind φ = 0) (hnd : ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) ≠ -1) :
    φ = constHom x y (φ 0) := by
  have hinc0 : homIncrease φ = 0 := by
    rw [homIncrease_eq_homWind_mul hn φ, hw, zero_mul]
  have hnonneg : ∀ k : ZMod m, 0 ≤ cycleStepSign (φ k) (φ (k + 1)) := by
    intro k
    rcases cycleStepSign_hom_mem hn φ k with h | h | h
    · omega
    · omega
    · exact absurd h (hnd k)
  have hall0 : ∀ k : ZMod m, cycleStepSign (φ k) (φ (k + 1)) = 0 := by
    intro k
    have hle := Finset.single_le_sum (fun t _ ↦ hnonneg t) (Finset.mem_univ k)
    change cycleStepSign (φ k) (φ (k + 1)) ≤ homIncrease φ at hle
    have hk0 := hnonneg k
    omega
  have heq_next : ∀ k : ZMod m, φ (k + 1) = φ k :=
    fun k ↦ eq_of_cycleStepSign_eq_zero hn φ k (hall0 k)
  have hconst0 : ∀ k : ℕ, φ (k : ZMod m) = φ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => push_cast; rw [heq_next _, ihk]
  ext i
  have hi := hconst0 i.val
  rwa [ZMod.natCast_zmod_val] at hi

/-- Induced subgraph `Mon_0(C, D)` of wind-`0` monotone (non-decreasing / constant) homomorphisms
(`main.tex:502-509`). -/
def monZeroSubgraph {m n : ℕ} [NeZero m]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) :
    Digraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) //
      homWind φ = 0 ∧ ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) ≠ -1} :=
  (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).induce
    {φ | homWind φ = 0 ∧ ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) ≠ -1}

/-- **Fact 3.1 (`main.tex:502-509`)**: `Mon_0(C, D)` is isomorphic (`Digraph.Iso`) to
`reflexiveCycle n y`. -/
def fact_3_1_mon_zero_iso {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) :
    (monZeroSubgraph x y).Iso (reflexiveCycle n y) where
  toFun φ := φ.1 0
  invFun d :=
    ⟨constHom x y d, homWind_constHom hn x y d, fun _ ↦ by simp [cycleStepSign_self hn]⟩
  left_inv φ := Subtype.ext (eq_constHom_of_homWind_zero_no_dec hn φ.1 φ.2.1 φ.2.2).symm
  right_inv _ := rfl
  map_rel_iff' {φ₁ φ₂} := by
    dsimp
    rw [monZeroSubgraph, Digraph.induce_adj]
    constructor
    · intro hadj u v _
      have h1 := eq_constHom_of_homWind_zero_no_dec hn φ₁.1 φ₁.2.1 φ₁.2.2
      have h2 := eq_constHom_of_homWind_zero_no_dec hn φ₂.1 φ₂.2.1 φ₂.2.2
      rw [h1, h2]
      exact hadj
    · intro hadj
      exact hadj (reflexiveCycle_isReflexive m x 0)

/-! ### Selection-Function ↔ Increasing Homomorphism Bijection (`w ≥ 1`) -/

private theorem leStar_edge_compat {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (u : ZMod m) (d : ZMod n) (hle : (y d).leStar (x u)) :
    ((reflexiveCycle m x).Adj u (u + 1) → (reflexiveCycle n y).Adj d (d + 1)) ∧
    ((reflexiveCycle m x).Adj (u + 1) u → (reflexiveCycle n y).Adj (d + 1) d) := by
  rcases hle with heq | hsym
  · constructor
    · intro h
      have hx := (reflexiveCycle_adj_succ_iff hm x u).mp h
      exact (reflexiveCycle_adj_succ_iff hn y d).mpr (by rw [heq]; exact hx)
    · intro h
      have hx := (reflexiveCycle_adj_pred_iff hm x u).mp h
      exact (reflexiveCycle_adj_pred_iff hn y d).mpr (by rw [heq]; exact hx)
  · constructor <;> intro _
    · exact (reflexiveCycle_adj_succ_iff hn y d).mpr (by rw [hsym]; decide)
    · exact (reflexiveCycle_adj_pred_iff hn y d).mpr (by rw [hsym]; decide)

theorem edge_leStar_of_inc_step {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (u : ZMod m) (hinc : φ (u + 1) = φ u + 1) :
    (y (φ u)).leStar (x u) := by
  cases hy : y (φ u) with
  | sym => exact .inr rfl
  | fwd =>
    refine .inl (Eq.symm ?_)
    have hnbwd : ¬ (reflexiveCycle n y).Adj (φ u + 1) (φ u) := by
      rw [reflexiveCycle_adj_pred_iff hn y (φ u), hy]; decide
    have hc : ¬ (reflexiveCycle m x).Adj (u + 1) u := fun h ↦
      hnbwd (by have := φ.map_rel h; rwa [hinc] at this)
    rw [reflexiveCycle_adj_pred_iff hm x u] at hc
    push Not at hc; exact hc
  | bwd =>
    refine .inl (Eq.symm ?_)
    have hnfwd : ¬ (reflexiveCycle n y).Adj (φ u) (φ u + 1) := by
      rw [reflexiveCycle_adj_succ_iff hn y (φ u), hy]; decide
    have hc : ¬ (reflexiveCycle m x).Adj u (u + 1) := fun h ↦
      hnfwd (by have := φ.map_rel h; rwa [hinc] at this)
    rw [reflexiveCycle_adj_succ_iff hm x u] at hc
    push Not at hc; exact hc

theorem filter_lt_card_eq_of_eq {N m : ℕ} (α : Fin N ↪o Fin m) (t₀ : Fin N) :
    (Finset.univ.filter fun t : Fin N ↦ (α t).val < (α t₀).val).card = t₀.val := by
  have heq : (Finset.univ.filter fun t : Fin N ↦ (α t).val < (α t₀).val) =
      Finset.univ.filter fun t : Fin N ↦ t < t₀ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change α t < α t₀ ↔ t < t₀
    exact α.strictMono.lt_iff_lt
  rw [heq]
  have heq2 : (Finset.univ.filter fun t : Fin N ↦ t < t₀) =
      (Finset.range t₀.val).attach.image fun k ↦ ⟨k.1, by
        have hk := Finset.mem_range.mp k.2; omega⟩ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    constructor
    · intro ht
      exact ⟨t.val, Finset.mem_range.mpr ht, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact Finset.mem_range.mp ha
  rw [heq2, Finset.card_image_of_injective _ (fun a b h ↦ by
    ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]

theorem filter_lt_succ_of_mem {N m : ℕ} (α : Fin N ↪o Fin m)
    {k : ℕ} (_hk : k + 1 < m) (t₀ : Fin N) (ht₀ : (α t₀).val = k) :
    (Finset.univ.filter fun t : Fin N ↦ (α t).val < k + 1).card =
      (Finset.univ.filter fun t : Fin N ↦ (α t).val < k).card + 1 := by
  have heq : (Finset.univ.filter fun t : Fin N ↦ (α t).val < k + 1) =
      insert t₀ (Finset.univ.filter fun t : Fin N ↦ (α t).val < k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · exact .inr h
      · exact .inl (α.injective (Fin.ext (h.trans ht₀.symm)))
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : t₀ ∉ Finset.univ.filter (fun t : Fin N ↦ (α t).val < k) := by
    simp [ht₀]
  rw [heq, Finset.card_insert_of_notMem hnot]

theorem filter_lt_succ_of_not_mem {N m : ℕ} (α : Fin N ↪o Fin m) (k : ℕ)
    (hnot : ∀ t : Fin N, (α t).val ≠ k) :
    (Finset.univ.filter fun t : Fin N ↦ (α t).val < k + 1).card =
      (Finset.univ.filter fun t : Fin N ↦ (α t).val < k).card := by
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := hnot t
  omega

/-- Canonical wind-`w` (`w ≥ 1`) increasing homomorphism constructed from a selection function
`α : SelectionSubword x y w i`. -/
def homOfSelection {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (α : SelectionSubword x y w i) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) where
  toFun u := i + ((Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < u.val).card : ZMod n)
  map_rel' {u v} huv := by
    let f : ZMod m → ZMod n := fun z ↦
      i + ((Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < z.val).card : ZMod n)
    have hadj_step : ∀ a : ZMod m,
        ((reflexiveCycle m x).Adj a (a + 1) → (reflexiveCycle n y).Adj (f a) (f (a + 1))) ∧
        ((reflexiveCycle m x).Adj (a + 1) a → (reflexiveCycle n y).Adj (f (a + 1)) (f a)) := by
      intro a
      by_cases ha1 : a.val + 1 < m
      · have hval1 : (a + 1).val = a.val + 1 := by
          have h1 : a + 1 = ((a.val + 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt ha1]
        by_cases hex : ∃ t₀ : Fin (w * n), (α.1 t₀).val = a.val
        · obtain ⟨t₀, ht₀⟩ := hex
          have hc0 : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < a.val).card =
              t₀.val := by
            simpa [ht₀] using filter_lt_card_eq_of_eq α.1 t₀
          have hc1 : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < a.val + 1).card =
              t₀.val + 1 := by
            rw [filter_lt_succ_of_mem α.1 ha1 t₀ ht₀, hc0]
          have hfa : f a = i + (t₀.val : ZMod n) := by simp [f, hc0]
          have hfa1 : f (a + 1) = f a + 1 := by
            simp only [f, hval1, hc1, hfa]
            push_cast; ring
          have hle := α.2 t₀
          rw [repeatStr_apply, shiftStr_apply] at hle
          have hau : ((α.1 t₀).val : ZMod m) = a := by
            rw [ht₀, ZMod.natCast_zmod_val]
          rw [hau, ← hfa] at hle
          rw [hfa1]
          exact leStar_edge_compat hm hn a (f a) hle
        · push Not at hex
          have hceq : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < (a + 1).val).card =
              (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < a.val).card := by
            rw [hval1, filter_lt_succ_of_not_mem α.1 a.val hex]
          have heq : f (a + 1) = f a := by simp only [f, hceq]
          rw [heq]
          exact ⟨fun _ ↦ reflexiveCycle_isReflexive n y _, fun _ ↦ reflexiveCycle_isReflexive n y _⟩
      · have hm_pos : 0 < m := NeZero.pos m
        have ha_eq : a.val = m - 1 := by have := ZMod.val_lt a; omega
        have ha_add : a + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val a, ha_eq]
          have hm1 : (m - 1) + 1 = m := by omega
          calc ((m - 1 : ℕ) : ZMod m) + 1 = ((m - 1 + 1 : ℕ) : ZMod m) := by push_cast; ring
            _ = (m : ZMod m) := by rw [hm1]
            _ = 0 := ZMod.natCast_self m
        have hf0 : f 0 = i := by simp [f]
        have hwn_pos : 0 < w * n := by have := NeZero.pos n; nlinarith
        by_cases hex : ∃ t₀ : Fin (w * n), (α.1 t₀).val = m - 1
        · obtain ⟨t₀, ht₀⟩ := hex
          have ht₀_last : t₀.val = w * n - 1 := by
            by_contra hne
            have hlt_v : t₀.val < w * n - 1 := Nat.lt_of_le_of_ne (by omega) hne
            have hlt : t₀ < ⟨w * n - 1, by omega⟩ := Fin.lt_def.mpr hlt_v
            have hmono : (α.1 t₀).val < (α.1 ⟨w * n - 1, by omega⟩).val :=
              Fin.lt_def.mp (α.1.strictMono hlt)
            have hlt_m := (α.1 ⟨w * n - 1, by omega⟩).isLt
            rw [ht₀] at hmono
            omega
          have hc0 : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < a.val).card =
              w * n - 1 := by
            rw [ha_eq, ← ht₀, filter_lt_card_eq_of_eq α.1 t₀, ht₀_last]
          have hfa : f a = i + ((w * n - 1 : ℕ) : ZMod n) := by simp [f, hc0]
          have hfa1 : f (a + 1) = f a + 1 := by
            rw [ha_add, hf0, hfa]
            have hcast : ((w * n - 1 : ℕ) : ZMod n) + 1 = ((w * n : ℕ) : ZMod n) := by
              have hwn_eq : (w * n - 1) + 1 = w * n := by omega
              calc ((w * n - 1 : ℕ) : ZMod n) + 1 = ((w * n - 1 + 1 : ℕ) : ZMod n) := by
                    push_cast; ring
                _ = ((w * n : ℕ) : ZMod n) := by rw [hwn_eq]
            have hzero : ((w * n : ℕ) : ZMod n) = 0 := by simp
            rw [add_assoc, hcast, hzero, add_zero]
          have hle := α.2 t₀
          rw [repeatStr_apply, shiftStr_apply, ht₀_last] at hle
          have hau : ((α.1 t₀).val : ZMod m) = a := by
            rw [ht₀, ← ha_eq, ZMod.natCast_zmod_val]
          have hd_eq : i + ((w * n - 1 : ℕ) : ZMod n) = f a := hfa.symm
          rw [hau, hd_eq] at hle
          rw [hfa1]
          exact leStar_edge_compat hm hn a (f a) hle
        · push Not at hex
          have hall : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < a.val) =
              Finset.univ := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hlt := (α.1 t).isLt
            have hne := hex t
            omega
          have hc0 : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < a.val).card =
              w * n := by
            rw [hall, Finset.card_univ, Fintype.card_fin]
          have hfa : f a = i := by
            simp only [f, hc0]
            have hzero : ((w * n : ℕ) : ZMod n) = 0 := by simp
            rw [hzero, add_zero]
          have heq : f (a + 1) = f a := by rw [ha_add, hf0, hfa]
          rw [heq]
          exact ⟨fun _ ↦ reflexiveCycle_isReflexive n y _, fun _ ↦ reflexiveCycle_isReflexive n y _⟩
    simp only [reflexiveCycle_adj] at huv
    rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
    · exact reflexiveCycle_isReflexive n y _
    · exact (hadj_step u).1 (by simp [reflexiveCycle_adj, h1])
    · exact (hadj_step v).2 (by simp [reflexiveCycle_adj, h2])

@[simp] theorem homOfSelection_apply {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (α : SelectionSubword x y w i) (u : ZMod m) :
    homOfSelection hm hn hw i α u =
      i + ((Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < u.val).card : ZMod n) := rfl

theorem homOfSelection_zero {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (α : SelectionSubword x y w i) :
    homOfSelection hm hn hw i α 0 = i := by
  simp [homOfSelection]

theorem homOfSelection_step_val {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ}
    (hw : 1 ≤ w) (i : ZMod n) (α : SelectionSubword x y w i) (k : Fin m) :
    cycleStepSign (homOfSelection hm hn hw i α (k.val : ZMod m))
        (homOfSelection hm hn hw i α ((k.val : ZMod m) + 1)) =
      if ∃ t : Fin (w * n), α.1 t = k then 1 else 0 := by
  let φ := homOfSelection hm hn hw i α
  have hku : (k.val : ZMod m).val = k.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  by_cases hk1 : k.val + 1 < m
  · have hku1 : ((k.val : ZMod m) + 1).val = k.val + 1 := by
      have : ((k.val : ZMod m) + 1) = ((k.val + 1 : ℕ) : ZMod m) := by push_cast; ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hk1]
    split_ifs with hex
    · obtain ⟨t₀, ht₀⟩ := hex
      have hsucc : φ ((k.val : ZMod m) + 1) = φ (k.val : ZMod m) + 1 := by
        simp only [φ, homOfSelection_apply, hku, hku1]
        rw [filter_lt_succ_of_mem α.1 hk1 t₀ (congrArg Fin.val ht₀)]
        push_cast; ring
      rw [hsucc, cycleStepSign_succ]
    · have hnot : ∀ t : Fin (w * n), (α.1 t).val ≠ k.val := fun t ht ↦ hex ⟨t, Fin.ext ht⟩
      have heq : φ ((k.val : ZMod m) + 1) = φ (k.val : ZMod m) := by
        simp only [φ, homOfSelection_apply, hku, hku1]
        rw [filter_lt_succ_of_not_mem α.1 k.val hnot]
      rw [heq, cycleStepSign_self hn]
  · have hk_eq : k.val = m - 1 := by omega
    have hm_pos : 0 < m := NeZero.pos m
    have hwn_pos : 0 < w * n := by have := NeZero.pos n; nlinarith
    have hk_add : ((k.val : ZMod m) + 1) = 0 := by
      rw [hk_eq]
      have hm1 : (m - 1) + 1 = m := by omega
      calc ((m - 1 : ℕ) : ZMod m) + 1 = ((m - 1 + 1 : ℕ) : ZMod m) := by push_cast; ring
        _ = (m : ZMod m) := by rw [hm1]
        _ = 0 := ZMod.natCast_self m
    split_ifs with hex
    · obtain ⟨t₀, ht₀⟩ := hex
      have ht₀_val : (α.1 t₀).val = m - 1 := by rw [ht₀, hk_eq]
      have ht₀_last : t₀.val = w * n - 1 := by
        by_contra hne
        have hlt : t₀ < ⟨w * n - 1, by omega⟩ := Fin.lt_def.mpr (by
          change t₀.val < w * n - 1; omega)
        have hmono : (α.1 t₀).val < (α.1 ⟨w * n - 1, by omega⟩).val :=
          Fin.lt_def.mp (α.1.strictMono hlt)
        have hlt_m := (α.1 ⟨w * n - 1, by omega⟩).isLt
        rw [ht₀_val] at hmono
        omega
      have hc0 : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k.val).card =
          w * n - 1 := by
        rw [hk_eq, ← ht₀_val, filter_lt_card_eq_of_eq α.1 t₀, ht₀_last]
      have hsucc : φ ((k.val : ZMod m) + 1) = φ (k.val : ZMod m) + 1 := by
        rw [hk_add, homOfSelection_zero]
        simp only [φ, homOfSelection_apply, hku, hc0]
        have hcast : ((w * n - 1 : ℕ) : ZMod n) + 1 = ((w * n : ℕ) : ZMod n) := by
          have hwn_eq : (w * n - 1) + 1 = w * n := by omega
          calc ((w * n - 1 : ℕ) : ZMod n) + 1 = ((w * n - 1 + 1 : ℕ) : ZMod n) := by
                push_cast; ring
            _ = ((w * n : ℕ) : ZMod n) := by rw [hwn_eq]
        have hzero : ((w * n : ℕ) : ZMod n) = 0 := by simp
        rw [add_assoc, hcast, hzero, add_zero]
      rw [hsucc, cycleStepSign_succ]
    · have hnot : ∀ t : Fin (w * n), (α.1 t).val ≠ m - 1 :=
        fun t ht ↦ hex ⟨t, Fin.ext (ht.trans hk_eq.symm)⟩
      have hall : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k.val) = Finset.univ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hlt := (α.1 t).isLt
        have hne := hnot t
        omega
      have heq : φ ((k.val : ZMod m) + 1) = φ (k.val : ZMod m) := by
        rw [hk_add, homOfSelection_zero]
        simp only [φ, homOfSelection_apply, hku, hall, Finset.card_univ, Fintype.card_fin]
        have hzero : ((w * n : ℕ) : ZMod n) = 0 := by simp
        rw [hzero, add_zero]
      rw [heq, cycleStepSign_self hn]

theorem homOfSelection_homIncrease {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (α : SelectionSubword x y w i) :
    homIncrease (homOfSelection hm hn hw i α) = ((w * n : ℕ) : ℤ) := by
  classical
  let φ := homOfSelection hm hn hw i α
  let e : Fin m ≃ ZMod m :=
    { toFun := fun k ↦ (k.val : ZMod m)
      invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun k ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  calc homIncrease φ
      = ∑ k : Fin m, cycleStepSign (φ (e k)) (φ (e k + 1)) := (e.sum_comp _).symm
    _ = ∑ k : Fin m, (if ∃ t : Fin (w * n), α.1 t = k then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact homOfSelection_step_val hm hn hw i α k
    _ = ((Finset.univ.filter fun k : Fin m ↦ ∃ t : Fin (w * n), α.1 t = k).card : ℤ) := by
        simp
    _ = ((Finset.univ.image α.1).card : ℤ) := by
        congr 2; ext k; simp
    _ = ((w * n : ℕ) : ℤ) := by
        rw [Finset.card_image_of_injective _ α.1.injective, Finset.card_univ, Fintype.card_fin]

theorem homOfSelection_homWind {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (α : SelectionSubword x y w i) :
    homWind (homOfSelection hm hn hw i α) = (w : ℤ) := by
  rw [homWind_def, homOfSelection_homIncrease hm hn hw i α]
  have hn0 : (n : ℤ) ≠ 0 := by omega
  push_cast
  exact Int.mul_ediv_cancel (w : ℤ) hn0

theorem homOfSelection_isIncreasingHom {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ}
    (hw : 1 ≤ w) (i : ZMod n) (α : SelectionSubword x y w i) :
    IsIncreasingHom (homOfSelection hm hn hw i α) := by
  classical
  constructor
  · intro u
    have hu : u = ((⟨u.val, ZMod.val_lt u⟩ : Fin m).val : ZMod m) := (ZMod.natCast_zmod_val u).symm
    rw [hu, homOfSelection_step_val hm hn hw i α ⟨u.val, ZMod.val_lt u⟩]
    split_ifs <;> simp
  · have hwn_pos : 0 < w * n := by have := NeZero.pos n; nlinarith
    let t₀ : Fin (w * n) := ⟨0, hwn_pos⟩
    refine ⟨((α.1 t₀).val : ZMod m), ?_⟩
    rw [homOfSelection_step_val hm hn hw i α (α.1 t₀)]
    simp

/-- Inverse bijection: extract a `SelectionSubword x y w i` from a wind-`w` (`w ≥ 1`) increasing
homomorphism `φ` with `φ 0 = i`. -/
noncomputable def selectionOfHom {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (_hw : 1 ≤ w)
    (i : ZMod n) (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hinc : IsIncreasingHom φ) (hwind : homWind φ = (w : ℤ)) (hzero : φ 0 = i) :
    SelectionSubword x y w i := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    cycleStepSign (φ (k.val : ZMod m)) (φ ((k.val : ZMod m) + 1)) = 1
  have hS_card : S.card = w * n := by
    let e : Fin m ≃ ZMod m :=
      { toFun := fun k ↦ (k.val : ZMod m)
        invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun k ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
        right_inv := fun z ↦ ZMod.natCast_zmod_val z }
    have hsum : homIncrease φ = (S.card : ℤ) := by
      calc homIncrease φ
          = ∑ k : Fin m, cycleStepSign (φ (e k)) (φ (e k + 1)) := (e.sum_comp _).symm
        _ = ∑ k : Fin m, (if k ∈ S then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rcases hinc.1 (e k) with h1 | h0
            · have hk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              simp [hk, h1]
            · have hk : k ∉ S := by
                intro hmem
                have h1 := (Finset.mem_filter.mp hmem).2
                change cycleStepSign (φ (e k)) (φ (e k + 1)) = 1 at h1
                omega
              simp [hk, h0]
        _ = (S.card : ℤ) := by simp
    have hinc_eq := homIncrease_eq_homWind_mul hn φ
    rw [hsum, hwind] at hinc_eq
    exact_mod_cast hinc_eq
  let α : Fin (w * n) ↪o Fin m := S.orderEmbOfFin hS_card
  have hφ_prefix : ∀ k : ℕ, k ≤ m →
      φ (k : ZMod m) = i + ((Finset.univ.filter fun t : Fin (w * n) ↦ (α t).val < k).card :
        ZMod n) := by
    intro k hk
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      have hk_lt : k < m := by omega
      have ih' := ih (by omega)
      have hcast : ((k + 1 : ℕ) : ZMod m) = (k : ZMod m) + 1 := by push_cast; ring
      let kf : Fin m := ⟨k, hk_lt⟩
      by_cases hmem : kf ∈ S
      · have hsign1 : cycleStepSign (φ (k : ZMod m)) (φ ((k : ZMod m) + 1)) = 1 :=
          (Finset.mem_filter.mp hmem).2
        have hstep1 : φ ((k + 1 : ℕ) : ZMod m) = φ (k : ZMod m) + 1 := by
          rw [hcast]; exact succ_of_cycleStepSign_eq_one hn φ (k : ZMod m) hsign1
        have hmem_rg : kf ∈ Set.range α :=
          (Finset.range_orderEmbOfFin S hS_card).symm ▸ hmem
        obtain ⟨t₀, ht₀⟩ := hmem_rg
        have hαk : (α t₀).val = k := congrArg Fin.val ht₀
        have heq_s : (Finset.univ.filter fun t : Fin (w * n) ↦ (α t).val < k + 1) =
            insert t₀ (Finset.univ.filter fun t : Fin (w * n) ↦ (α t).val < k) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
            · exact .inr h
            · exact .inl (α.injective (Fin.ext (h.trans hαk.symm)))
          · rintro (rfl | h) <;> omega
        have hnot_t0 : t₀ ∉ Finset.univ.filter (fun t : Fin (w * n) ↦ (α t).val < k) := by
          simp [hαk]
        rw [hstep1, ih', heq_s, Finset.card_insert_of_notMem hnot_t0]
        push_cast; ring
      · have hsign0 : cycleStepSign (φ (k : ZMod m)) (φ ((k : ZMod m) + 1)) = 0 := by
          rcases hinc.1 (k : ZMod m) with h1 | h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ kf, h1⟩) hmem
          · exact h0
        have hstep0 : φ ((k + 1 : ℕ) : ZMod m) = φ (k : ZMod m) := by
          rw [hcast]; exact eq_of_cycleStepSign_eq_zero hn φ (k : ZMod m) hsign0
        have hnot : ∀ t : Fin (w * n), (α t).val ≠ k := by
          intro t ht
          have hmem_t : α t ∈ S := S.orderEmbOfFin_mem hS_card t
          have heq : α t = kf := Fin.ext ht
          rw [heq] at hmem_t
          exact hmem hmem_t
        rw [hstep0, ih', filter_lt_succ_of_not_mem α k hnot]
  refine ⟨α, fun j ↦ ?_⟩
  have hαj_mem : α j ∈ S := S.orderEmbOfFin_mem hS_card j
  have hsign1 : cycleStepSign (φ ((α j).val : ZMod m)) (φ (((α j).val : ZMod m) + 1)) = 1 :=
    (Finset.mem_filter.mp hαj_mem).2
  have hstep1 : φ (((α j).val : ZMod m) + 1) = φ ((α j).val : ZMod m) + 1 :=
    succ_of_cycleStepSign_eq_one hn φ ((α j).val : ZMod m) hsign1
  have hval_j : φ ((α j).val : ZMod m) = i + (j.val : ZMod n) := by
    rw [hφ_prefix (α j).val (le_of_lt (α j).isLt), filter_lt_card_eq_of_eq α j]
  have hle := edge_leStar_of_inc_step hm hn φ ((α j).val : ZMod m) hstep1
  rwa [repeatStr_apply, shiftStr_apply, ← hval_j]

theorem homOfSelection_selectionOfHom {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ}
    (hw : 1 ≤ w) (i : ZMod n) (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hinc : IsIncreasingHom φ) (hwind : homWind φ = (w : ℤ)) (hzero : φ 0 = i) :
    homOfSelection hm hn hw i (selectionOfHom hm hn hw i φ hinc hwind hzero) = φ := by
  classical
  let α := (selectionOfHom hm hn hw i φ hinc hwind hzero).1
  have hS_step : ∀ k : Fin m,
      cycleStepSign (homOfSelection hm hn hw i (selectionOfHom hm hn hw i φ hinc hwind hzero)
        (k.val : ZMod m))
        (homOfSelection hm hn hw i (selectionOfHom hm hn hw i φ hinc hwind hzero)
          ((k.val : ZMod m) + 1)) =
      cycleStepSign (φ (k.val : ZMod m)) (φ ((k.val : ZMod m) + 1)) := by
    intro k
    rw [homOfSelection_step_val hm hn hw i (selectionOfHom hm hn hw i φ hinc hwind hzero) k]
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
      cycleStepSign (φ (j.val : ZMod m)) (φ ((j.val : ZMod m) + 1)) = 1
    have hrg : Set.range α = (S : Set (Fin m)) := by
      change Set.range (S.orderEmbOfFin _) = (S : Set (Fin m))
      exact Finset.range_orderEmbOfFin S _
    by_cases hmem : k ∈ S
    · have hex : ∃ t : Fin (w * n), α t = k := by
        have hk_rg : k ∈ Set.range α := by rw [hrg]; exact hmem
        exact hk_rg
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hex hn)]
      exact (Finset.mem_filter.mp hmem).2.symm
    · have hnot : ¬ ∃ t : Fin (w * n), α t = k := by
        intro hex
        have hk_rg : k ∈ Set.range α := hex
        rw [hrg] at hk_rg
        exact hmem hk_rg
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)]
      rcases hinc.1 (k.val : ZMod m) with h1 | h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩) hmem
      · exact h0.symm
  let ψ := homOfSelection hm hn hw i (selectionOfHom hm hn hw i φ hinc hwind hzero)
  have hrec : ∀ k : ℕ, k ≤ m → ψ (k : ZMod m) = φ (k : ZMod m) := by
    intro k hk
    induction k with
    | zero => simp [ψ, hzero]
    | succ k ih =>
      have hk_lt : k < m := by omega
      have hcast : ((k + 1 : ℕ) : ZMod m) = (k : ZMod m) + 1 := by push_cast; ring
      have ih' := ih (by omega)
      have hstep := hS_step ⟨k, hk_lt⟩
      change cycleStepSign (ψ (k : ZMod m)) (ψ ((k : ZMod m) + 1)) =
        cycleStepSign (φ (k : ZMod m)) (φ ((k : ZMod m) + 1)) at hstep
      have hψ1 := cycleStepSign_hom_step hn ψ (k : ZMod m)
      have hφ1 := cycleStepSign_hom_step hn φ (k : ZMod m)
      rw [hcast, hψ1, hφ1, hstep, ih']
  ext u
  have hu := hrec u.val (le_of_lt (ZMod.val_lt u))
  rwa [ZMod.natCast_zmod_val] at hu

theorem selectionOfHom_homOfSelection {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ}
    (hw : 1 ≤ w) (i : ZMod n) (α : SelectionSubword x y w i) :
    selectionOfHom hm hn hw i (homOfSelection hm hn hw i α)
      (homOfSelection_isIncreasingHom hm hn hw i α)
      (homOfSelection_homWind hm hn hw i α)
      (homOfSelection_zero hm hn hw i α) = α := by
  classical
  apply Subtype.ext
  apply RelEmbedding.ext
  intro t
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    cycleStepSign (homOfSelection hm hn hw i α (k.val : ZMod m))
      (homOfSelection hm hn hw i α ((k.val : ZMod m) + 1)) = 1
  have hS_eq : S = Finset.univ.image α.1 := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [homOfSelection_step_val hm hn hw i α k]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun h1 ↦ by simp at h1, fun hex ↦ absurd hex h⟩
  have hcard : S.card = w * n := by
    rw [hS_eq, Finset.card_image_of_injective _ α.1.injective, Finset.card_univ, Fintype.card_fin]
  change (S.orderEmbOfFin hcard) t = α.1 t
  have h_unique : S.orderEmbOfFin hcard = OrderEmbedding.ofStrictMono α.1 α.1.strictMono := by
    refine (Finset.orderEmbOfFin_unique' hcard ?_).symm
    intro k
    rw [hS_eq, Finset.mem_image]
    simp
  rw [h_unique]
  rfl

end Papers.arxiv_2501_01599

