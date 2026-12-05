module

public import Papers.arxiv_2508_16323.TorusRealization

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Endemic Schemes of Genus Two and Realizability Examples

Formalizes Section 3.2, Theorem `triples`(b), and Section 3.3 Examples 1–8 of
`arXiv:2508.16323v1`.

## Main declarations

- `hasTriangle_of_primitive_vectors`: any `N`-scheme realized by primitive integer vectors
  satisfies `(△)` (`HasTriangle`) without assuming nonzero entries.
- `not_torus_add_decomp_of_odd_dvd`: an all-odd `4`-scheme with `p`- and `q`-divisibility
  conditions (`p ∤ m₀₁`, `q ∤ m₂₃`) cannot be written as `m₁ + m₂` with both `m₁, m₂`
  torus-realizable.
- `endemicScheme4`, `realizableOnGenus_two_endemicScheme4`, `isGEndemic_two_endemicScheme4`,
  and `infinite_isGEndemic_two_four`: construction of infinitely many `2`-endemic `4`-schemes
  `(q; pq, pq; pq, pq, p)` (Theorem `triples`(b)).
- `ex1`, ..., `ex8`: the eight Section 3.3 examples with verified `AllNonzero`, `HasTriangle`,
  `HasSquare` / `¬ HasSquare`, exact `toz` values at `p = 2, 3, 5`, `HasCircledast`, and
  torus realizability / non-realizability under standard Lean axioms.

## Source correspondence

- `kesisen.tex` Section 3.2, Theorem `\label{triples}`(b), and
  Section 3.3.

## Formalization Notes

- In Section 3.2, the parity argument treats `E' ∈ {3, 4, 5}` without accounting for `E' = 1`
  (symmetric to `E'' = 5`) or vanishing entries in `(⊛₂)`; `not_torus_add_decomp_of_odd_dvd`
  proves the claim directly from realizing `0`-or-primitive vectors.
- In Section 3.3, Examples 4, 6, and 8 print `toz(m; 3)` as `1`, `1`, and `5` respectively,
  whereas the exact values are `2`, `2`, and `3`; Examples 7 and 8 are stated under the
  standing `(□)` assumption (`HasSquare`), which fails at `(0, 1, 2, 4)` (`pluckerQuad ≠ 0`),
  so neither is realizable on a torus.
-/

public section

open Matrix

namespace Papers.arxiv_2508_16323

/-! ### 1. Primitive-Vector Divisibility and Parity Non-Decomposability -/

/-- If `v : Fin N → (Fin 2 → ℤ)` realizes `m : NScheme N` (`m i j = det(v i, v j)`) and `v a`
is primitive, then any integer dividing both `m a b` and `m a c` also divides `m b c`. -/
theorem dvd_of_isPrimitiveVec_det {N : ℕ} {m : NScheme N}
    (v : Fin N → (Fin 2 → ℤ))
    (hdet : ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j)
    {a b c : Fin N} (ha : IsPrimitiveVec (v a))
    {k : ℤ} (hab : k ∣ m a b) (hac : k ∣ m a c) : k ∣ m b c := by
  have hall : ∀ x y : Fin N, v x 0 * v y 1 - v x 1 * v y 0 = m x y := fun x y ↦ by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hdet x y hxy
    · simp only [m.diag]; ring
    · rw [m.skew y x, ← hdet y x hyx]; ring
  rw [isPrimitiveVec_def] at ha
  obtain ⟨w, hw⟩ := ha
  have hw' : v a 0 * w 0 + v a 1 * w 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hw
  have hid : m b c =
      -(w 0 * v c 0 + w 1 * v c 1) * m a b + (w 0 * v b 0 + w 1 * v b 1) * m a c := by
    rw [← hall b c, ← hall a b, ← hall a c]
    linear_combination -(v b 0 * v c 1 - v b 1 * v c 0) * hw'
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hab _) (dvd_mul_of_dvd_right hac _)

/-- Any `N`-scheme realized by primitive vectors `v : Fin N → (Fin 2 → ℤ)` (without requiring
nonzero entries) satisfies `(△)` (`HasTriangle`). -/
theorem hasTriangle_of_primitive_vectors {N : ℕ} {m : NScheme N}
    (v : Fin N → (Fin 2 → ℤ)) (hv : ∀ i, IsPrimitiveVec (v i))
    (hdet : ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j) : HasTriangle m := by
  rw [hasTriangle_def]
  intro i j k _ _
  have h12_13 : Int.gcd (m i j) (m i k) ∣ Int.gcd (m i j) (m j k) :=
    Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (Int.gcd_dvd_left _ _)
      (dvd_of_isPrimitiveVec_det v hdet (hv i) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)))
  have h12_23 : Int.gcd (m i j) (m j k) ∣ Int.gcd (m i k) (m j k) := by
    have hd1 : (Int.gcd (m i j) (m j k) : ℤ) ∣ m j i := by
      rw [m.skew i j]
      exact dvd_neg.mpr (Int.gcd_dvd_left _ _)
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd
      (dvd_of_isPrimitiveVec_det v hdet (hv j) hd1 (Int.gcd_dvd_right _ _))
      (Int.gcd_dvd_right _ _))
  have h13_23 : Int.gcd (m i k) (m j k) ∣ Int.gcd (m i j) (m i k) := by
    have hd1 : (Int.gcd (m i k) (m j k) : ℤ) ∣ m k i := by
      rw [m.skew i k]
      exact dvd_neg.mpr (Int.gcd_dvd_left _ _)
    have hd2 : (Int.gcd (m i k) (m j k) : ℤ) ∣ m k j := by
      rw [m.skew j k]
      exact dvd_neg.mpr (Int.gcd_dvd_right _ _)
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd
      (dvd_of_isPrimitiveVec_det v hdet (hv k) hd1 hd2)
      (Int.gcd_dvd_left _ _))
  exact ⟨Nat.dvd_antisymm h12_13 (h12_23.trans h13_23),
    Nat.dvd_antisymm h12_23 (h13_23.trans h12_13)⟩

/-- Any `N`-scheme (`4 ≤ N`) whose upper-triangular entries are all odd violates `(□)`
(`HasSquare`). -/
theorem not_hasSquare_of_odd {N : ℕ} (hN : 4 ≤ N) {m : NScheme N}
    (hodd : ∀ i j : Fin N, i < j → Odd (m i j)) : ¬ HasSquare m := by
  intro hs
  rw [hasSquare_def] at hs
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let i3 : Fin N := ⟨3, by omega⟩
  have h01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
  have h12 : i1 < i2 := Fin.lt_def.mpr (by simp [i1, i2])
  have h23 : i2 < i3 := Fin.lt_def.mpr (by simp [i2, i3])
  have h02 : i0 < i2 := Fin.lt_def.mpr (by simp [i0, i2])
  have h13 : i1 < i3 := Fin.lt_def.mpr (by simp [i1, i3])
  have h03 : i0 < i3 := Fin.lt_def.mpr (by simp [i0, i3])
  have hpq := hs i0 i1 i2 i3 h01 h12 h23
  rw [pluckerQuad_def] at hpq
  have h1 : Odd (m i0 i1 * m i2 i3) := (hodd i0 i1 h01).mul (hodd i2 i3 h23)
  have h2 : Odd (m i0 i2 * m i1 i3) := (hodd i0 i2 h02).mul (hodd i1 i3 h13)
  have h3 : Odd (m i0 i3 * m i1 i2) := (hodd i0 i3 h03).mul (hodd i1 i2 h12)
  have hsum : Odd (m i0 i1 * m i2 i3 - m i0 i2 * m i1 i3 + m i0 i3 * m i1 i2) :=
    (h1.sub_odd h2).add_odd h3
  rw [hpq] at hsum
  exact Int.not_odd_zero hsum

/-- Any all-odd `N`-scheme with `4 ≤ N` is not torus-realizable. -/
theorem not_realizableOnTorus_of_odd {N : ℕ} (hN : 4 ≤ N) {m : NScheme N}
    (hodd : ∀ i j : Fin N, i < j → Odd (m i j)) : ¬ RealizableOnTorus m :=
  fun hm ↦ not_hasSquare_of_odd hN hodd hm.hasSquare

/-- Any all-odd `N`-scheme with `4 ≤ N` has `2 ≤ minGenus m`. -/
theorem two_le_minGenus_of_odd {N : ℕ} (hN : 4 ≤ N) {m : NScheme N}
    (hodd : ∀ i j : Fin N, i < j → Odd (m i j)) : 2 ≤ minGenus m := by
  by_contra hlt
  have hle : minGenus m ≤ 1 := by omega
  have hmem : RealizableOnGenus (minGenus m) m := by
    rw [minGenus_def]
    exact Nat.sInf_mem (realizableOnGenus_nonempty m)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0, realizableOnGenus_zero_iff] at hmem
    have h01 : Odd (m ⟨0, by omega⟩ ⟨1, by omega⟩) := hodd _ _ (Fin.lt_def.mpr (by simp))
    rw [hmem, NScheme.zero_apply] at h01
    exact Int.not_odd_zero h01
  · rw [h1, ← realizableOnTorus_def] at hmem
    exact not_realizableOnTorus_of_odd hN hodd hmem

private lemma nz_zmod2_det_eq_zero_iff :
    ∀ a b : {u : ZMod 2 × ZMod 2 // u ≠ (0, 0)},
      a.1.1 * b.1.2 - a.1.2 * b.1.1 = 0 ↔ a = b := by
  decide

private lemma zmod2_cast_nz_of_primitive {u : Fin 2 → ℤ} (hu : IsPrimitiveVec u) :
    ((u 0 : ZMod 2), (u 1 : ZMod 2)) ≠ (0, 0) := by
  rw [isPrimitiveVec_def] at hu
  obtain ⟨w, hw⟩ := hu
  have hw' : u 0 * w 0 + u 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hw
  intro hzero
  have h0 : (u 0 : ZMod 2) = 0 := congrArg Prod.fst hzero
  have h1 : (u 1 : ZMod 2) = 0 := congrArg Prod.snd hzero
  have hmod := congrArg (Int.cast (R := ZMod 2)) hw'
  push_cast at hmod
  rw [h0, h1, zero_mul, zero_mul, add_zero] at hmod
  exact zero_ne_one hmod

private lemma not_all_primitive_of_odd_sum {v₁ v₂ : Fin 4 → (Fin 2 → ℤ)}
    (hv₁ : ∀ i, IsPrimitiveVec (v₁ i)) (hv₂ : ∀ i, IsPrimitiveVec (v₂ i))
    (hodd : ∀ i j : Fin 4, i < j →
      Odd ((v₁ i 0 * v₁ j 1 - v₁ i 1 * v₁ j 0) + (v₂ i 0 * v₂ j 1 - v₂ i 1 * v₂ j 0))) :
    False := by
  let x : Fin 4 → {u : ZMod 2 × ZMod 2 // u ≠ (0, 0)} :=
    fun i ↦ ⟨((v₁ i 0 : ZMod 2), (v₁ i 1 : ZMod 2)), zmod2_cast_nz_of_primitive (hv₁ i)⟩
  let y : Fin 4 → {u : ZMod 2 × ZMod 2 // u ≠ (0, 0)} :=
    fun i ↦ ⟨((v₂ i 0 : ZMod 2), (v₂ i 1 : ZMod 2)), zmod2_cast_nz_of_primitive (hv₂ i)⟩
  have hne_iff : ∀ i j : Fin 4, i ≠ j → (x i = x j ↔ y i ≠ y j) := by
    have hlt : ∀ a b : Fin 4, a < b → (x a = x b ↔ y a ≠ y b) := by
      intro a b hab
      rcases hodd a b hab with ⟨t, ht⟩
      have hmod := congrArg (Int.cast (R := ZMod 2)) ht
      push_cast at hmod
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add] at hmod
      have hx : ((x a).1.1 * (x b).1.2 - (x a).1.2 * (x b).1.1 = 0) ↔ x a = x b :=
        nz_zmod2_det_eq_zero_iff (x a) (x b)
      have hy : ((y a).1.1 * (y b).1.2 - (y a).1.2 * (y b).1.1 = 0) ↔ y a = y b :=
        nz_zmod2_det_eq_zero_iff (y a) (y b)
      change (x a).1.1 * (x b).1.2 - (x a).1.2 * (x b).1.1 +
        ((y a).1.1 * (y b).1.2 - (y a).1.2 * (y b).1.1) = 1 at hmod
      have hsum : ∀ p q : ZMod 2, p + q = 1 → (p = 0 ↔ q ≠ 0) := by decide
      exact hx.symm.trans ((hsum _ _ hmod).trans (not_congr hy))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · simpa [eq_comm, ne_comm] using hlt j i h
  have hcard : Fintype.card {u : ZMod 2 × ZMod 2 // u ≠ (0, 0)} < Fintype.card (Fin 4) := by
    decide
  obtain ⟨i, j, hij, hxij⟩ := Fintype.exists_ne_map_eq_of_card_lt x hcard
  have hyij : y i ≠ y j := (hne_iff i j hij).mp hxij
  by_cases hall : ∀ k : Fin 4, x k = x i
  · have hy_inj : Function.Injective y := by
      intro a b hab
      by_contra hne
      have hxa : x a = x b := (hall a).trans (hall b).symm
      exact ((hne_iff a b hne).mp hxa) hab
    obtain ⟨a, b, hab, hyab⟩ := Fintype.exists_ne_map_eq_of_card_lt y hcard
    exact hab (hy_inj hyab)
  · push Not at hall
    obtain ⟨k, hxk⟩ := hall
    have hki : k ≠ i := fun h ↦ hxk (congrArg x h)
    have hkj : k ≠ j := fun h ↦ hxk ((congrArg x h).trans hxij.symm)
    have hxkj : x k ≠ x j := fun h ↦ hxk (h.trans hxij.symm)
    have hyki : y k = y i := by
      by_contra hne
      exact hxk ((hne_iff k i hki).mpr hne)
    have hykj : y k = y j := by
      by_contra hne
      exact hxkj ((hne_iff k j hkj).mpr hne)
    exact hyij (hyki.symm.trans hykj)

private lemma not_torus_add_decomp_aux {m m₁ m₂ : NScheme 4}
    (hodd : ∀ i j : Fin 4, i < j → Odd (m i j))
    {p q : ℤ}
    (hp01 : ¬ p ∣ m 0 1) (hp02 : p ∣ m 0 2) (hp12 : p ∣ m 1 2)
    (hp03 : p ∣ m 0 3) (hp13 : p ∣ m 1 3) (hp23 : p ∣ m 2 3)
    (hq01 : q ∣ m 0 1) (hq02 : q ∣ m 0 2) (hq12 : q ∣ m 1 2)
    (hq03 : q ∣ m 0 3) (hq13 : q ∣ m 1 3) (hq23 : ¬ q ∣ m 2 3)
    (heq : m = m₁ + m₂)
    {v₁ v₂ : Fin 4 → (Fin 2 → ℤ)}
    (hv₁ : ∀ i, v₁ i = 0 ∨ IsPrimitiveVec (v₁ i))
    (hdet₁ : ∀ i j, i < j → v₁ i 0 * v₁ j 1 - v₁ i 1 * v₁ j 0 = m₁ i j)
    (hv₂ : ∀ i, v₂ i = 0 ∨ IsPrimitiveVec (v₂ i))
    (hdet₂ : ∀ i j, i < j → v₂ i 0 * v₂ j 1 - v₂ i 1 * v₂ j 0 = m₂ i j)
    (hzero : ∃ i, v₁ i = 0) : False := by
  have hall₁ : ∀ a b : Fin 4, v₁ a 0 * v₁ b 1 - v₁ a 1 * v₁ b 0 = m₁ a b := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hdet₁ a b hab
    · simp only [m₁.diag]; ring
    · rw [m₁.skew b a, ← hdet₁ b a hba]; ring
  have hall₂ : ∀ a b : Fin 4, v₂ a 0 * v₂ b 1 - v₂ a 1 * v₂ b 0 = m₂ a b := fun a b ↦ by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hdet₂ a b hab
    · simp only [m₂.diag]; ring
    · rw [m₂.skew b a, ← hdet₂ b a hba]; ring
  have hsum : ∀ a b : Fin 4, m a b = m₁ a b + m₂ a b := fun a b ↦ by
    rw [heq, NScheme.add_apply]
  have hne0 : ∀ a b : Fin 4, a ≠ b → m a b ≠ 0 := fun a b hab ↦ by
    rcases lt_or_gt_of_ne hab with h | h
    · intro h0
      have ho := hodd a b h
      rw [h0] at ho
      exact Int.not_odd_zero ho
    · intro h0
      have ho := hodd b a h
      rw [m.skew a b, h0, neg_zero] at ho
      exact Int.not_odd_zero ho
  obtain ⟨i, hi⟩ := hzero
  have hmi : ∀ j : Fin 4, m₁ i j = 0 ∧ m₁ j i = 0 := fun j ↦ by
    have hij : m₁ i j = 0 := by rw [← hall₁ i j, hi]; simp
    exact ⟨hij, by rw [m₁.skew i j, hij, neg_zero]⟩
  have hv₂_prim : ∀ k : Fin 4, IsPrimitiveVec (v₂ k) := fun k ↦ by
    rcases hv₂ k with hk0 | hprim
    · exfalso
      by_cases hki : k = i
      · subst hki
        let j : Fin 4 := if k = 0 then 1 else 0
        have hne : k ≠ j := by fin_cases k <;> decide
        have hm2 : m₂ k j = 0 := by rw [← hall₂ k j, hk0]; simp
        exact hne0 k j hne (by rw [hsum k j, (hmi j).1, hm2, zero_add])
      · have hm2 : m₂ i k = 0 := by rw [← hall₂ i k, hk0]; simp
        exact hne0 i k (Ne.symm hki) (by rw [hsum i k, (hmi k).1, hm2, zero_add])
    · exact hprim
  have hm2_eq : ∀ j : Fin 4, m₂ i j = m i j ∧ m₂ j i = m j i := fun j ↦
    ⟨by have h := hsum i j; rw [(hmi j).1, zero_add] at h; exact h.symm,
     by have h := hsum j i; rw [(hmi j).2, zero_add] at h; exact h.symm⟩
  have hsub_dvd : ∀ {k : ℤ} {a b : Fin 4}, k ∣ m a b → k ∣ m₂ a b → k ∣ m₁ a b :=
    fun {k a b} h1 h2 ↦ by
      have heq1 : m₁ a b = m a b - m₂ a b := by linarith [hsum a b]
      rw [heq1]
      exact dvd_sub h1 h2
  have hadd_dvd : ∀ {k : ℤ} {a b : Fin 4}, k ∣ m₁ a b → k ∣ m₂ a b → k ∣ m a b :=
    fun {k a b} h1 h2 ↦ by rw [hsum a b]; exact dvd_add h1 h2
  fin_cases i <;> dsimp only at hi hmi hm2_eq
  · have hm01 : m₂ 0 1 = m 0 1 := (hm2_eq 1).1
    have hm02 : m₂ 0 2 = m 0 2 := (hm2_eq 2).1
    have hm03 : m₂ 0 3 = m 0 3 := (hm2_eq 3).1
    have hq01' : q ∣ m₂ 0 1 := hm01.symm ▸ hq01
    have hq02' : q ∣ m₂ 0 2 := hm02.symm ▸ hq02
    have hq03' : q ∣ m₂ 0 3 := hm03.symm ▸ hq03
    have hq12' : q ∣ m₂ 1 2 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 0) hq01' hq02'
    have hq13' : q ∣ m₂ 1 3 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 0) hq01' hq03'
    have hq23' : q ∣ m₂ 2 3 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 0) hq02' hq03'
    rcases hv₁ 1 with h10 | h1p
    · have hp12' : p ∣ m₂ 2 1 := by
        have hm1 : m₁ 1 2 = 0 := by rw [← hall₁ 1 2, h10]; simp
        have heq12 : m₂ 1 2 = m 1 2 := by linarith [hsum 1 2, hm1]
        rw [m₂.skew 1 2, heq12]
        exact dvd_neg.mpr hp12
      have hp02' : p ∣ m₂ 2 0 := by
        rw [m₂.skew 0 2, hm02]
        exact dvd_neg.mpr hp02
      have hp01' : p ∣ m₂ 0 1 := by
        rw [m₂.skew 1 0]
        exact dvd_neg.mpr (dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 2) hp12' hp02')
      exact hp01 (hm01 ▸ hp01')
    · exact hq23 (hadd_dvd (dvd_of_isPrimitiveVec_det v₁ hdet₁ h1p
        (hsub_dvd hq12 hq12') (hsub_dvd hq13 hq13')) hq23')
  · have hm10 : m₂ 1 0 = m 1 0 := (hm2_eq 0).1
    have hm12 : m₂ 1 2 = m 1 2 := (hm2_eq 2).1
    have hm13 : m₂ 1 3 = m 1 3 := (hm2_eq 3).1
    have hq10' : q ∣ m₂ 1 0 := by rw [hm10, m.skew 0 1]; exact dvd_neg.mpr hq01
    have hq12' : q ∣ m₂ 1 2 := hm12.symm ▸ hq12
    have hq13' : q ∣ m₂ 1 3 := hm13.symm ▸ hq13
    have hq02' : q ∣ m₂ 0 2 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 1) hq10' hq12'
    have hq03' : q ∣ m₂ 0 3 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 1) hq10' hq13'
    have hq23' : q ∣ m₂ 2 3 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 1) hq12' hq13'
    rcases hv₁ 0 with h00 | h0p
    · have hp02' : p ∣ m₂ 2 0 := by
        have hm1 : m₁ 0 2 = 0 := by rw [← hall₁ 0 2, h00]; simp
        have heq02 : m₂ 0 2 = m 0 2 := by linarith [hsum 0 2, hm1]
        rw [m₂.skew 0 2, heq02]
        exact dvd_neg.mpr hp02
      have hp12' : p ∣ m₂ 2 1 := by
        rw [m₂.skew 1 2, hm12]
        exact dvd_neg.mpr hp12
      have hp01' : p ∣ m₂ 0 1 := by
        rw [m₂.skew 1 0]
        exact dvd_neg.mpr (dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 2) hp12' hp02')
      have hm01 : m₂ 0 1 = m 0 1 := (hm2_eq 0).2
      exact hp01 (hm01 ▸ hp01')
    · exact hq23 (hadd_dvd (dvd_of_isPrimitiveVec_det v₁ hdet₁ h0p
        (hsub_dvd hq02 hq02') (hsub_dvd hq03 hq03')) hq23')
  · have hm20 : m₂ 2 0 = m 2 0 := (hm2_eq 0).1
    have hm21 : m₂ 2 1 = m 2 1 := (hm2_eq 1).1
    have hm23 : m₂ 2 3 = m 2 3 := (hm2_eq 3).1
    have hp20' : p ∣ m₂ 2 0 := by rw [hm20, m.skew 0 2]; exact dvd_neg.mpr hp02
    have hp21' : p ∣ m₂ 2 1 := by rw [hm21, m.skew 1 2]; exact dvd_neg.mpr hp12
    have hp23' : p ∣ m₂ 2 3 := hm23.symm ▸ hp23
    have hp01' : p ∣ m₂ 0 1 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 2) hp20' hp21'
    have hp03' : p ∣ m₂ 0 3 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 2) hp20' hp23'
    have hp13' : p ∣ m₂ 1 3 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 2) hp21' hp23'
    rcases hv₁ 3 with h30 | h3p
    · have hq03' : q ∣ m₂ 0 3 := by
        have hm1 : m₁ 0 3 = 0 := by rw [← hall₁ 0 3, h30]; simp
        have heq03 : m₂ 0 3 = m 0 3 := by linarith [hsum 0 3, hm1]
        rw [heq03]; exact hq03
      have hm02' : m₂ 0 2 = m 0 2 := (hm2_eq 0).2
      have hq02' : q ∣ m₂ 0 2 := hm02'.symm ▸ hq02
      exact hq23 (hm23 ▸ dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 0) hq02' hq03')
    · have hp30 : p ∣ m₁ 3 0 := by
        rw [m₁.skew 0 3]; exact dvd_neg.mpr (hsub_dvd hp03 hp03')
      have hp31 : p ∣ m₁ 3 1 := by
        rw [m₁.skew 1 3]; exact dvd_neg.mpr (hsub_dvd hp13 hp13')
      exact hp01 (hadd_dvd (dvd_of_isPrimitiveVec_det v₁ hdet₁ h3p hp30 hp31) hp01')
  · have hm30 : m₂ 3 0 = m 3 0 := (hm2_eq 0).1
    have hm31 : m₂ 3 1 = m 3 1 := (hm2_eq 1).1
    have hm32 : m₂ 3 2 = m 3 2 := (hm2_eq 2).1
    have hp30' : p ∣ m₂ 3 0 := by rw [hm30, m.skew 0 3]; exact dvd_neg.mpr hp03
    have hp31' : p ∣ m₂ 3 1 := by rw [hm31, m.skew 1 3]; exact dvd_neg.mpr hp13
    have hp32' : p ∣ m₂ 3 2 := by rw [hm32, m.skew 2 3]; exact dvd_neg.mpr hp23
    have hp01' : p ∣ m₂ 0 1 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 3) hp30' hp31'
    have hp02' : p ∣ m₂ 0 2 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 3) hp30' hp32'
    have hp12' : p ∣ m₂ 1 2 := dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 3) hp31' hp32'
    rcases hv₁ 2 with h20 | h2p
    · have hq02' : q ∣ m₂ 0 2 := by
        have hm1 : m₁ 0 2 = 0 := by rw [← hall₁ 0 2, h20]; simp
        have heq02 : m₂ 0 2 = m 0 2 := by linarith [hsum 0 2, hm1]
        rw [heq02]; exact hq02
      have hm03' : m₂ 0 3 = m 0 3 := (hm2_eq 0).2
      have hq03' : q ∣ m₂ 0 3 := hm03'.symm ▸ hq03
      have hm23' : m₂ 2 3 = m 2 3 := (hm2_eq 2).2
      exact hq23 (hm23' ▸ dvd_of_isPrimitiveVec_det v₂ hdet₂ (hv₂_prim 0) hq02' hq03')
    · have hp20 : p ∣ m₁ 2 0 := by
        rw [m₁.skew 0 2]; exact dvd_neg.mpr (hsub_dvd hp02 hp02')
      have hp21 : p ∣ m₁ 2 1 := by
        rw [m₁.skew 1 2]; exact dvd_neg.mpr (hsub_dvd hp12 hp12')
      exact hp01 (hadd_dvd (dvd_of_isPrimitiveVec_det v₁ hdet₁ h2p hp20 hp21) hp01')

/-- An all-odd `4`-scheme `m` admitting integers `p, q` dividing all entries except `p ∤ m₀₁`
and `q ∤ m₂₃` cannot decompose as `m = m₁ + m₂` with both `m₁, m₂` realizable on a torus. -/
theorem not_torus_add_decomp_of_odd_dvd {m : NScheme 4}
    (hodd : ∀ i j : Fin 4, i < j → Odd (m i j)) {p q : ℤ}
    (hp01 : ¬ p ∣ m 0 1) (hp02 : p ∣ m 0 2) (hp12 : p ∣ m 1 2)
    (hp03 : p ∣ m 0 3) (hp13 : p ∣ m 1 3) (hp23 : p ∣ m 2 3)
    (hq01 : q ∣ m 0 1) (hq02 : q ∣ m 0 2) (hq12 : q ∣ m 1 2)
    (hq03 : q ∣ m 0 3) (hq13 : q ∣ m 1 3) (hq23 : ¬ q ∣ m 2 3) :
    ¬ ∃ m₁ m₂ : NScheme 4, RealizableOnTorus m₁ ∧ RealizableOnTorus m₂ ∧ m = m₁ + m₂ := by
  rintro ⟨m₁, m₂, hm₁, hm₂, heq⟩
  obtain ⟨v₁, hv₁, hdet₁⟩ := exists_vectors_of_realizableOnTorus hm₁
  obtain ⟨v₂, hv₂, hdet₂⟩ := exists_vectors_of_realizableOnTorus hm₂
  by_cases h1 : ∀ i, IsPrimitiveVec (v₁ i)
  · by_cases h2 : ∀ i, IsPrimitiveVec (v₂ i)
    · refine not_all_primitive_of_odd_sum h1 h2 fun i j hij ↦ ?_
      rw [hdet₁ i j hij, hdet₂ i j hij, ← NScheme.add_apply, ← heq]
      exact hodd i j hij
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      have hzero : ∃ i, v₂ i = 0 := ⟨i, Or.resolve_right (hv₂ i) hi⟩
      exact not_torus_add_decomp_aux hodd hp01 hp02 hp12 hp03 hp13 hp23
        hq01 hq02 hq12 hq03 hq13 hq23 (heq.trans (add_comm m₁ m₂)) hv₂ hdet₂ hv₁ hdet₁ hzero
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have hzero : ∃ i, v₁ i = 0 := ⟨i, Or.resolve_right (hv₁ i) hi⟩
    exact not_torus_add_decomp_aux hodd hp01 hp02 hp12 hp03 hp13 hp23
      hq01 hq02 hq12 hq03 hq13 hq23 heq hv₁ hdet₁ hv₂ hdet₂ hzero

/-! ### 2. Infinitely Many `2`-Endemic `4`-Schemes (`Theorem triples`(b)) -/

/-- The `4`-scheme `(q; pq, pq; pq, pq, p)` constructed in Section 3.2. -/
def endemicScheme4 (p q : ℕ) : NScheme 4 :=
  NScheme.scheme4 (q : ℤ) ((p : ℤ) * q) ((p : ℤ) * q) ((p : ℤ) * q) ((p : ℤ) * q) (p : ℤ)

@[simp] theorem endemicScheme4_01 (p q : ℕ) : endemicScheme4 p q 0 1 = q := by
  simp [endemicScheme4]

@[simp] theorem endemicScheme4_02 (p q : ℕ) : endemicScheme4 p q 0 2 = (p : ℤ) * q := by
  simp [endemicScheme4]

@[simp] theorem endemicScheme4_12 (p q : ℕ) : endemicScheme4 p q 1 2 = (p : ℤ) * q := by
  simp [endemicScheme4]

@[simp] theorem endemicScheme4_03 (p q : ℕ) : endemicScheme4 p q 0 3 = (p : ℤ) * q := by
  simp [endemicScheme4]

@[simp] theorem endemicScheme4_13 (p q : ℕ) : endemicScheme4 p q 1 3 = (p : ℤ) * q := by
  simp [endemicScheme4]

@[simp] theorem endemicScheme4_23 (p q : ℕ) : endemicScheme4 p q 2 3 = p := by
  simp [endemicScheme4]

/-- For every `p, q : ℕ`, `endemicScheme4 p q` is realizable on a surface of genus `2`. -/
theorem realizableOnGenus_two_endemicScheme4 (p q : ℕ) :
    RealizableOnGenus 2 (endemicScheme4 p q) := by
  let v : Fin 4 → Fin (2 + 2) → ℤ :=
    ![ ![0, 1, 1, 0],
       ![(q : ℤ), 1, 1, 0],
       ![(p : ℤ) * q, 1, 0, 0],
       ![(p : ℤ) * q - p, 1, 0, -(p : ℤ)] ]
  refine realizableOnGenus_of_primitive_vectors (g := 2) (by decide) (endemicScheme4 p q) v
    (fun i ↦ isPrimitiveVec_of_eq_one 1 (by fin_cases i <;> rfl)) (fun i j hij ↦ ?_)
  rw [dotProduct_jFin_mulVec, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | simp [v, endemicScheme4]

/-- For distinct odd primes `p ≠ q`, `endemicScheme4 p q` is `2`-endemic. -/
theorem isGEndemic_two_endemicScheme4 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q) : IsGEndemic 2 (endemicScheme4 p q) := by
  have hp_odd : Odd (p : ℤ) := Int.odd_iff.mpr (by
    have h : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact_mod_cast h)
  have hq_odd : Odd (q : ℤ) := Int.odd_iff.mpr (by
    have h : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    exact_mod_cast h)
  have hodd : ∀ i j : Fin 4, i < j → Odd (endemicScheme4 p q i j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simpa [endemicScheme4] using hq_odd)
      | (simpa [endemicScheme4] using hp_odd.mul hq_odd)
      | (simpa [endemicScheme4] using hp_odd)
  have hmin2 : minGenus (endemicScheme4 p q) = 2 := le_antisymm
    (minGenus_le_of_realizableOnGenus (realizableOnGenus_two_endemicScheme4 p q))
    (two_le_minGenus_of_odd le_rfl hodd)
  have hp_ndvd_q : ¬ (p : ℤ) ∣ (q : ℤ) := by
    intro h
    have hnat : p ∣ q := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime hq).mp hnat with h1 | heq
    · exact hp.ne_one h1
    · exact hpq heq
  have hq_ndvd_p : ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro h
    have hnat : q ∣ p := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime hp).mp hnat with h1 | heq
    · exact hq.ne_one h1
    · exact hpq.symm heq
  rw [isGEndemic_def]
  refine ⟨le_rfl, hmin2, ?_⟩
  rintro ⟨g₁, g₂, hg₁, hg₂, hsum, m₁, m₂, hm₁, hm₂, heq⟩
  have hg₁_eq : g₁ = 1 := by omega
  have hg₂_eq : g₂ = 1 := by omega
  subst hg₁_eq; subst hg₂_eq
  rw [← realizableOnTorus_def] at hm₁ hm₂
  refine not_torus_add_decomp_of_odd_dvd hodd (p := (p : ℤ)) (q := (q : ℤ))
    (by simpa using hp_ndvd_q) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using hq_ndvd_p)
    ⟨m₁, m₂, hm₁, hm₂, heq⟩

/-- **Theorem `triples`(b)**: there are infinitely many `2`-endemic `4`-schemes. -/
theorem infinite_isGEndemic_two_four : Set.Infinite {m : NScheme 4 | IsGEndemic 2 m} := by
  let S : Set ℕ := {p : ℕ | p.Prime ∧ 3 < p}
  have hS : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (n + 1) 4)
    exact ⟨p, ⟨hp, by omega⟩, by omega⟩
  have hinj : Set.InjOn (fun p ↦ endemicScheme4 p 3) S := by
    intro p₁ _ p₂ _ heq
    have h23 := congrArg (fun m : NScheme 4 ↦ m 2 3) heq
    simp only [endemicScheme4_23] at h23
    exact Int.ofNat.inj h23
  have hsub : (fun p ↦ endemicScheme4 p 3) '' S ⊆ {m : NScheme 4 | IsGEndemic 2 m} := by
    rintro m ⟨p, ⟨hp, hp3⟩, rfl⟩
    exact isGEndemic_two_endemicScheme4 hp Nat.prime_three (by omega) (by decide) (by omega)
  exact (hS.image hinj).mono hsub

/-! ### 3. Section 3.3 Examples 1–8 (`toz` and Torus Realizability) -/

private lemma padicValInt_eq_of_dvd {p k : ℕ} (hp : 1 < p) {a : ℤ} (ha : a ≠ 0)
    (hdvd : (p : ℤ) ^ k ∣ a) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ a) :
    padicValInt p a = k := by
  have hne : p ≠ 1 := by omega
  have h1 : k ≤ padicValInt p a :=
    Or.resolve_left ((padicValInt_dvd_iff_of_ne_one hne k a).mp hdvd) ha
  have h2 : ¬ k + 1 ≤ padicValInt p a := fun h ↦
    hndvd ((padicValInt_dvd_iff_of_ne_one hne (k + 1) a).mpr (Or.inr h))
  omega

private lemma padicValNat_eq_of_dvd {p k n : ℕ} (hp : 1 < p) (hn : n ≠ 0)
    (hdvd : p ^ k ∣ n) (hndvd : ¬ p ^ (k + 1) ∣ n) :
    padicValNat p n = k := by
  have h := padicValInt_eq_of_dvd hp (Int.natCast_ne_zero.mpr hn)
    (by exact_mod_cast hdvd) (by exact_mod_cast hndvd)
  rwa [padicValInt.of_nat, ← Nat.padicValNat_def] at h

private lemma g123_eq_fin {N : ℕ} (m : NScheme N) (h3 : 3 ≤ N)
    (i0 i1 i2 : Fin N) (h0 : i0.val = 0) (h1 : i1.val = 1) (h2 : i2.val = 2) :
    g123 m = Int.gcd (m i0 i1) (m i0 i2) := by
  rw [g123_eq_of_le m h3, show (⟨0, by omega⟩ : Fin N) = i0 from Fin.ext h0.symm,
    show (⟨1, by omega⟩ : Fin N) = i1 from Fin.ext h1.symm,
    show (⟨2, by omega⟩ : Fin N) = i2 from Fin.ext h2.symm]

private lemma tozEntry_eq_zero {N : ℕ} (m : NScheme N) (p : ℕ) {j : Fin N} (hj : j.val = 0) :
    tozEntry m p j = 0 := by
  simp [tozEntry_def, hj]

private lemma tozEntry_eq_one {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m) {j : Fin N} (hj : j.val = 1) :
    tozEntry m p j = 1 := by
  simp [tozEntry_def, hc, hj]

private lemma tozEntry_eq_two {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m)
    {j : Fin N} (i0 i1 i2 : Fin N) (hj : j.val = 2)
    (h0 : i0.val = 0) (h1 : i1.val = 1) (h2 : i2.val = 2) :
    tozEntry m p j =
      if 0 < padicValInt p (m i0 i2) ∧
          padicValInt p (m i0 i2) = padicValInt p (m i1 i2) ∧
          padicValInt p (m i0 i2) = padicValInt p (m i0 i1)
      then 1 else 0 := by
  have h3 : 3 ≤ N := hc.2.1
  have e0 : (⟨0, by omega⟩ : Fin N) = i0 := Fin.ext h0.symm
  have e1 : (⟨1, by omega⟩ : Fin N) = i1 := Fin.ext h1.symm
  have e2 : (⟨2, by omega⟩ : Fin N) = i2 := Fin.ext h2.symm
  simp only [tozEntry_def, hc, and_self, dite_true, hj, OfNat.ofNat_ne_zero, ite_false,
    Nat.reduceEqDiff, ite_true, e0, e1, e2]

private lemma tozEntry_eq_ge_three {N : ℕ} (m : NScheme N) {p : ℕ}
    (hc : p.Prime ∧ 3 ≤ N ∧ 1 < g123 m ∧ p ∣ g123 m)
    {j : Fin N} (i0 i1 i2 : Fin N) (hj : 3 ≤ j.val)
    (h0 : i0.val = 0) (h1 : i1.val = 1) (h2 : i2.val = 2) :
    tozEntry m p j =
      if 0 < padicValInt p (m i0 j) ∧
          padicValInt p (m i0 j) = padicValInt p (m i1 j) ∧
          padicValInt p (m i0 j) = padicValInt p (m i2 j) ∧
          padicValInt p (m i0 j) ≤ nuL p m
      then (p : ℚ) ^ ((padicValInt p (m i0 j) : ℤ) - (nuL p m : ℤ))
      else 0 := by
  have h3 : 3 ≤ N := hc.2.1
  have hn0 : j.val ≠ 0 := by omega
  have hn1 : j.val ≠ 1 := by omega
  have hn2 : j.val ≠ 2 := by omega
  have e0 : (⟨0, by omega⟩ : Fin N) = i0 := Fin.ext h0.symm
  have e1 : (⟨1, by omega⟩ : Fin N) = i1 := Fin.ext h1.symm
  have e2 : (⟨2, by omega⟩ : Fin N) = i2 := Fin.ext h2.symm
  simp only [tozEntry_def, hc, and_self, dite_true, hn0, hn1, hn2, ite_false, e0, e1, e2]

private lemma exists_normalized_primitive_vectors_of_realizableOnTorus
    {N : ℕ} (hN : 2 ≤ N) {m : NScheme N} (hm : RealizableOnTorus m) (hnz : m.AllNonzero)
    (i0 : Fin N) (hi0 : i0.val = 0) :
    ∃ r : Fin N → ℤ,
      (∀ j : Fin N, 0 < j.val → Int.gcd (r j) (m i0 j) = 1) ∧
      ∀ i j : Fin N, 0 < i.val → i < j →
        r i * m i0 j - m i0 i * r j = m i j := by
  obtain ⟨v, hv, hdet⟩ := exists_primitive_vectors_of_realizableOnTorus hN hm hnz
  have hv0 := hv i0
  rw [isPrimitiveVec_def] at hv0
  obtain ⟨w, hw⟩ := hv0
  have hbez : v i0 0 * w 0 + v i0 1 * w 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hw
  let A : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' !![w 0, w 1; -v i0 1, v i0 0] <| by
    rw [Matrix.det_fin_two_of]
    rw [show w 0 * v i0 0 - w 1 * -v i0 1 = 1 by linarith]
    exact isUnit_one
  let v' : Fin N → Fin 2 → ℤ := fun i ↦ A.val *ᵥ v i
  have hA_coe : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![w 0, w 1; -v i0 1, v i0 0] := rfl
  have hv'0_0 : v' i0 0 = 1 := by
    change (A.val *ᵥ v i0) 0 = 1
    simp only [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hv'0_1 : v' i0 1 = 0 := by
    change (A.val *ᵥ v i0) 1 = 0
    simp only [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hdet' : ∀ a b : Fin N, a < b → v' a 0 * v' b 1 - v' a 1 * v' b 0 = m a b := by
    intro a b hab
    have ha0 : v' a 0 = w 0 * v a 0 + w 1 * v a 1 := by
      change (A.val *ᵥ v a) 0 = _
      simp [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have ha1 : v' a 1 = -v i0 1 * v a 0 + v i0 0 * v a 1 := by
      change (A.val *ᵥ v a) 1 = _
      simp [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hb0 : v' b 0 = w 0 * v b 0 + w 1 * v b 1 := by
      change (A.val *ᵥ v b) 0 = _
      simp [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hb1 : v' b 1 = -v i0 1 * v b 0 + v i0 0 * v b 1 := by
      change (A.val *ᵥ v b) 1 = _
      simp [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [ha0, ha1, hb0, hb1, ← hdet a b hab]
    linear_combination (v a 0 * v b 1 - v a 1 * v b 0) * hbez
  have hv'j1 : ∀ j : Fin N, 0 < j.val → v' j 1 = m i0 j := fun j hj ↦ by
    have hij : i0 < j := Fin.lt_def.mpr (hi0.symm ▸ hj)
    have hd := hdet' i0 j hij
    rw [hv'0_0, hv'0_1, one_mul, zero_mul, sub_zero] at hd
    exact hd
  refine ⟨fun i ↦ v' i 0, fun j hj ↦ ?_, fun i j hi hij ↦ ?_⟩
  · rw [← hv'j1 j hj, ← isPrimitiveVec_fin2_iff_gcd]
    exact (hv j).map_gl A
  · have hd := hdet' i j hij
    rwa [hv'j1 i hi, hv'j1 j (lt_trans hi hij)] at hd

private lemma nsmul_allNonzero {N c : ℕ} (hc : c ≠ 0) {m : NScheme N} (hm : m.AllNonzero) :
    (c • m).AllNonzero := by
  rw [NScheme.allNonzero_def] at hm ⊢
  intro i j hij
  rw [NScheme.nsmul_apply]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc) (hm hij)

private lemma nsmul_hasSquare {N c : ℕ} {m : NScheme N} (hs : HasSquare m) :
    HasSquare (c • m) := by
  rw [hasSquare_def] at hs ⊢
  intro i j k l hij hjk hkl
  have hpq := hs i j k l hij hjk hkl
  rw [pluckerQuad_def] at hpq ⊢
  simp only [NScheme.nsmul_apply]
  linear_combination ((c : ℤ) ^ 2) * hpq

private lemma nsmul_hasTriangle {N c : ℕ} {m : NScheme N} (ht : HasTriangle m) :
    HasTriangle (c • m) := by
  rw [hasTriangle_def] at ht ⊢
  intro i j k hij hjk
  obtain ⟨h1, h2⟩ := ht i j k hij hjk
  simp only [NScheme.nsmul_apply, Int.gcd_mul_left, h1, h2, and_self]

/-- Example 1 (`kesisen.tex` Section 3.3): the `4`-scheme `(1; 1, 1; 2, 1, -1)`. -/
def ex1 : NScheme 4 :=
  NScheme.scheme4 1 1 1 2 1 (-1)

theorem ex1_realizableOnTorus : RealizableOnTorus ex1 := by
  let v : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![1, 1], ![0, 1], ![1, 2] ]
  refine realizableOnTorus_of_vectors ex1 v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
  · fin_cases i
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact isPrimitiveVec_of_eq_one 1 rfl
    · exact isPrimitiveVec_of_eq_one 0 rfl
  · fin_cases i <;> fin_cases j <;> simp_all [v, ex1]

theorem ex1_allNonzero : ex1.AllNonzero := by
  rw [NScheme.allNonzero_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ex1]

theorem ex1_hasSquare : HasSquare ex1 := ex1_realizableOnTorus.hasSquare

theorem ex1_hasTriangle : HasTriangle ex1 := ex1_realizableOnTorus.hasTriangle ex1_allNonzero

theorem toz_ex1 (p : ℕ) : toz ex1 p = 0 := by
  apply toz_eq_zero_of_not
  rintro ⟨_, _, hgt, _⟩
  rw [g123_eq_fin ex1 (by decide) 0 1 2 rfl rfl rfl] at hgt
  simp [ex1] at hgt

theorem ex1_hasCircledast : HasCircledast ex1 := by
  rw [hasCircledast_def]
  intro p hp _
  rw [toz_ex1]
  exact_mod_cast hp.pos

/-- Example 2 (`kesisen.tex` Section 3.3): the `4`-scheme `3 • ex1 = (3; 3, 3; 6, 3, -3)`. -/
def ex2 : NScheme 4 :=
  3 • ex1

theorem ex2_allNonzero : ex2.AllNonzero := nsmul_allNonzero (by decide) ex1_allNonzero
theorem ex2_hasSquare : HasSquare ex2 := nsmul_hasSquare ex1_hasSquare
theorem ex2_hasTriangle : HasTriangle ex2 := nsmul_hasTriangle ex1_hasTriangle

theorem toz_ex2_two : toz ex2 2 = 0 := by
  apply toz_eq_zero_of_not
  rintro ⟨_, _, _, hdvd⟩
  rw [g123_eq_fin ex2 (by decide) 0 1 2 rfl rfl rfl] at hdvd
  simp [ex2, ex1] at hdvd

theorem toz_ex2_three : toz ex2 3 = 3 := by
  have hc : Nat.Prime 3 ∧ 3 ≤ 4 ∧ 1 < g123 ex2 ∧ 3 ∣ g123 ex2 := by
    refine ⟨Nat.prime_three, by decide, ?_, ?_⟩ <;>
    · rw [g123_eq_fin ex2 (by decide) 0 1 2 rfl rfl rfl]; simp [ex2, ex1]
  have hnu : nuL 3 ex2 = 1 := by
    rw [nuL_def, g123_eq_fin ex2 (by decide) 0 1 2 rfl rfl rfl]
    have hg : Int.gcd (ex2 0 1) (ex2 0 2) = 3 := by simp [ex2, ex1]
    rw [hg]
    exact padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hv3 : padicValInt 3 (3 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hv6 : padicValInt 3 (6 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hvn3 : padicValInt 3 (-3 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_def, Fin.sum_univ_four, tozEntry_eq_zero _ _ rfl, tozEntry_eq_one _ hc rfl,
    tozEntry_eq_two _ hc 0 1 2 rfl rfl rfl rfl,
    tozEntry_eq_ge_three _ hc 0 1 2 (by decide) rfl rfl rfl, hnu]
  simp only [ex2, NScheme.nsmul_apply, ex1, NScheme.scheme4_01, NScheme.scheme4_02,
    NScheme.scheme4_12, NScheme.scheme4_03, NScheme.scheme4_13, NScheme.scheme4_23]
  norm_num [hv3, hv6, hvn3]

theorem ex2_not_hasCircledast : ¬ HasCircledast ex2 := by
  intro h
  rw [hasCircledast_def] at h
  have h3 := h 3 Nat.prime_three (by decide)
  rw [toz_ex2_three] at h3
  norm_num at h3

theorem ex2_not_realizableOnTorus : ¬ RealizableOnTorus ex2 := by
  intro hm
  obtain ⟨r, hgcd, hdet⟩ := exists_normalized_primitive_vectors_of_realizableOnTorus
    (by decide) hm ex2_allNonzero 0 rfl
  have h12 := hdet 1 2 (by decide) (by decide)
  have h13 := hdet 1 3 (by decide) (by decide)
  simp only [ex2, NScheme.nsmul_apply, ex1, NScheme.scheme4_01, NScheme.scheme4_02,
    NScheme.scheme4_12, NScheme.scheme4_03, NScheme.scheme4_13] at h12 h13
  have hdvd : ∀ j : Fin 4, 0 < j.val → ¬ (3 : ℤ) ∣ r j := by
    intro j hj h3
    have hdiv : (3 : ℤ) ∣ ex2 0 j := by
      rw [ex2, NScheme.nsmul_apply]
      exact dvd_mul_right 3 _
    have h1 : (3 : ℤ) ∣ 1 := by
      rw [← Nat.cast_one, ← hgcd j hj]
      exact Int.dvd_coe_gcd h3 hdiv
    omega
  have hnd1 := hdvd 1 (by decide)
  have hnd2 := hdvd 2 (by decide)
  have hnd3 := hdvd 3 (by decide)
  have h2eq : r 2 = r 1 - 1 := by omega
  have h3eq : r 3 = 2 * r 1 - 1 := by omega
  rw [h2eq] at hnd2
  rw [h3eq] at hnd3
  have hmod : r 1 % 3 = 0 ∨ r 1 % 3 = 1 ∨ r 1 % 3 = 2 := by omega
  rcases hmod with h | h | h <;> omega

/-- Example 3 (`kesisen.tex` Section 3.3): the `4`-scheme `(9; 9, 9; 6, 3, -3)`. -/
def ex3 : NScheme 4 :=
  NScheme.scheme4 9 9 9 6 3 (-3)

theorem ex3_def : ex3 = NScheme.scheme4 9 9 9 6 3 (-3) := by rfl

theorem ex3_realizableOnTorus : RealizableOnTorus ex3 := by
  let v : Fin 4 → Fin 2 → ℤ := ![ ![1, 0], ![2, 9], ![1, 9], ![1, 6] ]
  refine realizableOnTorus_of_vectors ex3 v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
  · fin_cases i
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact (isPrimitiveVec_fin2_iff_gcd _).mpr (by decide)
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact isPrimitiveVec_of_eq_one 0 rfl
  · fin_cases i <;> fin_cases j <;> simp_all [v, ex3]

theorem ex3_allNonzero : ex3.AllNonzero := by
  rw [NScheme.allNonzero_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ex3]

theorem ex3_hasSquare : HasSquare ex3 := ex3_realizableOnTorus.hasSquare

theorem ex3_hasTriangle : HasTriangle ex3 := ex3_realizableOnTorus.hasTriangle ex3_allNonzero

theorem toz_ex3_two : toz ex3 2 = 0 := by
  apply toz_eq_zero_of_not
  rintro ⟨_, _, _, hdvd⟩
  rw [g123_eq_fin ex3 (by decide) 0 1 2 rfl rfl rfl] at hdvd
  simp [ex3] at hdvd

theorem toz_ex3_three : toz ex3 3 = 7 / 3 := by
  have hc : Nat.Prime 3 ∧ 3 ≤ 4 ∧ 1 < g123 ex3 ∧ 3 ∣ g123 ex3 := by
    refine ⟨Nat.prime_three, by decide, ?_, ?_⟩ <;>
    · rw [g123_eq_fin ex3 (by decide) 0 1 2 rfl rfl rfl]; simp [ex3]
  have hnu : nuL 3 ex3 = 2 := by
    rw [nuL_def, g123_eq_fin ex3 (by decide) 0 1 2 rfl rfl rfl]
    have hg : Int.gcd (ex3 0 1) (ex3 0 2) = 9 := by simp [ex3]
    rw [hg]
    exact padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hv9 : padicValInt 3 (9 : ℤ) = 2 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hv6 : padicValInt 3 (6 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hv3 : padicValInt 3 (3 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hvn3 : padicValInt 3 (-3 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_def, Fin.sum_univ_four, tozEntry_eq_zero _ _ rfl, tozEntry_eq_one _ hc rfl,
    tozEntry_eq_two _ hc 0 1 2 rfl rfl rfl rfl,
    tozEntry_eq_ge_three _ hc 0 1 2 (by decide) rfl rfl rfl, hnu]
  simp only [ex3, NScheme.scheme4_01, NScheme.scheme4_02, NScheme.scheme4_12,
    NScheme.scheme4_03, NScheme.scheme4_13, NScheme.scheme4_23]
  norm_num [hv9, hv6, hv3, hvn3]

theorem ex3_hasCircledast : HasCircledast ex3 := by
  rw [hasCircledast_def]
  intro p hp hlt
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · rw [toz_ex3_two]; norm_num
  · rw [toz_ex3_three]; norm_num

theorem ex3_hasCircledast3 : HasCircledast3 ex3 := by
  rw [hasCircledast3_def]
  intro i j k l hij hjk hkl ⟨h02, h12, h03, h13, h23⟩
  have hi : i = 0 := by ext; omega
  have hj : j = 1 := by ext; omega
  have hk : k = 2 := by ext; omega
  have hl : l = 3 := by ext; omega
  subst hi hj hk hl
  have hv9 : padicValInt 3 (9 : ℤ) = 2 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  have hv6 : padicValInt 3 (6 : ℤ) = 1 :=
    padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  simp only [ex3, NScheme.scheme4_01, NScheme.scheme4_03] at h03
  rw [hv9, hv6] at h03
  omega

private def upper6Table
    (a01 a02 a12 a03 a13 a23 a04 a14 a24 a34 a05 a15 a25 a35 a45 : ℤ)
    (i j : Fin 6) : ℤ :=
  match i.val, j.val with
  | 0, 1 => a01 | 0, 2 => a02 | 1, 2 => a12
  | 0, 3 => a03 | 1, 3 => a13 | 2, 3 => a23
  | 0, 4 => a04 | 1, 4 => a14 | 2, 4 => a24 | 3, 4 => a34
  | 0, 5 => a05 | 1, 5 => a15 | 2, 5 => a25 | 3, 5 => a35 | 4, 5 => a45
  | _, _ => 0

private def ex4Table : Fin 6 → Fin 6 → ℤ :=
  upper6Table 3 3 6 1 4 2 (-1) 2 4 2 1 1 (-1) (-1) (-1)

/-- Example 4 (`kesisen.tex` Section 3.3): `6`-scheme realizable on a torus with
`toz(ex4; 3) = 2`. -/
def ex4 : NScheme 6 :=
  NScheme.ofUpper fun i j _ ↦ ex4Table i j

private lemma ex4_lt {i j : Fin 6} (hij : i < j) : ex4 i j = ex4Table i j :=
  NScheme.ofUpper_apply_lt (fun i j _ ↦ ex4Table i j) hij

private lemma ex4_vals :
    ex4 0 1 = 3 ∧ ex4 0 2 = 3 ∧ ex4 1 2 = 6 ∧
    ex4 0 3 = 1 ∧ ex4 1 3 = 4 ∧ ex4 2 3 = 2 ∧
    ex4 0 4 = -1 ∧ ex4 1 4 = 2 ∧ ex4 2 4 = 4 ∧
    ex4 0 5 = 1 ∧ ex4 1 5 = 1 ∧ ex4 2 5 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ex4_lt (by decide)]; decide

theorem ex4_realizableOnTorus : RealizableOnTorus ex4 := by
  let v : Fin 6 → Fin 2 → ℤ :=
    ![ ![1, 0], ![1, 3], ![-1, 3], ![-1, 1], ![-1, -1], ![0, 1] ]
  refine realizableOnTorus_of_vectors ex4 v (fun i ↦ Or.inr ?_) (fun i j hij ↦ ?_)
  · fin_cases i
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact isPrimitiveVec_of_eq_one 0 rfl
    · exact isPrimitiveVec_of_eq_neg_one 0 rfl
    · exact isPrimitiveVec_of_eq_neg_one 0 rfl
    · exact isPrimitiveVec_of_eq_neg_one 0 rfl
    · exact isPrimitiveVec_of_eq_one 1 rfl
  · rw [ex4_lt hij]
    have hdet : ∀ a b : Fin 6, a < b → v a 0 * v b 1 - v a 1 * v b 0 = ex4Table a b := by
      decide
    exact hdet i j hij

theorem ex4_allNonzero : ex4.AllNonzero := by
  rw [NScheme.allNonzero_def]
  intro i j hij
  rw [ex4_lt hij]
  have h : ∀ a b : Fin 6, a < b → ex4Table a b ≠ 0 := by decide
  exact h i j hij

private lemma toz_six_zero {m : NScheme 6} {p : ℕ}
    (hndvd : ¬ p ∣ Int.gcd (m 0 1) (m 0 2)) : toz m p = 0 := by
  apply toz_eq_zero_of_not
  rintro ⟨_, _, _, hdvd⟩
  rw [g123_eq_fin m (by decide) 0 1 2 rfl rfl rfl] at hdvd
  exact hndvd hdvd

private lemma toz_six_eq {m : NScheme 6} {p G L : ℕ} (hp : p.Prime)
    (hg : Int.gcd (m 0 1) (m 0 2) = G) (h1 : 1 < G) (hdvd : p ∣ G)
    (hnu : padicValNat p G = L) :
    toz m p = 1 +
      (if 0 < padicValInt p (m 0 2) ∧ padicValInt p (m 0 2) = padicValInt p (m 1 2) ∧
          padicValInt p (m 0 2) = padicValInt p (m 0 1) then 1 else 0) +
      (if 0 < padicValInt p (m 0 3) ∧ padicValInt p (m 0 3) = padicValInt p (m 1 3) ∧
          padicValInt p (m 0 3) = padicValInt p (m 2 3) ∧ padicValInt p (m 0 3) ≤ L
        then (p : ℚ) ^ ((padicValInt p (m 0 3) : ℤ) - (L : ℤ)) else 0) +
      (if 0 < padicValInt p (m 0 4) ∧ padicValInt p (m 0 4) = padicValInt p (m 1 4) ∧
          padicValInt p (m 0 4) = padicValInt p (m 2 4) ∧ padicValInt p (m 0 4) ≤ L
        then (p : ℚ) ^ ((padicValInt p (m 0 4) : ℤ) - (L : ℤ)) else 0) +
      (if 0 < padicValInt p (m 0 5) ∧ padicValInt p (m 0 5) = padicValInt p (m 1 5) ∧
          padicValInt p (m 0 5) = padicValInt p (m 2 5) ∧ padicValInt p (m 0 5) ≤ L
        then (p : ℚ) ^ ((padicValInt p (m 0 5) : ℤ) - (L : ℤ)) else 0) := by
  have hg' : g123 m = Int.gcd (m 0 1) (m 0 2) := g123_eq_fin m (by decide) 0 1 2 rfl rfl rfl
  have hc : p.Prime ∧ 3 ≤ 6 ∧ 1 < g123 m ∧ p ∣ g123 m :=
    ⟨hp, by decide, hg' ▸ hg ▸ h1, hg' ▸ hg ▸ hdvd⟩
  have hnu' : nuL p m = L := by rw [nuL_def, hg', hg, hnu]
  rw [toz_def, Fin.sum_univ_six, tozEntry_eq_zero _ _ rfl, tozEntry_eq_one _ hc rfl,
    tozEntry_eq_two _ hc 0 1 2 rfl rfl rfl rfl,
    tozEntry_eq_ge_three _ hc 0 1 2 (by decide) rfl rfl rfl,
    tozEntry_eq_ge_three _ hc 0 1 2 (by decide) rfl rfl rfl,
    tozEntry_eq_ge_three _ hc 0 1 2 (by decide) rfl rfl rfl, hnu', zero_add]

private lemma pv3_1 : padicValInt 3 (1 : ℤ) = 0 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_n1 : padicValInt 3 (-1 : ℤ) = 0 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_3 : padicValInt 3 (3 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_n3 : padicValInt 3 (-3 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_5 : padicValInt 3 (5 : ℤ) = 0 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_n5 : padicValInt 3 (-5 : ℤ) = 0 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_6 : padicValInt 3 (6 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_n6 : padicValInt 3 (-6 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_9 : padicValInt 3 (9 : ℤ) = 2 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_n9 : padicValInt 3 (-9 : ℤ) = 2 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_12 : padicValInt 3 (12 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_15 : padicValInt 3 (15 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_18 : padicValInt 3 (18 : ℤ) = 2 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv3_30 : padicValInt 3 (30 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)

private lemma pv5_5 : padicValInt 5 (5 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_n5 : padicValInt 5 (-5 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_10 : padicValInt 5 (10 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_n10 : padicValInt 5 (-10 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_15 : padicValInt 5 (15 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_n15 : padicValInt 5 (-15 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_20 : padicValInt 5 (20 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_25 : padicValInt 5 (25 : ℤ) = 2 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
private lemma pv5_30 : padicValInt 5 (30 : ℤ) = 1 :=
  padicValInt_eq_of_dvd (by decide) (by decide) (by decide) (by decide)

theorem ex4_hasSquare : HasSquare ex4 := ex4_realizableOnTorus.hasSquare

theorem ex4_hasTriangle : HasTriangle ex4 := ex4_realizableOnTorus.hasTriangle ex4_allNonzero

theorem toz_ex4_two : toz ex4 2 = 0 :=
  toz_six_zero (by rw [ex4_vals.1, ex4_vals.2.1]; decide)

theorem toz_ex4_three : toz ex4 3 = 2 := by
  obtain ⟨h01, h02, h12, h03, _, _, h04, _, _, h05, _, _⟩ := ex4_vals
  have hg : Int.gcd (ex4 0 1) (ex4 0 2) = 3 := by rw [h01, h02]; decide
  have hnu : padicValNat 3 3 = 1 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_six_eq Nat.prime_three hg (by decide) (by decide) hnu, h01, h02, h12, h03, h04, h05]
  norm_num [pv3_3, pv3_6, pv3_1, pv3_n1]

theorem toz_ex4_five : toz ex4 5 = 0 :=
  toz_six_zero (by rw [ex4_vals.1, ex4_vals.2.1]; decide)

theorem ex4_hasCircledast : HasCircledast ex4 := by
  rw [hasCircledast_def]
  intro p hp hlt
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · rw [toz_ex4_two]; norm_num
  · rw [toz_ex4_three]; norm_num
  · exact absurd hp (by decide)
  · rw [toz_ex4_five]; norm_num

/-- Example 5 (`kesisen.tex` Section 3.3): `3 • ex4`, with `toz(ex5; 3) = 3` and not
torus-realizable. -/
def ex5 : NScheme 6 :=
  3 • ex4

theorem ex5_allNonzero : ex5.AllNonzero := nsmul_allNonzero (by decide) ex4_allNonzero
theorem ex5_hasSquare : HasSquare ex5 := nsmul_hasSquare ex4_hasSquare
theorem ex5_hasTriangle : HasTriangle ex5 := nsmul_hasTriangle ex4_hasTriangle

theorem toz_ex5_two : toz ex5 2 = 0 :=
  toz_six_zero (by
    simp only [ex5, NScheme.nsmul_apply, ex4_vals.1, ex4_vals.2.1]; decide)

theorem toz_ex5_five : toz ex5 5 = 0 :=
  toz_six_zero (by
    simp only [ex5, NScheme.nsmul_apply, ex4_vals.1, ex4_vals.2.1]; decide)

theorem toz_ex5_three : toz ex5 3 = 3 := by
  obtain ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25⟩ := ex4_vals
  have hg : Int.gcd (ex5 0 1) (ex5 0 2) = 9 := by
    simp only [ex5, NScheme.nsmul_apply, h01, h02]; decide
  have hnu : padicValNat 3 9 = 2 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_six_eq Nat.prime_three hg (by decide) (by decide) hnu]
  simp only [ex5, NScheme.nsmul_apply, h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25]
  norm_num [pv3_9, pv3_18, pv3_3, pv3_12, pv3_6, pv3_n3]

theorem ex5_not_hasCircledast : ¬ HasCircledast ex5 := by
  intro h
  rw [hasCircledast_def] at h
  have h3 := h 3 Nat.prime_three (by decide)
  rw [toz_ex5_three] at h3
  norm_num at h3

theorem ex5_not_realizableOnTorus : ¬ RealizableOnTorus ex5 := by
  intro hm
  obtain ⟨r, hgcd, hdet⟩ := exists_normalized_primitive_vectors_of_realizableOnTorus
    (by decide) hm ex5_allNonzero 0 rfl
  have h13 := hdet 1 3 (by decide) (by decide)
  have h14 := hdet 1 4 (by decide) (by decide)
  have h15 := hdet 1 5 (by decide) (by decide)
  simp only [ex5, NScheme.nsmul_apply, ex4_vals.1, ex4_vals.2.2.2.1, ex4_vals.2.2.2.2.1,
    ex4_vals.2.2.2.2.2.2.1, ex4_vals.2.2.2.2.2.2.2.1, ex4_vals.2.2.2.2.2.2.2.2.2.1,
    ex4_vals.2.2.2.2.2.2.2.2.2.2.1] at h13 h14 h15
  have hdvd : ∀ j : Fin 6, 0 < j.val → ¬ (3 : ℤ) ∣ r j := by
    intro j hj h3
    have hdiv : (3 : ℤ) ∣ ex5 0 j := by
      rw [ex5, NScheme.nsmul_apply]
      exact dvd_mul_right 3 _
    have h1 : (3 : ℤ) ∣ 1 := by
      rw [← Nat.cast_one, ← hgcd j hj]
      exact Int.dvd_coe_gcd h3 hdiv
    omega
  have hnd3 := hdvd 3 (by decide)
  have hnd4 := hdvd 4 (by decide)
  have hnd5 := hdvd 5 (by decide)
  have hmod : r 1 % 9 = 0 ∨ r 1 % 9 = 1 ∨ r 1 % 9 = 2 ∨ r 1 % 9 = 3 ∨ r 1 % 9 = 4 ∨
      r 1 % 9 = 5 ∨ r 1 % 9 = 6 ∨ r 1 % 9 = 7 ∨ r 1 % 9 = 8 := by omega
  rcases hmod with h | h | h | h | h | h | h | h | h <;> omega

/-- Example 6 (`kesisen.tex` Section 3.3): `5 • ex4`, with `toz(ex6; 3) = 2`,
`toz(ex6; 5) = 5`, and not torus-realizable. -/
def ex6 : NScheme 6 :=
  5 • ex4

theorem ex6_allNonzero : ex6.AllNonzero := nsmul_allNonzero (by decide) ex4_allNonzero
theorem ex6_hasSquare : HasSquare ex6 := nsmul_hasSquare ex4_hasSquare
theorem ex6_hasTriangle : HasTriangle ex6 := nsmul_hasTriangle ex4_hasTriangle

theorem toz_ex6_two : toz ex6 2 = 0 :=
  toz_six_zero (by
    simp only [ex6, NScheme.nsmul_apply, ex4_vals.1, ex4_vals.2.1]; decide)

theorem toz_ex6_three : toz ex6 3 = 2 := by
  obtain ⟨h01, h02, h12, h03, _, _, h04, _, _, h05, _, _⟩ := ex4_vals
  have hg : Int.gcd (ex6 0 1) (ex6 0 2) = 15 := by
    simp only [ex6, NScheme.nsmul_apply, h01, h02]; decide
  have hnu : padicValNat 3 15 = 1 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_six_eq Nat.prime_three hg (by decide) (by decide) hnu]
  simp only [ex6, NScheme.nsmul_apply, h01, h02, h12, h03, h04, h05]
  norm_num [pv3_15, pv3_30, pv3_5, pv3_n5]

theorem toz_ex6_five : toz ex6 5 = 5 := by
  obtain ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25⟩ := ex4_vals
  have hg : Int.gcd (ex6 0 1) (ex6 0 2) = 15 := by
    simp only [ex6, NScheme.nsmul_apply, h01, h02]; decide
  have hnu : padicValNat 5 15 = 1 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_six_eq (by decide) hg (by decide) (by decide) hnu]
  simp only [ex6, NScheme.nsmul_apply, h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25]
  norm_num [pv5_15, pv5_30, pv5_5, pv5_20, pv5_10, pv5_n5]

theorem ex6_not_hasCircledast : ¬ HasCircledast ex6 := by
  intro h
  rw [hasCircledast_def] at h
  have h5 := h 5 (by decide) (by decide)
  rw [toz_ex6_five] at h5
  norm_num at h5

theorem ex6_not_realizableOnTorus : ¬ RealizableOnTorus ex6 := by
  intro hm
  obtain ⟨r, hgcd, hdet⟩ := exists_normalized_primitive_vectors_of_realizableOnTorus
    (by decide) hm ex6_allNonzero 0 rfl
  have h12 := hdet 1 2 (by decide) (by decide)
  have h13 := hdet 1 3 (by decide) (by decide)
  have h14 := hdet 1 4 (by decide) (by decide)
  have h15 := hdet 1 5 (by decide) (by decide)
  simp only [ex6, NScheme.nsmul_apply, ex4_vals.1, ex4_vals.2.1, ex4_vals.2.2.1,
    ex4_vals.2.2.2.1, ex4_vals.2.2.2.2.1, ex4_vals.2.2.2.2.2.2.1, ex4_vals.2.2.2.2.2.2.2.1,
    ex4_vals.2.2.2.2.2.2.2.2.2.1, ex4_vals.2.2.2.2.2.2.2.2.2.2.1] at h12 h13 h14 h15
  have hdvd : ∀ j : Fin 6, 0 < j.val → ¬ (5 : ℤ) ∣ r j := by
    intro j hj h5
    have hdiv : (5 : ℤ) ∣ ex6 0 j := by
      rw [ex6, NScheme.nsmul_apply]
      exact dvd_mul_right 5 _
    have h1 : (5 : ℤ) ∣ 1 := by
      rw [← Nat.cast_one, ← hgcd j hj]
      exact Int.dvd_coe_gcd h5 hdiv
    omega
  have hnd1 := hdvd 1 (by decide)
  have hnd2 := hdvd 2 (by decide)
  have hnd3 := hdvd 3 (by decide)
  have hnd4 := hdvd 4 (by decide)
  have hnd5 := hdvd 5 (by decide)
  have hmod : r 1 % 5 = 0 ∨ r 1 % 5 = 1 ∨ r 1 % 5 = 2 ∨ r 1 % 5 = 3 ∨ r 1 % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h <;> omega

private def ex7Table : Fin 6 → Fin 6 → ℤ :=
  upper6Table 15 20 25 5 10 5 (-15) 15 5 5 (-10) (-5) 10 5 (-5)

/-- Example 7 (`kesisen.tex` Section 3.3): `6`-scheme satisfying `(△)` and `(⊛)` with
`toz(ex7; 5) = 4`, but violating `(□)` at `(0, 1, 2, 4)` (`pluckerQuad = -600 ≠ 0`). -/
def ex7 : NScheme 6 :=
  NScheme.ofUpper fun i j _ ↦ ex7Table i j

private lemma ex7_lt {i j : Fin 6} (hij : i < j) : ex7 i j = ex7Table i j :=
  NScheme.ofUpper_apply_lt (fun i j _ ↦ ex7Table i j) hij

private lemma ex7_vals :
    ex7 0 1 = 15 ∧ ex7 0 2 = 20 ∧ ex7 1 2 = 25 ∧
    ex7 0 3 = 5 ∧ ex7 1 3 = 10 ∧ ex7 2 3 = 5 ∧
    ex7 0 4 = -15 ∧ ex7 1 4 = 15 ∧ ex7 2 4 = 5 ∧
    ex7 0 5 = -10 ∧ ex7 1 5 = -5 ∧ ex7 2 5 = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ex7_lt (by decide)]; decide

theorem ex7_allNonzero : ex7.AllNonzero := by
  rw [NScheme.allNonzero_def]
  intro i j hij
  rw [ex7_lt hij]
  have h : ∀ a b : Fin 6, a < b → ex7Table a b ≠ 0 := by decide
  exact h i j hij

theorem ex7_hasTriangle : HasTriangle ex7 := by
  rw [hasTriangle_def]
  intro i j k hij hjk
  rw [ex7_lt hij, ex7_lt (lt_trans hij hjk), ex7_lt hjk]
  have h : ∀ a b c : Fin 6, a < b → b < c →
      Int.gcd (ex7Table a b) (ex7Table a c) = Int.gcd (ex7Table a b) (ex7Table b c) ∧
        Int.gcd (ex7Table a b) (ex7Table b c) = Int.gcd (ex7Table a c) (ex7Table b c) := by
    decide
  exact h i j k hij hjk

theorem ex7_not_hasSquare : ¬ HasSquare ex7 := by
  intro hs
  rw [hasSquare_def] at hs
  have hpq := hs 0 1 2 4 (by decide) (by decide) (by decide)
  rw [pluckerQuad_def, ex7_vals.1, ex7_vals.2.2.2.2.2.2.2.2.1, ex7_vals.2.1,
    ex7_vals.2.2.2.2.2.2.2.1, ex7_vals.2.2.2.2.2.2.1, ex7_vals.2.2.1] at hpq
  revert hpq; decide

theorem ex7_not_realizableOnTorus : ¬ RealizableOnTorus ex7 :=
  fun hm ↦ ex7_not_hasSquare hm.hasSquare

theorem toz_ex7_two : toz ex7 2 = 0 :=
  toz_six_zero (by rw [ex7_vals.1, ex7_vals.2.1]; decide)

theorem toz_ex7_three : toz ex7 3 = 0 :=
  toz_six_zero (by rw [ex7_vals.1, ex7_vals.2.1]; decide)

theorem toz_ex7_five : toz ex7 5 = 4 := by
  obtain ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25⟩ := ex7_vals
  have hg : Int.gcd (ex7 0 1) (ex7 0 2) = 5 := by rw [h01, h02]; decide
  have hnu : padicValNat 5 5 = 1 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_six_eq (by decide) hg (by decide) (by decide) hnu,
    h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25]
  norm_num [pv5_15, pv5_20, pv5_25, pv5_5, pv5_10, pv5_n15, pv5_n10, pv5_n5]

theorem ex7_hasCircledast : HasCircledast ex7 := by
  rw [hasCircledast_def]
  intro p hp hlt
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · rw [toz_ex7_two]; norm_num
  · rw [toz_ex7_three]; norm_num
  · exact absurd hp (by decide)
  · rw [toz_ex7_five]; norm_num

private def ex8Table : Fin 6 → Fin 6 → ℤ :=
  upper6Table 9 12 15 3 6 3 (-9) 9 3 3 (-6) (-3) 6 3 (-3)

/-- Example 8 (`kesisen.tex` Section 3.3): `6`-scheme satisfying `(△)`, with exact
`toz(ex8; 3) = 3` (failing `(⊛)`) and violating `(□)` at `(0, 1, 2, 4)`
(`pluckerQuad = -216 ≠ 0`). -/
def ex8 : NScheme 6 :=
  NScheme.ofUpper fun i j _ ↦ ex8Table i j

private lemma ex8_lt {i j : Fin 6} (hij : i < j) : ex8 i j = ex8Table i j :=
  NScheme.ofUpper_apply_lt (fun i j _ ↦ ex8Table i j) hij

private lemma ex8_vals :
    ex8 0 1 = 9 ∧ ex8 0 2 = 12 ∧ ex8 1 2 = 15 ∧
    ex8 0 3 = 3 ∧ ex8 1 3 = 6 ∧ ex8 2 3 = 3 ∧
    ex8 0 4 = -9 ∧ ex8 1 4 = 9 ∧ ex8 2 4 = 3 ∧
    ex8 0 5 = -6 ∧ ex8 1 5 = -3 ∧ ex8 2 5 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ex8_lt (by decide)]; decide

theorem ex8_allNonzero : ex8.AllNonzero := by
  rw [NScheme.allNonzero_def]
  intro i j hij
  rw [ex8_lt hij]
  have h : ∀ a b : Fin 6, a < b → ex8Table a b ≠ 0 := by decide
  exact h i j hij

theorem ex8_hasTriangle : HasTriangle ex8 := by
  rw [hasTriangle_def]
  intro i j k hij hjk
  rw [ex8_lt hij, ex8_lt (lt_trans hij hjk), ex8_lt hjk]
  have h : ∀ a b c : Fin 6, a < b → b < c →
      Int.gcd (ex8Table a b) (ex8Table a c) = Int.gcd (ex8Table a b) (ex8Table b c) ∧
        Int.gcd (ex8Table a b) (ex8Table b c) = Int.gcd (ex8Table a c) (ex8Table b c) := by
    decide
  exact h i j k hij hjk

theorem ex8_not_hasSquare : ¬ HasSquare ex8 := by
  intro hs
  rw [hasSquare_def] at hs
  have hpq := hs 0 1 2 4 (by decide) (by decide) (by decide)
  rw [pluckerQuad_def, ex8_vals.1, ex8_vals.2.2.2.2.2.2.2.2.1, ex8_vals.2.1,
    ex8_vals.2.2.2.2.2.2.2.1, ex8_vals.2.2.2.2.2.2.1, ex8_vals.2.2.1] at hpq
  revert hpq; decide

theorem ex8_not_realizableOnTorus : ¬ RealizableOnTorus ex8 :=
  fun hm ↦ ex8_not_hasSquare hm.hasSquare

theorem toz_ex8_two : toz ex8 2 = 0 :=
  toz_six_zero (by rw [ex8_vals.1, ex8_vals.2.1]; decide)

theorem toz_ex8_five : toz ex8 5 = 0 :=
  toz_six_zero (by rw [ex8_vals.1, ex8_vals.2.1]; decide)

theorem toz_ex8_three : toz ex8 3 = 3 := by
  obtain ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25⟩ := ex8_vals
  have hg : Int.gcd (ex8 0 1) (ex8 0 2) = 3 := by rw [h01, h02]; decide
  have hnu : padicValNat 3 3 = 1 :=
    padicValNat_eq_of_dvd (by decide) (by decide) (by decide) (by decide)
  rw [toz_six_eq Nat.prime_three hg (by decide) (by decide) hnu,
    h01, h02, h12, h03, h13, h23, h04, h14, h24, h05, h15, h25]
  norm_num [pv3_9, pv3_12, pv3_15, pv3_3, pv3_6, pv3_n9, pv3_n6, pv3_n3]

theorem ex8_not_hasCircledast : ¬ HasCircledast ex8 := by
  intro h
  rw [hasCircledast_def] at h
  have h3 := h 3 Nat.prime_three (by decide)
  rw [toz_ex8_three] at h3
  norm_num at h3

end Papers.arxiv_2508_16323
