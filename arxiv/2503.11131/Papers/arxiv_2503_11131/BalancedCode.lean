module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2503_11131.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `ε`-Balanced Codes via Reed–Solomon + Hadamard Concatenation (`arXiv:2503.11131`, §3)

This module proves **Lemma `lem:eps-biased`** (`main.tex:281-293`) over any finite field `F` and
constructs the explicit generator matrix `balancedCodeMatrix` used in the MDP and NCP reductions
(Sections 4 and 5; its deterministic polynomial-time computability certificate lives in
`Papers.arxiv_2503_11131.BalancedCodePolyTime`):

- `exists_monic_irreducible_natDegree_eq`: over every finite field `F`, there exists a monic
  irreducible polynomial of every positive degree `m` (via `FiniteField.Extension`).
- `card_filter_dotProduct_ne_zero`: the `q`-ary Hadamard code sends every nonzero `v ∈ F ^ m`
  to a word of exact Hamming weight `(q - 1) * q ^ (m - 1) = (1 - 1 / q) * q ^ m`.
- `exists_eps_biased_code` (**Lemma `lem:eps-biased`**, `main.tex:281-293`): for any `0 < ε < 1`,
  finite field `F`, and `n : ℕ`, there exists `N ≤ (|F| * n / ε) ^ 2` and an injective linear
  code `C : F ^ n →ₗ[F] F ^ N` whose nonzero codewords all have Hamming weight in
  `[(1 - ε) * (1 - 1 / |F|) * N, (1 - 1 / |F|) * N]`.
- `not_eps_biased_injective_of_eps_two`: counterexample showing that for `ε = 2`, `F = ZMod 2`,
  `n = 1`, no injective linear map `C : F ^ 1 →ₗ F ^ N` with `N ≤ (2 * 1 / 2) ^ 2 = 1` satisfies
  the upper weight bound `(1 - 1 / 2) * N`.
- `balancedCodeMatrix` and `balancedCodeMatrix_spec`: explicit construction (via trial-division
  search for a monic irreducible of degree `m = max 1 (Nat.clog q (R * n))`, arithmetic in
  `F[X] / (f)`, Reed–Solomon evaluation, and `q`-ary Hadamard concatenation) producing a
  `(2 / R)`-balanced generator matrix of block length `N = Q ^ 2` with `Q = q ^ m ≤ q * R * n`.
-/

public section

namespace Papers.arxiv_2503_11131

open Finset Matrix Polynomial

/-! ### Finite-field irreducible polynomials and `q`-ary Hadamard weight -/

/-- Over any finite field `F`, there exists a monic irreducible polynomial of every positive
degree `m`. -/
theorem exists_monic_irreducible_natDegree_eq (F : Type*) [Field F] [Finite F]
    {m : ℕ} (hm : m ≠ 0) :
    ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = m := by
  classical
  let ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero m := ⟨hm⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F (FiniteField.Extension F p m)
  have hint : IsIntegral F α := .of_finite _ α
  refine ⟨minpoly F α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension F p m]

/-- The `q`-ary Hadamard weight identity: for any nonzero vector `v : Fin m → F` over a finite
field `F` of size `q`, exactly `(q - 1) * q ^ (m - 1)` vectors `w : Fin m → F` satisfy
`v ⬝ᵥ w ≠ 0` (equivalently `q * #{w | v ⬝ᵥ w ≠ 0} = (q - 1) * q ^ m`). -/
theorem card_filter_dotProduct_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {v : Fin m → F} (hv : v ≠ 0) :
    Fintype.card F * (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w ≠ 0).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ m := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  have hzero : (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w = 0).card * Fintype.card F =
      (Fintype.card F) ^ m := by
    let φ : (Fin m → F) → F × (Fin m → F) := fun w =>
      (v ⬝ᵥ w, Function.update w i₀ (w i₀ - (v ⬝ᵥ w) / v i₀))
    have hbij : Finset.card (Finset.univ : Finset (Fin m → F)) =
        Finset.card ((Finset.univ : Finset F) ×ˢ
          (Finset.univ.filter fun u : Fin m → F => v ⬝ᵥ u = 0)) := by
      refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
      · intro w _
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, φ]
        have hdot : v ⬝ᵥ Function.update w i₀ (w i₀ - (v ⬝ᵥ w) / v i₀) =
            v ⬝ᵥ w - v i₀ * ((v ⬝ᵥ w) / v i₀) := by
          set s := v ⬝ᵥ w with hs
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              v i * Function.update w i₀ (w i₀ - s / v i₀) i =
              ∑ i ∈ Finset.univ.erase i₀, v i * w i :=
            Finset.sum_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          calc v ⬝ᵥ Function.update w i₀ (w i₀ - s / v i₀)
              = v i₀ * Function.update w i₀ (w i₀ - s / v i₀) i₀ +
                  ∑ i ∈ Finset.univ.erase i₀,
                    v i * Function.update w i₀ (w i₀ - s / v i₀) i :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
            _ = v i₀ * (w i₀ - s / v i₀) + ∑ i ∈ Finset.univ.erase i₀, v i * w i := by
                rw [Function.update_self, hrest]
            _ = (v i₀ * w i₀ + ∑ i ∈ Finset.univ.erase i₀, v i * w i) - v i₀ * (s / v i₀) := by
                ring
            _ = s - v i₀ * (s / v i₀) := by
                have hadd := Finset.add_sum_erase Finset.univ (fun i => v i * w i)
                  (Finset.mem_univ i₀)
                rw [hadd, ← dotProduct, ← hs]
        rw [hdot, mul_div_cancel₀ _ hi₀, sub_self]
      · intro w₁ _ w₂ _ h
        have hc : v ⬝ᵥ w₁ = v ⬝ᵥ w₂ := congrArg Prod.fst h
        have hu := congrArg Prod.snd h
        ext i
        by_cases hi : i = i₀
        · rw [hi]
          have h0 := congrFun hu i₀
          simp only [φ, hc, Function.update_self] at h0
          exact sub_left_inj.1 h0
        · have h0 := congrFun hu i
          simpa only [φ, Function.update_of_ne hi] using h0
      · rintro ⟨a, u⟩ hu
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hu
        let w : Fin m → F := Function.update u i₀ (u i₀ + a / v i₀)
        have hdot : v ⬝ᵥ w = a := by
          have : v ⬝ᵥ w = v ⬝ᵥ u + v i₀ * (a / v i₀) := by
            have hrest : ∑ i ∈ Finset.univ.erase i₀,
                v i * Function.update u i₀ (u i₀ + a / v i₀) i =
                ∑ i ∈ Finset.univ.erase i₀, v i * u i :=
              Finset.sum_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            calc v ⬝ᵥ w
                = v i₀ * Function.update u i₀ (u i₀ + a / v i₀) i₀ +
                    ∑ i ∈ Finset.univ.erase i₀,
                      v i * Function.update u i₀ (u i₀ + a / v i₀) i :=
                  (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
              _ = v i₀ * (u i₀ + a / v i₀) + ∑ i ∈ Finset.univ.erase i₀, v i * u i := by
                  rw [Function.update_self, hrest]
              _ = (v i₀ * u i₀ + ∑ i ∈ Finset.univ.erase i₀, v i * u i) + v i₀ * (a / v i₀) := by
                  ring
              _ = v ⬝ᵥ u + v i₀ * (a / v i₀) := by
                  have hadd := Finset.add_sum_erase Finset.univ (fun i => v i * u i)
                    (Finset.mem_univ i₀)
                  rw [hadd, ← dotProduct]
          rw [this, hu, zero_add, mul_div_cancel₀ _ hi₀]
        refine ⟨w, Finset.mem_univ _, Prod.ext hdot ?_⟩
        ext i
        by_cases hi : i = i₀
        · rw [hi]
          simp [φ, w, hdot]
        · simp [φ, w, hi]
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin] at hbij
    linarith
  have hpart : (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w = 0).card +
      (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w ≠ 0).card = (Fintype.card F) ^ m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → F)))
      (fun w => v ⬝ᵥ w = 0)
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hq] at hzero hpart ⊢
  nlinarith

/-! ### Executable polynomial arithmetic over `F` and trial-division irreducible search -/

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [getD_of_lt (l₁ ++ l₂) d (by simp; omega), List.getElem_append_left hi, getD_of_lt l₁ d hi]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h : i < (l₁ ++ l₂).length
  · rw [getD_of_lt (l₁ ++ l₂) d h, List.getElem_append_right hi,
      getD_of_lt l₂ d (by simp at h; omega)]
  · rw [getD_of_le (l₁ ++ l₂) d (by omega), getD_of_le l₂ d (by simp at h; omega)]

private lemma mul_modByMonic_self' {F : Type*} [CommRing F] {g : F[X]} (hg : g.Monic)
    (q : F[X]) : (q * g) %ₘ g = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd hg).2 (dvd_mul_left g q)

private lemma modByMonic_mul_left_modByMonic {F : Type*} [CommRing F] {g : F[X]} (hg : g.Monic)
    (a b : F[X]) : ((a %ₘ g) * b) %ₘ g = (a * b) %ₘ g := by
  have hdiv : a * b = (a %ₘ g) * b + (a /ₘ g * b) * g := by
    have h := Polynomial.modByMonic_add_div a g
    calc a * b = (a %ₘ g + g * (a /ₘ g)) * b := by rw [h]
      _ = (a %ₘ g) * b + (a /ₘ g * b) * g := by ring
  rw [hdiv, Polynomial.add_modByMonic, mul_modByMonic_self' hg, add_zero]

/-- Interpret a little-endian coefficient list `[a₀, a₁, …, a_d]` as a polynomial over `F`. -/
noncomputable def polyOfList {F : Type*} [Semiring F] (l : List F) : F[X] :=
  l.foldr (fun c p => Polynomial.C c + Polynomial.X * p) 0

@[simp] theorem polyOfList_nil {F : Type*} [Semiring F] :
    polyOfList ([] : List F) = 0 := by
  rfl

@[simp] theorem polyOfList_cons {F : Type*} [Semiring F] (a : F) (l : List F) :
    polyOfList (a :: l) = Polynomial.C a + Polynomial.X * polyOfList l := by
  rfl

/-- The `i`-th coefficient of `polyOfList l` is `l.getD i 0`. -/
theorem coeff_polyOfList {F : Type*} [Semiring F] (l : List F) (i : ℕ) :
    (polyOfList l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

private lemma coeff_finset_sum {F : Type*} [Semiring F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- `polyOfList l` has degree strictly less than `l.length` (when `l ≠ []`). -/
theorem degree_polyOfList_lt {F : Type*} [Semiring F] (l : List F) (_hl : 0 < l.length) :
    (polyOfList l).degree < l.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyOfList, getD_of_le _ _ hm]

/-- Appending `[1]` to a list `v` of length `m` yields a monic polynomial of `natDegree = m`. -/
theorem polyOfList_append_one {F : Type*} [Semiring F] [Nontrivial F] (v : List F) :
    (polyOfList (v ++ [1])).Monic ∧ (polyOfList (v ++ [1])).natDegree = v.length := by
  have hcoeff : ∀ i, (polyOfList (v ++ [1])).coeff i =
      if i < v.length then v.getD i 0 else if i = v.length then 1 else 0 := by
    intro i
    rw [coeff_polyOfList]
    by_cases h1 : i < v.length
    · simp only [h1, ↓reduceIte]
      exact getD_append_left v [1] 0 h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = v.length
      · subst h2
        simp only [↓reduceIte]
        rw [getD_append_right v [1] 0 le_rfl, Nat.sub_self]
        rfl
      · simp only [h2, ↓reduceIte]
        exact getD_of_le (v ++ [1]) 0 (by simp; omega)
  have hle : (polyOfList (v ++ [1])).natDegree ≤ v.length := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [hcoeff i]
    have h1 : ¬ i < v.length := by omega
    have h2 : i ≠ v.length := by omega
    simp [h1, h2]
  have hlead : (polyOfList (v ++ [1])).coeff v.length = 1 := by
    rw [hcoeff v.length]
    simp
  have hge : v.length ≤ (polyOfList (v ++ [1])).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hlead.symm ▸ one_ne_zero)
  have hdeg : (polyOfList (v ++ [1])).natDegree = v.length := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hlead]

/-- Every monic polynomial `p : F[X]` of degree `m` is `polyOfList (v ++ [1])` for a length-`m`
list `v`. -/
theorem exists_list_polyOfList_append_one {F : Type*} [Semiring F] {p : F[X]}
    (hmon : p.Monic) :
    ∃ v : List F, v.length = p.natDegree ∧ polyOfList (v ++ [1]) = p := by
  refine ⟨(List.range p.natDegree).map fun i => p.coeff i, by simp, ?_⟩
  ext i
  rw [coeff_polyOfList]
  by_cases h1 : i < p.natDegree
  · rw [getD_append_left _ _ _ (by simp [h1]),
      getD_of_lt _ _ (by simp [h1]), List.getElem_map, List.getElem_range]
  · by_cases h2 : i = p.natDegree
    · subst h2
      rw [getD_append_right _ _ _ (by simp), List.length_map, List.length_range, Nat.sub_self]
      simpa using hmon.leadingCoeff.symm
    · rw [getD_of_le _ _ (by simp; omega)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- One Horner reduction step `(a + X * rem) mod g` for a monic polynomial `g` of length `d + 1`
(degree `d = g.length - 1`). Always returns a list of length `g.length - 1`. -/
@[expose] def polyShiftAdd {F : Type*} [Ring F] (g : List F) (a : F) (rem : List F) : List F :=
  let d := g.length - 1
  let shifted := a :: rem
  let top := shifted.getD d 0
  (List.range d).map fun i => shifted.getD i 0 - top * g.getD i 0

@[simp] theorem length_polyShiftAdd {F : Type*} [Ring F] (g : List F) (a : F) (rem : List F) :
    (polyShiftAdd g a rem).length = g.length - 1 := by
  simp [polyShiftAdd]

private theorem polyOfList_polyShiftAdd {F : Type*} [CommRing F]
    {g : List F} {d : ℕ} (hg_len : g.length = d + 1) (hg_last : g.getD d 0 = 1)
    (a : F) {rem : List F} (hrem : rem.length = d) :
    polyOfList (polyShiftAdd g a rem) =
      (Polynomial.C a + Polynomial.X * polyOfList rem) -
        Polynomial.C ((a :: rem).getD d 0) * polyOfList g := by
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_polyOfList]
  have hshift_coeff : (Polynomial.C a + Polynomial.X * polyOfList rem).coeff i =
      (a :: rem).getD i 0 := by
    rw [← polyOfList_cons, coeff_polyOfList]
  rw [hshift_coeff]
  have hd : g.length - 1 = d := by omega
  by_cases hi : i < d
  · simp only [polyShiftAdd, hd]
    rw [getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  · rw [getD_of_le _ _ (by simp [polyShiftAdd, hd]; omega)]
    by_cases heq : i = d
    · subst heq
      rw [hg_last, mul_one, sub_self]
    · have h1 : (a :: rem).getD i 0 = 0 := getD_of_le _ _ (by simp [hrem]; omega)
      have h2 : g.getD i 0 = 0 := getD_of_le _ _ (by omega)
      rw [h1, h2, mul_zero, sub_self]

/-- Remainder of polynomial `f` modulo a monic polynomial `g` (of length `d + 1`), represented as
a coefficient list of length `g.length - 1`. -/
@[expose] def polyModMonic {F : Type*} [Ring F] (f g : List F) : List F :=
  f.reverse.foldl (fun rem a => polyShiftAdd g a rem) (List.replicate (g.length - 1) 0)

private theorem length_foldl_polyShiftAdd {F : Type*} [Ring F] (g : List F)
    (l : List F) (rem : List F) (hrem : rem.length = g.length - 1) :
    (l.foldl (fun r a => polyShiftAdd g a r) rem).length = g.length - 1 := by
  induction l generalizing rem with
  | nil => exact hrem
  | cons a l ih => exact ih _ (length_polyShiftAdd g a rem)

@[simp] theorem length_polyModMonic {F : Type*} [Ring F] (f g : List F) :
    (polyModMonic f g).length = g.length - 1 :=
  length_foldl_polyShiftAdd g f.reverse _ (by simp)

private theorem polyOfList_monic_of_len_last {F : Type*} [Semiring F] [Nontrivial F]
    {g : List F} {d : ℕ} (hg_len : g.length = d + 1) (hg_last : g.getD d 0 = 1) :
    (polyOfList g).Monic ∧ (polyOfList g).natDegree = d := by
  have hgtail : g = g.take d ++ [1] := by
    apply List.ext_getElem (by simp [hg_len])
    intro i hi _
    by_cases h : i < d
    · rw [List.getElem_append_left (by simp [hg_len]; omega), List.getElem_take]
    · have hid : i = d := by omega
      have hlen_take : (g.take d).length = d := by simp [hg_len]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_take, hid, Nat.sub_self, List.getElem_singleton]
      have hgd : g.getD d 0 = g[d]'(by omega) := getD_of_lt g 0 (by omega)
      rw [← hgd, hg_last]
  rw [hgtail]
  simpa [List.length_take, hg_len] using polyOfList_append_one (g.take d)

private theorem polyOfList_polyModMonic_modByMonic {F : Type*} [Field F]
    {g : List F} {d : ℕ} (hd : 1 ≤ d) (hg_len : g.length = d + 1) (hg_last : g.getD d 0 = 1)
    (f : List F) :
    polyOfList (polyModMonic f g) = polyOfList f %ₘ polyOfList g := by
  have hmon := polyOfList_monic_of_len_last hg_len hg_last
  have hmod : ∀ l : List F, ∀ rem : List F, rem.length = d →
      polyOfList (l.foldl (fun r a => polyShiftAdd g a r) rem) %ₘ polyOfList g =
      (polyOfList l.reverse + Polynomial.X ^ l.length * polyOfList rem) %ₘ polyOfList g := by
    intro l
    induction l with
    | nil =>
      intro rem _
      simp
    | cons a l ih =>
      intro rem hrem
      rw [List.foldl_cons, ih _ (by rw [length_polyShiftAdd]; omega)]
      rw [polyOfList_polyShiftAdd hg_len hg_last a hrem]
      have hrev : polyOfList (a :: l).reverse =
          polyOfList l.reverse + Polynomial.X ^ l.length * Polynomial.C a := by
        rw [List.reverse_cons]
        have happ : ∀ u : List F, polyOfList (u ++ [a]) =
            polyOfList u + Polynomial.X ^ u.length * Polynomial.C a := by
          intro u
          induction u with
          | nil => simp
          | cons b u ihu =>
            simp only [List.cons_append, polyOfList_cons, ihu, List.length_cons, pow_succ']
            ring
        simpa [List.length_reverse] using happ l.reverse
      rw [hrev, List.length_cons, pow_succ]
      have hdiff :
          polyOfList l.reverse +
            Polynomial.X ^ l.length *
              (Polynomial.C a + Polynomial.X * polyOfList rem -
                Polynomial.C ((a :: rem).getD d 0) * polyOfList g) =
          (polyOfList l.reverse + Polynomial.X ^ l.length * Polynomial.C a +
            Polynomial.X ^ l.length * Polynomial.X * polyOfList rem) -
            (Polynomial.X ^ l.length * Polynomial.C ((a :: rem).getD d 0)) * polyOfList g := by
        ring
      rw [hdiff, Polynomial.sub_modByMonic, mul_modByMonic_self' hmon.1, sub_zero]
  have h0 : polyOfList (List.replicate (g.length - 1) (0 : F)) = 0 := by
    ext i
    rw [coeff_polyOfList, Polynomial.coeff_zero]
    by_cases h : i < g.length - 1
    · rw [getD_of_lt _ _ (by simp [h]), List.getElem_replicate]
    · rw [getD_of_le _ _ (by simp; omega)]
  have hdeg_lt : (polyOfList (polyModMonic f g)).degree < (polyOfList g).degree := by
    rw [Polynomial.degree_eq_natDegree hmon.1.ne_zero, hmon.2]
    have hlen : (polyModMonic f g).length = d := by rw [length_polyModMonic]; omega
    exact hlen ▸ degree_polyOfList_lt (polyModMonic f g) (by omega)
  have hrem_eq := hmod f.reverse (List.replicate (g.length - 1) 0) (by simp [hg_len])
  rw [List.reverse_reverse, h0, mul_zero, add_zero] at hrem_eq
  rw [← (Polynomial.modByMonic_eq_self_iff hmon.1).2 hdeg_lt]
  exact hrem_eq

/-- Multiplication of two coefficient lists `a, b` modulo a monic polynomial `g` of length `d + 1`,
returning a coefficient list of length `g.length - 1`. -/
@[expose] def polyMulMod {F : Type*} [Ring F] (g a b : List F) : List F :=
  let d := g.length - 1
  a.reverse.foldl
    (fun acc c =>
      let shifted := polyShiftAdd g 0 acc
      (List.range d).map fun i => shifted.getD i 0 + c * b.getD i 0)
    (List.replicate d 0)

@[simp] theorem length_polyMulMod {F : Type*} [Ring F] (g a b : List F) :
    (polyMulMod g a b).length = g.length - 1 := by
  have h : ∀ (l acc : List F), acc.length = g.length - 1 →
      (l.foldl (fun acc c =>
        let shifted := polyShiftAdd g 0 acc
        (List.range (g.length - 1)).map fun i => shifted.getD i 0 + c * b.getD i 0) acc).length =
      g.length - 1 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons c l ih => intro acc _; exact ih _ (by simp)
  exact h a.reverse _ (by simp)

private theorem polyOfList_polyMulMod {F : Type*} [Field F]
    {g : List F} {d : ℕ} (hd : 1 ≤ d) (hg_len : g.length = d + 1) (hg_last : g.getD d 0 = 1)
    {a b : List F} (hb : b.length = d) :
    polyOfList (polyMulMod g a b) = (polyOfList a * polyOfList b) %ₘ polyOfList g := by
  have hmon := polyOfList_monic_of_len_last hg_len hg_last
  have hd_eq : g.length - 1 = d := by omega
  have hstep : ∀ (acc : List F) (c : F), acc.length = d →
      polyOfList ((List.range d).map fun i => (polyShiftAdd g 0 acc).getD i 0 + c * b.getD i 0) =
      polyOfList (polyShiftAdd g 0 acc) + Polynomial.C c * polyOfList b := by
    intro acc c _
    ext i
    rw [coeff_polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_polyOfList,
      coeff_polyOfList]
    by_cases hi : i < d
    · rw [getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    · rw [getD_of_le _ _ (by simp; omega),
        getD_of_le _ _ (by rw [length_polyShiftAdd]; omega),
        getD_of_le _ _ (by omega), mul_zero, add_zero]
  have hfold : ∀ l : List F, ∀ acc : List F, acc.length = d →
      polyOfList (l.foldl (fun acc c =>
        let shifted := polyShiftAdd g 0 acc
        (List.range d).map fun i => shifted.getD i 0 + c * b.getD i 0) acc) %ₘ polyOfList g =
      (polyOfList l.reverse * polyOfList b + Polynomial.X ^ l.length * polyOfList acc) %ₘ
        polyOfList g := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons c l ih =>
      intro acc hacc
      rw [List.foldl_cons, ih _ (by simp)]
      rw [hstep acc c hacc, polyOfList_polyShiftAdd hg_len hg_last 0 hacc]
      have hrev : polyOfList (c :: l).reverse =
          polyOfList l.reverse + Polynomial.X ^ l.length * Polynomial.C c := by
        rw [List.reverse_cons]
        have happ : ∀ u : List F, polyOfList (u ++ [c]) =
            polyOfList u + Polynomial.X ^ u.length * Polynomial.C c := by
          intro u
          induction u with
          | nil => simp
          | cons u0 u ihu =>
            simp only [List.cons_append, polyOfList_cons, ihu, List.length_cons, pow_succ']
            ring
        simpa [List.length_reverse] using happ l.reverse
      rw [hrev, List.length_cons, pow_succ]
      have hdiff :
          polyOfList l.reverse * polyOfList b +
            Polynomial.X ^ l.length *
              (Polynomial.C 0 + Polynomial.X * polyOfList acc -
                Polynomial.C ((0 :: acc).getD d 0) * polyOfList g +
                Polynomial.C c * polyOfList b) =
          ((polyOfList l.reverse + Polynomial.X ^ l.length * Polynomial.C c) * polyOfList b +
            Polynomial.X ^ l.length * Polynomial.X * polyOfList acc) -
            (Polynomial.X ^ l.length * Polynomial.C ((0 :: acc).getD d 0)) * polyOfList g := by
        rw [map_zero, zero_add]
        ring
      rw [hdiff, Polynomial.sub_modByMonic, mul_modByMonic_self' hmon.1, sub_zero]
  have h0 : polyOfList (List.replicate d (0 : F)) = 0 := by
    ext i
    rw [coeff_polyOfList, Polynomial.coeff_zero]
    by_cases h : i < d
    · rw [getD_of_lt _ _ (by simp [h]), List.getElem_replicate]
    · rw [getD_of_le _ _ (by simp; omega)]
  have hdeg_lt : (polyOfList (polyMulMod g a b)).degree < (polyOfList g).degree := by
    rw [Polynomial.degree_eq_natDegree hmon.1.ne_zero, hmon.2]
    have hlen : (polyMulMod g a b).length = d := by rw [length_polyMulMod]; omega
    exact hlen ▸ degree_polyOfList_lt (polyMulMod g a b) (by omega)
  have hrem_eq := hfold a.reverse (List.replicate d 0) (by simp)
  rw [List.reverse_reverse, h0, mul_zero, add_zero] at hrem_eq
  rw [← (Polynomial.modByMonic_eq_self_iff hmon.1).2 hdeg_lt]
  simpa only [polyMulMod, hd_eq] using hrem_eq

/-- Enumerate all length-`k` lists over a fixed alphabet list `elems : List F`. -/
@[expose] def enumVecs {F : Type*} (elems : List F) : ℕ → List (List F)
  | 0 => [[]]
  | k + 1 => (enumVecs elems k).flatMap fun v => elems.map fun a => a :: v

/-- Every element of `enumVecs elems k` has length `k`. -/
theorem length_mem_enumVecs {F : Type*} (elems : List F) :
    ∀ k, ∀ v ∈ enumVecs elems k, v.length = k
  | 0, v, hv => by simp [enumVecs] at hv; simp [hv]
  | k + 1, v, hv => by
    simp only [enumVecs, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨u, hu, a, _, rfl⟩ := hv
    simp [length_mem_enumVecs elems k u hu]

/-- The number of vectors in `enumVecs elems k` is `elems.length ^ k`. -/
@[simp] theorem length_enumVecs {F : Type*} (elems : List F) :
    ∀ k, (enumVecs elems k).length = elems.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [enumVecs, List.length_flatMap, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul, length_enumVecs elems k, pow_succ]

/-- If `elems` is `Nodup`, then `enumVecs elems k` is `Nodup`. -/
theorem nodup_enumVecs {F : Type*} {elems : List F} (hnd : elems.Nodup) :
    ∀ k, (enumVecs elems k).Nodup
  | 0 => List.nodup_singleton []
  | k + 1 => by
    rw [enumVecs, List.nodup_flatMap]
    refine ⟨fun u _ => hnd.map (fun _ _ h => List.cons.inj h |>.1), ?_⟩
    exact (nodup_enumVecs hnd k).imp fun {u₁ u₂} hne => by
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨a₁, _, rfl⟩ := List.mem_map.1 hw₁
      obtain ⟨a₂, _, hcons⟩ := List.mem_map.1 hw₂
      exact hne (List.cons.inj hcons).2.symm

/-- If `elems` contains every element of `F`, then `enumVecs elems k` contains every length-`k`
list over `F`. -/
theorem mem_enumVecs_iff {F : Type*} {elems : List F} (hfull : ∀ a : F, a ∈ elems) :
    ∀ k (v : List F), v ∈ enumVecs elems k ↔ v.length = k
  | 0, v => by cases v <;> simp [enumVecs]
  | k + 1, v => by
    cases v with
    | nil => simp [enumVecs]
    | cons a u =>
      simp only [enumVecs, List.mem_flatMap, List.mem_map, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨u', hu', a', _, h⟩
        have ⟨_, hu⟩ := List.cons.inj h
        rw [← hu]
        exact (mem_enumVecs_iff hfull k u').1 hu'
      · intro hu
        exact ⟨u, (mem_enumVecs_iff hfull k u).2 hu, a, hfull a, rfl⟩

/-- All monic polynomials of degree `1 ≤ d < m` over `elems`. -/
@[expose] def allMonicLT {F : Type*} [One F] (elems : List F) (m : ℕ) : List (List F) :=
  (List.range (m - 1)).flatMap fun j => (enumVecs elems (j + 1)).map fun v => v ++ [1]

/-- Trial-division irreducibility test for a monic polynomial `f` of degree `m ≥ 1`. -/
@[expose] def isIrreducibleMonic {F : Type*} [Field F] [DecidableEq F] (elems : List F) (m : ℕ)
    (f : List F) : Bool :=
  (allMonicLT elems m).all fun g => !(polyModMonic f g).all fun c => decide (c = 0)

/-- Deterministic trial-division search for the first monic irreducible polynomial of degree `m`
over `elems`. -/
@[expose] def findIrreducible {F : Type*} [Field F] [DecidableEq F] (elems : List F) (m : ℕ) :
    List F :=
  (((enumVecs elems m).map fun v => v ++ [1]).find? (isIrreducibleMonic elems m)).getD
    (List.replicate m 0 ++ [1])

private theorem all_zero_iff_polyOfList_eq_zero {F : Type*} [Semiring F] [DecidableEq F]
    (l : List F) :
    (l.all fun c => decide (c = 0)) = true ↔ polyOfList l = 0 := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    ext i
    rw [coeff_polyOfList, Polynomial.coeff_zero]
    by_cases hi : i < l.length
    · rw [getD_of_lt _ _ hi]
      exact h _ (List.getElem_mem hi)
    · exact getD_of_le _ _ (Nat.le_of_not_lt hi)
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hc := congrArg (fun p : F[X] => p.coeff i) h
    rw [coeff_polyOfList, getD_of_lt _ _ hi, Polynomial.coeff_zero] at hc
    exact hc

private theorem isIrreducibleMonic_eq_true_iff {F : Type*} [Field F] [DecidableEq F]
    {elems : List F} (hfull : ∀ a : F, a ∈ elems) {m : ℕ} (hm : 1 ≤ m)
    {v : List F} (hv : v.length = m) :
    isIrreducibleMonic elems m (v ++ [1]) = true ↔ Irreducible (polyOfList (v ++ [1])) := by
  have hf := polyOfList_append_one v
  rw [hv] at hf
  have hnotunit : ¬ IsUnit (polyOfList (v ++ [1])) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  simp only [isIrreducibleMonic, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  constructor
  · intro hall
    refine ⟨hnotunit, fun a b hab => ?_⟩
    by_contra hboth
    push Not at hboth
    have ha0 : a ≠ 0 := fun h0 => hf.1.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hf.1.ne_zero (by rw [hab, h0, mul_zero])
    have hadeg : 1 ≤ a.natDegree := by
      by_contra h0
      have ha_zero : a.natDegree = 0 := by omega
      apply hboth.1
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_zero]
      exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc => ha0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha_zero, hc, map_zero]))
    have hbdeg : 1 ≤ b.natDegree := by
      by_contra h0
      have hb_zero : b.natDegree = 0 := by omega
      apply hboth.2
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb_zero]
      exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc => hb0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_zero, hc, map_zero]))
    have hsum : a.natDegree + b.natDegree = m := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf.2]
    have ha_lt : a.natDegree < m := by omega
    let gpoly : F[X] := Polynomial.C a.leadingCoeff⁻¹ * a
    have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 ha0
    have hg_mon : gpoly.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    have hg_deg : gpoly.natDegree = a.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
    obtain ⟨u, hu_len, hu_eq⟩ := exists_list_polyOfList_append_one hg_mon
    have hu_mem : u ++ [1] ∈ allMonicLT elems m := by
      simp only [allMonicLT, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨u.length - 1, by omega, u, ?_, rfl⟩
      rw [show u.length - 1 + 1 = u.length by omega]
      exact (mem_enumVecs_iff hfull u.length u).2 rfl
    have hg_last : (u ++ [1]).getD u.length 0 = 1 := by
      rw [getD_append_right u [1] 0 le_rfl, Nat.sub_self]; rfl
    have hmod := polyOfList_polyModMonic_modByMonic (d := u.length) (by omega)
      (by simp) hg_last (v ++ [1])
    have hdvd : gpoly ∣ polyOfList (v ++ [1]) := by
      refine ⟨Polynomial.C a.leadingCoeff * b, ?_⟩
      calc polyOfList (v ++ [1]) = a * b := hab
        _ = (Polynomial.C a.leadingCoeff⁻¹ * a) * (Polynomial.C a.leadingCoeff * b) := by
          rw [mul_left_comm, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one,
            one_mul]
    rw [hu_eq, (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).2 hdvd] at hmod
    exact hall (u ++ [1]) hu_mem
      (List.all_eq_true.1 ((all_zero_iff_polyOfList_eq_zero _).2 hmod))
  · intro hirr g hg
    simp only [allMonicLT, List.mem_flatMap, List.mem_range, List.mem_map] at hg
    obtain ⟨j, hj, u, hu, rfl⟩ := hg
    have hu_len : u.length = j + 1 := (mem_enumVecs_iff hfull (j + 1) u).1 hu
    have hg_last : (u ++ [1]).getD u.length 0 = 1 := by
      rw [getD_append_right u [1] 0 le_rfl, Nat.sub_self]; rfl
    have hmod := polyOfList_polyModMonic_modByMonic (d := u.length) (by omega)
      (by simp) hg_last (v ++ [1])
    have hg_prop := polyOfList_append_one u
    intro h0
    have hpoly0 : polyOfList (polyModMonic (v ++ [1]) (u ++ [1])) = 0 :=
      (all_zero_iff_polyOfList_eq_zero _).1 (List.all_eq_true.2 h0)
    rw [hpoly0] at hmod
    have hdvd : polyOfList (u ++ [1]) ∣ polyOfList (v ++ [1]) :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hg_prop.1).1 hmod.symm
    obtain ⟨qpoly, hqeq⟩ := hdvd
    have hq0 : qpoly ≠ 0 := fun hq => hf.1.ne_zero (by rw [hqeq, hq, mul_zero])
    rcases hirr.isUnit_or_isUnit hqeq with hu1 | hu2
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
      omega
    · have hqdeg := Polynomial.natDegree_eq_zero_of_isUnit hu2
      have hsum : (polyOfList (u ++ [1])).natDegree + qpoly.natDegree = m := by
        rw [← Polynomial.natDegree_mul hg_prop.1.ne_zero hq0, ← hqeq, hf.2]
      omega

/-- `findIrreducible elems m` returns a length-`(m + 1)` list representing a monic irreducible
polynomial of degree `m` whenever `1 ≤ m` and `elems` covers `F`. -/
theorem findIrreducible_spec {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {elems : List F} (hfull : ∀ a : F, a ∈ elems) {m : ℕ} (hm : 1 ≤ m) :
    (findIrreducible elems m).length = m + 1 ∧
    (findIrreducible elems m).getD m 0 = 1 ∧
    (polyOfList (findIrreducible elems m)).Monic ∧
    Irreducible (polyOfList (findIrreducible elems m)) ∧
    (polyOfList (findIrreducible elems m)).natDegree = m := by
  obtain ⟨p, hp_mon, hp_irr, hp_deg⟩ := exists_monic_irreducible_natDegree_eq F (by omega : m ≠ 0)
  obtain ⟨v0, hv0_len, hv0_eq⟩ := exists_list_polyOfList_append_one hp_mon
  rw [hp_deg] at hv0_len
  have hsome : (((enumVecs elems m).map fun v => v ++ [1]).find?
      (isIrreducibleMonic elems m)).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨v0 ++ [1], List.mem_map.2 ⟨v0, (mem_enumVecs_iff hfull m v0).2 hv0_len, rfl⟩, ?_⟩
    rw [isIrreducibleMonic_eq_true_iff hfull hm hv0_len, hv0_eq]
    exact hp_irr
  obtain ⟨f, hf_eq⟩ := Option.isSome_iff_exists.1 hsome
  have hf_mem := List.mem_of_find?_eq_some hf_eq
  have hf_test := List.find?_some hf_eq
  obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.1 hf_mem
  have hv_len : v.length = m := (mem_enumVecs_iff hfull m v).1 hv_mem
  have hfind : findIrreducible elems m = v ++ [1] := by
    unfold findIrreducible
    rw [hf_eq, Option.getD_some]
  rw [hfind]
  have hp := polyOfList_append_one v
  rw [hv_len] at hp
  refine ⟨by simp [hv_len], ?_, hp.1,
    (isIrreducibleMonic_eq_true_iff hfull hm hv_len).1 hf_test, hp.2⟩
  rw [getD_append_right v [1] 0 (by omega), hv_len, Nat.sub_self]
  rfl

/-! ### Executable RS + Hadamard generator matrix -/

/-- Extension degree `m = max 1 (Nat.clog q (R * n))` for reciprocal error `R` and message length
`n` over a field of size `q`. -/
@[expose] def balancedDegParam (q R n : ℕ) : ℕ :=
  max 1 (Nat.clog q (R * n))

/-- Upper bound `balancedDegParam q R n ≤ R * n + 1` for any `q ≥ 2`. -/
theorem balancedDegParam_le {q R n : ℕ} (hq : 2 ≤ q) :
    balancedDegParam q R n ≤ R * n + 1 := by
  unfold balancedDegParam
  have hclog_le : Nat.clog q (R * n) ≤ R * n :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < q)).2
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  exact max_le (by omega) (hclog_le.trans (Nat.le_succ _))

/-- The powers `[1, a, a ^ 2, …, a ^ (n - 1)]` of `a` in `F[X] / (g)`, each as a list of length
`g.length - 1`. -/
@[expose] def polyPowers {F : Type*} [Ring F] (g a : List F) (n : ℕ) : List (List F) :=
  let m := g.length - 1
  let one : List F := 1 :: List.replicate (m - 1) 0
  ((List.range n).foldl (fun st _ => (polyMulMod g st.1 a, st.2 ++ [st.1])) (one, [])).2

/-- Iterative characterization of `polyPowers g a n` via `Function.iterate`. -/
theorem polyPowers_eq_iterate {F : Type*} [Ring F] (g a : List F) (n : ℕ) :
    polyPowers g a n =
      ((fun st : List F × List (List F) => (polyMulMod g st.1 a, st.2 ++ [st.1]))^[n]
        ((1 : F) :: List.replicate (g.length - 1 - 1) 0, ([] : List (List F)))).2 := by
  unfold polyPowers
  dsimp only
  rw [List.foldl_const, List.length_range]

/-- Dot product of two coefficient lists over `F`. -/
@[expose] def listDot {F : Type*} [Semiring F] (u v : List F) : F :=
  (u.zip v).foldl (fun acc p => acc + p.1 * p.2) 0

/-- Explicit generator matrix `C ∈ F ^ (Q ^ 2 × n)` of the Reed–Solomon + Hadamard concatenated
code over a finite field `F` with reciprocal balance parameter `R` (`ε = 1 / R`). -/
@[expose] noncomputable def balancedCodeMatrix (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (R n : ℕ) : List (List F) :=
  let q := Fintype.card F
  let elems : List F := Finset.univ.toList
  let m := balancedDegParam q R n
  let f := findIrreducible elems m
  let vecs := enumVecs elems m
  vecs.flatMap fun a =>
    let pows := polyPowers f a n
    vecs.map fun w => pows.map fun ak => listDot ak w

/-- `listDot a v` equals `vecOfList m a ⬝ᵥ vecOfList m v` whenever `v.length = m`. -/
theorem listDot_eq_dotProduct_right {F : Type*} [Semiring F] :
    ∀ {m : ℕ} {a v : List F}, v.length = m →
      listDot a v = vecOfList m a ⬝ᵥ vecOfList m v := by
  have hfold : ∀ (l : List (F × F)) (acc : F),
      l.foldl (fun s p => s + p.1 * p.2) acc = acc + (l.map fun p => p.1 * p.2).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p l ih => intro acc; simp [ih, add_assoc]
  intro m
  induction m with
  | zero =>
    intro a v hv
    simp [List.eq_nil_of_length_eq_zero hv, listDot, dotProduct]
  | succ m ih =>
    intro a v hv
    cases v with
    | nil => simp at hv
    | cons b v =>
      have hv' : v.length = m := by simpa using hv
      cases a with
      | nil =>
        simp [listDot, dotProduct, vecOfList_apply]
      | cons c a =>
        rw [listDot, hfold, zero_add]
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, dotProduct,
          Fin.sum_univ_succ, vecOfList_apply, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
          List.getD_cons_succ]
        have hprev := ih (a := a) hv'
        rw [listDot, hfold, zero_add] at hprev
        rw [hprev, dotProduct]
        simp only [vecOfList_apply]

private theorem length_polyPowers {F : Type*} [Ring F] (g a : List F) (n : ℕ) :
    (polyPowers g a n).length = n := by
  unfold polyPowers
  have h : ∀ t : ℕ,
      ((List.range t).foldl (fun st _ => (polyMulMod g st.1 a, st.2 ++ [st.1]))
        (1 :: List.replicate (g.length - 1 - 1) (0 : F), ([] : List (List F)))).2.length = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [List.range_succ, ih]
  exact h n

private theorem polyPowers_spec {F : Type*} [Field F] {g : List F} {m : ℕ}
    (hm : 1 ≤ m) (hg_len : g.length = m + 1) (hg_last : g.getD m 0 = 1)
    {a : List F} (ha : a.length = m) (n : ℕ) :
    ∀ k : ℕ, (hk : k < n) →
      ((polyPowers g a n)[k]'(by rw [length_polyPowers]; exact hk)).length = m ∧
      polyOfList ((polyPowers g a n)[k]'(by rw [length_polyPowers]; exact hk)) =
        (polyOfList a) ^ k %ₘ polyOfList g := by
  have hmon := polyOfList_monic_of_len_last hg_len hg_last
  have hone_len : (1 :: List.replicate (m - 1) (0 : F)).length = m := by simp; omega
  have hone_poly : polyOfList (1 :: List.replicate (m - 1) (0 : F)) = 1 := by
    ext i
    rw [coeff_polyOfList, Polynomial.coeff_one]
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hj : j < m - 1
      · rw [getD_of_lt _ _ (by simp [hj]), List.getElem_replicate]
      · rw [getD_of_le _ _ (by simp; omega)]
  have hinv : ∀ t : ℕ,
      let st := (List.range t).foldl
        (fun st _ => (polyMulMod g st.1 a, st.2 ++ [st.1]))
        (1 :: List.replicate (g.length - 1 - 1) (0 : F), [])
      st.1.length = m ∧
      polyOfList st.1 = (polyOfList a) ^ t %ₘ polyOfList g ∧
      st.2.length = t ∧
      ∀ k : ℕ, (hk : k < t) →
        (st.2.getD k []).length = m ∧
        polyOfList (st.2.getD k []) = (polyOfList a) ^ k %ₘ polyOfList g := by
    intro t
    induction t with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, hg_len, Nat.add_sub_cancel, pow_zero]
      refine ⟨hone_len, ?_, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      rw [hone_poly]
      symm
      exact (Polynomial.modByMonic_eq_self_iff hmon.1).2 (by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.1.ne_zero, hmon.2]
        exact_mod_cast hm)
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1_len, h1_poly, h2_len, h2_spec⟩ := ih
      refine ⟨by rw [length_polyMulMod]; omega, ?_, by simp [h2_len], fun k hk => ?_⟩
      · rw [polyOfList_polyMulMod hm hg_len hg_last ha, h1_poly,
          modByMonic_mul_left_modByMonic hmon.1, pow_succ]
      · by_cases hkt : k < t
        · rw [getD_append_left _ _ _ (by omega)]
          exact h2_spec k hkt
        · have hkeq : k = t := by omega
          rw [hkeq, getD_append_right _ _ _ (by omega), h2_len, Nat.sub_self]
          exact ⟨h1_len, h1_poly⟩
  obtain ⟨_, _, hlen, hspec⟩ := hinv n
  intro k hk
  have hgd : (polyPowers g a n).getD k [] =
      (polyPowers g a n)[k]'(by rw [length_polyPowers]; exact hk) :=
    getD_of_lt _ _ (by rw [length_polyPowers]; exact hk)
  rw [← hgd]
  exact hspec k hk

/-- Exact parameter and weight specification of `balancedCodeMatrix F R n`: for `R ≥ 1` and
`n ≥ 1`, letting `m = balancedDegParam q R n` and `Q = q ^ m`, we have `R * n ≤ Q ≤ q * R * n`,
the matrix has `Q * Q` rows of length `n`, and for every nonzero `x : Fin n → F`,
`(1 - 1 / R) * (1 - 1 / q) * Q ^ 2 ≤ ‖C *ᵥ x‖₀ ≤ (1 - 1 / q) * Q ^ 2` (in fact
`q * ‖C *ᵥ x‖₀ = r * (q - 1) * Q` with `Q - (n - 1) ≤ r ≤ Q`). -/
theorem balancedCodeMatrix_spec (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) :
    let q := Fintype.card F
    let m := balancedDegParam q R n
    let Q := q ^ m
    let M := balancedCodeMatrix F R n
    let C := matOfList (Q * Q) n M
    1 ≤ m ∧ R * n ≤ Q ∧ Q ≤ q * (R * n) ∧
    M.length = Q * Q ∧ (∀ row ∈ M, row.length = n) ∧
    ∀ x : Fin n → F, x ≠ 0 →
      (Q - (n - 1)) * ((q - 1) * Q) ≤ q * hammingNorm (C *ᵥ x) ∧
      q * hammingNorm (C *ᵥ x) ≤ Q * ((q - 1) * Q) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set elems : List F := Finset.univ.toList
  have helems_len : elems.length = q := Finset.length_toList _
  have helems_nd : elems.Nodup := Finset.nodup_toList _
  have helems_full : ∀ a : F, a ∈ elems := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  set m := balancedDegParam q R n
  set Q := q ^ m
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hRn1 : 1 ≤ R * n := Nat.mul_pos hR hn
  have hRn_le : R * n ≤ Q := by
    have h1 : Nat.clog q (R * n) ≤ m := le_max_right 1 _
    exact (Nat.le_pow_clog (by omega : 1 < q) (R * n)).trans (Nat.pow_le_pow_right (by omega) h1)
  have hQ_le : Q ≤ q * (R * n) := by
    by_cases hclog : Nat.clog q (R * n) ≤ 1
    · have hm_eq : m = 1 := le_antisymm (max_le le_rfl hclog) hm1
      rw [show Q = q ^ m from rfl, hm_eq, pow_one]
      exact Nat.le_mul_of_pos_right q hRn1
    · have hm_eq : m = Nat.clog q (R * n) := max_eq_right (by omega)
      have hlt : q ^ (m - 1) < R * n := by
        rw [hm_eq]
        exact (Nat.lt_clog_iff_pow_lt (by omega : 1 < q)).1 (by omega)
      have hpow : q ^ m = q * q ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm1]
      rw [show Q = q ^ m from rfl, hpow]
      exact Nat.mul_le_mul_left q hlt.le
  set f := findIrreducible elems m
  obtain ⟨hf_len, hf_last, hf_mon, hf_irr, hf_deg⟩ := findIrreducible_spec helems_full hm1
  set vecs := enumVecs elems m
  have hvecs_len : vecs.length = Q := by rw [length_enumVecs, helems_len]
  have hvecs_nd : vecs.Nodup := nodup_enumVecs helems_nd m
  have hM_len : (balancedCodeMatrix F R n).length = Q * Q := by
    simp only [balancedCodeMatrix, show Fintype.card F = q from rfl,
      show Finset.univ.toList = elems from rfl, show balancedDegParam q R n = m from rfl,
      show findIrreducible elems m = f from rfl, show enumVecs elems m = vecs from rfl,
      List.length_flatMap, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul, hvecs_len]
  have hM_rows : ∀ row ∈ balancedCodeMatrix F R n, row.length = n := by
    intro row hrow
    simp only [balancedCodeMatrix, show Fintype.card F = q from rfl,
      show Finset.univ.toList = elems from rfl, show balancedDegParam q R n = m from rfl,
      show findIrreducible elems m = f from rfl, show enumVecs elems m = vecs from rfl,
      List.mem_flatMap, List.mem_map] at hrow
    obtain ⟨a, _, w, _, rfl⟩ := hrow
    rw [List.length_map]
    exact length_polyPowers f a n
  refine ⟨hm1, hRn_le, hQ_le, hM_len, hM_rows, fun x hx0 => ?_⟩
  -- Interpret rows via `AdjoinRoot (polyOfList f)`
  have : Fact (Irreducible (polyOfList f)) := ⟨hf_irr⟩
  let K := AdjoinRoot (polyOfList f)
  let pb : Module.Basis (Fin m) F K :=
    (AdjoinRoot.powerBasisAux' hf_mon).reindex (finCongr hf_deg)
  have : Module.Finite F K := Module.Finite.of_basis pb
  have hKfin : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = Q := by
    have h1 := Module.card_eq_pow_finrank (K := F) (V := K)
    have h2 : Module.finrank F K = m := by
      rw [Module.finrank_eq_card_basis pb, Fintype.card_fin]
    simpa [h2, q, Q] using h1
  -- Bijection `idxVec : Fin Q ≃ (Fin m → F)` given by `vecs`
  have hidx_inj : Function.Injective (fun i : Fin Q => vecOfList m (vecs[i.val]'(by omega))) := by
    intro i₁ i₂ h
    have hv1 : (vecs[i₁.val]'(by omega)).length = m :=
      length_mem_enumVecs elems m _ (List.getElem_mem _)
    have hv2 : (vecs[i₂.val]'(by omega)).length = m :=
      length_mem_enumVecs elems m _ (List.getElem_mem _)
    have hlist : vecs[i₁.val]'(by omega) = vecs[i₂.val]'(by omega) := by
      apply List.ext_getElem (by omega)
      intro j hj _
      have := congrFun h ⟨j, by omega⟩
      simpa only [vecOfList_apply, getD_of_lt _ _ hj,
        getD_of_lt _ _ (by omega : j < (vecs[i₂.val]'(by omega)).length)] using this
    exact Fin.ext ((List.Nodup.getElem_inj_iff hvecs_nd).1 hlist)
  let eW : Fin Q ≃ (Fin m → F) := Equiv.ofBijective
    (fun i : Fin Q => vecOfList m (vecs[i.val]'(by omega)))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hidx_inj, by simp [Fintype.card_fin, q, Q]⟩)
  -- For any list `v` of length `m`, `pb.repr (AdjoinRoot.mk (polyOfList f) (polyOfList v))`
  -- has coordinates `vecOfList m v`!
  have hrepr_mk : ∀ v : List F, v.length = m →
      (pb.repr (AdjoinRoot.mk (polyOfList f) (polyOfList v)) : Fin m → F) = vecOfList m v := by
    intro v hv
    ext j
    have hre : pb.repr (AdjoinRoot.mk (polyOfList f) (polyOfList v)) j =
        ((AdjoinRoot.modByMonicHom hf_mon)
          (AdjoinRoot.mk (polyOfList f) (polyOfList v))).coeff j.val := by
      have h1 : pb.repr (AdjoinRoot.mk (polyOfList f) (polyOfList v)) j =
          (AdjoinRoot.powerBasisAux' hf_mon).repr (AdjoinRoot.mk (polyOfList f) (polyOfList v))
            (Fin.cast hf_deg.symm j) := by
        dsimp only [pb]
        rw [Module.Basis.repr_reindex_apply]
        rfl
      rw [h1]
      exact AdjoinRoot.powerBasisAux'_repr_apply_to_fun hf_mon
        (AdjoinRoot.mk (polyOfList f) (polyOfList v)) (Fin.cast hf_deg.symm j)
    rw [hre, AdjoinRoot.modByMonicHom_mk hf_mon]
    have hdeg_lt : (polyOfList v).degree < (polyOfList f).degree := by
      rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
      exact hv ▸ degree_polyOfList_lt v (by omega)
    rw [(Polynomial.modByMonic_eq_self_iff hf_mon).2 hdeg_lt, coeff_polyOfList]
    rfl
  -- Bijection `eK : Fin Q ≃ K` sending `i` to `AdjoinRoot.mk (polyOfList f) (polyOfList vecs[i])`
  have heK_inj : Function.Injective (fun i : Fin Q =>
      AdjoinRoot.mk (polyOfList f) (polyOfList (vecs[i.val]'(by omega)))) := by
    intro i₁ i₂ h
    have hv1 : (vecs[i₁.val]'(by omega)).length = m :=
      length_mem_enumVecs elems m _ (List.getElem_mem _)
    have hv2 : (vecs[i₂.val]'(by omega)).length = m :=
      length_mem_enumVecs elems m _ (List.getElem_mem _)
    have hr := congrArg (fun z => (pb.repr z : Fin m → F)) h
    rw [hrepr_mk _ hv1, hrepr_mk _ hv2] at hr
    exact hidx_inj hr
  let eK : Fin Q ≃ K := Equiv.ofBijective
    (fun i : Fin Q => AdjoinRoot.mk (polyOfList f) (polyOfList (vecs[i.val]'(by omega))))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨heK_inj, by rw [Fintype.card_fin, hKcard]⟩)
  -- Identify `(C *ᵥ x) idx` with `(pb.repr (P.eval (eK p.1))) ⬝ᵥ eW p.2`
  let P : K[X] := ∑ k : Fin n, Polynomial.C (algebraMap F K (x k)) * Polynomial.X ^ k.val
  have hCx : ∀ (i j : Fin Q),
      (matOfList (Q * Q) n (balancedCodeMatrix F R n) *ᵥ x) (finProdFinEquiv (i, j)) =
      (pb.repr (P.eval (eK i)) : Fin m → F) ⬝ᵥ eW j := by
    intro i j
    have ha_len : (vecs[i.val]'(by omega)).length = m :=
      length_mem_enumVecs elems m _ (List.getElem_mem _)
    have hw_len : (vecs[j.val]'(by omega)).length = m :=
      length_mem_enumVecs elems m _ (List.getElem_mem _)
    have hpows := polyPowers_spec hm1 hf_len hf_last ha_len n
    have hpows_len : (polyPowers f (vecs[i.val]'(by omega)) n).length = n := length_polyPowers _ _ _
    -- Row `(i, j)` of `balancedCodeMatrix` is `polyPowers` dotted with `vecs[j]`
    have hrow_eq : (balancedCodeMatrix F R n).getD (finProdFinEquiv (i, j)).val [] =
        (polyPowers f (vecs[i.val]'(by omega)) n).map fun ak =>
          listDot ak (vecs[j.val]'(by omega)) := by
      have hidx : (finProdFinEquiv (i, j)).val = i.val * Q + j.val := by
        change j.val + Q * i.val = i.val * Q + j.val
        ring
      have hflat : ∀ (L : List (List F)) (Frow : List F → List (List F)) (b : ℕ),
          (∀ a ∈ L, (Frow a).length = b) →
          ∀ (p q : ℕ) (hp : p < L.length) (hq : q < b),
          (L.flatMap Frow).getD (p * b + q) [] = (Frow (L[p]'hp)).getD q [] := by
        intro L Frow b hblen
        induction L with
        | nil => intro p _ hp; exact absurd hp (Nat.not_lt_zero p)
        | cons a L ih =>
          intro p q hp hq
          rw [List.flatMap_cons]
          have ha_b : (Frow a).length = b := hblen a List.mem_cons_self
          cases p with
          | zero =>
            simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [getD_append_left _ _ _ (by omega)]
          | succ p' =>
            have hle : (Frow a).length ≤ (p' + 1) * b + q := by
              rw [ha_b, Nat.succ_mul]; omega
            rw [getD_append_right _ _ _ hle, ha_b,
              show (p' + 1) * b + q - b = p' * b + q by rw [Nat.succ_mul]; omega]
            exact ih (fun a' ha' => hblen a' (List.mem_cons_of_mem _ ha')) p' q
              (by simpa using hp) hq
      have hsub := hflat vecs
        (fun a => vecs.map fun w => (polyPowers f a n).map fun ak => listDot ak w)
        Q (fun a _ => by simp [hvecs_len]) i.val j.val (by omega) j.isLt
      rw [hidx]
      change (vecs.flatMap fun a =>
        vecs.map fun w => (polyPowers f a n).map fun ak => listDot ak w).getD (i.val * Q + j.val)
        [] = _
      rw [hsub, getD_of_lt _ _ (by simp [hvecs_len]), List.getElem_map]
    -- Expand `C *ᵥ x` at `finProdFinEquiv (i, j)`
    simp only [Matrix.mulVec, dotProduct, matOfList_apply, hrow_eq]
    have hlhs : ∑ k : Fin n,
        (((polyPowers f (vecs[i.val]'(by omega)) n).map fun ak =>
            listDot ak (vecs[j.val]'(by omega))).getD k.val 0) * x k =
        ∑ k : Fin n,
          (vecOfList m
            ((polyPowers f (vecs[i.val]'(by omega)) n)[k.val]'(by rw [hpows_len]; exact k.isLt))
            ⬝ᵥ eW j) * x k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_len : k.val < ((polyPowers f (vecs[i.val]'(by omega)) n).map fun ak =>
          listDot ak (vecs[j.val]'(by omega))).length := by simp [hpows_len]
      rw [getD_of_lt _ _ hk_len, List.getElem_map]
      congr 1
      exact listDot_eq_dotProduct_right hw_len
    rw [hlhs]
    -- Compare with `(pb.repr (P.eval (eK i))) ⬝ᵥ eW j`
    have hPeval : P.eval (eK i) =
        ∑ k : Fin n, x k • AdjoinRoot.mk (polyOfList f)
          (polyOfList
            ((polyPowers f (vecs[i.val]'(by omega)) n)[k.val]'(by
              rw [hpows_len]; exact k.isLt))) := by
      rw [show P.eval (eK i) = Polynomial.evalRingHom (eK i) P from rfl, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Algebra.smul_def]
      congr 1
      rw [(hpows k.val k.isLt).2]
      have hmk : AdjoinRoot.mk (polyOfList f)
          ((polyOfList (vecs[i.val]'(by omega))) ^ k.val %ₘ polyOfList f) =
          AdjoinRoot.mk (polyOfList f) ((polyOfList (vecs[i.val]'(by omega))) ^ k.val) := by
        have hdiv := Polynomial.modByMonic_add_div
          ((polyOfList (vecs[i.val]'(by omega))) ^ k.val) (polyOfList f)
        conv_rhs => rw [← hdiv]
        rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
      rw [hmk, map_pow]
      rfl
    have hsum_apply : ∀ (s : Finset (Fin n)) (G : Fin n → (Fin m →₀ F)) (l : Fin m),
        (∑ k ∈ s, G k) l = ∑ k ∈ s, G k l := by
      intro s G l
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hPeval, map_sum]
    simp only [dotProduct, hsum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrepr_mk _ (hpows k.val k.isLt).1]
    refine Finset.sum_congr rfl fun l _ => by ring
  -- Now count nonzero evaluations of `P` on `K`
  have hPcoeff : ∀ k : Fin n, P.coeff k.val = algebraMap F K (x k) := fun k => by
    rw [show P = ∑ j : Fin n, Polynomial.C (algebraMap F K (x j)) * Polynomial.X ^ j.val from rfl,
      coeff_finset_sum]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Fin.val_ne_of_ne hj.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hPne : P ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hx0
    intro h0
    have := hPcoeff k₀
    rw [h0, Polynomial.coeff_zero] at this
    exact hk₀ ((algebraMap F K).injective (by simpa using this.symm))
  have hPdeg : P.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
    rw [show P = ∑ k : Fin n, Polynomial.C (algebraMap F K (x k)) * Polynomial.X ^ k.val from rfl,
      coeff_finset_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : j ≠ k.val := by omega
    simp [hne]
  let r := (Finset.univ.filter fun α : K => P.eval α ≠ 0).card
  have hr_le : r ≤ Q := by
    calc r ≤ (Finset.univ : Finset K).card := Finset.card_filter_le _ _
      _ = Q := by rw [Finset.card_univ, hKcard]
  have hroots : (Finset.univ.filter fun α : K => P.eval α = 0).card ≤ n - 1 := by
    calc (Finset.univ.filter fun α : K => P.eval α = 0).card
        ≤ P.roots.toFinset.card := by
          refine Finset.card_le_card fun α hα => ?_
          simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
          exact (Finset.mem_filter.1 hα).2
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ n - 1 := hPdeg
  have hr_ge : Q - (n - 1) ≤ r := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (fun α => P.eval α = 0)
    rw [Finset.card_univ, hKcard] at hpart
    have hr_eq : (Finset.univ.filter fun α : K => ¬ P.eval α = 0).card = r := rfl
    omega
  have hnorm : q * hammingNorm (matOfList (Q * Q) n (balancedCodeMatrix F R n) *ᵥ x) =
      r * ((q - 1) * Q) := by
    have hsum : hammingNorm (matOfList (Q * Q) n (balancedCodeMatrix F R n) *ᵥ x) =
        ∑ i : Fin Q,
          (Finset.univ.filter fun j : Fin Q =>
            (pb.repr (P.eval (eK i)) : Fin m → F) ⬝ᵥ eW j ≠ 0).card := by
      simp only [hammingNorm]
      have hbij : (Finset.univ.filter fun idx : Fin (Q * Q) =>
          (matOfList (Q * Q) n (balancedCodeMatrix F R n) *ᵥ x) idx ≠ 0).card =
          (Finset.univ.filter fun p : Fin Q × Fin Q =>
            (pb.repr (P.eval (eK p.1)) : Fin m → F) ⬝ᵥ eW p.2 ≠ 0).card := by
        refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
        · intro idx hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
          have h := hCx (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
          rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
          rwa [← h]
        · intro _ _ _ _ h; exact finProdFinEquiv.symm.injective h
        · intro p hp
          refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rwa [hCx p.1 p.2]
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
    rw [hsum, Finset.mul_sum]
    have hterm : ∀ i : Fin Q,
        q * (Finset.univ.filter fun j : Fin Q =>
          (pb.repr (P.eval (eK i)) : Fin m → F) ⬝ᵥ eW j ≠ 0).card =
        if P.eval (eK i) ≠ 0 then (q - 1) * Q else 0 := by
      intro i
      have hcard_eq : (Finset.univ.filter fun j : Fin Q =>
          (pb.repr (P.eval (eK i)) : Fin m → F) ⬝ᵥ eW j ≠ 0).card =
          (Finset.univ.filter fun w : Fin m → F =>
            (pb.repr (P.eval (eK i)) : Fin m → F) ⬝ᵥ w ≠ 0).card := by
        refine Finset.card_bij (fun j _ => eW j) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · intro _ _ _ _ h; exact eW.injective h
        · intro w hw
          refine ⟨eW.symm w, ?_, eW.apply_symm_apply w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.apply_symm_apply] at hw ⊢; exact hw
      rw [hcard_eq]
      by_cases hne : P.eval (eK i) = 0
      · simp [hne, dotProduct]
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hvec_ne : (pb.repr (P.eval (eK i)) : Fin m → F) ≠ 0 := by
          intro h0
          apply hne
          exact pb.repr.injective (by rw [map_zero]; ext j; exact congrFun h0 j)
        exact card_filter_dotProduct_ne_zero hvec_ne
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    refine Finset.card_bij (fun i _ => eK i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro _ _ _ _ h; exact eK.injective h
    · intro α hα
      refine ⟨eK.symm α, ?_, eK.apply_symm_apply α⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply] at hα ⊢; exact hα
  rw [hnorm]
  exact ⟨Nat.mul_le_mul_right _ hr_ge, Nat.mul_le_mul_right _ hr_le⟩

/-! ### Abstract Lemma `lem:eps-biased` (`main.tex:281-293`) -/

/-- **Lemma `lem:eps-biased` (`main.tex:281-293`)**: for any `0 < ε < 1`, any finite field `F` of
size `q`, and any `n : ℕ`, there exist `N ≤ (q * n / ε) ^ 2` and an injective linear map
`C : F ^ n →ₗ[F] F ^ N` such that every nonzero `x ∈ F ^ n` satisfies
`(1 - ε) * (1 - 1 / q) * N ≤ ‖C x‖₀ ≤ (1 - 1 / q) * N`. -/
theorem exists_eps_biased_code (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∃ (N : ℕ) (C : (Fin n → F) →ₗ[F] (Fin N → F)),
      (N : ℝ) ≤ ((Fintype.card F : ℝ) * (n : ℝ) / ε) ^ 2 ∧
      Function.Injective C ∧
      ∀ x : Fin n → F, x ≠ 0 →
        (1 - ε) * (1 - 1 / (Fintype.card F : ℝ)) * (N : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧
        (hammingNorm (C x) : ℝ) ≤ (1 - 1 / (Fintype.card F : ℝ)) * (N : ℝ) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, by simp, fun x y _ => Subsingleton.elim x y, fun x hx => ?_⟩
    exact absurd (Subsingleton.elim x 0) hx
  -- Pick smallest `m ≥ 1` with `n ≤ ε * q ^ m`
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (n : ℝ) ≤ ε * (q : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) / ε)
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have hpow : (m + 1 : ℝ) ≤ (q : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_pow_self (by omega : 1 < q)).le
    have h1 : (n : ℝ) / ε ≤ (q : ℝ) ^ (m + 1) := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hε0).1 h1
  classical
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ (n : ℝ) ≤ ε * (q : ℝ) ^ m := Nat.find_spec hex
  have hm1 : 1 ≤ m := hm_spec.1
  have hm_le : (n : ℝ) ≤ ε * (q : ℝ) ^ m := hm_spec.2
  have hQ_upper : ((q ^ m : ℕ) : ℝ) ≤ (q : ℝ) * (n : ℝ) / ε := by
    by_cases hm_eq : m = 1
    · rw [hm_eq, pow_one]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hε0]
      nlinarith
    · have hm_prev : m - 1 < m := by omega
      have hnot := Nat.find_min hex hm_prev
      push Not at hnot
      have hlt : ε * (q : ℝ) ^ (m - 1) < (n : ℝ) := hnot (by omega)
      have hpow : ((q ^ m : ℕ) : ℝ) = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
        rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel hm1]
      rw [hpow, le_div_iff₀ hε0]
      nlinarith
  -- Construct F_Q = AdjoinRoot f of degree m over F
  obtain ⟨f, hf_mon, hf_irr, hf_deg⟩ := exists_monic_irreducible_natDegree_eq F (by omega : m ≠ 0)
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let pb : Module.Basis (Fin m) F K :=
    (AdjoinRoot.powerBasisAux' hf_mon).reindex (finCongr hf_deg)
  have : Module.Finite F K := Module.Finite.of_basis pb
  have hKfin : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = q ^ m := by
    have h1 := Module.card_eq_pow_finrank (K := F) (V := K)
    have h2 : Module.finrank F K = m := by
      rw [Module.finrank_eq_card_basis pb, Fintype.card_fin]
    simpa [h2, q] using h1
  -- Use `eW' : Fin (q ^ m) ≃ (Fin m → F)` directly via `Fintype.equivFinOfCardEq`
  let eW' : Fin (q ^ m) ≃ (Fin m → F) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin, q])).symm
  let eK' : Fin (q ^ m) ≃ K := (Fintype.equivFinOfCardEq hKcard).symm
  let N := q ^ m * q ^ m
  -- RS + Hadamard linear map `C : (Fin n → F) →ₗ[F] (Fin N → F)`
  let evalAt : K → (Fin n → F) →ₗ[F] K := fun α =>
    { toFun := fun x => ∑ k : Fin n, (x k) • (α ^ k.val)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  let C : (Fin n → F) →ₗ[F] (Fin N → F) :=
    { toFun := fun x idx =>
        let p := finProdFinEquiv.symm idx
        (pb.repr (evalAt (eK' p.1) x) : Fin m → F) ⬝ᵥ eW' p.2
      map_add' := fun x y => by
        ext idx
        simp [map_add, add_dotProduct]
      map_smul' := fun c x => by
        ext idx
        simp [map_smul, smul_dotProduct] }
  have hN_le : (N : ℝ) ≤ ((q : ℝ) * (n : ℝ) / ε) ^ 2 := by
    have hN : (N : ℝ) = ((q ^ m : ℕ) : ℝ) ^ 2 := by
      simp only [N, Nat.cast_mul, sq]
    rw [hN]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_upper 2
  have hweight : ∀ x : Fin n → F, x ≠ 0 →
      (1 - ε) * (1 - 1 / (q : ℝ)) * (N : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧
      (hammingNorm (C x) : ℝ) ≤ (1 - 1 / (q : ℝ)) * (N : ℝ) := by
    intro x hx0
    -- Lift `x` to a nonzero polynomial `P : K[X]` of degree `< n`
    let P : K[X] := ∑ k : Fin n, Polynomial.C (algebraMap F K (x k)) * Polynomial.X ^ k.val
    have hPeval : ∀ α : K, P.eval α = evalAt α x := fun α => by
      rw [show P.eval α = Polynomial.evalRingHom α P from rfl, map_sum]
      simp [evalAt, Polynomial.coe_evalRingHom, Algebra.smul_def]
    have hPcoeff : ∀ k : Fin n, P.coeff k.val = algebraMap F K (x k) := fun k => by
      rw [show P = ∑ j : Fin n, Polynomial.C (algebraMap F K (x j)) * Polynomial.X ^ j.val from rfl,
        coeff_finset_sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Fin.val_ne_of_ne hj.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hPne : P ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hx0
      intro h0
      have := hPcoeff k₀
      rw [h0, Polynomial.coeff_zero] at this
      exact hk₀ ((algebraMap F K).injective (by simpa using this.symm))
    have hPdeg : P.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
      rw [show P = ∑ k : Fin n, Polynomial.C (algebraMap F K (x k)) * Polynomial.X ^ k.val from rfl,
        coeff_finset_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : j ≠ k.val := by omega
      simp [hne]
    -- Count nonzero evaluations of `P` on `K`
    let r := (Finset.univ.filter fun α : K => P.eval α ≠ 0).card
    have hr_le : r ≤ q ^ m := by
      calc r ≤ (Finset.univ : Finset K).card := Finset.card_filter_le _ _
        _ = q ^ m := by rw [Finset.card_univ, hKcard]
    have hroots : (Finset.univ.filter fun α : K => P.eval α = 0).card ≤ n - 1 := by
      calc (Finset.univ.filter fun α : K => P.eval α = 0).card
          ≤ P.roots.toFinset.card := by
            refine Finset.card_le_card fun α hα => ?_
            simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
            exact (Finset.mem_filter.1 hα).2
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ n - 1 := hPdeg
    have hr_ge : q ^ m - (n - 1) ≤ r := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (fun α => P.eval α = 0)
      rw [Finset.card_univ, hKcard] at hpart
      have hr_eq : (Finset.univ.filter fun α : K => ¬ P.eval α = 0).card = r := rfl
      omega
    -- Relate `hammingNorm (C x)` to `r` via the `q`-ary Hadamard weight formula
    have hnorm : q * hammingNorm (C x) = r * ((q - 1) * q ^ m) := by
      have hsum : hammingNorm (C x) =
          ∑ i : Fin (q ^ m),
            (Finset.univ.filter fun j : Fin (q ^ m) =>
              (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ eW' j ≠ 0).card := by
        simp only [hammingNorm]
        have hbij : (Finset.univ.filter fun idx : Fin N => C x idx ≠ 0).card =
            (Finset.univ.filter fun p : Fin (q ^ m) × Fin (q ^ m) =>
              (pb.repr (evalAt (eK' p.1) x) : Fin m → F) ⬝ᵥ eW' p.2 ≠ 0).card := by
          refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
          · intro idx hidx
            rw [Finset.mem_filter] at hidx ⊢
            exact ⟨Finset.mem_univ _, hidx.2⟩
          · intro _ _ _ _ h; exact finProdFinEquiv.symm.injective h
          · intro p hp
            rw [Finset.mem_filter] at hp
            refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            change (pb.repr (evalAt (eK' (finProdFinEquiv.symm (finProdFinEquiv p)).1) x) :
              Fin m → F) ⬝ᵥ eW' (finProdFinEquiv.symm (finProdFinEquiv p)).2 ≠ 0
            rw [finProdFinEquiv.symm_apply_apply]
            exact hp.2
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
      rw [hsum, Finset.mul_sum]
      have hterm : ∀ i : Fin (q ^ m),
          q * (Finset.univ.filter fun j : Fin (q ^ m) =>
            (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ eW' j ≠ 0).card =
          if P.eval (eK' i) ≠ 0 then (q - 1) * q ^ m else 0 := by
        intro i
        have hcard_eq : (Finset.univ.filter fun j : Fin (q ^ m) =>
            (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ eW' j ≠ 0).card =
            (Finset.univ.filter fun w : Fin m → F =>
              (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ w ≠ 0).card := by
          refine Finset.card_bij (fun j _ => eW' j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          · intro _ _ _ _ h; exact eW'.injective h
          · intro w hw
            refine ⟨eW'.symm w, ?_, eW'.apply_symm_apply w⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply] at hw ⊢; exact hw
        rw [hcard_eq, hPeval]
        by_cases hne : evalAt (eK' i) x = 0
        · simp [hne, dotProduct]
        · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
          have hvec_ne : (pb.repr (evalAt (eK' i) x) : Fin m → F) ≠ 0 := by
            intro h0
            apply hne
            exact pb.repr.injective (by rw [map_zero]; ext j; exact congrFun h0 j)
          exact card_filter_dotProduct_ne_zero hvec_ne
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul]
      congr 1
      refine Finset.card_bij (fun i _ => eK' i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro _ _ _ _ h; exact eK'.injective h
      · intro α hα
        refine ⟨eK'.symm α, ?_, eK'.apply_symm_apply α⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply] at hα ⊢; exact hα
    -- Convert `q * hammingNorm (C x) = r * ((q - 1) * q ^ m)` to real inequalities
    have hnormR : (q : ℝ) * (hammingNorm (C x) : ℝ) = (r : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ m) := by
      have h1 : (q : ℝ) * (hammingNorm (C x) : ℝ) =
          (r : ℝ) * (((q - 1 : ℕ) : ℝ) * ((q ^ m : ℕ) : ℝ)) := by exact_mod_cast hnorm
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow] at h1
      exact h1
    have hN_eq : (N : ℝ) = (q : ℝ) ^ m * (q : ℝ) ^ m := by
      simp only [N, Nat.cast_mul, Nat.cast_pow]
    have h1q : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp
    have hr_leR : (r : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast hr_le
    have hr_geR : (1 - ε) * (q : ℝ) ^ m ≤ (r : ℝ) := by
      have h1 : (q : ℝ) ^ m - (n : ℝ) ≤ (r : ℝ) := by
        have hle_qm : n - 1 ≤ q ^ m := by
          have : (n : ℝ) ≤ (q : ℝ) ^ m := by nlinarith [pow_pos hqR m]
          have : n ≤ q ^ m := by exact_mod_cast this
          omega
        have hsub : ((q ^ m - (n - 1) : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
        rw [Nat.cast_sub hle_qm, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one] at hsub
        linarith
      linarith
    have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      linarith
    have hqm_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ m := by positivity
    constructor
    · rw [hN_eq]
      have hmul : (q : ℝ) * ((1 - ε) * (1 - 1 / (q : ℝ)) * ((q : ℝ) ^ m * (q : ℝ) ^ m)) =
          ((1 - ε) * (q : ℝ) ^ m) * (((q : ℝ) - 1) * (q : ℝ) ^ m) := by
        field_simp
      have hle' : ((1 - ε) * (q : ℝ) ^ m) * (((q : ℝ) - 1) * (q : ℝ) ^ m) ≤
          (r : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hr_geR (mul_nonneg hq1_nonneg hqm_nonneg)
      nlinarith
    · rw [hN_eq]
      have hmul : (q : ℝ) * ((1 - 1 / (q : ℝ)) * ((q : ℝ) ^ m * (q : ℝ) ^ m)) =
          (q : ℝ) ^ m * (((q : ℝ) - 1) * (q : ℝ) ^ m) := by
        field_simp
      have hle' : (r : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ m) ≤
          (q : ℝ) ^ m * (((q : ℝ) - 1) * (q : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hr_leR (mul_nonneg hq1_nonneg hqm_nonneg)
      nlinarith
  refine ⟨N, C, hN_le, ?_, hweight⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hlb := (hweight x hx0).1
  rw [hx, hammingNorm_zero, Nat.cast_zero] at hlb
  have hpos : (0 : ℝ) < (1 - ε) * (1 - 1 / (q : ℝ)) * (N : ℝ) := by
    have h1 : (0 : ℝ) < 1 - ε := by linarith
    have h2 : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
      have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
      rw [sub_pos, div_lt_one hqR]
      exact this
    have h3 : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := mul_pos (pow_pos (by omega) m) (pow_pos (by omega) m)
      exact_mod_cast this
    positivity
  linarith

/-- Counterexample for `ε = 2`, `F = ZMod 2`, `n = 1` showing that Lemma `lem:eps-biased`
(`main.tex:281-284`) requires `ε < 1` (or `ε < 1 / 2` as in `main.tex:286`) for an injective
linear error-correcting code: with `N ≤ (2 * 1 / 2) ^ 2 = 1`, no injective linear map
`C : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)` satisfies `‖C x‖₀ ≤ (1 - 1 / 2) * N` for all
nonzero `x`. -/
theorem not_eps_biased_injective_of_eps_two :
    ¬ ∃ (N : ℕ) (C : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)),
        (N : ℝ) ≤ ((Fintype.card (ZMod 2) : ℝ) * (1 : ℝ) / 2) ^ 2 ∧
        Function.Injective C ∧
        ∀ x : Fin 1 → ZMod 2, x ≠ 0 →
          (hammingNorm (C x) : ℝ) ≤ (1 - 1 / (Fintype.card (ZMod 2) : ℝ)) * (N : ℝ) := by
  rintro ⟨N, C, hNle, hCinj, hCwt⟩
  rw [ZMod.card] at hNle hCwt
  have hN1 : N ≤ 1 := by
    norm_num at hNle
    exact hNle
  let x : Fin 1 → ZMod 2 := fun _ => 1
  have hx0 : x ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hCx0 : C x ≠ 0 := fun h => hx0 (hCinj (by rwa [map_zero]))
  have hpos : 1 ≤ hammingNorm (C x) := hammingNorm_pos_iff.2 hCx0
  have hub := hCwt x hx0
  have hposR : (1 : ℝ) ≤ (hammingNorm (C x) : ℝ) := by exact_mod_cast hpos
  have hN1R : (N : ℝ) ≤ 1 := by exact_mod_cast hN1
  norm_num at hub
  linarith

end Papers.arxiv_2503_11131
