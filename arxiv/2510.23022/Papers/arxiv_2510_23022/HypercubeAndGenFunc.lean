module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Asymptotics.Defs

import TauCeti.RingTheory.PowerSeries.Geometric
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Intermediate Value Theorem, Dimension Reduction, and Generating Functions

Formalization of Sections 4.3.1–4.3.2 of Isaac Rajagopal, *Possible Sizes of Sumsets*
(`arXiv:2510.23022`, Discrete Analysis 2026):

* Discrete hypercube intermediate value theorem (`lemmahypercubeIVT`) for entrywise nonincreasing
  integer-valued functions on `[1, n_0] × ⋯ × [1, n_{d-1}]`.
* Dimension reduction (`lemmadimension`, `mem_sumsetSizeSet_of_fin_pi`) showing that sumset size
  tuples in `ℤ^r` coincide with those in `ℤ`.
* Disjoint union construction `disjointUnion` in `ℤ^(r + s + 2)` and multiplicativity of the
  sumset generating function `genFunc` (`lemmagenfunc`).
* Power series asymptotic classes `SeriesBigO`, `SeriesThetaPos`, truncation equivalence
  `SeriesTruncEq`, the product stability lemma `lemmaProductsofGenFuncs`, finite-order
  quantitative coefficient bounds (`coeff_mul_one_sub_prod_bound`), and the binomial-coefficient
  expansion `inv_one_sub_X_coeff` of `(1 - X)⁻ᶜ`.

## Main declarations

* `Papers.arxiv_2510_23022.hypercubeBox`, `Papers.arxiv_2510_23022.stepMax`,
  `Papers.arxiv_2510_23022.dropMin`
* `Papers.arxiv_2510_23022.lemmahypercubeIVT`
* `Papers.arxiv_2510_23022.lemmadimension`
* `Papers.arxiv_2510_23022.mem_sumsetSizeSet_of_fin_pi`
* `Papers.arxiv_2510_23022.disjointUnion`, `Papers.arxiv_2510_23022.genFunc`,
  `Papers.arxiv_2510_23022.lemmagenfunc`
* `Papers.arxiv_2510_23022.SeriesBigO`, `Papers.arxiv_2510_23022.SeriesThetaPos`,
  `Papers.arxiv_2510_23022.SeriesTruncEq`
* `Papers.arxiv_2510_23022.lemmaProductsofGenFuncs`
* `Papers.arxiv_2510_23022.coeff_mul_one_sub_prod_bound`
* `Papers.arxiv_2510_23022.inv_one_sub_X_coeff`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Sections 4.3.1–4.3.2:
* Lemma `\label{lemmahypercubeIVT}` (L550–553, proof L567–573): `lemmahypercubeIVT`.
* Lemma `\label{lemmadimension}` (L576–583): `lemmadimension`.
* Definition `\label{defDisjointUnion}` (L587–589): `disjointUnion`.
* Definition `\label{defGenFunc}` (L591–593): `genFunc`.
* Lemma `\label{lemmagenfunc}` (L596–601): `lemmagenfunc`.
* Definitions `O[[\cdot]]`, `\Theta_+[[\cdot]]`, `\equiv` (L608–610):
  `SeriesBigO`, `SeriesThetaPos`, `SeriesTruncEq`.
* Lemma `\label{lemmaProductsofGenFuncs}` (L614–621): `lemmaProductsofGenFuncs`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section HypercubeIVT

/-- The discrete hypercube box `[1, n 0] × ⋯ × [1, n (d - 1)]` in `Fin d → ℕ`. -/
def hypercubeBox {d : ℕ} (n : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Icc 1 (n i)

theorem hypercubeBox_def {d : ℕ} (n : Fin d → ℕ) :
    hypercubeBox n = Fintype.piFinset fun i ↦ Finset.Icc 1 (n i) := by
  rfl

@[simp]
theorem mem_hypercubeBox_iff {d : ℕ} {n : Fin d → ℕ} {x : Fin d → ℕ} :
    x ∈ hypercubeBox n ↔ ∀ i, 1 ≤ x i ∧ x i ≤ n i := by
  simp [hypercubeBox, Finset.mem_Icc]

/-- The all-ones corner belongs to `hypercubeBox n` whenever `∀ i, 1 ≤ n i`. -/
theorem mem_hypercubeBox_one {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (fun _ ↦ 1) ∈ hypercubeBox n :=
  mem_hypercubeBox_iff.mpr fun i ↦ ⟨le_rfl, hn i⟩

/-- `hypercubeBox n` is nonempty whenever `∀ i, 1 ≤ n i`. -/
theorem hypercubeBox_nonempty {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (hypercubeBox n).Nonempty :=
  ⟨fun _ ↦ 1, mem_hypercubeBox_one hn⟩

/-- Updating one coordinate of a point in `hypercubeBox n` within bounds stays in the box. -/
theorem update_mem_hypercubeBox {d : ℕ} {n : Fin d → ℕ} {x : Fin d → ℕ}
    (hx : x ∈ hypercubeBox n) {i : Fin d} {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n i) :
    Function.update x i a ∈ hypercubeBox n := by
  rw [mem_hypercubeBox_iff] at hx ⊢
  intro j
  by_cases hj : j = i
  · subst hj
    simp [ha1, han]
  · simp [hj, hx j]

/-- Maximum one-step drop of `f` along coordinate `i` over `hypercubeBox n`, returning `0` when
no coordinate-`i` increment remains in the box. -/
noncomputable def stepMax {d : ℕ} (n : Fin d → ℕ) (f : (Fin d → ℕ) → ℤ) (i : Fin d) : ℤ := by
  classical
  exact if hne : ((hypercubeBox n).filter fun x ↦ x i + 1 ≤ n i).Nonempty then
    ((hypercubeBox n).filter fun x ↦ x i + 1 ≤ n i).sup' hne
      fun x ↦ f x - f (Function.update x i (x i + 1))
  else 0

/-- Minimum total drop of `f` from `1` to `n i` in coordinate `i` over `hypercubeBox n`,
returning `0` when `hypercubeBox n` is empty. -/
noncomputable def dropMin {d : ℕ} (n : Fin d → ℕ) (f : (Fin d → ℕ) → ℤ) (i : Fin d) : ℤ := by
  classical
  exact if hne : (hypercubeBox n).Nonempty then
    (hypercubeBox n).inf' hne fun x ↦
      f (Function.update x i 1) - f (Function.update x i (n i))
  else 0

/-- Every one-step drop along coordinate `i` is bounded above by `stepMax n f i`. -/
theorem le_stepMax {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ} {i : Fin d}
    {x : Fin d → ℕ} (hx : x ∈ hypercubeBox n) (hxi : x i + 1 ≤ n i) :
    f x - f (Function.update x i (x i + 1)) ≤ stepMax n f i := by
  classical
  have hmem : x ∈ (hypercubeBox n).filter fun y ↦ y i + 1 ≤ n i :=
    Finset.mem_filter.mpr ⟨hx, hxi⟩
  rw [stepMax]
  split_ifs with hne
  · exact Finset.le_sup' (fun y ↦ f y - f (Function.update y i (y i + 1))) hmem
  · exact absurd ⟨x, hmem⟩ hne

/-- Variant of `le_stepMax` for a point updated at coordinate `i` to `a` with `1 ≤ a` and
`a + 1 ≤ n i`. -/
theorem sub_succ_le_stepMax {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ} {i : Fin d}
    {x : Fin d → ℕ} (hx : x ∈ hypercubeBox n) {a : ℕ} (ha1 : 1 ≤ a) (han : a + 1 ≤ n i) :
    f (Function.update x i a) - f (Function.update x i (a + 1)) ≤ stepMax n f i := by
  have hx' : Function.update x i a ∈ hypercubeBox n :=
    update_mem_hypercubeBox hx ha1 (by omega)
  have hle := le_stepMax (f := f) (i := i) hx' (by simpa using han)
  simpa [Function.update_idem] using hle

/-- Upper bound for `stepMax n f i` from a uniform nonnegatively-bounded one-step difference. -/
theorem stepMax_le {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ} {i : Fin d} {M : ℤ}
    (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ hypercubeBox n, x i + 1 ≤ n i →
      f x - f (Function.update x i (x i + 1)) ≤ M) :
    stepMax n f i ≤ M := by
  classical
  rw [stepMax]
  split_ifs with hne
  · refine Finset.sup'_le hne _ fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    exact hM x hx.1 hx.2
  · exact hM0

/-- `stepMax n f i` is nonnegative whenever `f` is entrywise nonincreasing on `hypercubeBox n`. -/
theorem stepMax_nonneg {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ}
    (hmono : ∀ x ∈ hypercubeBox n, ∀ i, x i + 1 ≤ n i →
      f (Function.update x i (x i + 1)) ≤ f x)
    (i : Fin d) : 0 ≤ stepMax n f i := by
  classical
  rw [stepMax]
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    have hmem := Finset.mem_filter.mp hx
    have hle : 0 ≤ f x - f (Function.update x i (x i + 1)) :=
      sub_nonneg.mpr (hmono x hmem.1 i hmem.2)
    exact le_trans hle (Finset.le_sup' (fun y ↦ f y - f (Function.update y i (y i + 1))) hx)
  · exact le_rfl

/-- `dropMin n f i` is bounded above by the endpoint drop at any `x ∈ hypercubeBox n`. -/
theorem dropMin_le {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ} {i : Fin d}
    {x : Fin d → ℕ} (hx : x ∈ hypercubeBox n) :
    dropMin n f i ≤ f (Function.update x i 1) - f (Function.update x i (n i)) := by
  classical
  rw [dropMin]
  split_ifs with hne
  · exact Finset.inf'_le (fun y ↦ f (Function.update y i 1) - f (Function.update y i (n i))) hx
  · exact absurd ⟨x, hx⟩ hne

/-- `dropMin n f i` is bounded above by `f x - f (Function.update x i (n i))` when `x i = 1`. -/
theorem dropMin_le_sub_endpoints {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ} {i : Fin d}
    {x : Fin d → ℕ} (hx : x ∈ hypercubeBox n) (hxi : x i = 1) :
    dropMin n f i ≤ f x - f (Function.update x i (n i)) := by
  have h := dropMin_le (f := f) (i := i) hx
  rwa [← hxi, Function.update_eq_self] at h

/-- Lower bound for `dropMin n f i` when `hypercubeBox n` is nonempty. -/
theorem le_dropMin {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ} {i : Fin d} {M : ℤ}
    (hne : (hypercubeBox n).Nonempty)
    (hM : ∀ x ∈ hypercubeBox n,
      M ≤ f (Function.update x i 1) - f (Function.update x i (n i))) :
    M ≤ dropMin n f i := by
  classical
  rw [dropMin]
  split_ifs
  exact Finset.le_inf' hne _ hM

private lemma antitone_update_coord {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ}
    (hmono : ∀ x ∈ hypercubeBox n, ∀ i, x i + 1 ≤ n i →
      f (Function.update x i (x i + 1)) ≤ f x)
    {x : Fin d → ℕ} (hx : x ∈ hypercubeBox n) (i : Fin d) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n i) :
    f (Function.update x i b) ≤ f (Function.update x i a) := by
  induction b with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ih' := ih (by omega) (by omega)
      have hxk : Function.update x i k ∈ hypercubeBox n :=
        update_mem_hypercubeBox hx (by omega) (by omega)
      have hstep := hmono (Function.update x i k) hxk i (by simp [hb])
      simp only [Function.update_self, Function.update_idem] at hstep
      exact le_trans hstep ih'

private lemma antitone_hypercubeBox {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ}
    (hmono : ∀ x ∈ hypercubeBox n, ∀ i, x i + 1 ≤ n i →
      f (Function.update x i (x i + 1)) ≤ f x)
    {x₁ x₂ : Fin d → ℕ} (hx₁ : x₁ ∈ hypercubeBox n) (hx₂ : x₂ ∈ hypercubeBox n)
    (hle : ∀ j, x₂ j ≤ x₁ j) : f x₁ ≤ f x₂ := by
  have hrec : ∀ (k : ℕ) (y₁ : Fin d → ℕ), y₁ ∈ hypercubeBox n →
      (∀ j, x₂ j ≤ y₁ j) → (∀ j : Fin d, k ≤ j.1 → y₁ j = x₂ j) → f y₁ ≤ f x₂ := by
    intro k
    induction k with
    | zero =>
      intro y₁ _ _ heq
      rw [show y₁ = x₂ from funext fun j ↦ heq j (Nat.zero_le _)]
    | succ k ih =>
      intro y₁ hy₁ hyle heq
      by_cases hk : k < d
      · let i : Fin d := ⟨k, hk⟩
        let y' : Fin d → ℕ := Function.update y₁ i (x₂ i)
        have hx₂i := mem_hypercubeBox_iff.mp hx₂ i
        have hy₁i := mem_hypercubeBox_iff.mp hy₁ i
        have hy' : y' ∈ hypercubeBox n := update_mem_hypercubeBox hy₁ hx₂i.1 hx₂i.2
        have hy'_le : ∀ j, x₂ j ≤ y' j := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp [y']
          · simp [y', hj, hyle j]
        have hy'_eq : ∀ j : Fin d, k ≤ j.1 → y' j = x₂ j := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp [y']
          · have hkj : k + 1 ≤ j.1 := by
              have : j.1 ≠ k := fun heq_k ↦ hji (Fin.ext heq_k)
              omega
            simpa [y', hji] using heq j hkj
        have hcoord := antitone_update_coord hmono hy₁ i hx₂i.1 (hyle i) hy₁i.2
        rw [Function.update_eq_self] at hcoord
        exact le_trans hcoord (ih y' hy' hy'_le hy'_eq)
      · exact ih y₁ hy₁ hyle fun j hj ↦ heq j (by omega)
  exact hrec d x₁ hx₁ hle fun j hj ↦ absurd j.2 (by omega)

/-- `dropMin n f i` is nonnegative whenever `f` is entrywise nonincreasing on `hypercubeBox n`. -/
theorem dropMin_nonneg {d : ℕ} {n : Fin d → ℕ} {f : (Fin d → ℕ) → ℤ}
    (hmono : ∀ x ∈ hypercubeBox n, ∀ i, x i + 1 ≤ n i →
      f (Function.update x i (x i + 1)) ≤ f x)
    (i : Fin d) : 0 ≤ dropMin n f i := by
  classical
  rw [dropMin]
  split_ifs with hne
  · refine Finset.le_inf' hne _ fun x hx ↦ ?_
    have hmem := mem_hypercubeBox_iff.mp hx i
    exact sub_nonneg.mpr (antitone_update_coord hmono hx i le_rfl (by omega) le_rfl)
  · exact le_rfl

private def prefixSlice {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (y : Fin d → ℕ) :
    Finset (Fin d → ℕ) :=
  (hypercubeBox n).filter fun x ↦ ∀ j : Fin d, m < j.1 → x j = y j

private def topPrefix {d : ℕ} (n : Fin d → ℕ) (m : ℕ) (y : Fin d → ℕ) : Fin d → ℕ :=
  fun j ↦ if j.1 ≤ m then n j else y j

private def botPrefix {d : ℕ} (m : ℕ) (y : Fin d → ℕ) : Fin d → ℕ :=
  fun j ↦ if j.1 ≤ m then 1 else y j

private lemma topPrefix_mem {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) (m : ℕ)
    {y : Fin d → ℕ} (hy : y ∈ hypercubeBox n) : topPrefix n m y ∈ hypercubeBox n := by
  rw [mem_hypercubeBox_iff] at hy ⊢
  intro j; dsimp [topPrefix]; split_ifs
  · exact ⟨hn j, le_rfl⟩
  · exact hy j

private lemma botPrefix_mem {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i) (m : ℕ)
    {y : Fin d → ℕ} (hy : y ∈ hypercubeBox n) : botPrefix m y ∈ hypercubeBox n := by
  rw [mem_hypercubeBox_iff] at hy ⊢
  intro j; dsimp [botPrefix]; split_ifs
  · exact ⟨le_rfl, hn j⟩
  · exact hy j

/-- Hypercube Intermediate Value Theorem: if `f : hypercubeBox n → ℤ` is entrywise
nonincreasing, its first-coordinate maximum one-step drop satisfies `stepMax n f ⟨0, hd⟩ = 1`,
and `stepMax n f (i + 1) ≤ dropMin n f i` for every `i + 1 < d`, then the image of `f` on
`hypercubeBox n` equals the closed integer interval `[f n, f (fun _ ↦ 1)]`. -/
theorem lemmahypercubeIVT {d : ℕ} (hd : 1 ≤ d) {n : Fin d → ℕ} (hn : ∀ i, 1 ≤ n i)
    {f : (Fin d → ℕ) → ℤ}
    (hmono : ∀ x ∈ hypercubeBox n, ∀ i (_hi : x i + 1 ≤ n i),
      f (Function.update x i (x i + 1)) ≤ f x)
    (hδ1 : stepMax n f ⟨0, hd⟩ = 1)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < d),
      stepMax n f ⟨i + 1, hi⟩ ≤ dropMin n f ⟨i, by omega⟩) :
    ((hypercubeBox n).image f : Set ℤ) = Set.Icc (f n) (f fun _ ↦ 1) := by
  have hind : ∀ (m : ℕ), m < d → ∀ y ∈ hypercubeBox n,
      ((prefixSlice n m y).image f : Set ℤ) =
        Set.Icc (f (topPrefix n m y)) (f (botPrefix m y)) := by
    intro m
    induction m with
    | zero =>
      intro hm y hy
      let i0 : Fin d := ⟨0, hm⟩
      let g : ℕ → ℤ := fun a ↦ f (Function.update y i0 a)
      have hset : ((prefixSlice n 0 y).image f : Set ℤ) = g '' (Set.Icc 1 (n i0)) := by
        ext z
        simp only [Finset.mem_coe, Finset.mem_image, prefixSlice, Finset.mem_filter,
          mem_hypercubeBox_iff, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨x, ⟨hx, htail⟩, rfl⟩
          refine ⟨x i0, hx i0, ?_⟩
          have hx_eq : Function.update y i0 (x i0) = x := funext fun j ↦ by
            by_cases hj : j = i0
            · subst hj; simp
            · have hjpos : 0 < j.1 := by have : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega
              simp [hj, htail j hjpos]
          simp [g, hx_eq]
        · rintro ⟨a, ha, rfl⟩
          refine ⟨Function.update y i0 a,
            ⟨mem_hypercubeBox_iff.mp (update_mem_hypercubeBox hy ha.1 ha.2), fun j hj ↦ ?_⟩, rfl⟩
          have hji : j ≠ i0 := fun heq ↦ by subst heq; exact absurd hj (by simp [i0])
          simp [hji]
      have htop : topPrefix n 0 y = Function.update y i0 (n i0) := funext fun j ↦ by
        by_cases hj : j = i0
        · subst hj; simp [topPrefix, i0]
        · have hjpos : ¬ j.1 ≤ 0 := by have : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega
          simp [topPrefix, hj, hjpos]
      have hbot : botPrefix 0 y = Function.update y i0 1 := funext fun j ↦ by
        by_cases hj : j = i0
        · subst hj; simp [botPrefix, i0]
        · have hjpos : ¬ j.1 ≤ 0 := by have : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega
          simp [botPrefix, hj, hjpos]
      have hinterval : ∀ k, 1 ≤ k → k ≤ n i0 → g '' (Set.Icc 1 k) = Set.Icc (g k) (g 1) := by
        intro k hk1 hkn
        induction k with
        | zero => omega
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
          · have ht0 : t = 0 := by omega
            subst ht0; simp
          · have ht1 : 1 ≤ t := by omega
            have hIcc : Set.Icc 1 (t + 1) = insert (t + 1) (Set.Icc 1 t) := by
              ext a; simp only [Set.mem_Icc, Set.mem_insert_iff]; omega
            rw [hIcc, Set.image_insert_eq, ih ht1 (by omega)]
            have hxt : Function.update y i0 t ∈ hypercubeBox n :=
              update_mem_hypercubeBox hy ht1 (by omega)
            have hdec : g (t + 1) ≤ g t := by
              have hle := hmono (Function.update y i0 t) hxt i0 (by simpa using hkn)
              simpa [g, Function.update_idem] using hle
            have hdiff : g t - g (t + 1) ≤ 1 := by
              have hle := sub_succ_le_stepMax (f := f) hy ht1 hkn
              have hδ1' : stepMax n f i0 = 1 := hδ1
              simpa [g, hδ1'] using hle
            have hg1 : g t ≤ g 1 := antitone_update_coord hmono hy i0 le_rfl ht1 (by omega)
            ext z; simp only [Set.mem_insert_iff, Set.mem_Icc]; omega
      rw [hset, htop, hbot]
      exact hinterval (n i0) (hn i0) le_rfl
    | succ m ih =>
      intro hm1 y hy
      have ih' := ih (by omega)
      let i1 : Fin d := ⟨m + 1, hm1⟩
      let i0 : Fin d := ⟨m, by omega⟩
      let L : ℕ → ℤ := fun a ↦ f (topPrefix n m (Function.update y i1 a))
      let R : ℕ → ℤ := fun a ↦ f (botPrefix m (Function.update y i1 a))
      have hslice : prefixSlice n (m + 1) y =
          (Finset.Icc 1 (n i1)).biUnion fun a ↦ prefixSlice n m (Function.update y i1 a) := by
        ext x
        simp only [prefixSlice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
          mem_hypercubeBox_iff]
        constructor
        · rintro ⟨hx, htail⟩
          refine ⟨x i1, hx i1, hx, fun j hj ↦ ?_⟩
          by_cases hji : j = i1
          · subst hji; simp
          · have hjm : m + 1 < j.1 := by have : j.1 ≠ m + 1 := fun heq ↦ hji (Fin.ext heq); omega
            simp [hji, htail j hjm]
        · rintro ⟨a, _, hx, htail⟩
          refine ⟨hx, fun j hj ↦ ?_⟩
          have hji : j ≠ i1 := fun heq ↦ by subst heq; exact absurd hj (by simp [i1])
          simpa [hji] using htail j (by omega)
      have himg : ((prefixSlice n (m + 1) y).image f : Set ℤ) =
          ⋃ a ∈ Finset.Icc 1 (n i1), Set.Icc (L a) (R a) := by
        rw [hslice]
        ext z
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc,
          Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨x, ⟨a, ha, hxm⟩, rfl⟩
          refine ⟨a, ha, ?_⟩
          have hz := ih' (Function.update y i1 a) (update_mem_hypercubeBox hy (i := i1) ha.1 ha.2)
          rw [← hz]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hxm)
        · rintro ⟨a, ha, hza⟩
          have hz := ih' (Function.update y i1 a) (update_mem_hypercubeBox hy (i := i1) ha.1 ha.2)
          rw [← hz] at hza
          obtain ⟨x, hxm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hza)
          exact ⟨x, ⟨a, ha, hxm⟩, rfl⟩
      have htop_eq : topPrefix n (m + 1) y = topPrefix n m (Function.update y i1 (n i1)) :=
        funext fun j ↦ by
          by_cases hji : j = i1
          · subst hji; simp [topPrefix, i1]
          · have hjiff : (j.1 ≤ m + 1) ↔ (j.1 ≤ m) := by
              have : j.1 ≠ m + 1 := fun heq ↦ hji (Fin.ext heq); omega
            simp [topPrefix, hjiff, hji]
      have hbot_eq : botPrefix (m + 1) y = botPrefix m (Function.update y i1 1) :=
        funext fun j ↦ by
          by_cases hji : j = i1
          · subst hji; simp [botPrefix, i1]
          · have hjiff : (j.1 ≤ m + 1) ↔ (j.1 ≤ m) := by
              have : j.1 ≠ m + 1 := fun heq ↦ hji (Fin.ext heq); omega
            simp [botPrefix, hjiff, hji]
      have hLR_le : ∀ a, 1 ≤ a → a ≤ n i1 → L a ≤ R a := fun a ha1 han ↦ by
        have hy_a := update_mem_hypercubeBox hy (i := i1) ha1 han
        refine antitone_hypercubeBox hmono (topPrefix_mem hn m hy_a) (botPrefix_mem hn m hy_a) ?_
        intro j; dsimp [topPrefix, botPrefix]; split_ifs
        · exact hn j
        · exact le_rfl
      have hL_anti : ∀ a, 1 ≤ a → a + 1 ≤ n i1 → L (a + 1) ≤ L a := fun a ha1 han ↦ by
        have htop_a := topPrefix_mem hn m (update_mem_hypercubeBox hy (i := i1) ha1 (by omega))
        have hupd : Function.update (topPrefix n m (Function.update y i1 a)) i1 (a + 1) =
            topPrefix n m (Function.update y i1 (a + 1)) := funext fun j ↦ by
          by_cases hji : j = i1
          · subst hji; simp [topPrefix, show ¬ i1.1 ≤ m by simp [i1]]
          · simp [topPrefix, hji]
        have hi1_val : topPrefix n m (Function.update y i1 a) i1 = a := by
          simp [topPrefix, show ¬ i1.1 ≤ m by simp [i1]]
        have hle := hmono _ htop_a i1 (by rw [hi1_val]; exact han)
        rwa [hi1_val, hupd] at hle
      have hR_anti : ∀ a, 1 ≤ a → a + 1 ≤ n i1 → R (a + 1) ≤ R a := fun a ha1 han ↦ by
        have hbot_a := botPrefix_mem hn m (update_mem_hypercubeBox hy (i := i1) ha1 (by omega))
        have hupd : Function.update (botPrefix m (Function.update y i1 a)) i1 (a + 1) =
            botPrefix m (Function.update y i1 (a + 1)) := funext fun j ↦ by
          by_cases hji : j = i1
          · subst hji; simp [botPrefix, show ¬ i1.1 ≤ m by simp [i1]]
          · simp [botPrefix, hji]
        have hi1_val : botPrefix m (Function.update y i1 a) i1 = a := by
          simp [botPrefix, show ¬ i1.1 ≤ m by simp [i1]]
        have hle := hmono _ hbot_a i1 (by rw [hi1_val]; exact han)
        rwa [hi1_val, hupd] at hle
      have hoverlap : ∀ a, 1 ≤ a → a + 1 ≤ n i1 → L a ≤ R (a + 1) := fun a ha1 han ↦ by
        have hy_a := update_mem_hypercubeBox hy (i := i1) ha1 (by omega)
        let z : Fin d → ℕ := botPrefix m (Function.update y i1 a)
        have hz : z ∈ hypercubeBox n := botPrefix_mem hn m hy_a
        have hz_i0 : z i0 = 1 := by simp [z, botPrefix, show i0.1 ≤ m by simp [i0]]
        have hz_i1 : z i1 = a := by simp [z, botPrefix, show ¬ i1.1 ≤ m by simp [i1]]
        have hstep_R : R a - R (a + 1) ≤ stepMax n f i1 := by
          have hupd : Function.update z i1 (a + 1) =
              botPrefix m (Function.update y i1 (a + 1)) := funext fun j ↦ by
            by_cases hji : j = i1
            · subst hji; simp [botPrefix, show ¬ i1.1 ≤ m by simp [i1]]
            · simp [z, botPrefix, hji]
          have hle := le_stepMax (f := f) hz (by rw [hz_i1]; exact han)
          rwa [hz_i1, hupd] at hle
        let z' : Fin d → ℕ := Function.update z i0 (n i0)
        have hz' : z' ∈ hypercubeBox n := update_mem_hypercubeBox hz (hn i0) le_rfl
        have hdrop_z : dropMin n f i0 ≤ R a - f z' := dropMin_le_sub_endpoints hz hz_i0
        have hL_le_z' : L a ≤ f z' := by
          refine antitone_hypercubeBox hmono (topPrefix_mem hn m hy_a) hz' fun j ↦ ?_
          by_cases hji0 : j = i0
          · subst hji0; simp [z', topPrefix, show i0.1 ≤ m by simp [i0]]
          · simp only [z', Function.update_of_ne hji0, z, topPrefix, botPrefix]
            split_ifs
            · exact hn j
            · exact le_rfl
        have hgap : stepMax n f i1 ≤ dropMin n f i0 := hstep m hm1
        linarith
      have hunion : ∀ k, 1 ≤ k → k ≤ n i1 →
          (⋃ a ∈ Finset.Icc 1 k, Set.Icc (L a) (R a)) = Set.Icc (L k) (R 1) := by
        intro k hk1 hkn
        induction k with
        | zero => omega
        | succ t ihk =>
          rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
          · have ht0 : t = 0 := by omega
            subst ht0; simp
          · have ht1 : 1 ≤ t := by omega
            have ihk' := ihk ht1 (by omega)
            have hLt : L (t + 1) ≤ L t := hL_anti t ht1 hkn
            have hRt : R (t + 1) ≤ R t := hR_anti t ht1 hkn
            have hLR1 : L t ≤ R (t + 1) := hoverlap t ht1 hkn
            have hLRt : L (t + 1) ≤ R (t + 1) := hLR_le (t + 1) (by omega) hkn
            have hRt1 : R (t + 1) ≤ R 1 := by
              have hmonoR : ∀ u, 1 ≤ u → u ≤ t + 1 → R u ≤ R 1 := fun u hu1 hun ↦ by
                induction u with
                | zero => omega
                | succ v ihv =>
                  rcases Nat.eq_or_lt_of_le hu1 with heqv | _
                  · have hv0 : v = 0 := by omega
                    subst hv0; exact le_rfl
                  · exact le_trans (hR_anti v (by omega) (by omega)) (ihv (by omega) (by omega))
              exact hmonoR (t + 1) (by omega) le_rfl
            ext z
            simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
            constructor
            · rintro ⟨a, ⟨ha1, hat⟩, hzL, hzR⟩
              rcases Nat.eq_or_lt_of_le hat with rfl | hlt_a
              · exact ⟨hzL, le_trans hzR hRt1⟩
              · have hz_in : z ∈ Set.Icc (L t) (R 1) := by
                  rw [← ihk']
                  exact Set.mem_iUnion.mpr
                    ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩, ⟨hzL, hzR⟩⟩⟩
                exact ⟨le_trans hLt hz_in.1, hz_in.2⟩
            · rintro ⟨hzL, hzR⟩
              rcases le_or_gt z (R (t + 1)) with hleR | hgtR
              · exact ⟨t + 1, ⟨by omega, le_rfl⟩, hzL, hleR⟩
              · have hz_in : z ∈ Set.Icc (L t) (R 1) := ⟨le_trans hLR1 hgtR.le, hzR⟩
                rw [← ihk'] at hz_in
                obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hz_in
                obtain ⟨ha', hza'⟩ := Set.mem_iUnion.mp ha
                simp only [Finset.mem_Icc] at ha'
                exact ⟨a, ⟨ha'.1, by omega⟩, hza'⟩
      rw [himg, htop_eq, hbot_eq]
      exact hunion (n i1) (hn i1) le_rfl
  let oneVec : Fin d → ℕ := fun _ ↦ 1
  have htop_full : topPrefix n (d - 1) oneVec = n := funext fun j ↦ by
    have hj : j.1 ≤ d - 1 := Nat.le_pred_of_lt j.2
    dsimp [topPrefix]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
  have hbot_full : botPrefix (d - 1) oneVec = oneVec := funext fun j ↦ by
    have hj : j.1 ≤ d - 1 := Nat.le_pred_of_lt j.2
    dsimp [botPrefix]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
  have hslice_full : prefixSlice n (d - 1) oneVec = hypercubeBox n := by
    ext x
    simp only [prefixSlice, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ j hj
    exact absurd j.2 (by omega)
  have hres := hind (d - 1) (by omega) oneVec (mem_hypercubeBox_one hn)
  rw [hslice_full, htop_full, hbot_full] at hres
  exact hres

end HypercubeIVT

section DimensionReduction

private lemma nsmul_image_addMonoidHom {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] (φ : X →+ Y) (A : Finset X) (m : ℕ) :
    m • (A.image φ) = (m • A).image φ := by
  induction m with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    ext y
    simp only [Finset.mem_zero, Finset.mem_image, exists_eq_left, map_zero, eq_comm]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    ext y
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨x, hx, rfl⟩, v, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨x + a, ⟨x, hx, a, ha, rfl⟩, map_add φ x a⟩
    · rintro ⟨z, ⟨x, hx, a, ha, rfl⟩, rfl⟩
      exact ⟨φ x, ⟨x, hx, rfl⟩, φ a, ⟨a, ha, rfl⟩, (map_add φ x a).symm⟩

private lemma exists_int_finset_freiman_equiv {η : ℕ} (hη : 1 ≤ η) :
    ∀ r, 1 ≤ r → ∀ (A : Finset (Fin r → ℤ)),
      ∃ A' : Finset ℤ, A'.card = A.card ∧ ∀ m, 1 ≤ m → m ≤ η → (m • A').card = (m • A).card := by
  intro r
  induction r with
  | zero =>
    intro hr; omega
  | succ r ih =>
    intro _ A
    by_cases hr0 : r = 0
    · subst hr0
      let e : (Fin 1 → ℤ) →+ ℤ :=
        { toFun := fun x ↦ x 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have he_inj : Function.Injective e := fun x y hxy ↦ funext fun i ↦ by
        have hi : i = 0 := Subsingleton.elim i 0
        simpa [hi, e] using hxy
      refine ⟨A.image e, Finset.card_image_of_injective A he_inj, fun m _ _ ↦ ?_⟩
      rw [nsmul_image_addMonoidHom, Finset.card_image_of_injective _ he_inj]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      let M : ℕ := A.sup fun a ↦ Finset.univ.sup fun j : Fin (r + 1) ↦ (a j).natAbs
      let M' : ℕ := 2 * η * M + 1
      let i0 : Fin r := ⟨0, hr1⟩
      let j0 : Fin (r + 1) := ⟨0, by omega⟩
      let φ : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) :=
        { toFun := fun x i ↦
            if i.1 = 0 then x j0 + (M' : ℤ) * x (Fin.last r) else x i.castSucc
          map_zero' := by funext i; split_ifs <;> simp
          map_add' := fun x y ↦ by
            funext i; by_cases hi : i.1 = 0 <;> simp [hi]; ring }
      have hbound : ∀ m (x : Fin (r + 1) → ℤ), x ∈ m • A → ∀ j, (x j).natAbs ≤ m * M := by
        intro m
        induction m with
        | zero =>
          intro x hx j
          rw [zero_nsmul, Finset.mem_zero] at hx
          subst hx; simp
        | succ t iht =>
          intro x hx j
          rw [succ_nsmul, Finset.mem_add] at hx
          obtain ⟨u, hu, a, ha, rfl⟩ := hx
          have hu_b := iht u hu j
          have ha_b : (a j).natAbs ≤ M := by
            have h1 := Finset.le_sup (f := fun k : Fin (r + 1) ↦ (a k).natAbs) (Finset.mem_univ j)
            exact le_trans h1 (Finset.le_sup (f := fun b ↦
              Finset.univ.sup fun k : Fin (r + 1) ↦ (b k).natAbs) ha)
          have hadd := Int.natAbs_add_le (u j) (a j)
          rw [Pi.add_apply]
          nlinarith
      have hφ_inj : ∀ m, m ≤ η → Set.InjOn φ ((m • A : Finset (Fin (r + 1) → ℤ)) : Set _) := by
        intro m hm x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        have h0 : (φ x) i0 = (φ y) i0 := congrFun hxy i0
        have h0' : x j0 + (M' : ℤ) * x (Fin.last r) = y j0 + (M' : ℤ) * y (Fin.last r) := by
          simpa [φ, i0] using h0
        have hmul : (M' : ℤ) * (x (Fin.last r) - y (Fin.last r)) = y j0 - x j0 := by linarith
        have hnat : M' * (x (Fin.last r) - y (Fin.last r)).natAbs = (y j0 - x j0).natAbs := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
        have hxj := hbound m x hx j0
        have hyj := hbound m y hy j0
        have hdiff_le : (y j0 - x j0).natAbs ≤ 2 * η * M := by
          have h1 := Int.natAbs_sub_le (y j0) (x j0)
          nlinarith
        have hlast_zero : (x (Fin.last r) - y (Fin.last r)).natAbs = 0 := by
          have hlt : M' * (x (Fin.last r) - y (Fin.last r)).natAbs < M' := by
            rw [hnat]; exact Nat.lt_of_le_of_lt hdiff_le (Nat.lt_succ_self _)
          by_contra hne
          have hpos : 1 ≤ (x (Fin.last r) - y (Fin.last r)).natAbs := Nat.pos_of_ne_zero hne
          have hge : M' ≤ M' * (x (Fin.last r) - y (Fin.last r)).natAbs :=
            Nat.le_mul_of_pos_right M' hpos
          omega
        have hlast : x (Fin.last r) = y (Fin.last r) :=
          sub_eq_zero.mp (Int.natAbs_eq_zero.mp hlast_zero)
        have hj0_eq : x j0 = y j0 := by rw [hlast] at h0'; linarith
        funext j
        by_cases hjr : j.1 = r
        · have hlastj : j = Fin.last r := Fin.ext hjr
          rw [hlastj]; exact hlast
        · have hjlt : j.1 < r := by omega
          by_cases hjz : j.1 = 0
          · have hj0' : j = j0 := Fin.ext hjz
            rw [hj0']; exact hj0_eq
          · let i : Fin r := ⟨j.1, hjlt⟩
            have hi_ne : i.1 ≠ 0 := hjz
            simpa [φ, i, hi_ne] using congrFun hxy i
      have hA_card : (A.image φ).card = A.card := by
        refine Finset.card_image_of_injOn ?_
        have h1 := hφ_inj 1 hη
        rwa [one_nsmul] at h1
      obtain ⟨A', hA'card, hA'sum⟩ := ih hr1 (A.image φ)
      refine ⟨A', hA'card.trans hA_card, fun m hm1 hmη ↦ ?_⟩
      rw [hA'sum m hm1 hmη, nsmul_image_addMonoidHom]
      exact Finset.card_image_of_injOn (hφ_inj m hmη)

/-- Dimension reduction: the tuples `(|A|, |2 A|, ..., |η A|)` achievable by `κ`-element subsets
of `ℤ^r` (`r ≥ 1`) coincide with those achievable by `κ`-element subsets of `ℤ`. -/
theorem lemmadimension {η r κ : ℕ} (hη : 1 ≤ η) (hr : 1 ≤ r) :
    {t : Fin η → ℕ | ∃ A : Finset (Fin r → ℤ), A.card = κ ∧ ∀ i, t i = ((i.1 + 1) • A).card} =
      {t : Fin η → ℕ | ∃ A : Finset ℤ, A.card = κ ∧ ∀ i, t i = ((i.1 + 1) • A).card} := by
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hAcard, ht⟩
    obtain ⟨A', hA'card, hA'sum⟩ := exists_int_finset_freiman_equiv hη r hr A
    refine ⟨A', hA'card.trans hAcard, fun i ↦ ?_⟩
    rw [ht i, hA'sum (i.1 + 1) (by omega) (by omega)]
  · rintro ⟨A, hAcard, ht⟩
    let ι : ℤ →+ (Fin r → ℤ) :=
      { toFun := fun z j ↦ if j.1 = 0 then z else 0
        map_zero' := by funext j; split_ifs <;> rfl
        map_add' := fun x y ↦ by funext j; by_cases hj : j.1 = 0 <;> simp [hj] }
    have hι_inj : Function.Injective ι := fun x y hxy ↦ by
      simpa [ι] using congrFun hxy ⟨0, hr⟩
    refine ⟨A.image ι, (Finset.card_image_of_injective A hι_inj).trans hAcard, fun i ↦ ?_⟩
    rw [ht i, nsmul_image_addMonoidHom, Finset.card_image_of_injective _ hι_inj]

/-- Any `h`-fold sumset size of a `k`-element subset of `ℤ^r` (`r ≥ 1`) lies in
`Finset.sumsetSizeSet ℤ h k`. -/
theorem mem_sumsetSizeSet_of_fin_pi {r : ℕ} (hr : 1 ≤ r) {h : ℕ+} {k : ℕ}
    {A : Finset (Fin r → ℤ)} (hcard : A.card = k) :
    ((h : ℕ) • A).card ∈ Finset.sumsetSizeSet ℤ h k := by
  have hh1 : 1 ≤ (h : ℕ) := h.pos
  let t : Fin (h : ℕ) → ℕ := fun i ↦ ((i.1 + 1) • A).card
  have ht : t ∈ {t : Fin (h : ℕ) → ℕ |
      ∃ B : Finset (Fin r → ℤ), B.card = k ∧ ∀ i, t i = ((i.1 + 1) • B).card} :=
    ⟨A, hcard, fun _ ↦ rfl⟩
  rw [lemmadimension hh1 hr] at ht
  obtain ⟨A', hA'card, hA't⟩ := ht
  rw [Finset.mem_sumsetSizeSet_iff]
  refine ⟨A', hA'card, ?_⟩
  rw [Finset.pnatSumset_eq_nsmul]
  have hlast := hA't ⟨(h : ℕ) - 1, by omega⟩
  have hidx : ((h : ℕ) - 1) + 1 = (h : ℕ) := by omega
  dsimp [t] at hlast
  rw [hidx] at hlast
  exact hlast.symm

end DimensionReduction

section DisjointUnionAndGenFunc

/-- Left embedding `a ↦ (a, 0, 1, 0)` from `ℤ^r` into `ℤ^(r + s + 2)`. -/
def disjointUnionLeft (r s : ℕ) (a : Fin r → ℤ) : Fin (r + s + 2) → ℤ :=
  fun k ↦ if hk : k.1 < r then a ⟨k.1, hk⟩ else if k.1 = r + s then 1 else 0

/-- Right embedding `b ↦ (0, b, 0, 1)` from `ℤ^s` into `ℤ^(r + s + 2)`. -/
def disjointUnionRight (r s : ℕ) (b : Fin s → ℤ) : Fin (r + s + 2) → ℤ :=
  fun k ↦
    if _ : k.1 < r then 0
    else if hk : k.1 < r + s then b ⟨k.1 - r, by omega⟩
    else if k.1 = r + s + 1 then 1
    else 0

theorem disjointUnionLeft_def (r s : ℕ) (a : Fin r → ℤ) :
    disjointUnionLeft r s a =
      fun k ↦ if hk : k.1 < r then a ⟨k.1, hk⟩ else if k.1 = r + s then 1 else 0 := by
  rfl

theorem disjointUnionRight_def (r s : ℕ) (b : Fin s → ℤ) :
    disjointUnionRight r s b =
      fun k ↦
        if _ : k.1 < r then 0
        else if hk : k.1 < r + s then b ⟨k.1 - r, by omega⟩
        else if k.1 = r + s + 1 then 1
        else 0 := by
  rfl

theorem disjointUnionLeft_injective (r s : ℕ) :
    Function.Injective (disjointUnionLeft r s) := fun a₁ a₂ h ↦ funext fun i ↦ by
  simpa [disjointUnionLeft, i.2] using congrFun h ⟨i.1, by omega⟩

theorem disjointUnionRight_injective (r s : ℕ) :
    Function.Injective (disjointUnionRight r s) := fun b₁ b₂ h ↦ funext fun j ↦ by
  have heval := congrFun h ⟨r + j.1, by omega⟩
  have hnlt : ¬ r + j.1 < r := by omega
  have hlt : r + j.1 < r + s := by omega
  have hsub : (⟨r + j.1 - r, by omega⟩ : Fin s) = j := Fin.ext (Nat.add_sub_cancel_left r j.1)
  simpa [disjointUnionRight, hnlt, hlt, hsub] using heval

theorem disjointUnionLeft_ne_right {r s : ℕ} (a : Fin r → ℤ) (b : Fin s → ℤ) :
    disjointUnionLeft r s a ≠ disjointUnionRight r s b := fun h ↦ by
  have heval := congrFun h ⟨r + s, by omega⟩
  have hnlt1 : ¬ r + s < r := by omega
  simp [disjointUnionLeft, disjointUnionRight, hnlt1] at heval

/-- Disjoint union `A ⊔ B` of `A ⊂ ℤ^r` and `B ⊂ ℤ^s` inside `ℤ^(r + s + 2)`. -/
def disjointUnion {r s : ℕ} (A : Finset (Fin r → ℤ)) (B : Finset (Fin s → ℤ)) :
    Finset (Fin (r + s + 2) → ℤ) :=
  A.image (disjointUnionLeft r s) ∪ B.image (disjointUnionRight r s)

theorem disjointUnion_def {r s : ℕ} (A : Finset (Fin r → ℤ)) (B : Finset (Fin s → ℤ)) :
    disjointUnion A B = A.image (disjointUnionLeft r s) ∪ B.image (disjointUnionRight r s) := by
  rfl

theorem disjointUnion_eq_union {r s : ℕ} (A : Finset (Fin r → ℤ)) (B : Finset (Fin s → ℤ)) :
    disjointUnion A B = A.image (disjointUnionLeft r s) ∪ B.image (disjointUnionRight r s) := by
  rfl

@[simp]
theorem mem_disjointUnion_iff {r s : ℕ} {A : Finset (Fin r → ℤ)} {B : Finset (Fin s → ℤ)}
    {x : Fin (r + s + 2) → ℤ} :
    x ∈ disjointUnion A B ↔
      (∃ a ∈ A, disjointUnionLeft r s a = x) ∨ (∃ b ∈ B, disjointUnionRight r s b = x) := by
  simp [disjointUnion]

/-- Cardinality of `disjointUnion A B` equals `A.card + B.card`. -/
theorem disjointUnion_card {r s : ℕ} (A : Finset (Fin r → ℤ)) (B : Finset (Fin s → ℤ)) :
    (disjointUnion A B).card = A.card + B.card := by
  have hdisj : Disjoint (A.image (disjointUnionLeft r s)) (B.image (disjointUnionRight r s)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_image] at hxA hxB
    obtain ⟨a, _, rfl⟩ := hxA
    obtain ⟨b, _, hab⟩ := hxB
    exact disjointUnionLeft_ne_right a b hab.symm
  rw [disjointUnion_eq_union, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (disjointUnionLeft_injective r s),
    Finset.card_image_of_injective _ (disjointUnionRight_injective r s)]

private def combineVec (r s i j : ℕ) (x : Fin r → ℤ) (y : Fin s → ℤ) :
    Fin (r + s + 2) → ℤ :=
  fun k ↦
    if hk1 : k.1 < r then x ⟨k.1, hk1⟩
    else if hk2 : k.1 < r + s then y ⟨k.1 - r, by omega⟩
    else if k.1 = r + s then (i : ℤ)
    else (j : ℤ)

private lemma combineVec_zero (r s : ℕ) : combineVec r s 0 0 0 0 = 0 := by
  funext k; dsimp [combineVec]; split_ifs <;> rfl

private lemma combineVec_add (r s i₁ j₁ i₂ j₂ : ℕ) (x₁ x₂ : Fin r → ℤ) (y₁ y₂ : Fin s → ℤ) :
    combineVec r s i₁ j₁ x₁ y₁ + combineVec r s i₂ j₂ x₂ y₂ =
      combineVec r s (i₁ + i₂) (j₁ + j₂) (x₁ + x₂) (y₁ + y₂) := by
  funext k; dsimp [combineVec]; split_ifs <;> simp

private lemma combineVec_one_zero (r s : ℕ) (a : Fin r → ℤ) :
    combineVec r s 1 0 a 0 = disjointUnionLeft r s a := by
  funext k; dsimp [combineVec, disjointUnionLeft]; split_ifs <;> first | rfl | omega

private lemma combineVec_zero_one (r s : ℕ) (b : Fin s → ℤ) :
    combineVec r s 0 1 0 b = disjointUnionRight r s b := by
  funext k; dsimp [combineVec, disjointUnionRight]; split_ifs <;> first | rfl | omega

private lemma combineVec_eq_iff {r s i₁ j₁ i₂ j₂ : ℕ} {x₁ x₂ : Fin r → ℤ} {y₁ y₂ : Fin s → ℤ}
    (h : combineVec r s i₁ j₁ x₁ y₁ = combineVec r s i₂ j₂ x₂ y₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  have hi : i₁ = i₂ := by
    have hev := congrFun h ⟨r + s, by omega⟩
    have hn1 : ¬ r + s < r := by omega
    have hn2 : ¬ r + s < r + s := by omega
    simp only [combineVec, hn1, hn2, ↓reduceDIte, ↓reduceIte] at hev
    exact Int.ofNat.inj hev
  have hj : j₁ = j₂ := by
    have hev := congrFun h ⟨r + s + 1, by omega⟩
    have hn1 : ¬ r + s + 1 < r := by omega
    have hn2 : ¬ r + s + 1 < r + s := by omega
    have hn3 : r + s + 1 ≠ r + s := by omega
    simp only [combineVec, hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte] at hev
    exact Int.ofNat.inj hev
  have hx : x₁ = x₂ := funext fun k ↦ by
    simpa [combineVec, k.2] using congrFun h ⟨k.1, by omega⟩
  have hy : y₁ = y₂ := funext fun k ↦ by
    have hev := congrFun h ⟨r + k.1, by omega⟩
    have hn1 : ¬ r + k.1 < r := by omega
    have hlt2 : r + k.1 < r + s := by omega
    have hsub : (⟨r + k.1 - r, by omega⟩ : Fin s) = k := Fin.ext (Nat.add_sub_cancel_left r k.1)
    simpa [combineVec, hn1, hlt2, hsub] using hev
  exact ⟨hi, hj, hx, hy⟩

private lemma nsmul_disjointUnion_eq {r s : ℕ} (A : Finset (Fin r → ℤ))
    (B : Finset (Fin s → ℤ)) (η : ℕ) :
    η • disjointUnion A B =
      (Finset.range (η + 1)).biUnion fun i ↦
        ((i • A) ×ˢ ((η - i) • B)).image fun p ↦ combineVec r s i (η - i) p.1 p.2 := by
  induction η with
  | zero =>
    rw [zero_nsmul, Finset.range_one, Finset.singleton_biUnion]
    ext v
    simp only [Finset.mem_zero, Finset.mem_image, Finset.mem_product, Nat.sub_zero, zero_nsmul,
      Prod.exists]
    constructor
    · rintro rfl; exact ⟨0, 0, ⟨rfl, rfl⟩, combineVec_zero r s⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl⟩; exact combineVec_zero r s
  | succ t ih =>
    rw [succ_nsmul, ih]
    ext v
    simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_product, Prod.exists, mem_disjointUnion_iff]
    constructor
    · rintro ⟨u, ⟨i, hi, x, y, ⟨hx, hy⟩, rfl⟩, w, (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
      · refine ⟨i + 1, by omega, x + a, y, ⟨?_, ?_⟩, ?_⟩
        · rw [succ_nsmul]; exact Finset.add_mem_add hx ha
        · simpa [show t + 1 - (i + 1) = t - i by omega] using hy
        · rw [← combineVec_one_zero, combineVec_add, add_zero, add_zero,
            show t + 1 - (i + 1) = t - i by omega]
      · refine ⟨i, by omega, x, y + b, ⟨hx, ?_⟩, ?_⟩
        · have hsub : t + 1 - i = (t - i) + 1 := by omega
          rw [hsub, succ_nsmul]; exact Finset.add_mem_add hy hb
        · rw [← combineVec_zero_one, combineVec_add, add_zero, add_zero,
            show t + 1 - i = t - i + 1 by omega]
    · rintro ⟨i, hi, x, y, ⟨hx, hy⟩, rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp only [Nat.sub_zero, zero_nsmul, Finset.mem_zero] at hx hy
        subst hx
        rw [succ_nsmul, Finset.mem_add] at hy
        obtain ⟨y', hy', b, hb, rfl⟩ := hy
        have h0 : (0 : Fin r → ℤ) ∈ (0 : ℕ) • A := by rw [zero_nsmul]; exact Finset.mem_zero.mpr rfl
        refine ⟨combineVec r s 0 t 0 y', ⟨0, by omega, 0, y', ⟨h0, by simpa using hy'⟩, rfl⟩,
          disjointUnionRight r s b, Or.inr ⟨b, hb, rfl⟩, ?_⟩
        rw [← combineVec_zero_one, combineVec_add, zero_add, zero_add, Nat.sub_zero]
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rw [succ_nsmul, Finset.mem_add] at hx
        obtain ⟨x', hx', a, ha, rfl⟩ := hx
        have hsub : t + 1 - i'.succ = t - i' := by omega
        rw [hsub] at hy
        refine ⟨combineVec r s i' (t - i') x' y, ⟨i', by omega, x', y, ⟨hx', hy⟩, rfl⟩,
          disjointUnionLeft r s a, Or.inl ⟨a, ha, rfl⟩, ?_⟩
        rw [← combineVec_one_zero, combineVec_add, hsub, add_zero, add_zero]

/-- Cardinality of the `η`-fold sumset of `disjointUnion A B`. -/
theorem card_nsmul_disjointUnion {r s : ℕ} (A : Finset (Fin r → ℤ)) (B : Finset (Fin s → ℤ))
    (η : ℕ) :
    (η • disjointUnion A B).card =
      ∑ i ∈ Finset.range (η + 1), (i • A).card * ((η - i) • B).card := by
  rw [nsmul_disjointUnion_eq]
  have hdisj : (Finset.range (η + 1) : Set ℕ).PairwiseDisjoint fun i ↦
      ((i • A) ×ˢ ((η - i) • B)).image fun p ↦ combineVec r s i (η - i) p.1 p.2 := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_image] at hv₁ hv₂
    obtain ⟨p₁, _, rfl⟩ := hv₁
    obtain ⟨p₂, _, hp₂⟩ := hv₂
    exact hne (combineVec_eq_iff hp₂).1.symm
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinj : Function.Injective (fun p : (Fin r → ℤ) × (Fin s → ℤ) ↦
      combineVec r s i (η - i) p.1 p.2) := fun p₁ p₂ hp ↦ by
    obtain ⟨_, _, hx, hy⟩ := combineVec_eq_iff hp
    exact Prod.ext hx hy
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product]

/-- Generating function `F_A(z) = ∑ η, |η A| z^η` of a finite subset `A` of an additive
commutative monoid. -/
noncomputable def genFunc {X : Type*} [AddCommMonoid X] [DecidableEq X] (A : Finset X) :
    PowerSeries ℝ :=
  PowerSeries.mk fun η ↦ ((η • A).card : ℝ)

theorem genFunc_def {X : Type*} [AddCommMonoid X] [DecidableEq X] (A : Finset X) :
    genFunc A = PowerSeries.mk fun η ↦ ((η • A).card : ℝ) := by
  rfl

@[simp]
theorem coeff_genFunc {X : Type*} [AddCommMonoid X] [DecidableEq X] (η : ℕ) (A : Finset X) :
    PowerSeries.coeff η (genFunc A) = ((η • A).card : ℝ) :=
  PowerSeries.coeff_mk η _

@[simp]
theorem constantCoeff_genFunc {X : Type*} [AddCommMonoid X] [DecidableEq X] (A : Finset X) :
    PowerSeries.constantCoeff (genFunc A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFunc, zero_nsmul]
  simp

/-- Transporting a finite set along an additive equivalence preserves `genFunc`. -/
theorem genFunc_image_addEquiv {X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃+ Y) (A : Finset X) :
    genFunc (A.image e) = genFunc A := by
  ext η
  rw [coeff_genFunc, coeff_genFunc]
  change ((η • A.image e.toAddMonoidHom).card : ℝ) = ((η • A).card : ℝ)
  have hinj : Function.Injective e.toAddMonoidHom := e.injective
  rw [nsmul_image_addMonoidHom, Finset.card_image_of_injective _ hinj]

/-- Multiplicativity of the generating function under `disjointUnion`. -/
theorem lemmagenfunc {r s : ℕ} (A : Finset (Fin r → ℤ)) (B : Finset (Fin s → ℤ)) :
    genFunc (disjointUnion A B) = genFunc A * genFunc B := by
  ext η
  rw [coeff_genFunc, card_nsmul_disjointUnion, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_genFunc, coeff_genFunc]

end DisjointUnionAndGenFunc

section SeriesAsymptotics

/-- A sequence of power series `P n` belongs to `O[[a z]]` up to order `h`: each `P n` has
constant term `1`, and for all `i ≤ h`, `(P n).coeff i = O(a n ^ i)` as `n → ∞`. -/
def SeriesBigO (h : ℕ) (a : ℕ → ℝ) (P : ℕ → PowerSeries ℝ) : Prop :=
  (∀ n, PowerSeries.coeff 0 (P n) = 1) ∧
    ∀ i ≤ h, (fun n ↦ PowerSeries.coeff i (P n)) =O[Filter.atTop] fun n ↦ a n ^ i

theorem seriesBigO_def (h : ℕ) (a : ℕ → ℝ) (P : ℕ → PowerSeries ℝ) :
    SeriesBigO h a P =
      ((∀ n, PowerSeries.coeff 0 (P n) = 1) ∧
        ∀ i ≤ h, (fun n ↦ PowerSeries.coeff i (P n)) =O[Filter.atTop] fun n ↦ a n ^ i) := by
  rfl

theorem seriesBigO_iff {h : ℕ} {a : ℕ → ℝ} {P : ℕ → PowerSeries ℝ} :
    SeriesBigO h a P ↔
      (∀ n, PowerSeries.coeff 0 (P n) = 1) ∧
        ∀ i ≤ h, (fun n ↦ PowerSeries.coeff i (P n)) =O[Filter.atTop] fun n ↦ a n ^ i := by
  rfl

/-- A sequence of power series `P n` belongs to `Θ_+[[a z]]` up to order `h`: each `P n` has
constant term `1`, and for all `i ≤ h`, `(P n).coeff i = Θ(a n ^ i)` with eventually positive
coefficients as `n → ∞`. -/
def SeriesThetaPos (h : ℕ) (a : ℕ → ℝ) (P : ℕ → PowerSeries ℝ) : Prop :=
  (∀ n, PowerSeries.coeff 0 (P n) = 1) ∧
    ∀ i ≤ h,
      ((fun n ↦ PowerSeries.coeff i (P n)) =O[Filter.atTop] fun n ↦ a n ^ i) ∧
      ((fun n ↦ a n ^ i) =O[Filter.atTop] fun n ↦ PowerSeries.coeff i (P n)) ∧
      (∀ᶠ n in Filter.atTop, 0 < PowerSeries.coeff i (P n))

theorem seriesThetaPos_def (h : ℕ) (a : ℕ → ℝ) (P : ℕ → PowerSeries ℝ) :
    SeriesThetaPos h a P =
      ((∀ n, PowerSeries.coeff 0 (P n) = 1) ∧
        ∀ i ≤ h,
          ((fun n ↦ PowerSeries.coeff i (P n)) =O[Filter.atTop] fun n ↦ a n ^ i) ∧
          ((fun n ↦ a n ^ i) =O[Filter.atTop] fun n ↦ PowerSeries.coeff i (P n)) ∧
          (∀ᶠ n in Filter.atTop, 0 < PowerSeries.coeff i (P n))) := by
  rfl

theorem seriesThetaPos_iff {h : ℕ} {a : ℕ → ℝ} {P : ℕ → PowerSeries ℝ} :
    SeriesThetaPos h a P ↔
      (∀ n, PowerSeries.coeff 0 (P n) = 1) ∧
        ∀ i ≤ h,
          ((fun n ↦ PowerSeries.coeff i (P n)) =O[Filter.atTop] fun n ↦ a n ^ i) ∧
          ((fun n ↦ a n ^ i) =O[Filter.atTop] fun n ↦ PowerSeries.coeff i (P n)) ∧
          (∀ᶠ n in Filter.atTop, 0 < PowerSeries.coeff i (P n)) := by
  rfl

/-- Equivalence of power series modulo `z^(h + 1)`, i.e., agreement on coefficients `i ≤ h`. -/
def SeriesTruncEq (h : ℕ) (P Q : PowerSeries ℝ) : Prop :=
  ∀ i ≤ h, PowerSeries.coeff i P = PowerSeries.coeff i Q

theorem seriesTruncEq_def (h : ℕ) (P Q : PowerSeries ℝ) :
    SeriesTruncEq h P Q = ∀ i ≤ h, PowerSeries.coeff i P = PowerSeries.coeff i Q := by
  rfl

@[simp]
theorem seriesTruncEq_iff {h : ℕ} {P Q : PowerSeries ℝ} :
    SeriesTruncEq h P Q ↔ ∀ i ≤ h, PowerSeries.coeff i P = PowerSeries.coeff i Q := by
  rfl

theorem SeriesTruncEq.refl (h : ℕ) (P : PowerSeries ℝ) : SeriesTruncEq h P P :=
  fun _ _ ↦ rfl

theorem SeriesTruncEq.symm {h : ℕ} {P Q : PowerSeries ℝ} (hPQ : SeriesTruncEq h P Q) :
    SeriesTruncEq h Q P :=
  fun i hi ↦ (hPQ i hi).symm

theorem SeriesTruncEq.trans {h : ℕ} {P Q R : PowerSeries ℝ}
    (hPQ : SeriesTruncEq h P Q) (hQR : SeriesTruncEq h Q R) : SeriesTruncEq h P R :=
  fun i hi ↦ (hPQ i hi).trans (hQR i hi)

theorem SeriesTruncEq.mul_congr {h : ℕ} {P₁ Q₁ P₂ Q₂ : PowerSeries ℝ}
    (h₁ : SeriesTruncEq h P₁ Q₁) (h₂ : SeriesTruncEq h P₂ Q₂) :
    SeriesTruncEq h (P₁ * P₂) (Q₁ * Q₂) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [h₁ p.1 (by omega), h₂ p.2 (by omega)]

theorem SeriesTruncEq.prod_congr {ι : Type*} {s : Finset ι} {h : ℕ}
    {P Q : ι → PowerSeries ℝ} (hs : ∀ j ∈ s, SeriesTruncEq h (P j) (Q j)) :
    SeriesTruncEq h (∏ j ∈ s, P j) (∏ j ∈ s, Q j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (hs a (Finset.mem_insert_self a s)).mul_congr
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

private lemma isLittleO_pow_of_pos {a b : ℕ → ℝ} (hba : b =o[Filter.atTop] a) :
    ∀ m, 1 ≤ m → (fun n ↦ b n ^ m) =o[Filter.atTop] fun n ↦ a n ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with heq | hlt
    · have hk0 : k = 0 := by omega
      subst hk0; simpa using hba
    · have hbig : (fun n ↦ b n ^ k) =O[Filter.atTop] fun n ↦ a n ^ k := (ih (by omega)).isBigO
      simpa [pow_succ'] using hba.mul_isBigO hbig

private lemma seriesThetaPos_mul_seriesBigO {h : ℕ} {a b : ℕ → ℝ}
    {F G : ℕ → PowerSeries ℝ} (hF : SeriesThetaPos h a F)
    (hba : b =o[Filter.atTop] a) (hG : SeriesBigO h b G) :
    SeriesThetaPos h a (fun n ↦ F n * G n) := by
  rw [seriesThetaPos_iff] at hF ⊢
  rw [seriesBigO_iff] at hG
  refine ⟨fun n ↦ ?_, fun i hi ↦ ?_⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF.1 n, hG.1 n, mul_one]
  · rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have h0 : ∀ n, PowerSeries.coeff 0 (F n * G n) = 1 := fun n ↦ by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF.1 n, hG.1 n, mul_one]
      simp_rw [h0, pow_zero]
      exact ⟨Asymptotics.isBigO_refl _ _, Asymptotics.isBigO_refl _ _,
        Filter.Eventually.of_forall fun _ ↦ zero_lt_one⟩
    · let R : ℕ → ℝ := fun n ↦
        ∑ ν ∈ Finset.range i, PowerSeries.coeff ν (F n) * PowerSeries.coeff (i - ν) (G n)
      have hsplit : ∀ n, PowerSeries.coeff i (F n * G n) =
          PowerSeries.coeff i (F n) + R n := fun n ↦ by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Nat.sub_self, hG.1 n, mul_one, add_comm]
      have hR_o : R =o[Filter.atTop] fun n ↦ a n ^ i := by
        have hsum : ∀ m ≤ i, (fun n ↦ ∑ ν ∈ Finset.range m,
            PowerSeries.coeff ν (F n) * PowerSeries.coeff (i - ν) (G n)) =o[Filter.atTop]
            fun n ↦ a n ^ i := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ihm =>
            simp_rw [Finset.sum_range_succ]
            refine (ihm (by omega)).add ?_
            have hFν := (hF.2 m (by omega)).1
            have hGν := hG.2 (i - m) (by omega)
            have hba_pow := isLittleO_pow_of_pos hba (i - m) (by omega)
            have hprod := hFν.mul_isLittleO (hGν.trans_isLittleO hba_pow)
            simpa [← pow_add, show m + (i - m) = i by omega] using hprod
        exact hsum i le_rfl
      have hF_O := (hF.2 i hi).1
      have ha_O := (hF.2 i hi).2.1
      have hF_pos := (hF.2 i hi).2.2
      have hsum_O : (fun n ↦ PowerSeries.coeff i (F n * G n)) =O[Filter.atTop]
          fun n ↦ a n ^ i := by
        simp_rw [hsplit]
        exact hF_O.add hR_o.isBigO
      have hR_o_F : R =o[Filter.atTop] fun n ↦ PowerSeries.coeff i (F n) :=
        hR_o.trans_isBigO ha_O
      have hbound : ∀ᶠ n in Filter.atTop,
          ‖R n‖ ≤ (1 / 2 : ℝ) * ‖PowerSeries.coeff i (F n)‖ :=
        hR_o_F.bound (by norm_num)
      have hev : ∀ᶠ n in Filter.atTop,
          0 < PowerSeries.coeff i (F n * G n) ∧
            ‖PowerSeries.coeff i (F n)‖ ≤ 2 * ‖PowerSeries.coeff i (F n * G n)‖ := by
        filter_upwards [hF_pos, hbound] with n hpos hnR
        rw [hsplit n]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hnR
        have hle : (1 / 2 : ℝ) * PowerSeries.coeff i (F n) ≤ PowerSeries.coeff i (F n) + R n := by
          linarith [neg_abs_le (R n)]
        have hpos_sum : 0 < PowerSeries.coeff i (F n) + R n := by linarith
        refine ⟨hpos_sum, ?_⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hpos_sum]
        linarith
      have hF_le_prod : (fun n ↦ PowerSeries.coeff i (F n)) =O[Filter.atTop]
          fun n ↦ PowerSeries.coeff i (F n * G n) :=
        Asymptotics.IsBigO.of_bound 2 (hev.mono fun _ h ↦ h.2)
      exact ⟨hsum_O, ha_O.trans hF_le_prod, hev.mono fun _ h ↦ h.1⟩

/-- Product stability for generating-function asymptotic classes: if `F ∈ Θ_+[[a z]]`, `b = o(a)`,
and each `G j ∈ O[[b z]]`, then `F * ∏ j, G j ∈ Θ_+[[a z]]`. -/
theorem lemmaProductsofGenFuncs {h r : ℕ} {a b : ℕ → ℝ} {F : ℕ → PowerSeries ℝ}
    {G : Fin r → ℕ → PowerSeries ℝ}
    (hF : SeriesThetaPos h a F) (hba : b =o[Filter.atTop] a)
    (hG : ∀ j, SeriesBigO h b (G j)) :
    SeriesThetaPos h a (fun n ↦ F n * ∏ j : Fin r, G j n) := by
  induction r with
  | zero => simpa using hF
  | succ r ih =>
    have hmul : (fun n ↦ F n * ∏ j : Fin (r + 1), G j n) =
        fun n ↦ (F n * ∏ j : Fin r, G j.castSucc n) * G (Fin.last r) n := by
      funext n; rw [Fin.prod_univ_castSucc, mul_assoc]
    rw [hmul]
    exact seriesThetaPos_mul_seriesBigO (ih (fun j ↦ hG j.castSucc)) hba (hG (Fin.last r))

/-- Vanishing of low-order coefficients of a product of power series with constant term `1`. -/
theorem coeff_prod_eq_zero_of_lt {m d₀ : ℕ} {Q : Fin m → PowerSeries ℝ}
    (hQ0 : ∀ j, PowerSeries.coeff 0 (Q j) = 1)
    (hQlt : ∀ j i, 1 ≤ i → i < d₀ → PowerSeries.coeff i (Q j) = 0) :
    PowerSeries.coeff 0 (∏ j, Q j) = 1 ∧
      ∀ i, 1 ≤ i → i < d₀ → PowerSeries.coeff i (∏ j, Q j) = 0 := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, true_and]
    intro i hi _
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun hi0 ↦ absurd hi0 (by omega)]
  | succ m ih =>
    obtain ⟨ih0, ihlt⟩ := ih (fun j ↦ hQ0 j.castSucc) (fun j i hi hlt ↦ hQlt j.castSucc i hi hlt)
    rw [Fin.prod_univ_castSucc]
    constructor
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih0, hQ0 (Fin.last m), mul_one]
    · intro i hi hlt
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rw [Finset.mem_range] at hν
      rcases Nat.eq_zero_or_pos ν with rfl | hνpos
      · rw [Nat.sub_zero, hQlt (Fin.last m) i hi hlt, mul_zero]
      · rw [ihlt ν hνpos (by omega), zero_mul]

/-- Quantitative coefficient bound for a finite product of power series with constant term `1`. -/
theorem coeff_prod_bound {m h : ℕ} {B : ℝ} (hB : 0 ≤ B) {Q : Fin m → PowerSeries ℝ}
    (hQ0 : ∀ j, PowerSeries.coeff 0 (Q j) = 1)
    (hQB : ∀ j i, 1 ≤ i → i ≤ h → |PowerSeries.coeff i (Q j)| ≤ B ^ i) :
    PowerSeries.coeff 0 (∏ j, Q j) = 1 ∧
      ∀ i ≤ h, |PowerSeries.coeff i (∏ j, Q j)| ≤ (m : ℝ) ^ i * B ^ i := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, Nat.cast_zero, true_and]
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp
    · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun hi0 ↦ absurd hi0 (by omega), abs_zero]
      positivity
  | succ m ih =>
    obtain ⟨ih0, ihB⟩ := ih (fun j ↦ hQ0 j.castSucc) (fun j i hi hih ↦ hQB j.castSucc i hi hih)
    rw [Fin.prod_univ_castSucc]
    constructor
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih0, hQ0 (Fin.last m), mul_one]
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih0, hQ0 (Fin.last m)]
        simp
      · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have htri : |∑ ν ∈ Finset.range (i + 1),
            PowerSeries.coeff ν (∏ j : Fin m, Q j.castSucc) *
              PowerSeries.coeff (i - ν) (Q (Fin.last m))| ≤
            ∑ ν ∈ Finset.range (i + 1),
              |PowerSeries.coeff ν (∏ j : Fin m, Q j.castSucc)| *
                |PowerSeries.coeff (i - ν) (Q (Fin.last m))| := by
          have h := Finset.abs_sum_le_sum_abs (fun ν ↦
            PowerSeries.coeff ν (∏ j : Fin m, Q j.castSucc) *
              PowerSeries.coeff (i - ν) (Q (Fin.last m))) (Finset.range (i + 1))
          simpa only [abs_mul] using h
        have hterm : ∑ ν ∈ Finset.range (i + 1),
            |PowerSeries.coeff ν (∏ j : Fin m, Q j.castSucc)| *
              |PowerSeries.coeff (i - ν) (Q (Fin.last m))| ≤
            ∑ ν ∈ Finset.range (i + 1), (m : ℝ) ^ ν * B ^ i := by
          refine Finset.sum_le_sum fun ν hν ↦ ?_
          rw [Finset.mem_range] at hν
          have h1 := ihB ν (by omega)
          have h2 : |PowerSeries.coeff (i - ν) (Q (Fin.last m))| ≤ B ^ (i - ν) := by
            rcases Nat.eq_zero_or_pos (i - ν) with h0 | hpos
            · rw [h0, hQ0 (Fin.last m), abs_one, pow_zero]
            · exact hQB (Fin.last m) (i - ν) hpos (by omega)
          have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          have hpow : ((m : ℝ) ^ ν * B ^ ν) * B ^ (i - ν) = (m : ℝ) ^ ν * B ^ i := by
            rw [mul_assoc, ← pow_add, show ν + (i - ν) = i by omega]
          exact hmul.trans_eq hpow
        have hsum_bin : ∑ ν ∈ Finset.range (i + 1), (m : ℝ) ^ ν * B ^ i ≤
            ((m + 1 : ℕ) : ℝ) ^ i * B ^ i := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB i)
          have hchoose : ∑ ν ∈ Finset.range (i + 1), (m : ℝ) ^ ν ≤
              ∑ ν ∈ Finset.range (i + 1), (m : ℝ) ^ ν * 1 ^ (i - ν) * (Nat.choose i ν : ℝ) := by
            refine Finset.sum_le_sum fun ν hν ↦ ?_
            rw [Finset.mem_range] at hν
            have h1 : (1 : ℝ) ≤ (Nat.choose i ν : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : ν ≤ i)
            simpa [one_pow, mul_one] using le_mul_of_one_le_right (by positivity) h1
          have hadd := add_pow (m : ℝ) (1 : ℝ) i
          push_cast
          exact hchoose.trans_eq hadd.symm
        exact htri.trans (hterm.trans hsum_bin)

/-- Quantitative product bound for perturbation factors `Q j` with constant term `1` and vanishing
linear/quadratic terms (`Q j.coeff 1 = 0`, `Q j.coeff 2 = 0`). -/
theorem coeff_mul_one_sub_prod_bound {m h : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {Q : Fin m → PowerSeries ℝ}
    (hQ0 : ∀ j, PowerSeries.coeff 0 (Q j) = 1)
    (hQ1 : ∀ j, PowerSeries.coeff 1 (Q j) = 0)
    (hQ2 : ∀ j, PowerSeries.coeff 2 (Q j) = 0)
    (hQB : ∀ j i, 1 ≤ i → i ≤ h → |PowerSeries.coeff i (Q j)| ≤ B ^ i) :
    PowerSeries.coeff 0 (∏ j, Q j) = 1 ∧
      PowerSeries.coeff 1 (∏ j, Q j) = 0 ∧
      PowerSeries.coeff 2 (∏ j, Q j) = 0 ∧
      ∀ i, 1 ≤ i → i ≤ h →
        |PowerSeries.coeff i (∏ j, Q j)| ≤ ((m : ℝ) + 1) ^ i * B ^ i := by
  have hlt : ∀ j i, 1 ≤ i → i < 3 → PowerSeries.coeff i (Q j) = 0 := fun j i hi1 hi3 ↦ by
    have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl
    · exact hQ1 j
    · exact hQ2 j
  obtain ⟨hz0, hzlt⟩ := coeff_prod_eq_zero_of_lt hQ0 hlt
  obtain ⟨_, hbd⟩ := coeff_prod_bound hB hQ0 hQB
  refine ⟨hz0, hzlt 1 (by omega) (by omega), hzlt 2 (by omega) (by omega), fun i _ hi ↦ ?_⟩
  have hm_le : (m : ℝ) ^ i * B ^ i ≤ ((m : ℝ) + 1) ^ i * B ^ i :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) i)
      (pow_nonneg hB i)
  exact (hbd i hi).trans hm_le

/-- Expansion of `(F * P).coeff η - F.coeff η` when `P.coeff 0 = 1`. -/
theorem coeff_mul_sub_self_eq_sum {F P : PowerSeries ℝ}
    (hP0 : PowerSeries.coeff 0 P = 1) (η : ℕ) :
    PowerSeries.coeff η (F * P) - PowerSeries.coeff η F =
      ∑ ν ∈ Finset.range η, PowerSeries.coeff ν F * PowerSeries.coeff (η - ν) P := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, hP0, mul_one, add_sub_cancel_right]

private lemma inv_one_sub_X_eq_mk_one :
    (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = PowerSeries.mk 1 := by
  have hgeom := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℝ)
  rw [show (fun n : ℕ ↦ (1 : ℝ) ^ n) = (1 : ℕ → ℝ) from funext fun n ↦ one_pow n,
    map_one, one_mul] at hgeom
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := by simp
  exact (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr hgeom

private lemma sum_range_add_choose (d η : ℕ) :
    ∑ i ∈ Finset.range (η + 1), Nat.choose (i + d) d = Nat.choose (η + d + 1) (d + 1) := by
  induction η with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, show t + 1 + d = t + d + 1 by omega,
      add_comm ((t + d + 1).choose (d + 1)), ← Nat.choose_succ_succ]

private lemma mk_one_pow_succ_coeff (d η : ℕ) :
    PowerSeries.coeff η ((PowerSeries.mk 1 : PowerSeries ℝ) ^ (d + 1)) =
      (Nat.choose (η + d) η : ℝ) := by
  induction d generalizing η with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (η + 1),
        PowerSeries.coeff i ((PowerSeries.mk 1 : PowerSeries ℝ) ^ (d + 1)) *
          PowerSeries.coeff (η - i) (PowerSeries.mk 1) =
        ∑ i ∈ Finset.range (η + 1), (Nat.choose (i + d) d : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i, PowerSeries.coeff_mk, Pi.one_apply, mul_one,
        ← Nat.choose_symm (Nat.le_add_right i d), Nat.add_sub_cancel_left]
    rw [hsum]
    norm_cast
    rw [sum_range_add_choose, show η + d + 1 = η + (d + 1) by omega,
      ← Nat.choose_symm (by omega : η ≤ η + (d + 1)),
      show η + (d + 1) - η = d + 1 by omega]

/-- Coefficient formula `((1 - X) ^ c)⁻¹.coeff η = Nat.choose (η + c - 1) η` for `c η : ℕ`. -/
theorem inv_one_sub_X_coeff (c η : ℕ) :
    PowerSeries.coeff η (((1 - PowerSeries.X : PowerSeries ℝ) ^ c)⁻¹) =
      (Nat.choose (η + c - 1) η : ℝ) := by
  rw [← PowerSeries.inv_pow, inv_one_sub_X_eq_mk_one]
  cases c with
  | zero =>
    rw [pow_zero]
    cases η with
    | zero => simp
    | succ t =>
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero t)]
      simp
  | succ d =>
    simpa [Nat.add_sub_assoc (Nat.succ_le_succ (Nat.zero_le d))] using
      mk_one_pow_succ_coeff d η

end SeriesAsymptotics

end Papers.arxiv_2510_23022
