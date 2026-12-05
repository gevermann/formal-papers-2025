module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataly Brukhim, Ariel Bruner, Orit E. Raz,
   "A note on the distinct distances problem over finite fields", arXiv:2510.10869,
   https://arxiv.org/abs/2510.10869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.HammingDistance.Basic
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Section 2: Simplex Codes, Polynomial-Size Few-Distance Sets, and Binary Simplex Embeddings

This module formalizes Section 2 and the binary simplex-code embedding
used in Section 3 and Section 4 of
`arXiv:2510.10869` (`1-intro.tex` and `2-many_distances.tex`), strictly under standard Lean axioms:

1. **Linear-code weights vs. distances** (`hammingPosDistSet_linearCode_eq_weights`): for any
   linear code over a finite field, its nonzero pairwise distances coincide with the Hamming
   weights of its nonzero codewords.
2. **Coordinate realization of the $q$-ary simplex code** (`simplexCodeFin`): transports
   `TauCeti.simplexCode F (Fin m → F)` onto `Fin (projLength |F| m) → F`, proving cardinality
   `|F| ^ m`, constant nonzero weight `|F| ^ (m - 1)`, `hammingPosDistSet = {|F| ^ (m - 1)}`,
   and `hammingDistSet = {0, |F| ^ (m - 1)}` (`card = 2`).
3. **Concatenated zero-padded simplex codes** (`concatSimplexCode` and `thm_exist_few_distances`):
   proves that for any prime power `q ≥ 2` and constant `k : ℕ`, there exists a family
   `S n ⊆ Fin n → F` with `|S n| = \Theta(n^k)` (`Asymptotics.IsTheta`) and `|\Delta(S n)| = O(1)`
   (`Asymptotics.IsBigO`), together with explicit finite-`n` bounds for all `n ≥ k`.
4. **Binary simplex-code embedding** (`binarySimplexEmb`): embeds `Fin n → Fin q` (`2 ≤ q`) into
   `Fin (n * (2 ^ binaryExp q - 1)) → ZMod 2` scaling all Hamming distances by
   `2 ^ (binaryExp q - 1)` with `2 ^ binaryExp q ≤ 2 * q - 1`, preserving distance-set cardinality
   and `maxRainbowCard`.

## Main declarations

* `Papers.arxiv_2510_10869.projLength`
* `Papers.arxiv_2510_10869.projFinEquiv`
* `Papers.arxiv_2510_10869.simplexCodeFin`
* `Papers.arxiv_2510_10869.hammingPosDistSet_linearCode_eq_weights`
* `Papers.arxiv_2510_10869.concatSimplexCode`
* `Papers.arxiv_2510_10869.thm_exist_few_distances`
* `Papers.arxiv_2510_10869.thm_exist_few_distances_primePow`
* `Papers.arxiv_2510_10869.binaryExp`, `Papers.arxiv_2510_10869.binarySimplexEmb`
* `Papers.arxiv_2510_10869.simplexCode_card_hammingDistSet_two_ne_one`

## Source correspondence

* `2-many_distances.tex:5-28`: `hammingPosDistSet_linearCode_eq_weights`, `projLength`,
  `simplexCodeFin`, `card_simplexCodeFin`, `hammingNorm_eq_of_mem_simplexCodeFin`,
  `hammingDistSet_simplexCodeFin`.
* `1-intro.tex:41-44`, `2-many_distances.tex:35-58`:
  `concatSimplexCode`, `card_concatSimplexCode`, `hammingDistSet_concatSimplexCode`,
  `thm_exist_few_distances`, `thm_exist_few_distances_primePow`.
* `2-many_distances.tex:120-157`: `binaryExp`, `binarySimplexWordEmb`, `binarySimplexEmb`.

## Formalization Notes

* `2-many_distances.tex:27` and `2-many_distances.tex:53` write `|\Delta(S_q(m))| = 1` and
  `|\Delta(S)| = |\Delta(\mathbb{F}_2^k)| = k` whereas `1-intro.tex:12` defines
  `\Delta(S) = \{d_H(x,y) : x,y \in S\}` so `0 \in \Delta(S)` for nonempty `S`, giving `2` and
  `k + 1` respectively (`simplexCode_card_hammingDistSet_two_ne_one`,
  `concatSimplexCode_card_hammingDistSet_eq_succ`).
-/

public section

namespace Papers.arxiv_2510_10869

open Filter Finset PaperLib

/-! ### 1. Linear code weights and distances -/

/-- For any linear code `C` (given as a finset `S` with the same elements as `C`), the set of
positive pairwise Hamming distances equals the set of Hamming weights of nonzero codewords. -/
theorem hammingPosDistSet_linearCode_eq_weights {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (C : TauCeti.LinearCode F ι) (S : Finset (ι → F))
    (hSC : ∀ x, x ∈ S ↔ x ∈ C) :
    Finset.hammingPosDistSet S = (S.erase 0).image hammingNorm := by
  ext d
  simp only [Finset.mem_hammingPosDistSet, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨x - y,
      ⟨sub_ne_zero.mpr hxy, (hSC _).mpr (C.sub_mem ((hSC _).mp hx) ((hSC _).mp hy))⟩,
      (TauCeti.hammingDist_eq_hammingNorm_sub x y).symm⟩
  · rintro ⟨z, ⟨hz0, hzS⟩, rfl⟩
    refine ⟨z, hzS, 0, (hSC 0).mpr C.zero_mem, hz0, ?_⟩
    rw [hammingDist_zero_right]

/-! ### 2. Projective lengths and finite coordinate simplex codes -/

/-- The block length `(q ^ m - 1) / (q - 1) = ∑ i ∈ range m, q ^ i` of the `m`-dimensional
`q`-ary simplex code. -/
def projLength (q m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, q ^ i

/-- Definitional expansion of `projLength`. -/
theorem projLength_def (q m : ℕ) : projLength q m = ∑ i ∈ Finset.range m, q ^ i := by rfl

@[simp]
theorem projLength_zero (q : ℕ) : projLength q 0 = 0 := by simp [projLength_def]

@[simp]
theorem projLength_one (q : ℕ) : projLength q 1 = 1 := by simp [projLength_def]

theorem projLength_succ (q m : ℕ) : projLength q (m + 1) = projLength q m + q ^ m := by
  simp [projLength_def, Finset.sum_range_succ]

theorem projLength_mul_sub_one_add_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    projLength q m * (q - 1) + 1 = q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [projLength_succ, add_mul]
    have h1 : q ^ m * (q - 1) + q ^ m = q ^ (m + 1) := by
      rw [mul_tsub, mul_one, pow_succ]
      have hle : q ^ m ≤ q ^ m * q := Nat.le_mul_of_pos_right _ hq
      omega
    calc
      projLength q m * (q - 1) + q ^ m * (q - 1) + 1
          = (projLength q m * (q - 1) + 1) + q ^ m * (q - 1) := by ring
      _ = q ^ m + q ^ m * (q - 1) := by rw [ih]
      _ = q ^ (m + 1) := by omega

theorem projLength_eq_div {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    projLength q m = (q ^ m - 1) / (q - 1) := by
  have h := projLength_mul_sub_one_add_one (by omega : 1 ≤ q) m
  have hpos : 0 < q - 1 := by omega
  have heq : projLength q m * (q - 1) = q ^ m - 1 := by omega
  rw [← heq, Nat.mul_div_cancel _ hpos]

theorem projLength_mono {q : ℕ} : Monotone (projLength q) := by
  intro a b hab
  simp only [projLength_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem projLength_pos {q m : ℕ} (hm : 1 ≤ m) : 1 ≤ projLength q m := by
  calc
    1 = projLength q 1 := (projLength_one q).symm
    _ ≤ projLength q m := projLength_mono hm

theorem m_le_projLength {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : m ≤ projLength q m := by
  simp only [projLength_def]
  calc
    m = ∑ _i ∈ Finset.range m, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range m, q ^ i := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q hq

theorem pow_pred_le_projLength {q m : ℕ} (hm : 1 ≤ m) : q ^ (m - 1) ≤ projLength q m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega, projLength_succ]
  exact Nat.le_add_left _ _

theorem projLength_lt_two_mul_pow_pred {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    projLength q m < 2 * q ^ (m - 1) := by
  have h1 := projLength_mul_sub_one_add_one (by omega : 1 ≤ q) m
  have hpow : q ^ m = q * q ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hmul : q ≤ 2 * (q - 1) := by omega
  have hlt : projLength q m * (q - 1) < 2 * q ^ (m - 1) * (q - 1) := by
    calc
      projLength q m * (q - 1) < q ^ m := by omega
      _ = q * q ^ (m - 1) := hpow
      _ ≤ 2 * (q - 1) * q ^ (m - 1) := Nat.mul_le_mul_right _ hmul
      _ = 2 * q ^ (m - 1) * (q - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Canonical bijection between `Fin (projLength |F| m)` and `Projectivization F (Fin m → F)`. -/
noncomputable def projFinEquiv (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fin (projLength (Fintype.card F) m) ≃ Projectivization F (Fin m → F) :=
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  have hcard : Fintype.card (Projectivization F (Fin m → F)) =
      projLength (Fintype.card F) m := by
    rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F (Fin m → F)
      (Module.finrank_fin_fun F), Nat.card_eq_fintype_card, projLength_def]
  (Fintype.equivFinOfCardEq hcard).symm

private def vecToDual {F : Type*} [Field F] {m : ℕ} (v : Fin m → F) :
    Module.Dual F (Fin m → F) where
  toFun w := ∑ i : Fin m, v i * w i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma vecToDual_bijective {F : Type*} [Field F] {m : ℕ} :
    Function.Bijective (vecToDual (F := F) (m := m)) := by
  constructor
  · intro u v huv
    ext i
    have hi := congrArg (fun φ : Module.Dual F (Fin m → F) ↦ φ (Pi.single i 1)) huv
    simpa [vecToDual, Pi.single_apply] using hi
  · intro φ
    refine ⟨fun i ↦ φ (Pi.single i 1), ?_⟩
    rw [LinearMap.ext_iff]
    intro w
    have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [vecToDual, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Finite coordinate realization `S_q(m) ⊆ Fin (projLength |F| m) → F` of the `m`-dimensional
simplex code `TauCeti.simplexCode F (Fin m → F)` over a finite field `F`. -/
noncomputable def simplexCodeFin (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : Finset (Fin (projLength (Fintype.card F) m) → F) :=
  Finset.univ.image fun v j ↦
    TauCeti.projectiveEvalLinearMap F (Fin m → F) (vecToDual v) (projFinEquiv F m j)

theorem mem_simplexCodeFin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {w : Fin (projLength (Fintype.card F) m) → F} :
    w ∈ simplexCodeFin F m ↔
      ∃ φ : Module.Dual F (Fin m → F),
        (fun j ↦ TauCeti.projectiveEvalLinearMap F (Fin m → F) φ (projFinEquiv F m j)) = w := by
  simp only [simplexCodeFin, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨vecToDual v, rfl⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨v, rfl⟩ := vecToDual_bijective.surjective φ
    exact ⟨v, rfl⟩

private lemma evalProj_injective {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    Function.Injective (fun v : Fin m → F ↦ fun j ↦
      TauCeti.projectiveEvalLinearMap F (Fin m → F) (vecToDual v)
        (projFinEquiv F m j)) := by
  intro u v h
  apply vecToDual_bijective.injective
  apply TauCeti.projectiveEvalLinearMap_injective
  ext p
  have := congrFun h ((projFinEquiv F m).symm p)
  simpa only [Equiv.apply_symm_apply] using this

theorem zero_mem_simplexCodeFin {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (0 : Fin (projLength (Fintype.card F) m) → F) ∈ simplexCodeFin F m :=
  mem_simplexCodeFin.mpr ⟨0, by ext j; simp⟩

theorem sub_mem_simplexCodeFin {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    {u v : Fin (projLength (Fintype.card F) m) → F}
    (hu : u ∈ simplexCodeFin F m) (hv : v ∈ simplexCodeFin F m) :
    u - v ∈ simplexCodeFin F m := by
  obtain ⟨φ, rfl⟩ := mem_simplexCodeFin.mp hu
  obtain ⟨ψ, rfl⟩ := mem_simplexCodeFin.mp hv
  exact mem_simplexCodeFin.mpr ⟨φ - ψ, by ext j; simp⟩

theorem card_simplexCodeFin (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (simplexCodeFin F m).card = Fintype.card F ^ m := by
  dsimp only [simplexCodeFin]
  rw [Finset.card_image_of_injective _ (evalProj_injective m), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

theorem hammingNorm_eq_of_mem_simplexCodeFin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) {w : Fin (projLength (Fintype.card F) m) → F}
    (hw : w ∈ simplexCodeFin F m) (hw0 : w ≠ 0) :
    hammingNorm w = Fintype.card F ^ (m - 1) := by
  obtain ⟨φ, rfl⟩ := mem_simplexCodeFin.mp hw
  have hφ : φ ≠ 0 := fun h0 ↦ hw0 (by ext j; simp [h0])
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  have : Nontrivial (Fin m → F) := by
    refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩⟩
    intro h
    have h0 := congrFun h ⟨0, hm⟩
    exact zero_ne_one h0
  rw [show (fun j ↦ TauCeti.projectiveEvalLinearMap F (Fin m → F) φ (projFinEquiv F m j)) =
      TauCeti.projectiveEvalLinearMap F (Fin m → F) φ ∘ projFinEquiv F m from rfl,
    Equiv.hammingNorm_comp (projFinEquiv F m), TauCeti.hammingNorm_projectiveEvalLinearMap hφ,
    Module.finrank_fin_fun]

theorem hammingDist_eq_of_mem_simplexCodeFin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) {u v : Fin (projLength (Fintype.card F) m) → F}
    (hu : u ∈ simplexCodeFin F m) (hv : v ∈ simplexCodeFin F m) (huv : u ≠ v) :
    hammingDist u v = Fintype.card F ^ (m - 1) := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub]
  exact hammingNorm_eq_of_mem_simplexCodeFin hm (sub_mem_simplexCodeFin hu hv) (sub_ne_zero.mpr huv)

theorem hammingPosDistSet_simplexCodeFin (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    Finset.hammingPosDistSet (simplexCodeFin F m) = {Fintype.card F ^ (m - 1)} := by
  ext d
  simp only [Finset.mem_hammingPosDistSet, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact hammingDist_eq_of_mem_simplexCodeFin hm hu hv huv
  · rintro rfl
    have hcard : 1 < (simplexCodeFin F m).card := by
      rw [card_simplexCodeFin]
      have hq : 1 < Fintype.card F := Fintype.one_lt_card
      calc
        1 < Fintype.card F ^ 1 := by simpa using hq
        _ ≤ Fintype.card F ^ m := Nat.pow_le_pow_right Fintype.card_pos hm
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
    exact ⟨u, hu, v, hv, huv, hammingDist_eq_of_mem_simplexCodeFin hm hu hv huv⟩

theorem hammingDistSet_simplexCodeFin (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    Finset.hammingDistSet (simplexCodeFin F m) = {0, Fintype.card F ^ (m - 1)} := by
  have hne : (simplexCodeFin F m).Nonempty := ⟨0, zero_mem_simplexCodeFin m⟩
  rw [Finset.hammingDistSet_eq_insert_hammingPosDistSet hne, hammingPosDistSet_simplexCodeFin F hm]

theorem card_hammingDistSet_simplexCodeFin (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    (Finset.hammingDistSet (simplexCodeFin F m)).card = 2 := by
  rw [hammingDistSet_simplexCodeFin F hm, Finset.card_pair]
  exact (pow_ne_zero _ Fintype.card_ne_zero).symm

/-- Witness to the `0 ∈ Δ(S)` off-by-one discrepancy at `2-many_distances.tex:27`:
`simplexCodeFin (ZMod 2) 2` has cardinality `4`, positive distance set `{2}`, and full distance
set `{0, 2}` of cardinality `2 ≠ 1`. -/
theorem simplexCode_card_hammingDistSet_two_ne_one :
    (simplexCodeFin (ZMod 2) 2).card = 4 ∧
      Finset.hammingPosDistSet (simplexCodeFin (ZMod 2) 2) = {2} ∧
      (Finset.hammingDistSet (simplexCodeFin (ZMod 2) 2)).card = 2 ∧
      (Finset.hammingDistSet (simplexCodeFin (ZMod 2) 2)).card ≠ 1 := by
  have hcard : (simplexCodeFin (ZMod 2) 2).card = 4 := by
    rw [card_simplexCodeFin, ZMod.card]
    norm_num
  have hpos : Finset.hammingPosDistSet (simplexCodeFin (ZMod 2) 2) = {2} := by
    rw [hammingPosDistSet_simplexCodeFin (ZMod 2) (by omega), ZMod.card]
    norm_num
  have hdist : (Finset.hammingDistSet (simplexCodeFin (ZMod 2) 2)).card = 2 :=
    card_hammingDistSet_simplexCodeFin (ZMod 2) (by omega)
  exact ⟨hcard, hpos, hdist, by omega⟩

/-! ### 3. Word concatenation and proof of `thm:exist_few_distances` -/

/-- Concatenates `k` words of length `L` into a single word of length `k * L`. -/
def concatWords {α : Type*} {k L : ℕ} (x : Fin k → Fin L → α) : Fin (k * L) → α :=
  fun idx ↦ x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

theorem concatWords_def {α : Type*} {k L : ℕ} (x : Fin k → Fin L → α) :
    concatWords x =
      fun idx ↦ x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

@[simp]
theorem concatWords_apply {α : Type*} {k L : ℕ} (x : Fin k → Fin L → α) (i : Fin k) (j : Fin L) :
    concatWords x (finProdFinEquiv (i, j)) = x i j := by
  simp [concatWords_def]

theorem concatWords_injective {α : Type*} {k L : ℕ} :
    Function.Injective (concatWords (α := α) (k := k) (L := L)) := by
  intro x y hxy
  ext i j
  have := congrFun hxy (finProdFinEquiv (i, j))
  simpa only [concatWords_apply] using this

theorem hammingDist_concatWords {α : Type*} [DecidableEq α] {k L : ℕ}
    (x y : Fin k → Fin L → α) :
    hammingDist (concatWords x) (concatWords y) = ∑ i : Fin k, hammingDist (x i) (y i) := by
  rw [← Equiv.hammingDist_comp finProdFinEquiv (concatWords x) (concatWords y)]
  have h1 : (concatWords x ∘ finProdFinEquiv) = fun p : Fin k × Fin L ↦ x p.1 p.2 := by
    ext ⟨i, j⟩; simp
  have h2 : (concatWords y ∘ finProdFinEquiv) = fun p : Fin k × Fin L ↦ y p.1 p.2 := by
    ext ⟨i, j⟩; simp
  rw [h1, h2, hammingDist]
  simp_rw [Finset.card_filter, Fintype.sum_prod_type, hammingDist, Finset.card_filter]

/-- Largest dimension `m` such that `k * projLength q m ≤ n`. -/
def simplexParam (q k n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m ↦ if k * projLength q m ≤ n then m else 0

theorem simplexParam_def (q k n : ℕ) :
    simplexParam q k n =
      (Finset.range (n + 1)).sup fun m ↦ if k * projLength q m ≤ n then m else 0 := by rfl

theorem mul_projLength_simplexParam_le {q k n : ℕ} :
    k * projLength q (simplexParam q k n) ≤ n := by
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  obtain ⟨m, hm, hsup⟩ :=
    Finset.exists_mem_eq_sup (Finset.range (n + 1)) ⟨0, h0⟩
      (fun m ↦ if k * projLength q m ≤ n then m else 0)
  rw [simplexParam_def, hsup]
  split_ifs with hle
  · exact hle
  · simp

theorem le_simplexParam_of_le {q k n m : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hle : k * projLength q m ≤ n) :
    m ≤ simplexParam q k n := by
  have hm_le : m ≤ n := by
    calc
      m ≤ projLength q m := m_le_projLength hq m
      _ ≤ k * projLength q m := Nat.le_mul_of_pos_left _ hk
      _ ≤ n := hle
  have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)
  have hsup := Finset.le_sup (f := fun m ↦ if k * projLength q m ≤ n then m else 0) hmem
  simpa only [hle, ↓reduceIte, ← simplexParam_def] using hsup

theorem one_le_simplexParam {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ simplexParam q k n :=
  le_simplexParam_of_le hq hk (by simpa [projLength_one] using hkn)

theorem lt_mul_projLength_simplexParam_succ {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) :
    n < k * projLength q (simplexParam q k n + 1) := by
  by_contra! hle
  have := le_simplexParam_of_le hq hk hle
  omega

/-- The concatenated zero-padded `q`-ary simplex code `concatSimplexCode F k n ⊆ Fin n → F`:
for `k = 0`, `{0}`; for `1 ≤ k ≤ n`, `k` copies of `simplexCodeFin F (simplexParam |F| k n)`
concatenated and zero-padded to length `n`; for `n < k`, `∅`. -/
noncomputable def concatSimplexCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k n : ℕ) : Finset (Fin n → F) :=
  if _hk : k = 0 then {0}
  else if _hkn : k ≤ n then
    let m := simplexParam (Fintype.card F) k n
    have hm_le : k * projLength (Fintype.card F) m ≤ n := mul_projLength_simplexParam_le
    let emb : (Fin k → Fin (projLength (Fintype.card F) m) → F) ↪ (Fin n → F) :=
      ⟨fun x ↦ Finset.zeroPadEmb hm_le (concatWords x), fun _ _ h ↦
        concatWords_injective ((Finset.zeroPadEmb hm_le).injective h)⟩
    (Fintype.piFinset fun _ : Fin k ↦ simplexCodeFin F m).map emb
  else ∅

theorem card_concatSimplexCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (concatSimplexCode F k n).card =
      (Fintype.card F ^ simplexParam (Fintype.card F) k n) ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hcs : concatSimplexCode F k n =
      (Fintype.piFinset fun _ : Fin k ↦
        simplexCodeFin F (simplexParam (Fintype.card F) k n)).map
        ⟨fun x ↦ Finset.zeroPadEmb mul_projLength_simplexParam_le (concatWords x),
          fun _ _ h ↦ concatWords_injective
            ((Finset.zeroPadEmb mul_projLength_simplexParam_le).injective h)⟩ := by
    dsimp only [concatSimplexCode]
    split_ifs with h0
    · exact absurd h0 hk0
    · rfl
  rw [hcs, Finset.card_map, Fintype.card_piFinset]
  simp [card_simplexCodeFin, Finset.prod_const]

theorem card_concatSimplexCode_real_bounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (2 * k)) ^ k ≤ ((concatSimplexCode F k n).card : ℝ) ∧
      ((concatSimplexCode F k n).card : ℝ) ≤ (Fintype.card F * (n : ℝ) / k) ^ k := by
  set q := Fintype.card F
  set m := simplexParam q k n
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := one_le_simplexParam hq1 hk hkn
  have hupper_nat : q ^ m * k ≤ q * n := by
    have hp := pow_pred_le_projLength (q := q) hm1
    have hm_le : k * projLength q m ≤ n := mul_projLength_simplexParam_le
    have hqm : q ^ m = q * q ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    calc
      q ^ m * k = q * q ^ (m - 1) * k := by rw [hqm]
      _ = q * (k * q ^ (m - 1)) := by ring
      _ ≤ q * (k * projLength q m) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left k hp)
      _ ≤ q * n := Nat.mul_le_mul_left q hm_le
  have hlower_nat : n < 2 * k * q ^ m := by
    have hlt := lt_mul_projLength_simplexParam_succ (q := q) (k := k) (n := n) hq1 hk
    have hp := projLength_lt_two_mul_pow_pred hq2 (Nat.succ_pos m)
    rw [Nat.succ_sub_one] at hp
    calc
      n < k * projLength q (m + 1) := hlt
      _ < k * (2 * q ^ m) := Nat.mul_lt_mul_of_pos_left hp hk
      _ = 2 * k * q ^ m := by ring
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hupper_real : (q : ℝ) ^ m ≤ (q : ℝ) * (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hupper_nat
  have hlower_real : (n : ℝ) / (2 * (k : ℝ)) ≤ (q : ℝ) ^ m := by
    rw [div_le_iff₀ (by positivity)]
    have h := (by exact_mod_cast hlower_nat.le : (n : ℝ) ≤ 2 * (k : ℝ) * ((q : ℝ) ^ m))
    linarith
  rw [card_concatSimplexCode F hk hkn, Nat.cast_pow, Nat.cast_pow]
  constructor
  · exact pow_le_pow_left₀ (by positivity) hlower_real k
  · exact pow_le_pow_left₀ (by positivity) hupper_real k

theorem hammingDistSet_concatSimplexCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Finset.hammingDistSet (concatSimplexCode F k n) =
      (Finset.Icc 0 k).image (· * Fintype.card F ^ (simplexParam (Fintype.card F) k n - 1)) := by
  have hk0 : k ≠ 0 := by omega
  set q := Fintype.card F
  set m := simplexParam q k n
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hm1 : 1 ≤ m := one_le_simplexParam hq1 hk hkn
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hSC_gt : 1 < (simplexCodeFin F m).card := by
    rw [card_simplexCodeFin]
    calc
      1 < q ^ 1 := by simpa using hq_gt
      _ ≤ q ^ m := Nat.pow_le_pow_right hq1 hm1
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp hSC_gt
  have hm_le : k * projLength q m ≤ n := mul_projLength_simplexParam_le
  have hdist_map : ∀ x y : Fin k → Fin (projLength q m) → F,
      (∀ i, x i ∈ simplexCodeFin F m) → (∀ i, y i ∈ simplexCodeFin F m) →
      hammingDist (Finset.zeroPadEmb hm_le (concatWords x))
        (Finset.zeroPadEmb hm_le (concatWords y)) =
        (Finset.univ.filter fun i : Fin k ↦ x i ≠ y i).card * q ^ (m - 1) := by
    intro x y hx hy
    rw [Finset.hammingDist_zeroPadEmb, hammingDist_concatWords]
    have hterm : ∀ i : Fin k,
        hammingDist (x i) (y i) = (if x i ≠ y i then 1 else 0) * q ^ (m - 1) := by
      intro i
      by_cases hxy : x i = y i
      · simp [hxy]
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
        exact hammingDist_eq_of_mem_simplexCodeFin hm1 (hx i) (hy i) hxy
    simp_rw [hterm, ← Finset.sum_mul, Finset.card_filter]
  have hcs_eq : concatSimplexCode F k n =
      (Fintype.piFinset fun _ : Fin k ↦ simplexCodeFin F m).map
        ⟨fun x ↦ Finset.zeroPadEmb hm_le (concatWords x), fun _ _ h ↦
          concatWords_injective ((Finset.zeroPadEmb hm_le).injective h)⟩ := by
    dsimp only [concatSimplexCode]
    split_ifs with h0
    · exact absurd h0 hk0
    · rfl
  ext d
  rw [hcs_eq]
  simp only [Finset.mem_hammingDistSet, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(Finset.univ.filter fun i : Fin k ↦ x i ≠ y i).card, ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun i ↦ x i ≠ y i
    · exact (hdist_map x y hx hy).symm
  · rintro ⟨t, ⟨_, htk⟩, rfl⟩
    let x : Fin k → Fin (projLength q m) → F := fun _ ↦ u₀
    let y : Fin k → Fin (projLength q m) → F := fun i ↦ if i.val < t then v₀ else u₀
    have hx : ∀ i, x i ∈ simplexCodeFin F m := fun _ ↦ hu₀
    have hy : ∀ i, y i ∈ simplexCodeFin F m := fun i ↦ by
      dsimp only [y]
      split_ifs
      · exact hv₀
      · exact hu₀
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ?_⟩
    change hammingDist (Finset.zeroPadEmb hm_le (concatWords x))
      (Finset.zeroPadEmb hm_le (concatWords y)) = t * q ^ (m - 1)
    rw [hdist_map x y hx hy]
    congr 1
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin k ↦ i.val < t := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, y]
      by_cases hi : i.val < t
      · simp [hi, huv₀]
      · simp [hi]
    rw [hfilt]
    refine (Finset.card_bij (fun i _ ↦ i.val)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) htk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩).trans
      (Finset.card_range t)

theorem card_hammingDistSet_concatSimplexCode_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k n : ℕ) :
    (Finset.hammingDistSet (concatSimplexCode F k n)).card ≤ k + 1 := by
  by_cases hk : k = 0
  · subst hk
    simp [concatSimplexCode]
  · by_cases hkn : k ≤ n
    · rw [hammingDistSet_concatSimplexCode F (by omega) hkn]
      calc
        ((Finset.Icc 0 k).image _).card ≤ (Finset.Icc 0 k).card := Finset.card_image_le
        _ = k + 1 := by simp [Nat.card_Icc]
    · simp [concatSimplexCode, hk, hkn]

theorem card_hammingDistSet_concatSimplexCode_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.hammingDistSet (concatSimplexCode F k n)).card = k + 1 := by
  rw [hammingDistSet_concatSimplexCode F hk hkn, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro a _ b _ hab
    exact mul_right_cancel₀ (pow_ne_zero _ Fintype.card_ne_zero) hab

/-- **Theorem (`thm:exist_few_distances`)**: for every finite field `F` (of prime-power order
`q ≥ 2`) and every `k : ℕ`, there exists a family `S n ⊆ Fin n → F` such that `|S n| = \Theta(n^k)`
and `|\Delta(S n)| = O(1)` as `n → ∞`, with explicit universal bounds valid for all `n ≥ k`. -/
theorem thm_exist_few_distances (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    ∃ S : (n : ℕ) → Finset (Fin n → F),
      (fun n : ℕ ↦ ((S n).card : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) ∧
      (fun n : ℕ ↦ ((Finset.hammingDistSet (S n)).card : ℝ)) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (∀ n : ℕ, (Finset.hammingDistSet (S n)).card ≤ k + 1) ∧
      (1 ≤ k → ∀ n : ℕ, k ≤ n →
        ((n : ℝ) / (2 * k)) ^ k ≤ ((S n).card : ℝ) ∧
          ((S n).card : ℝ) ≤ (Fintype.card F * (n : ℝ) / k) ^ k) := by
  refine ⟨concatSimplexCode F k, ?_, ?_,
    fun n ↦ card_hammingDistSet_concatSimplexCode_le F k n,
    fun hk n hkn ↦ card_concatSimplexCode_real_bounds F hk hkn⟩
  · constructor
    · by_cases hk : k = 0
      · subst hk
        refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
        simp [concatSimplexCode]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        refine Asymptotics.isBigO_iff.mpr ⟨((Fintype.card F : ℝ) / k) ^ k, ?_⟩
        filter_upwards [Filter.eventually_ge_atTop k] with n hn
        have hup := (card_concatSimplexCode_real_bounds F hk1 hn).2
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
        calc
          ((concatSimplexCode F k n).card : ℝ) ≤
              ((Fintype.card F : ℝ) * (n : ℝ) / k) ^ k := hup
          _ = ((Fintype.card F : ℝ) / k * (n : ℝ)) ^ k := by ring_nf
          _ = ((Fintype.card F : ℝ) / k) ^ k * (n : ℝ) ^ k := mul_pow _ _ _
    · by_cases hk : k = 0
      · subst hk
        refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
        simp [concatSimplexCode]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        refine Asymptotics.isBigO_iff.mpr ⟨(2 * (k : ℝ)) ^ k, ?_⟩
        filter_upwards [Filter.eventually_ge_atTop k] with n hn
        have hlo := (card_concatSimplexCode_real_bounds F hk1 hn).1
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
        calc
          (n : ℝ) ^ k = (2 * (k : ℝ)) ^ k * ((n : ℝ) / (2 * (k : ℝ))) ^ k := by
            rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
          _ ≤ (2 * (k : ℝ)) ^ k * ((concatSimplexCode F k n).card : ℝ) := by
            gcongr
  · refine Asymptotics.isBigO_iff.mpr ⟨(k + 1 : ℝ), Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
    exact_mod_cast card_hammingDistSet_concatSimplexCode_le F k n

/-- Prime-power phrasing of `thm_exist_few_distances`: for every prime power `q ≥ 2` and `k : ℕ`,
there is a finite field `F` of order `q` carrying a family `S n ⊆ Fin n → F` with
`|S n| = \Theta(n^k)` and `|\Delta(S n)| = O(1)`. -/
theorem thm_exist_few_distances_primePow {q : ℕ} (hq : IsPrimePow q) (k : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = q ∧
      ∃ S : (n : ℕ) → Finset (Fin n → F),
        (fun n : ℕ ↦ ((S n).card : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) ∧
        (fun n : ℕ ↦ ((Finset.hammingDistSet (S n)).card : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨p, m, hp, hm_pos, hpm⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  classical
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p m) = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m hm_pos.ne', hpm]
  obtain ⟨S, htheta, hbigO, _, _⟩ := thm_exist_few_distances (GaloisField p m) k
  exact ⟨GaloisField p m, inferInstance, inferInstance, inferInstance, hcard, S, htheta, hbigO⟩

/-- Witness for `2-many_distances.tex:53` off-by-one: for `k = 2, n = 6` over `ZMod 2`,
`concatSimplexCode (ZMod 2) 2 6` has `|\Delta(S)| = 3 ≠ 2`. -/
theorem concatSimplexCode_card_hammingDistSet_eq_succ :
    (Finset.hammingDistSet (concatSimplexCode (ZMod 2) 2 6)).card = 3 ∧
      (Finset.hammingDistSet (concatSimplexCode (ZMod 2) 2 6)).card ≠ 2 := by
  have h := card_hammingDistSet_concatSimplexCode_eq (ZMod 2) (by omega) (by omega : 2 ≤ 6)
  exact ⟨h, by omega⟩

/-! ### 4. Binary simplex embedding for general alphabets -/

/-- Least exponent `m` such that `q ≤ 2 ^ m`. -/
def binaryExp (q : ℕ) : ℕ :=
  Nat.clog 2 q

theorem binaryExp_def (q : ℕ) : binaryExp q = Nat.clog 2 q := by rfl

theorem le_two_pow_binaryExp (q : ℕ) : q ≤ 2 ^ binaryExp q :=
  Nat.le_pow_clog (by omega) q

theorem one_le_binaryExp {q : ℕ} (hq : 2 ≤ q) : 1 ≤ binaryExp q := by
  rw [binaryExp_def]
  exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)

theorem two_le_binaryExp {q : ℕ} (hq : 3 ≤ q) : 2 ≤ binaryExp q := by
  rw [binaryExp_def]
  exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)

theorem two_pow_binaryExp_le_two_mul_sub_one {q : ℕ} (hq : 2 ≤ q) :
    2 ^ binaryExp q ≤ 2 * q - 1 := by
  have hm : 1 ≤ binaryExp q := one_le_binaryExp hq
  have hsub : binaryExp q - 1 < binaryExp q := Nat.sub_lt hm Nat.zero_lt_one
  have hlt : 2 ^ (binaryExp q - 1) < q := by
    rw [binaryExp_def] at hsub ⊢
    exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hsub
  have hpow : 2 ^ binaryExp q = 2 * 2 ^ (binaryExp q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  omega

/-- Constant-distance embedding of `Fin q` into the binary simplex code
`simplexCodeFin (ZMod 2) (binaryExp q) ⊆ Fin (2 ^ binaryExp q - 1) → ZMod 2`. -/
noncomputable def binarySimplexWordEmb (q : ℕ) :
    Fin q ↪ (Fin (2 ^ binaryExp q - 1) → ZMod 2) :=
  let m := binaryExp q
  have hcard : Fintype.card (simplexCodeFin (ZMod 2) m) = 2 ^ m := by
    rw [Fintype.card_coe, card_simplexCodeFin, ZMod.card]
  have hlen : projLength (Fintype.card (ZMod 2)) m = 2 ^ m - 1 := by
    rw [ZMod.card, projLength_eq_div (by omega)]
    simp
  ⟨fun a ↦ ((Fintype.equivFinOfCardEq hcard).symm
      (Fin.castLE (le_two_pow_binaryExp q) a)).1 ∘ finCongr hlen.symm,
    by
      intro a b hab
      have hab' : ((Fintype.equivFinOfCardEq hcard).symm
          (Fin.castLE (le_two_pow_binaryExp q) a)).1 =
          ((Fintype.equivFinOfCardEq hcard).symm
          (Fin.castLE (le_two_pow_binaryExp q) b)).1 := by
        ext j
        have := congrFun hab (finCongr hlen j)
        simpa using this
      have hab'' : Fin.castLE (le_two_pow_binaryExp q) a =
          Fin.castLE (le_two_pow_binaryExp q) b :=
        (Fintype.equivFinOfCardEq hcard).symm.injective (Subtype.ext hab')
      exact Fin.castLE_injective (le_two_pow_binaryExp q) hab''⟩

theorem hammingDist_binarySimplexWordEmb {q : ℕ} (hq : 2 ≤ q) {a b : Fin q} (hab : a ≠ b) :
    hammingDist (binarySimplexWordEmb q a) (binarySimplexWordEmb q b) =
      2 ^ (binaryExp q - 1) := by
  set m := binaryExp q
  have hm1 : 1 ≤ m := one_le_binaryExp hq
  have hcard : Fintype.card (simplexCodeFin (ZMod 2) m) = 2 ^ m := by
    rw [Fintype.card_coe, card_simplexCodeFin, ZMod.card]
  have hlen : projLength (Fintype.card (ZMod 2)) m = 2 ^ m - 1 := by
    rw [ZMod.card, projLength_eq_div (by omega)]
    simp
  let u := (Fintype.equivFinOfCardEq hcard).symm (Fin.castLE (le_two_pow_binaryExp q) a)
  let v := (Fintype.equivFinOfCardEq hcard).symm (Fin.castLE (le_two_pow_binaryExp q) b)
  have huv : u.1 ≠ v.1 := fun heq ↦ by
    have hsub : Fin.castLE (le_two_pow_binaryExp q) a = Fin.castLE (le_two_pow_binaryExp q) b :=
      (Fintype.equivFinOfCardEq hcard).symm.injective (Subtype.ext heq)
    exact hab (Fin.castLE_injective _ hsub)
  have hu_comp : binarySimplexWordEmb q a = u.1 ∘ finCongr hlen.symm := by rfl
  have hv_comp : binarySimplexWordEmb q b = v.1 ∘ finCongr hlen.symm := by rfl
  rw [hu_comp, hv_comp, Equiv.hammingDist_comp,
    hammingDist_eq_of_mem_simplexCodeFin hm1 u.2 v.2 huv, ZMod.card]

/-- Distance-scaling embedding of `Fin n → Fin q` into
`Fin (n * (2 ^ binaryExp q - 1)) → ZMod 2`. -/
noncomputable def binarySimplexEmb (q n : ℕ) :
    (Fin n → Fin q) ↪ (Fin (n * (2 ^ binaryExp q - 1)) → ZMod 2) where
  toFun x := concatWords fun i ↦ binarySimplexWordEmb q (x i)
  inj' _ _ h := by
    have h' := concatWords_injective h
    ext i
    exact congrArg Fin.val ((binarySimplexWordEmb q).injective (congrFun h' i))

theorem binarySimplexEmb_def (q n : ℕ) :
    (binarySimplexEmb q n : (Fin n → Fin q) → Fin (n * (2 ^ binaryExp q - 1)) → ZMod 2) =
      fun x ↦ concatWords fun i ↦ binarySimplexWordEmb q (x i) := by rfl

@[simp]
theorem binarySimplexEmb_apply (q n : ℕ) (x : Fin n → Fin q) :
    binarySimplexEmb q n x = concatWords fun i ↦ binarySimplexWordEmb q (x i) := by rfl

theorem hammingDist_binarySimplexEmb {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (x y : Fin n → Fin q) :
    hammingDist (binarySimplexEmb q n x) (binarySimplexEmb q n y) =
      2 ^ (binaryExp q - 1) * hammingDist x y := by
  rw [binarySimplexEmb_apply, binarySimplexEmb_apply, hammingDist_concatWords]
  have hterm : ∀ i : Fin n,
      hammingDist (binarySimplexWordEmb q (x i)) (binarySimplexWordEmb q (y i)) =
        (if x i ≠ y i then 1 else 0) * 2 ^ (binaryExp q - 1) := by
    intro i
    by_cases hxy : x i = y i
    · simp [hxy]
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
      exact hammingDist_binarySimplexWordEmb hq hxy
  simp_rw [hterm, ← Finset.sum_mul, mul_comm _ (2 ^ (binaryExp q - 1)), hammingDist,
    Finset.card_filter]

theorem hammingDistSet_image_binarySimplexEmb {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (S : Finset (Fin n → Fin q)) :
    Finset.hammingDistSet (S.image (binarySimplexEmb q n)) =
      (Finset.hammingDistSet S).image (2 ^ (binaryExp q - 1) * ·) := by
  ext d
  simp only [Finset.mem_hammingDistSet, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨hammingDist x y, ⟨x, hx, y, hy, rfl⟩, (hammingDist_binarySimplexEmb hq n x y).symm⟩
  · rintro ⟨d₀, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hammingDist_binarySimplexEmb hq n x y⟩

theorem card_hammingDistSet_image_binarySimplexEmb {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (S : Finset (Fin n → Fin q)) :
    (Finset.hammingDistSet (S.image (binarySimplexEmb q n))).card =
      (Finset.hammingDistSet S).card := by
  rw [hammingDistSet_image_binarySimplexEmb hq, Finset.card_image_of_injective]
  intro a b hab
  exact mul_left_cancel₀ (pow_ne_zero _ (by omega)) hab

theorem maxRainbowCard_image_binarySimplexEmb {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (S : Finset (Fin n → Fin q)) :
    Finset.maxRainbowCard (S.image (binarySimplexEmb q n)) = Finset.maxRainbowCard S := by
  have hrain : ∀ R : Finset (Fin n → Fin q),
      Finset.IsRainbow (R.image (binarySimplexEmb q n)) ↔ Finset.IsRainbow R := by
    intro R
    have hinj := (binarySimplexEmb q n).injective
    have hc : ∀ a b, 2 ^ (binaryExp q - 1) * a = 2 ^ (binaryExp q - 1) * b ↔ a = b :=
      fun a b ↦ mul_right_inj' (pow_ne_zero _ (by omega))
    constructor
    · intro hR x hx y hy z hz w hw hxy hdist
      have hdist' : hammingDist (binarySimplexEmb q n x) (binarySimplexEmb q n y) =
          hammingDist (binarySimplexEmb q n z) (binarySimplexEmb q n w) := by
        simpa only [hammingDist_binarySimplexEmb hq] using
          congrArg (2 ^ (binaryExp q - 1) * ·) hdist
      rcases hR (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
          (Finset.mem_image_of_mem _ hz) (Finset.mem_image_of_mem _ hw)
          (fun h ↦ hxy (hinj h)) hdist'
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hinj h1, hinj h2⟩
      · exact Or.inr ⟨hinj h1, hinj h2⟩
    · intro hR a ha b hb c hc' d hd hab hdist
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hc' with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
      rw [hammingDist_binarySimplexEmb hq, hammingDist_binarySimplexEmb hq, hc] at hdist
      rcases hR hx hy hz hw (fun h ↦ hab (congrArg _ h)) hdist with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  apply le_antisymm
  · rw [Finset.maxRainbowCard_le_iff]
    intro R' hR'S hR'
    let R := S.filter fun x ↦ binarySimplexEmb q n x ∈ R'
    have hR_img : R.image (binarySimplexEmb q n) = R' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, R]
      constructor
      · rintro ⟨x, ⟨_, hx'⟩, rfl⟩; exact hx'
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hR'S hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hR : Finset.IsRainbow R := (hrain R).mp (hR_img ▸ hR')
    calc
      R'.card = (R.image (binarySimplexEmb q n)).card := by rw [hR_img]
      _ = R.card := Finset.card_image_of_injective _ (binarySimplexEmb q n).injective
      _ ≤ Finset.maxRainbowCard S := hR.card_le_maxRainbowCard (Finset.filter_subset _ S)
  · rw [Finset.maxRainbowCard_le_iff]
    intro R hRS hR
    have hR' : Finset.IsRainbow (R.image (binarySimplexEmb q n)) := (hrain R).mpr hR
    calc
      R.card = (R.image (binarySimplexEmb q n)).card :=
        (Finset.card_image_of_injective _ (binarySimplexEmb q n).injective).symm
      _ ≤ Finset.maxRainbowCard (S.image (binarySimplexEmb q n)) :=
        hR'.card_le_maxRainbowCard (Finset.image_subset_image hRS)

end Papers.arxiv_2510_10869
