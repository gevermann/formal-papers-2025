module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294, https://arxiv.org/abs/2512.04294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2512_04294.Bracket

/-!
# Homogeneous Decomposition, Functional Equations, and Structural Lemmas

This module develops the structural analysis of weight-zero Rota--Baxter operators on the
modified Witt-type Lie superalgebra `ModifiedWitt R`, covering the linear homogeneous parity
decomposition, its failure to preserve the Rota--Baxter identity componentwise, the refutation
of the single-shift ansatz for general homogeneous odd weight-zero Rota--Baxter operators, the
equivalence between `IsWeightZeroRotaBaxter (oddOp k f g)` and the functional equation system
`(LL)`, `(GG)`, `(LG)`, the fundamental `(GG)` relation, and the repaired structural lemmas
for `g`.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.homDecomp_linear`,
  `Papers.arxiv_2512_04294.ModifiedWitt.homDecomp_unique`: existence and uniqueness of the
  even-odd homogeneous decomposition of any `R`-linear endomorphism of `ModifiedWitt R`.
- `Papers.arxiv_2512_04294.ModifiedWitt.homDecompCounterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_homDecompCounterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_isWeightZeroRotaBaxter_homDecompCounterexample_even`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_isWeightZeroRotaBaxter_homDecompCounterexample_odd`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_prop_homDecomp`:
  explicit weight-zero Rota--Baxter operator over `ℂ` whose even and odd homogeneous parts are
  not weight-zero Rota--Baxter operators, and the universal negation of componentwise
  preservation.
- `Papers.arxiv_2512_04294.ModifiedWitt.multiShiftOddWitness`,
  `Papers.arxiv_2512_04294.ModifiedWitt.multiShiftOddWitness_def`,
  `Papers.arxiv_2512_04294.ModifiedWitt.multiShiftOddWitness_L`,
  `Papers.arxiv_2512_04294.ModifiedWitt.multiShiftOddWitness_G`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isHomogeneous_one_multiShiftOddWitness`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_multiShiftOddWitness`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_forall_odd_isWeightZeroRotaBaxter_eq_oddOp`:
  explicit homogeneous odd weight-zero Rota--Baxter operator on `ModifiedWitt ℂ` sending
  `L₀ ↦ G₀ + G₁` and all other basis generators to `0`, refuting the single-shift ansatz
  `oddOp k f g`.
- `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_oddOp_iff`,
  `Papers.arxiv_2512_04294.ModifiedWitt.eq_fundamental`: equivalence between
  `IsWeightZeroRotaBaxter (oddOp k f g)` and `IsLL k f g ∧ IsGG k g ∧ IsLG k f g`, and the
  fundamental `(GG)` relation.
- `Papers.arxiv_2512_04294.ModifiedWitt.lem_gStructure_partOne`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_gStructure_partTwo_repaired`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_gStructure_partTwo_kOne_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_gStructure_partTwo_even_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_oddOp_deltaZero`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_gStructure_partTwo_even_zero_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lem_gStructure_partTwo_even_two_counterexample`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_lem_gStructure_partTwo_unguarded`,
  `Papers.arxiv_2512_04294.ModifiedWitt.not_lem_gStructure_partTwo_odd`:
  repaired structure theory of `g` together with `k = 1` and even-`k` counterexamples and
  universal-negation disproofs.
- `Papers.arxiv_2512_04294.ModifiedWitt.lem_symmetry_repaired`,
  `Papers.arxiv_2512_04294.ModifiedWitt.eq_zero_of_two_mul_eq_sub_one`: support symmetry valid
  for all `k ≠ 1` without an oddness assumption, and vanishing at `(k - 1) / 2`.
- `Papers.arxiv_2512_04294.ModifiedWitt.lem_propagation`: propagation of vanishing along
  `g n ≠ 0` including the boundary cases `n = (1 - k) / 2` and `m = 1 - k` (holding without
  needing `g 0 ≠ 0` or `k ≠ 1`).

## Source correspondence

- `main.tex` (arXiv:2512.04294):
  - Section 2.1: `homDecomp_linear`, `homDecomp_unique`, and the
    refutation `homDecompCounterexample` with `isWeightZeroRotaBaxter_homDecompCounterexample`,
    `not_isWeightZeroRotaBaxter_homDecompCounterexample_even`,
    `not_isWeightZeroRotaBaxter_homDecompCounterexample_odd`, and `not_prop_homDecomp`.
  - Section 2.1 (`main.tex:97`) and Section 6 (`main.tex:565`): refutation of the claim that
    every homogeneous odd weight-zero Rota--Baxter operator has the single-shift form
    `oddOp k f g` via `multiShiftOddWitness`, `multiShiftOddWitness_def`,
    `multiShiftOddWitness_L`, `multiShiftOddWitness_G`,
    `isHomogeneous_one_multiShiftOddWitness`, `isWeightZeroRotaBaxter_multiShiftOddWitness`,
    and `not_forall_odd_isWeightZeroRotaBaxter_eq_oddOp`.
  - Section 2.2:
    `isWeightZeroRotaBaxter_oddOp_iff` and `eq_fundamental`.
  - Section 2.3:
    `lem_gStructure_partOne`, `lem_gStructure_partTwo_repaired`,
    `lem_gStructure_partTwo_kOne_counterexample`, `lem_gStructure_partTwo_even_counterexample`,
    `not_lem_gStructure_partTwo_unguarded`, `not_lem_gStructure_partTwo_odd`,
    `lem_symmetry_repaired`, `eq_zero_of_two_mul_eq_sub_one`, and `lem_propagation`.

## Formalization Notes

- Section 2.1: claims that both homogeneous components of any
  weight-zero Rota--Baxter operator are individually weight-zero Rota--Baxter operators;
  `homDecompCounterexample` over `ℂ` satisfies `IsWeightZeroRotaBaxter` while neither its even
  nor its odd homogeneous component does (`not_prop_homDecomp`; the quadratic cross-terms of equal
  total parity cancel).
- Section 2.1 (`main.tex:97`) and Section 6 (`main.tex:565`): claim that every homogeneous odd
  weight-zero Rota--Baxter operator on `W` has the single-shift form `R_k` (`oddOp k f g`,
  mapping `L_m ↦ f (m + k) • G_{m + k}` and `G_n ↦ g (n + k) • L_{n + k}` for a single
  `k : ℤ`); refuted on `ModifiedWitt ℂ` by `multiShiftOddWitness` (`L₀ ↦ G₀ + G₁`, all
  other generators `↦ 0`), which is homogeneous of parity `1` and satisfies
  `IsWeightZeroRotaBaxter` because `[W₁, W₁] = 0` and `multiShiftOddWitness` vanishes on `W₁`,
  while `multiShiftOddWitness (L ℂ 0) = G ℂ 0 + G ℂ 1` has two distinct nonzero odd modes
  (`not_forall_odd_isWeightZeroRotaBaxter_eq_oddOp`).
- Section 2.3 (`\label{lem:g-structure}` part 2): omits `k ≠ 1` in claiming `g (1 - k) = 0` when
  `g 0 ≠ 0` (refuted at `k = 1` by `lem_gStructure_partTwo_kOne_counterexample` and
  `not_lem_gStructure_partTwo_unguarded`), and claims `k ≠ 1` forces `k` to be odd (refuted for
  every even `k`, e.g. `k = 0` and `k = 2`, by `g m = if m = 0 then 1 else 0` lifting to
  `oddOp k 0 g`; see `not_lem_gStructure_partTwo_odd`).
- Section 2.3: assumes `k` is odd via the preceding claim and expands
  the cleared coefficient of `g (-m)` as `(k - 1) * (-m + k - 1)` instead of
  `(2 * m + k - 1) * (-m + k - 1)`; `lem_symmetry_repaired` holds for all `k ≠ 1` with
  `2 * m + k - 1 ≠ 0`.
- Section 2.3 (`\label{lem:propagation}` proof): the converse proof applies `(GG)` at
  `(m + n, -n)` invoking `g (-n) ≠ 0` and `m ≠ 1 - k`, which fails at `n = (1 - k) / 2` and
  `m = 1 - k`; applying `(GG)` directly at `(m, n)` proves the full statement.
-/

public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section HomDecomp

/-- Every `R`-linear endomorphism of `ModifiedWitt R` decomposes as the sum of its even
(degree-`0`) and odd (degree-`1`) homogeneous parts. -/
theorem homDecomp_linear (R : Type*) [Semiring R] (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    Superalgebra.homogeneousPart (grading R) (grading R) 0 P +
      Superalgebra.homogeneousPart (grading R) (grading R) 1 P = P :=
  Superalgebra.homogeneousPart_zero_add_homogeneousPart_one (grading R) (grading R) P

private lemma homogeneousPart_add_eq {R : Type*} [Semiring R]
    {P P₀ P₁ : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hsum : P = P₀ + P₁)
    (h0 : TauCeti.LinearMap.IsHomogeneous P₀ (grading R) (grading R) 0)
    (h1 : TauCeti.LinearMap.IsHomogeneous P₁ (grading R) (grading R) 1) (d : ZMod 2) :
    Superalgebra.homogeneousPart (grading R) (grading R) d P =
      if d = 0 then P₀ else P₁ := by
  refine Superalgebra.linearMap_ext_of_mem (grading R) fun i x hx ↦ ?_
  rw [Superalgebra.homogeneousPart_apply_of_mem (grading R) (grading R) d P hx, hsum,
    LinearMap.add_apply, map_add]
  have hx0 : P₀ x ∈ grading R (i + 0) := h0.map_mem hx
  have hx1 : P₁ x ∈ grading R (i + 1) := h1.map_mem hx
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · have hne : i + 1 ≠ i + 0 := by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> decide
    rw [Superalgebra.proj_of_mem_same (grading R) hx0,
      Superalgebra.proj_of_mem_ne (grading R) hx1 hne, add_zero]
    rfl
  · have hne : i + 0 ≠ i + 1 := by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;> decide
    rw [Superalgebra.proj_of_mem_ne (grading R) hx0 hne,
      Superalgebra.proj_of_mem_same (grading R) hx1, zero_add]
    simp

/-- Uniqueness of the even-odd homogeneous decomposition of an `R`-linear endomorphism of
`ModifiedWitt R`. -/
theorem homDecomp_unique {R : Type*} [Semiring R]
    {P P₀ P₁ : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hsum : P = P₀ + P₁)
    (h0 : TauCeti.LinearMap.IsHomogeneous P₀ (grading R) (grading R) 0)
    (h1 : TauCeti.LinearMap.IsHomogeneous P₁ (grading R) (grading R) 1) :
    P₀ = Superalgebra.homogeneousPart (grading R) (grading R) 0 P ∧
      P₁ = Superalgebra.homogeneousPart (grading R) (grading R) 1 P :=
  ⟨by simpa using (homogeneousPart_add_eq hsum h0 h1 0).symm,
   by simpa using (homogeneousPart_add_eq hsum h0 h1 1).symm⟩

/-- Weight-zero Rota--Baxter operator on `ModifiedWitt ℂ` sending `L₀ ↦ -(L₀ + G₀)`,
`G₀ ↦ L₀ + G₀`, and all other basis generators to `0`, whose homogeneous parts fail to be
Rota--Baxter operators. -/
noncomputable def homDecompCounterexample : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ :=
  liftLG (fun m ↦ if m = 0 then -(L ℂ 0 + G ℂ 0) else 0)
    (fun n ↦ if n = 0 then L ℂ 0 + G ℂ 0 else 0)

/-- Definitional unfolding of `homDecompCounterexample`. -/
theorem homDecompCounterexample_def :
    homDecompCounterexample =
      liftLG (fun m ↦ if m = 0 then -(L ℂ 0 + G ℂ 0) else 0)
        (fun n ↦ if n = 0 then L ℂ 0 + G ℂ 0 else 0) := by rfl

/-- Evaluation of `homDecompCounterexample` on the even generator `L ℂ m`. -/
@[simp, grind =] theorem homDecompCounterexample_L (m : ℤ) :
    homDecompCounterexample (L ℂ m) = if m = 0 then -(L ℂ 0 + G ℂ 0) else 0 := by
  simp [homDecompCounterexample_def]

/-- Evaluation of `homDecompCounterexample` on the odd generator `G ℂ n`. -/
@[simp, grind =] theorem homDecompCounterexample_G (n : ℤ) :
    homDecompCounterexample (G ℂ n) = if n = 0 then L ℂ 0 + G ℂ 0 else 0 := by
  simp [homDecompCounterexample_def]

private def counterCoeff : ModifiedWitt ℂ →ₗ[ℂ] ℂ where
  toFun x := x.oddPart 0 - x.evenPart 0
  map_add' x y := by
    simp only [add_oddPart, add_evenPart, Finsupp.coe_add, Pi.add_apply]
    ring
  map_smul' r x := by
    simp only [smul_oddPart, smul_evenPart, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private lemma homDecompCounterexample_apply (x : ModifiedWitt ℂ) :
    homDecompCounterexample x = counterCoeff x • (L ℂ 0 + G ℂ 0) := by
  have h : homDecompCounterexample = counterCoeff.smulRight (L ℂ 0 + G ℂ 0) := by
    refine linearMap_ext_LG (fun m ↦ ?_) (fun n ↦ ?_)
    · by_cases hm : m = 0
      · subst hm
        simp [counterCoeff]
        abel
      · simp [counterCoeff, hm, Ne.symm hm]
    · by_cases hn : n = 0
      · subst hn
        simp [counterCoeff]
      · simp [counterCoeff, hn, Ne.symm hn]
  exact LinearMap.congr_fun h x

private lemma homDecompCounterexample_bracket_base (y : ModifiedWitt ℂ) :
    homDecompCounterexample ⁅L ℂ 0 + G ℂ 0, y⁆ = -homDecompCounterexample y := by
  have h : homDecompCounterexample.comp (bracketMap (L ℂ 0 + G ℂ 0)) =
      -homDecompCounterexample := by
    refine linearMap_ext_LG (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [LinearMap.comp_apply, bracketMap_apply, add_lie, lie_L_L, lie_G_L, map_add,
        map_smul, map_smul, homDecompCounterexample_L, homDecompCounterexample_G,
        LinearMap.neg_apply, homDecompCounterexample_L]
      by_cases hn : n = 0
      · subst hn
        simp
      · simp [hn]
    · rw [LinearMap.comp_apply, bracketMap_apply, add_lie, lie_L_G, lie_G_G, add_zero,
        map_smul, homDecompCounterexample_G, LinearMap.neg_apply, homDecompCounterexample_G]
      by_cases hn : n = 0
      · subst hn
        simp
        abel
      · simp [hn]
  exact LinearMap.congr_fun h y

/-- `homDecompCounterexample` is a genuine weight-zero Rota--Baxter operator on `ModifiedWitt ℂ`.
-/
theorem isWeightZeroRotaBaxter_homDecompCounterexample :
    IsWeightZeroRotaBaxter homDecompCounterexample := by
  rw [isWeightZeroRotaBaxter_iff]
  intro x y
  have hL : ⁅homDecompCounterexample x, homDecompCounterexample y⁆ = 0 := by
    rw [homDecompCounterexample_apply x, homDecompCounterexample_apply y, smul_lie, lie_smul,
      lie_self, smul_zero, smul_zero]
  have hx : ⁅homDecompCounterexample x, y⁆ = counterCoeff x • ⁅L ℂ 0 + G ℂ 0, y⁆ := by
    rw [homDecompCounterexample_apply x, smul_lie]
  have hy : ⁅x, homDecompCounterexample y⁆ = -(counterCoeff y • ⁅L ℂ 0 + G ℂ 0, x⁆) := by
    rw [homDecompCounterexample_apply y, lie_smul, ← lie_skew x, smul_neg]
  rw [hL, hx, hy, map_add, map_smul, map_neg, map_smul, homDecompCounterexample_bracket_base y,
    homDecompCounterexample_bracket_base x, homDecompCounterexample_apply x,
    homDecompCounterexample_apply y, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul,
    mul_comm (counterCoeff x), neg_add_cancel]

/-- The even homogeneous component of `homDecompCounterexample` fails the weight-zero Rota--Baxter
identity on `(L ℂ 0, G ℂ 0)`. -/
theorem not_isWeightZeroRotaBaxter_homDecompCounterexample_even :
    ¬ IsWeightZeroRotaBaxter
        (Superalgebra.homogeneousPart (grading ℂ) (grading ℂ) 0 homDecompCounterexample) := by
  intro hRB
  let P₀ := Superalgebra.homogeneousPart (grading ℂ) (grading ℂ) 0 homDecompCounterexample
  have hL0 : P₀ (L ℂ 0) = -L ℂ 0 := by
    rw [Superalgebra.homogeneousPart_apply_of_mem (grading ℂ) (grading ℂ) 0 _ (L_mem_zero 0),
      zero_add, homDecompCounterexample_L, proj_grading_zero]
    ext <;> simp
  have hG0 : P₀ (G ℂ 0) = G ℂ 0 := by
    rw [Superalgebra.homogeneousPart_apply_of_mem (grading ℂ) (grading ℂ) 0 _ (G_mem_one 0),
      add_zero, homDecompCounterexample_G, proj_grading_one]
    ext <;> simp
  have hval := hRB.map_bracket (L ℂ 0) (G ℂ 0)
  rw [hL0, hG0, neg_lie, lie_L_G] at hval
  simp only [sub_self, zero_sub, Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg,
    zero_add, add_neg_cancel, map_zero] at hval
  exact G_ne_zero 0 hval

/-- The odd homogeneous component of `homDecompCounterexample` fails the weight-zero Rota--Baxter
identity on `(L ℂ 0, G ℂ 0)`. -/
theorem not_isWeightZeroRotaBaxter_homDecompCounterexample_odd :
    ¬ IsWeightZeroRotaBaxter
        (Superalgebra.homogeneousPart (grading ℂ) (grading ℂ) 1 homDecompCounterexample) := by
  intro hRB
  let P₁ := Superalgebra.homogeneousPart (grading ℂ) (grading ℂ) 1 homDecompCounterexample
  have hL0 : P₁ (L ℂ 0) = -G ℂ 0 := by
    rw [Superalgebra.homogeneousPart_apply_of_mem (grading ℂ) (grading ℂ) 1 _ (L_mem_zero 0),
      zero_add, homDecompCounterexample_L, proj_grading_one]
    ext <;> simp
  have hG0 : P₁ (G ℂ 0) = L ℂ 0 := by
    rw [Superalgebra.homogeneousPart_apply_of_mem (grading ℂ) (grading ℂ) 1 _ (G_mem_one 0),
      show (1 : ZMod 2) + 1 = 0 by decide, homDecompCounterexample_G, proj_grading_zero]
    ext <;> simp
  have hval := hRB.map_bracket (L ℂ 0) (G ℂ 0)
  rw [hL0, hG0, neg_lie, lie_G_L, neg_lie, lie_G_G, lie_L_L] at hval
  simp only [sub_self, zero_add, Int.cast_one, one_smul, Int.cast_zero, zero_smul,
    neg_zero, add_zero, map_zero] at hval
  exact G_ne_zero (R := ℂ) 0 (neg_eq_zero.mp hval)

/-- Universal negation of componentwise preservation of weight-zero Rota--Baxter operators under
the even-odd homogeneous decomposition on `ModifiedWitt ℂ`. -/
theorem not_prop_homDecomp :
    ¬ ∀ P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ, IsWeightZeroRotaBaxter P →
        IsWeightZeroRotaBaxter
          (Superalgebra.homogeneousPart (grading ℂ) (grading ℂ) 0 P) ∧
        IsWeightZeroRotaBaxter
          (Superalgebra.homogeneousPart (grading ℂ) (grading ℂ) 1 P) := fun h ↦
  not_isWeightZeroRotaBaxter_homDecompCounterexample_even
    (h homDecompCounterexample isWeightZeroRotaBaxter_homDecompCounterexample).1

/-- Homogeneous odd weight-zero Rota--Baxter operator on `ModifiedWitt ℂ` sending `L₀ ↦ G₀ + G₁`
and all other basis generators to `0`, which does not have the single-shift form `oddOp k f g`
for any `k : ℤ`. -/
noncomputable def multiShiftOddWitness : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ :=
  liftLG (fun m ↦ if m = 0 then G ℂ 0 + G ℂ 1 else 0) (fun _ ↦ 0)

/-- Definitional unfolding of `multiShiftOddWitness`. -/
theorem multiShiftOddWitness_def :
    multiShiftOddWitness =
      liftLG (fun m ↦ if m = 0 then G ℂ 0 + G ℂ 1 else 0) (fun _ ↦ 0) := by rfl

/-- Evaluation of `multiShiftOddWitness` on the even generator `L ℂ m`. -/
@[simp, grind =] theorem multiShiftOddWitness_L (m : ℤ) :
    multiShiftOddWitness (L ℂ m) = if m = 0 then G ℂ 0 + G ℂ 1 else 0 := by
  simp [multiShiftOddWitness_def]

/-- Evaluation of `multiShiftOddWitness` on the odd generator `G ℂ n`. -/
@[simp, grind =] theorem multiShiftOddWitness_G (n : ℤ) :
    multiShiftOddWitness (G ℂ n) = 0 := by
  simp [multiShiftOddWitness_def]

/-- `multiShiftOddWitness` is homogeneous of odd parity `1` on `(ModifiedWitt ℂ, grading ℂ)`. -/
theorem isHomogeneous_one_multiShiftOddWitness :
    TauCeti.LinearMap.IsHomogeneous multiShiftOddWitness (grading ℂ) (grading ℂ) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · have hx1 : x.oddPart = 0 := mem_grading_zero_iff.mp hx
    rw [zero_add, eq_sum x, hx1, Finsupp.sum_zero_index, add_zero, Finsupp.sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    rw [map_smul, multiShiftOddWitness_L]
    refine Submodule.smul_mem _ _ ?_
    split_ifs
    · exact add_mem (G_mem_one 0) (G_mem_one 1)
    · exact zero_mem _
  · have hx0 : x.evenPart = 0 := mem_grading_one_iff.mp hx
    rw [show (1 : ZMod 2) + 1 = 0 by decide, eq_sum x, hx0, Finsupp.sum_zero_index, zero_add,
      Finsupp.sum, map_sum]
    refine sum_mem fun n _ ↦ ?_
    rw [map_smul, multiShiftOddWitness_G, smul_zero]
    exact zero_mem _

/-- `multiShiftOddWitness` is a genuine weight-zero Rota--Baxter operator on `ModifiedWitt ℂ`.
-/
theorem isWeightZeroRotaBaxter_multiShiftOddWitness :
    IsWeightZeroRotaBaxter multiShiftOddWitness := by
  rw [isWeightZeroRotaBaxter_iff_LG]
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · rw [multiShiftOddWitness_L, multiShiftOddWitness_L]
    split_ifs <;>
      simp only [add_lie, lie_add, lie_zero, zero_lie, lie_G_G, lie_G_L, lie_L_G,
        add_zero, zero_add, map_add, map_smul, multiShiftOddWitness_G, smul_zero, map_zero]
  · simp only [multiShiftOddWitness_G, lie_zero, zero_lie, add_zero, map_zero]
  · rw [multiShiftOddWitness_L, multiShiftOddWitness_G]
    split_ifs <;>
      simp only [lie_zero, zero_lie, add_lie, lie_G_G, add_zero, map_zero]

/-- Universal negation of the claim that every homogeneous odd weight-zero Rota--Baxter operator
on `ModifiedWitt ℂ` has the single-shift form `oddOp k f g`. -/
theorem not_forall_odd_isWeightZeroRotaBaxter_eq_oddOp :
    ¬ ∀ P : ModifiedWitt ℂ →ₗ[ℂ] ModifiedWitt ℂ,
        IsWeightZeroRotaBaxter P →
        TauCeti.LinearMap.IsHomogeneous P (grading ℂ) (grading ℂ) 1 →
        ∃ (k : ℤ) (f g : ℤ → ℂ), P = oddOp k f g := by
  intro h
  obtain ⟨k, f, g, hP⟩ :=
    h multiShiftOddWitness isWeightZeroRotaBaxter_multiShiftOddWitness
      isHomogeneous_one_multiShiftOddWitness
  have hL0 := LinearMap.congr_fun hP (L ℂ 0)
  rw [multiShiftOddWitness_L, oddOp_L] at hL0
  by_cases hk : k = 0
  · subst hk
    have h1 := congrArg (fun x : ModifiedWitt ℂ ↦ x.oddPart 1) hL0
    simp at h1
  · have h0 := congrArg (fun x : ModifiedWitt ℂ ↦ x.oddPart 0) hL0
    simp [Ne.symm hk] at h0

end HomDecomp

section FunctionalEquations

private lemma smul_L_eq_zero_iff {R : Type*} [Semiring R] {c : R} {m : ℤ} :
    c • L R m = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using congrArg (fun x : ModifiedWitt R ↦ x.evenPart m) h,
   fun h ↦ by rw [h, zero_smul]⟩

private lemma smul_L_eq_smul_L_iff {R : Type*} [Ring R] {a b : R} {m : ℤ} :
    a • L R m = b • L R m ↔ a = b := by
  rw [← sub_eq_zero, ← sub_smul, smul_L_eq_zero_iff, sub_eq_zero]

private lemma smul_G_eq_smul_G_iff {R : Type*} [Ring R] {a b : R} {n : ℤ} :
    a • G R n = b • G R n ↔ a = b := by
  rw [← sub_eq_zero, ← sub_smul]
  exact ⟨fun h ↦ sub_eq_zero.mp (by simpa using congrArg (fun x : ModifiedWitt R ↦ x.oddPart n) h),
    fun h ↦ by rw [h, sub_self, zero_smul]⟩

private lemma forall_shift_int (k : ℤ) (P : ℤ → ℤ → Prop) :
    (∀ m n : ℤ, P (m + k) (n + k)) ↔ (∀ m n : ℤ, P m n) :=
  ⟨fun h m n ↦ by simpa only [sub_add_cancel] using h (m - k) (n - k), fun h m n ↦ h _ _⟩

/-- A homogeneous odd operator `oddOp k f g` on `ModifiedWitt R` is a weight-zero Rota--Baxter
operator if and only if `(f, g)` satisfies the functional equations `(LL)`, `(GG)`, and `(LG)`. -/
theorem isWeightZeroRotaBaxter_oddOp_iff {R : Type*} [CommRing R]
    {k : ℤ} {f g : ℤ → R} :
    IsWeightZeroRotaBaxter (oddOp (R := R) k f g) ↔ IsLL k f g ∧ IsGG k g ∧ IsLG k f g := by
  rw [isWeightZeroRotaBaxter_iff_LG, isLL_iff, isGG_iff, isLG_iff]
  have hLL : (∀ m n : ℤ,
      ⁅oddOp (R := R) k f g (L R m), oddOp (R := R) k f g (L R n)⁆ =
        oddOp (R := R) k f g
          (⁅oddOp (R := R) k f g (L R m), L R n⁆ +
            ⁅L R m, oddOp (R := R) k f g (L R n)⁆)) ↔
      ∀ m n : ℤ, g (m + n) *
        (((m - n + k + 1 : ℤ) : R) * f m + ((m - n - k - 1 : ℤ) : R) * f n) = 0 := by
    conv_rhs => rw [← forall_shift_int k]
    refine forall₂_congr fun m n ↦ ?_
    simp only [oddOp_L, smul_lie, lie_smul, lie_G_G, smul_zero, lie_G_L, lie_L_G, map_add,
      map_smul, oddOp_G, smul_smul]
    rw [show m + k + n + k = (m + k) + (n + k) by abel,
      show m + (n + k) + k = (m + k) + (n + k) by abel,
      ← add_smul, eq_comm, smul_L_eq_zero_iff]
    exact iff_of_eq (congrArg (· = 0) (by push_cast; ring))
  have hGG : (∀ m n : ℤ,
      ⁅oddOp (R := R) k f g (G R m), oddOp (R := R) k f g (G R n)⁆ =
        oddOp (R := R) k f g
          (⁅oddOp (R := R) k f g (G R m), G R n⁆ +
            ⁅G R m, oddOp (R := R) k f g (G R n)⁆)) ↔
      ∀ m n : ℤ, ((m - n : ℤ) : R) * g m * g n =
        g (m + n) *
          (((m - n + k - 1 : ℤ) : R) * g m + ((m - n - k + 1 : ℤ) : R) * g n) := by
    conv_rhs => rw [← forall_shift_int k]
    refine forall₂_congr fun m n ↦ ?_
    simp only [oddOp_G, smul_lie, lie_smul, lie_L_L, lie_L_G, lie_G_L, map_add, map_smul,
      smul_smul]
    rw [show m + k + n + k = (m + k) + (n + k) by abel,
      show m + (n + k) + k = (m + k) + (n + k) by abel,
      ← add_smul, smul_L_eq_smul_L_iff]
    exact iff_of_eq (congrArg₂ (· = ·) (by push_cast; ring) (by push_cast; ring))
  have hLG : (∀ m n : ℤ,
      ⁅oddOp (R := R) k f g (L R m), oddOp (R := R) k f g (G R n)⁆ =
        oddOp (R := R) k f g
          (⁅oddOp (R := R) k f g (L R m), G R n⁆ +
            ⁅L R m, oddOp (R := R) k f g (G R n)⁆)) ↔
      ∀ m n : ℤ, ((m - n + 1 : ℤ) : R) * f m * g n =
        ((m - n - k : ℤ) : R) * f (m + n) * g n := by
    conv_rhs => rw [← forall_shift_int k]
    refine forall₂_congr fun m n ↦ ?_
    simp only [oddOp_L, oddOp_G, smul_lie, lie_smul, lie_G_L, lie_G_G, lie_L_L, smul_zero,
      zero_add, map_smul, smul_smul]
    rw [show m + (n + k) + k = (m + k) + (n + k) by abel, smul_G_eq_smul_G_iff]
    exact iff_of_eq (congrArg₂ (· = ·) (by push_cast; ring) (by push_cast; ring))
  rw [hLL, hGG, hLG]

/-- Fundamental `(GG)` relation obtained by setting `n = 0`: whenever `g m ≠ 0`,
`((m + k - 1 : ℤ) : K) * g m = ((k - 1 : ℤ) : K) * g 0`. -/
theorem eq_fundamental {K : Type*} [Field K] {k : ℤ} {g : ℤ → K}
    (hg : IsGG k g) {m : ℤ} (hm : g m ≠ 0) :
    ((m + k - 1 : ℤ) : K) * g m = ((k - 1 : ℤ) : K) * g 0 := by
  have h := hg m 0
  simp only [sub_zero, add_zero] at h
  have hfac : g m * (((m : ℤ) : K) * g 0) =
      g m * (((m + k - 1 : ℤ) : K) * g m + ((m - k + 1 : ℤ) : K) * g 0) := by
    calc g m * (((m : ℤ) : K) * g 0)
        = ((m : ℤ) : K) * g m * g 0 := by ring
      _ = g m * (((m + k - 1 : ℤ) : K) * g m + ((m - k + 1 : ℤ) : K) * g 0) := h
  have hcancel := mul_left_cancel₀ hm hfac
  push_cast at hcancel ⊢
  calc ((m : K) + (k : K) - 1) * g m
      = (((m : K) + (k : K) - 1) * g m + ((m : K) - (k : K) + 1) * g 0) -
          ((m : K) - (k : K) + 1) * g 0 := by ring
    _ = (m : K) * g 0 - ((m : K) - (k : K) + 1) * g 0 := by rw [← hcancel]
    _ = ((k : K) - 1) * g 0 := by ring

end FunctionalEquations

section StructureLemmas

/-- If `IsGG k g` holds over a characteristic-zero field `K` with `g 0 = 0` and `g` not
identically zero, then `g` is a nonzero scalar multiple of the delta function at `1 - k`. -/
theorem lem_gStructure_partOne {K : Type*} [Field K] [CharZero K] {k : ℤ} {g : ℤ → K}
    (hg : IsGG k g) (h0 : g 0 = 0) (hne : ∃ m : ℤ, g m ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ m : ℤ, g m = if m = 1 - k then c else 0 := by
  have hzero : ∀ m : ℤ, m ≠ 1 - k → g m = 0 := by
    intro m hm
    by_contra hgm
    have hfund := eq_fundamental hg hgm
    rw [h0, mul_zero] at hfund
    rcases mul_eq_zero.mp hfund with hcast | hgm0
    · have : m + k - 1 = 0 := Int.cast_eq_zero.mp hcast
      omega
    · exact hgm hgm0
  obtain ⟨m₀, hm₀⟩ := hne
  have hm₀_eq : m₀ = 1 - k := by
    by_contra hm₀_ne
    exact hm₀ (hzero m₀ hm₀_ne)
  subst hm₀_eq
  refine ⟨g (1 - k), hm₀, fun m ↦ ?_⟩
  split_ifs with hm
  · rw [hm]
  · exact hzero m hm

/-- Repaired second part of the basic structure lemma for `g`: over a characteristic-zero field `K`,
if `IsGG k g`, `g 0 ≠ 0`, and `k ≠ 1`, then `g (1 - k) = 0`. -/
theorem lem_gStructure_partTwo_repaired {K : Type*} [Field K] [CharZero K] {k : ℤ} {g : ℤ → K}
    (hg : IsGG k g) (h0 : g 0 ≠ 0) (hk : k ≠ 1) : g (1 - k) = 0 := by
  by_contra hne
  have hfund := eq_fundamental hg hne
  have h1 : (1 - k + k - 1 : ℤ) = 0 := by omega
  rw [h1, Int.cast_zero, zero_mul] at hfund
  rcases mul_eq_zero.mp hfund.symm with hcast | hg0
  · have : k - 1 = 0 := Int.cast_eq_zero.mp hcast
    exact hk (by omega)
  · exact h0 hg0

private lemma isGG_deltaZero {R : Type*} [CommRing R] (k : ℤ) :
    IsGG k (fun m : ℤ ↦ if m = 0 then (1 : R) else 0) := by
  intro m n
  by_cases hm : m = 0 <;> by_cases hn : n = 0
  · subst hm hn
    simp
  · subst hm
    simp [hn]
  · subst hn
    simp [hm]
  · by_cases hmn : m + n = 0
    · have heq : n = -m := eq_neg_of_add_eq_zero_right hmn
      subst heq
      simp [hm]
    · simp [hm, hn, hmn]

/-- Explicit counterexample at `k = 1` to the unguarded claim that `g 0 ≠ 0` implies
`g (1 - k) = 0`. -/
theorem lem_gStructure_partTwo_kOne_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    IsGG 1 g ∧ g 0 ≠ 0 ∧ g (1 - 1) ≠ 0 := by
  dsimp only
  refine ⟨isGG_deltaZero 1, one_ne_zero, ?_⟩
  simp

/-- Counterexample showing that `IsGG k g` with `g 0 ≠ 0` does not force `k` to be odd when
`k ≠ 1`: `g m = if m = 0 then 1 else 0` satisfies `IsGG k g` and `g 0 ≠ 0` for every `k : ℤ`. -/
theorem lem_gStructure_partTwo_even_counterexample (k : ℤ) :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    IsGG k g ∧ g 0 ≠ 0 :=
  ⟨isGG_deltaZero k, one_ne_zero⟩

/-- For every integer `k : ℤ` (in particular even `k ≠ 1`), the operator
`oddOp k 0 (fun m ↦ if m = 0 then 1 else 0)` is a genuine weight-zero Rota--Baxter operator on
`ModifiedWitt ℂ`. -/
theorem isWeightZeroRotaBaxter_oddOp_deltaZero (k : ℤ) :
    IsWeightZeroRotaBaxter (oddOp (R := ℂ) k 0 (fun m ↦ if m = 0 then 1 else 0)) := by
  rw [isWeightZeroRotaBaxter_oddOp_iff]
  refine ⟨?_, isGG_deltaZero k, ?_⟩
  · intro m n
    simp
  · intro m n
    simp

/-- Concrete specialization at `k = 0` (`Even 0 ∧ 0 ≠ 1`) refuting the claim that `g 0 ≠ 0` and
`k ≠ 1` force `k` to be odd, lifted to a weight-zero Rota--Baxter operator on `ModifiedWitt ℂ`. -/
theorem lem_gStructure_partTwo_even_zero_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    Even (0 : ℤ) ∧ (0 : ℤ) ≠ 1 ∧ IsGG 0 g ∧ g 0 ≠ 0 ∧
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) 0 0 g) :=
  ⟨⟨0, rfl⟩, by decide, isGG_deltaZero 0, one_ne_zero, isWeightZeroRotaBaxter_oddOp_deltaZero 0⟩

/-- Concrete specialization at `k = 2` (`Even 2 ∧ 2 ≠ 1`) refuting the claim that `g 0 ≠ 0` and
`k ≠ 1` force `k` to be odd, lifted to a weight-zero Rota--Baxter operator on `ModifiedWitt ℂ`. -/
theorem lem_gStructure_partTwo_even_two_counterexample :
    let g : ℤ → ℂ := fun m ↦ if m = 0 then 1 else 0
    Even (2 : ℤ) ∧ (2 : ℤ) ≠ 1 ∧ IsGG 2 g ∧ g 0 ≠ 0 ∧
      IsWeightZeroRotaBaxter (oddOp (R := ℂ) 2 0 g) :=
  ⟨⟨1, rfl⟩, by decide, isGG_deltaZero 2, one_ne_zero, isWeightZeroRotaBaxter_oddOp_deltaZero 2⟩

/-- Universal negation of the unguarded claim that `g 0 ≠ 0` implies `g (1 - k) = 0` for
homogeneous odd weight-zero Rota--Baxter operators over `ℂ` (refuted at `k = 1`). -/
theorem not_lem_gStructure_partTwo_unguarded :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
        IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) → g 0 ≠ 0 → g (1 - k) = 0 := fun h ↦
  lem_gStructure_partTwo_kOne_counterexample.2.2
    (h 1 0 (fun m ↦ if m = 0 then 1 else 0)
      (isWeightZeroRotaBaxter_oddOp_deltaZero 1) one_ne_zero)

/-- Universal negation of the claim that `g 0 ≠ 0` and `k ≠ 1` force `k` to be odd for
homogeneous odd weight-zero Rota--Baxter operators over `ℂ` (refuted at `k = 0`). -/
theorem not_lem_gStructure_partTwo_odd :
    ¬ ∀ (k : ℤ) (f g : ℤ → ℂ),
        IsWeightZeroRotaBaxter (oddOp (R := ℂ) k f g) → g 0 ≠ 0 → k ≠ 1 → Odd k := fun h ↦ by
  obtain ⟨m, hm⟩ :=
    h 0 0 (fun m ↦ if m = 0 then 1 else 0)
      (isWeightZeroRotaBaxter_oddOp_deltaZero 0) one_ne_zero (by decide)
  omega

/-- Repaired support symmetry lemma valid for all `k ≠ 1` (without assuming `k` is odd): if
`IsGG k g`, `g 0 ≠ 0`, `k ≠ 1`, `g m ≠ 0`, and `2 * m + k - 1 ≠ 0`, then `g (-m) ≠ 0` and
`((-m + k - 1 : ℤ) : K) * g (-m) = ((k - 1 : ℤ) : K) * g 0`. -/
theorem lem_symmetry_repaired {K : Type*} [Field K] [CharZero K] {k : ℤ} {g : ℤ → K}
    (hg : IsGG k g) (h0 : g 0 ≠ 0) (hk : k ≠ 1) {m : ℤ} (hm : g m ≠ 0)
    (hhalf : 2 * m + k - 1 ≠ 0) :
    g (-m) ≠ 0 ∧ ((-m + k - 1 : ℤ) : K) * g (-m) = ((k - 1 : ℤ) : K) * g 0 := by
  have hfund := eq_fundamental hg hm
  have hgg := hg m (-m)
  rw [show m - -m = 2 * m by omega, add_neg_cancel] at hgg
  have hcleared :
      ((2 * m + k - 1 : ℤ) : K) * g 0 * (((-m + k - 1 : ℤ) : K) * g (-m)) =
        ((2 * m + k - 1 : ℤ) : K) * g 0 * (((k - 1 : ℤ) : K) * g 0) := by
    have hmul := congrArg (fun x : K ↦ ((m + k - 1 : ℤ) : K) * x) hgg
    push_cast at hmul hfund ⊢
    calc (2 * (m : K) + (k : K) - 1) * g 0 * ((-↑m + ↑k - 1) * g (-m))
        = (g 0 * (2 * (m : K) + (k : K) - 1) - 2 * (m : K) * g (-m)) *
            (((m : K) + (k : K) - 1) * g m - ((k : K) - 1) * g 0) +
            ((m : K) + (k : K) - 1) * (2 * (m : K) * g m * g (-m)) -
            ((m : K) + (k : K) - 1) *
              (g 0 * ((2 * (m : K) + (k : K) - 1) * g m +
                (2 * (m : K) - (k : K) + 1) * g (-m))) +
            (2 * (m : K) + (k : K) - 1) * g 0 * (((k : K) - 1) * g 0) := by ring
      _ = (2 * (m : K) + (k : K) - 1) * g 0 * (((k : K) - 1) * g 0) := by
          rw [hfund, hmul]; ring
  have hhalfK : ((2 * m + k - 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hhalf
  have hsym : ((-m + k - 1 : ℤ) : K) * g (-m) = ((k - 1 : ℤ) : K) * g 0 :=
    mul_left_cancel₀ (mul_ne_zero hhalfK h0) hcleared
  refine ⟨fun hneg ↦ ?_, hsym⟩
  rw [hneg, mul_zero] at hsym
  rcases mul_eq_zero.mp hsym.symm with hcast | hg0
  · have : k - 1 = 0 := Int.cast_eq_zero.mp hcast
    exact hk (by omega)
  · exact h0 hg0

/-- Vanishing at `(k - 1) / 2`: over a characteristic-zero field `K`, if `IsGG k g`, `g 0 ≠ 0`,
`k ≠ 1`, and `2 * m = k - 1`, then `g m = 0`. -/
theorem eq_zero_of_two_mul_eq_sub_one {K : Type*} [Field K] [CharZero K] {k : ℤ} {g : ℤ → K}
    (hg : IsGG k g) (h0 : g 0 ≠ 0) (hk : k ≠ 1) {m : ℤ} (hm : 2 * m = k - 1) : g m = 0 := by
  by_contra hm_ne
  have hm0 : m ≠ 0 := by omega
  have hmK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hhalf : 2 * m + k - 1 ≠ 0 := by omega
  obtain ⟨hneg_ne, hsym⟩ := lem_symmetry_repaired hg h0 hk hm_ne hhalf
  have hk1 : k - 1 = 2 * m := hm.symm
  have hneg_val : g (-m) = 2 * g 0 := by
    have h1 : (m : K) * g (-m) = (m : K) * (2 * g 0) := by
      rw [show -m + k - 1 = m by omega, hk1] at hsym
      push_cast at hsym
      calc (m : K) * g (-m)
          = 2 * (m : K) * g 0 := hsym
        _ = (m : K) * (2 * g 0) := by ring
    exact mul_left_cancel₀ hmK h1
  have hfund := eq_fundamental hg hm_ne
  have hm_val : 3 * g m = 2 * g 0 := by
    have h1 : (m : K) * (3 * g m) = (m : K) * (2 * g 0) := by
      rw [show m + k - 1 = 3 * m by omega, hk1] at hfund
      push_cast at hfund
      calc (m : K) * (3 * g m)
          = (3 * (m : K)) * g m := by ring
        _ = (2 * (m : K)) * g 0 := hfund
        _ = (m : K) * (2 * g 0) := by ring
    exact mul_left_cancel₀ hmK h1
  have h1k : g (1 - k) = 0 := lem_gStructure_partTwo_repaired hg h0 hk
  have hneg2m : g (-2 * m) = 0 := by
    rwa [show -2 * m = 1 - k by omega]
  have hgg1 := hg m (-3 * m)
  rw [show m - -3 * m = 4 * m by omega, show m + -3 * m = -2 * m by omega, hneg2m, zero_mul]
    at hgg1
  have h4mK : ((4 * m : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hneg3m : g (-3 * m) = 0 := by
    rcases mul_eq_zero.mp hgg1 with hleft | h3m
    · exact False.elim (mul_ne_zero h4mK hm_ne hleft)
    · exact h3m
  have hgg2 := hg (2 * m) (-m)
  rw [show 2 * m - -m = 3 * m by omega, show 2 * m + -m = m by omega,
    show 3 * m + k - 1 = 5 * m by omega, show 3 * m - k + 1 = m by omega] at hgg2
  have h2m_val : 2 * g (2 * m) = g 0 := by
    have hmul := congrArg (fun x : K ↦ 3 * x) hgg2
    push_cast at hmul
    rw [hneg_val] at hmul
    have hmul' : 18 * (m : K) * g (2 * m) * g 0 =
        (3 * g m) * (5 * (m : K) * g (2 * m) + (m : K) * (2 * g 0)) := by
      calc 18 * (m : K) * g (2 * m) * g 0
          = 3 * (3 * (m : K) * g (2 * m) * (2 * g 0)) := by ring
        _ = 3 * (g m * (5 * (m : K) * g (2 * m) + (m : K) * (2 * g 0))) := hmul
        _ = (3 * g m) * (5 * (m : K) * g (2 * m) + (m : K) * (2 * g 0)) := by ring
    rw [hm_val] at hmul'
    have hdiff : (4 * (m : K) * g 0) * (2 * g (2 * m) - g 0) = 0 := by
      calc (4 * (m : K) * g 0) * (2 * g (2 * m) - g 0)
          = 18 * (m : K) * g (2 * m) * g 0 -
              (2 * g 0) * (5 * (m : K) * g (2 * m) + (m : K) * (2 * g 0)) := by ring
        _ = 0 := sub_eq_zero.mpr hmul'
    rcases mul_eq_zero.mp hdiff with hpre | hsub
    · have h4 : ((4 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
      exact False.elim (mul_ne_zero (mul_ne_zero h4 hmK) h0 (by simpa using hpre))
    · exact sub_eq_zero.mp hsub
  have h2m_ne : g (2 * m) ≠ 0 := by
    intro h2m0
    rw [h2m0, mul_zero] at h2m_val
    exact h0 h2m_val.symm
  have hgg3 := hg (-3 * m) (2 * m)
  rw [hneg3m, mul_zero, zero_mul, show -3 * m + 2 * m = -m by omega,
    show -3 * m - 2 * m - k + 1 = -7 * m by omega, mul_zero, zero_add] at hgg3
  have h7mK : ((-7 * m : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hprod : g (-m) * (((-7 * m : ℤ) : K) * g (2 * m)) = 0 := hgg3.symm
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hneg_ne h1
  · exact mul_ne_zero h7mK h2m_ne h2

/-- Propagation of annihilation: over a characteristic-zero field `K`, if `IsGG k g`, `g n ≠ 0`,
`m ≠ n`, and `m ≠ n + k - 1`, then `g m = 0 ↔ g (m + n) = 0`. -/
theorem lem_propagation {K : Type*} [Field K] [CharZero K] {k : ℤ} {g : ℤ → K}
    (hg : IsGG k g) {m n : ℤ} (hn : g n ≠ 0) (hmn : m ≠ n) (hmnk : m ≠ n + k - 1) :
    g m = 0 ↔ g (m + n) = 0 := by
  have hgg := hg m n
  refine ⟨fun hm ↦ ?_, fun hmn0 ↦ ?_⟩
  · rw [hm, mul_zero, zero_mul, mul_zero, zero_add] at hgg
    have hcoeff : ((m - n - k + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rcases mul_eq_zero.mp hgg.symm with hmn0 | hprod
    · exact hmn0
    · exact False.elim (mul_ne_zero hcoeff hn hprod)
  · rw [hmn0, zero_mul] at hgg
    have hcoeff : ((m - n : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rcases mul_eq_zero.mp hgg with hleft | hgn
    · exact (mul_eq_zero.mp hleft).resolve_left hcoeff
    · exact False.elim (hn hgn)

end StructureLemmas

end ModifiedWitt

end Papers.arxiv_2512_04294
