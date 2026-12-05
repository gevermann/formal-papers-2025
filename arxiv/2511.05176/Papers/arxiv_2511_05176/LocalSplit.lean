module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05176.LocalParts

/-!
# Useless Bivariates, Stability, and Local Splitting Guarantees

This module formalizes useless bivariate polynomials `g ∈ F[X][Y]`, point/word/set stability at
evaluation pairs `(α, β) ∈ F × F`, automatic stability of primitive non-useless polynomials of
`Y`-degree `1`, and the specification, base cases, `primPart` lifting, factorization combination,
and strict `Y`-degree drop guarantees of local splitting under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.IsUselessAt`, `Papers.arxiv_2511_05176.IsUseless`,
  `Papers.arxiv_2511_05176.not_dvd_of_monic_of_isUselessAt`,
  `Papers.arxiv_2511_05176.not_Y_sub_C_dvd_of_isUseless`:
  useless bivariate polynomials and exclusion of positive-degree `Y`-monic divisors.
* `Papers.arxiv_2511_05176.IsStableTypeA`, `Papers.arxiv_2511_05176.IsStableTypeB`,
  `Papers.arxiv_2511_05176.IsStableAt`, `Papers.arxiv_2511_05176.IsStableWord`,
  `Papers.arxiv_2511_05176.IsStableSet`:
  point, word, and set stability predicates and their local-part characterizations
  `isStableTypeA_iff_localParts`, `isStableTypeB_iff_localParts`.
* `Papers.arxiv_2511_05176.isStableAt_of_natDegree_eq_one`,
  `Papers.arxiv_2511_05176.isStableWord_of_natDegree_eq_one`,
  `Papers.arxiv_2511_05176.evalEval_eq_zero_iff_of_isStableAt`:
  stability of primitive non-useless `Y`-degree-`1` polynomials and exact zero-agreement matching
  for stable polynomials divisible by `Y - C f`.
* `Papers.arxiv_2511_05176.IsSplitOutput`,
  `Papers.arxiv_2511_05176.isSplitOutput_combine`,
  `Papers.arxiv_2511_05176.isSplitOutput_primPart`,
  `Papers.arxiv_2511_05176.natDegree_lt_and_add_le_of_not_isStableAt`:
  the local-split output specification, combination across factorizations `P = g * g'`, lifting
  from `primPart`, and strict `Y`-degree drop on unstable inputs.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 5.1,
    `\label{thm:split}` (specification), `\label{cor:split-on-unstable-inputs}`:
    `IsUselessAt`, `IsUseless`, `not_dvd_of_monic_of_isUselessAt`, `not_Y_sub_C_dvd_of_isUseless`,
    `IsStableTypeA`, `IsStableTypeB`, `IsStableAt`, `IsStableWord`, `IsStableSet`,
    `isStableTypeA_iff_localParts`, `isStableTypeB_iff_localParts`, `IsSplitOutput`,
    `natDegree_lt_and_add_le_of_not_isStableAt`.
  - Section 5.2, `\label{algo:det-gs-algo}` (Step 2 refinement termination on `Y`-degree `1`):
    `isStableAt_of_natDegree_eq_one`, `isStableWord_of_natDegree_eq_one`.
  - Section 5.3, `\label{lem:zeros-match-agreements}` (local zero-agreement step):
    `evalEval_eq_zero_iff_of_isStableAt`.
  - Section 6.2, `\label{lem:base-case-split}` (algebraic step):
    `isSplitOutput_combine`, `isSplitOutput_primPart`, `isSplitOutput_self_one_of_isStableTypeA`,
    `isSplitOutput_one_self_of_isStableTypeB`, `isSplitOutput_one_one_of_natDegree_eq_zero`.

## Formalization notes

* In Section 5.1 (`\label{obs:uselss}`, lines 593–603), the prose statement (line 594) omits
  `deg_Y R ≥ 1` on the `Y`-monic divisor `R` (supplied in the proof on line 602);
  `not_dvd_of_monic_of_isUselessAt` includes `1 ≤ R.natDegree`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

section UselessBivariates

variable {F : Type*} [Field F]

/-- A bivariate polynomial `g : F[X][Y]` is useless at `α : F` if `g(α, Y)` is a nonzero field
constant. -/
def IsUselessAt (g : F[X][Y]) (α : F) : Prop :=
  (evalBivarXRingHom α g).natDegree = 0 ∧ evalBivarXRingHom α g ≠ 0

theorem isUselessAt_def :
    IsUselessAt (F := F) =
      fun g α ↦ (evalBivarXRingHom α g).natDegree = 0 ∧ evalBivarXRingHom α g ≠ 0 := by
  ext g α; rfl

@[simp, grind =]
theorem isUselessAt_iff {g : F[X][Y]} {α : F} :
    IsUselessAt g α ↔ (evalBivarXRingHom α g).natDegree = 0 ∧ evalBivarXRingHom α g ≠ 0 := Iff.rfl

/-- A bivariate polynomial `g : F[X][Y]` is useless with respect to `E : Set F` if there exists
`α ∈ E` at which `g(α, Y)` is a nonzero field constant. -/
def IsUseless (g : F[X][Y]) (E : Set F) : Prop :=
  ∃ α ∈ E, IsUselessAt g α

theorem isUseless_def : IsUseless (F := F) = fun g E ↦ ∃ α ∈ E, IsUselessAt g α := by
  ext g E; rfl

@[simp, grind =]
theorem isUseless_iff {g : F[X][Y]} {E : Set F} :
    IsUseless g E ↔ ∃ α ∈ E, IsUselessAt g α := Iff.rfl

/-- If `g` is useless at `α`, then `g` is not divisible by any `Y`-monic polynomial `R` of
`Y`-degree at least `1`. -/
theorem not_dvd_of_monic_of_isUselessAt {g R : F[X][Y]} {α : F} (hg : IsUselessAt g α)
    (hR_monic : R.Monic) (hR_deg : 1 ≤ R.natDegree) : ¬ (R ∣ g) := by
  rcases isUselessAt_iff.mp hg with ⟨h0, hne⟩
  rintro ⟨R', rfl⟩
  have hmap : evalBivarXRingHom α (R * R') = evalBivarXRingHom α R * evalBivarXRingHom α R' :=
    map_mul _ _ _
  have hR_ne : evalBivarXRingHom α R ≠ 0 := left_ne_zero_of_mul (hmap ▸ hne)
  have hR'_ne : evalBivarXRingHom α R' ≠ 0 := right_ne_zero_of_mul (hmap ▸ hne)
  rw [hmap, natDegree_mul hR_ne hR'_ne, evalBivarXRingHom_apply,
    hR_monic.natDegree_map (evalRingHom α)] at h0
  omega

/-- If `g` is useless with respect to `E`, then `g` is not divisible by any `Y`-monic polynomial
`R` of `Y`-degree at least `1`. -/
theorem not_dvd_of_monic_of_isUseless {g R : F[X][Y]} {E : Set F} (hg : IsUseless g E)
    (hR_monic : R.Monic) (hR_deg : 1 ≤ R.natDegree) : ¬ (R ∣ g) := by
  rcases isUseless_iff.mp hg with ⟨α, _, hα⟩
  exact not_dvd_of_monic_of_isUselessAt hα hR_monic hR_deg

/-- If `g` is useless at `α`, then `g` has no factor of the form `Y - C f`. -/
theorem not_Y_sub_C_dvd_of_isUselessAt {g : F[X][Y]} {α : F} (hg : IsUselessAt g α) (f : F[X]) :
    ¬ ((Y - C f) ∣ g) :=
  not_dvd_of_monic_of_isUselessAt hg (monic_X_sub_C f) (by rw [natDegree_X_sub_C])

/-- If `g` is useless with respect to `E`, then `g` has no factor of the form `Y - C f`. -/
theorem not_Y_sub_C_dvd_of_isUseless {g : F[X][Y]} {E : Set F} (hg : IsUseless g E) (f : F[X]) :
    ¬ ((Y - C f) ∣ g) :=
  not_dvd_of_monic_of_isUseless hg (monic_X_sub_C f) (by rw [natDegree_X_sub_C])

end UselessBivariates

section StabilityAndLocalSplit

variable {F : Type*} [Field F]

/-- Type-A point stability at `(α, β)`: `deg P(α, Y) ≥ 1` and `P(α, Y) = γ (Y - β)^r` (`γ ≠ 0`,
`r ≥ 1`). -/
def IsStableTypeA (P : F[X][Y]) (α β : F) : Prop :=
  1 ≤ (evalBivarXRingHom α P).natDegree ∧
    ∃ (γ : F) (r : ℕ), γ ≠ 0 ∧ 1 ≤ r ∧ evalBivarXRingHom α P = C γ * (X - C β) ^ r

theorem isStableTypeA_def :
    IsStableTypeA (F := F) = fun P α β ↦
      1 ≤ (evalBivarXRingHom α P).natDegree ∧
        ∃ (γ : F) (r : ℕ), γ ≠ 0 ∧ 1 ≤ r ∧ evalBivarXRingHom α P = C γ * (X - C β) ^ r := by
  ext P α β; rfl

@[simp, grind =]
theorem isStableTypeA_iff {P : F[X][Y]} {α β : F} :
    IsStableTypeA P α β ↔
      1 ≤ (evalBivarXRingHom α P).natDegree ∧
        ∃ (γ : F) (r : ℕ), γ ≠ 0 ∧ 1 ≤ r ∧ evalBivarXRingHom α P = C γ * (X - C β) ^ r := Iff.rfl

/-- Equivalence between `IsStableTypeA P α β` and `IsClassA α β P`. -/
theorem isStableTypeA_iff_isClassA {P : F[X][Y]} {α β : F} :
    IsStableTypeA P α β ↔ IsClassA α β P := by
  rw [isStableTypeA_iff, isClassA_iff]

/-- Type-B point stability at `(α, β)`: `deg P(α, Y) ≥ 1` and `P(α, β) ≠ 0`. -/
def IsStableTypeB (P : F[X][Y]) (α β : F) : Prop :=
  1 ≤ (evalBivarXRingHom α P).natDegree ∧ P.evalEval α β ≠ 0

theorem isStableTypeB_def :
    IsStableTypeB (F := F) = fun P α β ↦
      1 ≤ (evalBivarXRingHom α P).natDegree ∧ P.evalEval α β ≠ 0 := by
  ext P α β; rfl

@[simp, grind =]
theorem isStableTypeB_iff {P : F[X][Y]} {α β : F} :
    IsStableTypeB P α β ↔ 1 ≤ (evalBivarXRingHom α P).natDegree ∧ P.evalEval α β ≠ 0 := Iff.rfl

/-- Equivalence between `IsStableTypeB P α β` and `IsClassB α β P`. -/
theorem isStableTypeB_iff_isClassB {P : F[X][Y]} {α β : F} :
    IsStableTypeB P α β ↔ IsClassB α β P := by
  rw [isStableTypeB_iff, isClassB_iff, and_comm]

/-- Point stability of `P` at `(α, β)`: either `IsStableTypeA P α β` or `IsStableTypeB P α β`. -/
def IsStableAt (P : F[X][Y]) (α β : F) : Prop :=
  IsStableTypeA P α β ∨ IsStableTypeB P α β

theorem isStableAt_def :
    IsStableAt (F := F) = fun P α β ↦ IsStableTypeA P α β ∨ IsStableTypeB P α β := by
  ext P α β; rfl

@[simp, grind =]
theorem isStableAt_iff {P : F[X][Y]} {α β : F} :
    IsStableAt P α β ↔ IsStableTypeA P α β ∨ IsStableTypeB P α β := Iff.rfl

/-- Stability of `P` with respect to a received word `w : Fin n → F × F`. -/
def IsStableWord {n : ℕ} (P : F[X][Y]) (w : Fin n → F × F) : Prop :=
  ∀ j : Fin n, IsStableAt P (w j).1 (w j).2

theorem isStableWord_def {n : ℕ} :
    IsStableWord (F := F) (n := n) = fun P w ↦ ∀ j : Fin n, IsStableAt P (w j).1 (w j).2 := by
  ext P w; rfl

@[simp, grind =]
theorem isStableWord_iff {n : ℕ} {P : F[X][Y]} {w : Fin n → F × F} :
    IsStableWord P w ↔ ∀ j : Fin n, IsStableAt P (w j).1 (w j).2 := Iff.rfl

/-- Stability of a finite polynomial set `S : Finset F[X][Y]` with respect to `w`. -/
def IsStableSet {n : ℕ} (S : Finset F[X][Y]) (w : Fin n → F × F) : Prop :=
  ∀ P ∈ S, IsStableWord P w

theorem isStableSet_def {n : ℕ} :
    IsStableSet (F := F) (n := n) = fun S w ↦ ∀ P ∈ S, IsStableWord P w := by
  ext S w; rfl

@[simp, grind =]
theorem isStableSet_iff {n : ℕ} {S : Finset F[X][Y]} {w : Fin n → F × F} :
    IsStableSet S w ↔ ∀ P ∈ S, IsStableWord P w := Iff.rfl

private lemma localRoot_decomp {P : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0) (β : F) :
    localRootMult P α β =
      localRootMult (localPartA P α β) α β + localRootMult (localPartC P α β) α β ∧
    (localRootCofactor P α β).natDegree =
      (localRootCofactor (localPartB P α β) α β).natDegree +
        (localRootCofactor (localPartC P α β) α β).natDegree := by
  have hassoc := associated_mul_localParts_of_evalBivarXRingHom_ne_zero hP β
  obtain ⟨hA, hB, hC, hD⟩ := evalBivarXRingHom_localParts_ne_zero P α β
  have hAB : evalBivarXRingHom α (localPartA P α β * localPartB P α β) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hA hB
  have hABC : evalBivarXRingHom α
      (localPartA P α β * localPartB P α β * localPartC P α β) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hAB hC
  obtain ⟨hm_eq, hd_eq⟩ := localRoot_of_associated hassoc α β
  have hmB : localRootMult (localPartB P α β) α β = 0 := by
    rcases localPartB_eq_one_or_isClassB P α β with h1 | hB'
    · rw [h1, localRootMult_one]
    · exact ((isClassB_iff_localRoot hB).mp hB').1
  have hdA : (localRootCofactor (localPartA P α β) α β).natDegree = 0 := by
    rcases localPartA_eq_one_or_isClassA P α β with h1 | hA'
    · rw [h1, localRootCofactor_one, natDegree_one]
    · exact ((isClassA_iff_localRoot hA).mp hA').2
  obtain ⟨hmD, hdD⟩ := (isClassD_iff_localRoot hD).mp (isClassD_localPartD P α β)
  constructor
  · rw [hm_eq, localRootMult_mul hABC hD, localRootMult_mul hAB hC, localRootMult_mul hA hB,
      hmB, hmD]; omega
  · rw [hd_eq, natDegree_localRootCofactor_mul hABC hD, natDegree_localRootCofactor_mul hAB hC,
      natDegree_localRootCofactor_mul hA hB, hdA, hdD]; omega

private lemma localParts_eq_one_iff_root_cofactor (P : F[X][Y]) (α β : F) :
    (localPartA P α β = 1 ↔ localRootMult (localPartA P α β) α β = 0) ∧
    (localPartB P α β = 1 ↔ (localRootCofactor (localPartB P α β) α β).natDegree = 0) ∧
    (localPartC P α β = 1 ↔ localRootMult (localPartC P α β) α β = 0) ∧
    (localPartC P α β = 1 ↔ (localRootCofactor (localPartC P α β) α β).natDegree = 0) := by
  obtain ⟨hA0, hB0, hC0, _⟩ := evalBivarXRingHom_localParts_ne_zero P α β
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases localPartA_eq_one_or_isClassA P α β with h1 | hA
    · simp [h1]
    · have hne : localPartA P α β ≠ 1 := fun h1 ↦ by
        rw [h1] at hA; exact absurd (isClassA_iff.mp hA).1 (by simp)
      have hm := ((isClassA_iff_localRoot hA0).mp hA).1
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
  · rcases localPartB_eq_one_or_isClassB P α β with h1 | hB
    · rw [h1, localRootCofactor_one, natDegree_one]; simp
    · have hne : localPartB P α β ≠ 1 := fun h1 ↦ by
        rw [h1] at hB; exact absurd (isClassB_iff.mp hB).2 (by simp)
      have hd := ((isClassB_iff_localRoot hB0).mp hB).2
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
  · rcases localPartC_eq_one_or_isClassC P α β with h1 | hC
    · simp [h1]
    · have hne : localPartC P α β ≠ 1 := fun h1 ↦ by
        rw [h1] at hC; have := hC.two_le_natDegree_evalBivarXRingHom; simp at this
      have hm := ((isClassC_iff_localRoot hC0).mp hC).1
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩
  · rcases localPartC_eq_one_or_isClassC P α β with h1 | hC
    · rw [h1, localRootCofactor_one, natDegree_one]; simp
    · have hne : localPartC P α β ≠ 1 := fun h1 ↦ by
        rw [h1] at hC; have := hC.two_le_natDegree_evalBivarXRingHom; simp at this
      have hd := ((isClassC_iff_localRoot hC0).mp hC).2
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩

/-- `IsStableTypeA P α β` holds iff `1 ≤ deg P(α, Y)`, `localPartB P α β = 1`, and
`localPartC P α β = 1`. -/
theorem isStableTypeA_iff_localParts {P : F[X][Y]} {α β : F} :
    IsStableTypeA P α β ↔
      1 ≤ (evalBivarXRingHom α P).natDegree ∧
        localPartB P α β = 1 ∧ localPartC P α β = 1 := by
  by_cases hP : evalBivarXRingHom α P = 0
  · simp [isStableTypeA_iff, hP]
  · obtain ⟨_, hd_eq⟩ := localRoot_decomp hP β
    obtain ⟨_, hB1, _, hC1⟩ := localParts_eq_one_iff_root_cofactor P α β
    rw [isStableTypeA_iff_isClassA, isClassA_iff_localRoot hP,
      natDegree_evalBivarXRingHom_eq_add hP β, hd_eq, hB1, hC1]; omega

/-- `IsStableTypeB P α β` holds iff `1 ≤ deg P(α, Y)`, `localPartA P α β = 1`, and
`localPartC P α β = 1`. -/
theorem isStableTypeB_iff_localParts {P : F[X][Y]} {α β : F} :
    IsStableTypeB P α β ↔
      1 ≤ (evalBivarXRingHom α P).natDegree ∧
        localPartA P α β = 1 ∧ localPartC P α β = 1 := by
  by_cases hP : evalBivarXRingHom α P = 0
  · simp [isStableTypeB_iff, hP]
  · obtain ⟨hm_eq, _⟩ := localRoot_decomp hP β
    obtain ⟨hA1, _, hC1, _⟩ := localParts_eq_one_iff_root_cofactor P α β
    rw [isStableTypeB_iff_isClassB, isClassB_iff_localRoot hP,
      natDegree_evalBivarXRingHom_eq_add hP β, hm_eq, hA1, hC1]; omega

/-- If `P(α, Y) ≠ 0` and `deg P(α, Y) = 0`, then `localPartA`, `localPartB`, and `localPartC` all
equal `1`, and `P` is associated to `localPartD P α β`. -/
theorem localParts_eq_one_of_natDegree_evalBivarXRingHom_eq_zero {P : F[X][Y]} {α : F}
    (hP : evalBivarXRingHom α P ≠ 0) (hdeg : (evalBivarXRingHom α P).natDegree = 0) (β : F) :
    localPartA P α β = 1 ∧ localPartB P α β = 1 ∧ localPartC P α β = 1 ∧
      Associated P (localPartD P α β) := by
  rw [natDegree_evalBivarXRingHom_eq_add hP β] at hdeg
  obtain ⟨hm_eq, hd_eq⟩ := localRoot_decomp hP β
  obtain ⟨hA1, hB1, hC1, _⟩ := localParts_eq_one_iff_root_cofactor P α β
  have hA := hA1.mpr (by omega)
  have hB := hB1.mpr (by omega)
  have hC := hC1.mpr (by omega)
  have hassoc := associated_mul_localParts_of_evalBivarXRingHom_ne_zero hP β
  rw [hA, hB, hC, one_mul, one_mul, one_mul] at hassoc
  exact ⟨hA, hB, hC, hassoc⟩

/-- If `g` is stable at `(α, β)` and `(Y - C f) ∣ g`, then `g(α, β) = 0 ↔ f(α) = β`. -/
theorem evalEval_eq_zero_iff_of_isStableAt {g : F[X][Y]} {f : F[X]} (hdvd : (Y - C f) ∣ g)
    {α β : F} (hstab : IsStableAt g α β) :
    g.evalEval α β = 0 ↔ f.eval α = β := by
  rw [isStableAt_iff] at hstab
  constructor
  · intro hg0
    rcases hstab with hA | hB
    · rcases isStableTypeA_iff.mp hA with ⟨_, γ, r, hγ, _, hfact⟩
      have hdvd_spec : X - C (f.eval α) ∣ C γ * (X - C β) ^ r := by
        simpa [hfact] using map_dvd (evalBivarXRingHom α) hdvd
      rw [dvd_iff_isRoot, IsRoot.def, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
        mul_eq_zero, or_iff_right hγ, pow_eq_zero_iff', sub_eq_zero] at hdvd_spec
      exact hdvd_spec.1
    · exact absurd hg0 (isStableTypeB_iff.mp hB).2
  · rintro heq
    rcases hdvd with ⟨q, rfl⟩
    rw [← eval_evalBivarXRingHom, map_mul, eval_mul,
      show (evalBivarXRingHom α (Y - C f)).eval β = 0 by simp [heq], zero_mul]

/-- Every polynomial `P : F[X][Y]` whose `X = α` specialization has `Y`-degree `1` is stable at
`(α, β)` for every `β : F`. -/
theorem isStableAt_of_natDegree_evalBivarXRingHom_eq_one {P : F[X][Y]} {α : F}
    (hdeg : (evalBivarXRingHom α P).natDegree = 1) (β : F) :
    IsStableAt P α β := by
  have hP : evalBivarXRingHom α P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hadd := natDegree_evalBivarXRingHom_eq_add hP β
  by_cases hm : localRootMult P α β = 0
  · exact isStableAt_iff.mpr (Or.inr (isStableTypeB_iff_isClassB.mpr
      ((isClassB_iff_localRoot hP).mpr ⟨hm, by omega⟩)))
  · exact isStableAt_iff.mpr (Or.inl (isStableTypeA_iff_isClassA.mpr
      ((isClassA_iff_localRoot hP).mpr ⟨by omega, by omega⟩)))

/-- Every primitive polynomial `g : F[X][Y]` of `Y`-degree `1` that is not useless at `α : F` is
stable at `(α, β)` for every `β : F`. -/
theorem isStableAt_of_natDegree_eq_one {g : F[X][Y]} (hg_prim : g.IsPrimitive)
    (hg_deg : g.natDegree = 1) {α : F} (hnu : ¬ IsUselessAt g α) (β : F) :
    IsStableAt g α β := by
  have hg_ne : evalBivarXRingHom α g ≠ 0 := evalBivarXRingHom_ne_zero_of_isPrimitive hg_prim α
  have hle : (evalBivarXRingHom α g).natDegree ≤ 1 := by
    rw [evalBivarXRingHom_apply]; exact natDegree_map_le.trans_eq hg_deg
  have hne0 : (evalBivarXRingHom α g).natDegree ≠ 0 :=
    fun h0 ↦ hnu (isUselessAt_iff.mpr ⟨h0, hg_ne⟩)
  exact isStableAt_of_natDegree_evalBivarXRingHom_eq_one (by omega) β

/-- Every primitive polynomial `g : F[X][Y]` of `Y`-degree `1` that is not useless on the
evaluation locus `Set.range (fun j ↦ (w j).1)` of `w : Fin n → F × F` is stable with respect to
`w`. -/
theorem isStableWord_of_natDegree_eq_one {n : ℕ} {g : F[X][Y]} {w : Fin n → F × F}
    (hg_prim : g.IsPrimitive) (hg_deg : g.natDegree = 1)
    (hnu : ¬ IsUseless g (Set.range fun j ↦ (w j).1)) :
    IsStableWord g w := by
  rw [isStableWord_iff]
  intro j
  refine isStableAt_of_natDegree_eq_one hg_prim hg_deg (fun hj ↦ hnu ?_) (w j).2
  exact isUseless_iff.mpr ⟨(w j).1, ⟨j, rfl⟩, hj⟩

/-- Output specification of local splitting at `(α, β)`: `P₁ = P_{A(α,β)} · R₁` and
`P₂ = P_{B(α,β)} · R₂` for some `R₁, R₂ : F[X][Y]` with `R₁ · R₂ ∣ P_{D(α,β)}`. -/
def IsSplitOutput (P : F[X][Y]) (α β : F) (P₁ P₂ : F[X][Y]) : Prop :=
  ∃ R₁ R₂ : F[X][Y],
    P₁ = localPartA P α β * R₁ ∧
    P₂ = localPartB P α β * R₂ ∧
    R₁ * R₂ ∣ localPartD P α β

theorem isSplitOutput_def :
    IsSplitOutput (F := F) = fun P α β P₁ P₂ ↦
      ∃ R₁ R₂ : F[X][Y],
        P₁ = localPartA P α β * R₁ ∧
        P₂ = localPartB P α β * R₂ ∧
        R₁ * R₂ ∣ localPartD P α β := by
  ext P α β P₁ P₂; rfl

@[simp, grind =]
theorem isSplitOutput_iff {P : F[X][Y]} {α β : F} {P₁ P₂ : F[X][Y]} :
    IsSplitOutput P α β P₁ P₂ ↔
      ∃ R₁ R₂ : F[X][Y],
        P₁ = localPartA P α β * R₁ ∧
        P₂ = localPartB P α β * R₂ ∧
        R₁ * R₂ ∣ localPartD P α β := Iff.rfl

/-- Equivalence between `IsSplitOutput` with exact equality and `IsSplitOutput` up to
`Associated`. -/
theorem isSplitOutput_iff_associated {P : F[X][Y]} {α β : F} {P₁ P₂ : F[X][Y]} :
    IsSplitOutput P α β P₁ P₂ ↔
      ∃ R₁ R₂ : F[X][Y],
        Associated P₁ (localPartA P α β * R₁) ∧
        Associated P₂ (localPartB P α β * R₂) ∧
        R₁ * R₂ ∣ localPartD P α β := by
  rw [isSplitOutput_iff]
  constructor
  · rintro ⟨R₁, R₂, rfl, rfl, hdvd⟩
    exact ⟨R₁, R₂, Associated.rfl, Associated.rfl, hdvd⟩
  · rintro ⟨R₁, R₂, h₁, h₂, ⟨Q, hQ⟩⟩
    rcases h₁.symm with ⟨u₁, hu₁⟩
    rcases h₂.symm with ⟨u₂, hu₂⟩
    refine ⟨R₁ * u₁, R₂ * u₂, by rw [← mul_assoc, hu₁], by rw [← mul_assoc, hu₂],
      ↑(u₁ * u₂)⁻¹ * Q, ?_⟩
    have hmul : (R₁ * ↑u₁) * (R₂ * ↑u₂) = (R₁ * R₂) * ↑(u₁ * u₂) := by
      rw [Units.val_mul]; ring
    rw [hmul, hQ, mul_assoc (R₁ * R₂), Units.mul_inv_cancel_left]

/-- Routing of linear divisors `Y - C f` into `P₁` or `P₂` under `IsSplitOutput`. -/
theorem Y_sub_C_dvd_of_isSplitOutput {P : F[X][Y]} (hP : P ≠ 0) {f : F[X]}
    (hdvd : (Y - C f) ∣ P) {α β : F} {P₁ P₂ : F[X][Y]} (hsplit : IsSplitOutput P α β P₁ P₂) :
    (f.eval α = β → (Y - C f) ∣ P₁) ∧ (f.eval α ≠ β → (Y - C f) ∣ P₂) := by
  rcases isSplitOutput_iff.mp hsplit with ⟨R₁, R₂, rfl, rfl, _⟩
  exact ⟨fun heq ↦ (Y_sub_C_dvd_localPartA hP hdvd heq).trans (dvd_mul_right _ _),
    fun hne ↦ (Y_sub_C_dvd_localPartB hP hdvd hne).trans (dvd_mul_right _ _)⟩

/-- Base-case split `(1, 1)` whenever `localPartA P α β = 1` and `localPartB P α β = 1`. -/
theorem isSplitOutput_one_one_of_localParts_eq_one {P : F[X][Y]} {α β : F}
    (hA : localPartA P α β = 1) (hB : localPartB P α β = 1) :
    IsSplitOutput P α β 1 1 :=
  isSplitOutput_iff.mpr ⟨1, 1, by simp [hA], by simp [hB], by simp⟩

/-- Base-case split `(1, 1)` when `P(α, Y) ≠ 0` and `deg P(α, Y) = 0`. -/
theorem isSplitOutput_one_one_of_natDegree_eq_zero {P : F[X][Y]} {α : F}
    (hP : evalBivarXRingHom α P ≠ 0) (hdeg : (evalBivarXRingHom α P).natDegree = 0) (β : F) :
    IsSplitOutput P α β 1 1 := by
  obtain ⟨hA, hB, _, _⟩ := localParts_eq_one_of_natDegree_evalBivarXRingHom_eq_zero hP hdeg β
  exact isSplitOutput_one_one_of_localParts_eq_one hA hB

/-- Base-case split `(P, 1)` when `IsStableTypeA P α β` holds. -/
theorem isSplitOutput_self_one_of_isStableTypeA {P : F[X][Y]} {α β : F}
    (hA : IsStableTypeA P α β) : IsSplitOutput P α β P 1 := by
  have hP := (isStableTypeA_iff_isClassA.mp hA).evalBivarXRingHom_ne_zero
  obtain ⟨_, hB, hC⟩ := isStableTypeA_iff_localParts.mp hA
  have hassoc := associated_mul_localParts_of_evalBivarXRingHom_ne_zero hP β
  rw [hB, hC, mul_one, mul_one] at hassoc
  exact isSplitOutput_iff_associated.mpr ⟨localPartD P α β, 1, hassoc, by simp [hB], by simp⟩

/-- Base-case split `(1, P)` when `IsStableTypeB P α β` holds. -/
theorem isSplitOutput_one_self_of_isStableTypeB {P : F[X][Y]} {α β : F}
    (hB : IsStableTypeB P α β) : IsSplitOutput P α β 1 P := by
  have hP := (isStableTypeB_iff_isClassB.mp hB).evalBivarXRingHom_ne_zero
  obtain ⟨_, hA, hC⟩ := isStableTypeB_iff_localParts.mp hB
  have hassoc := associated_mul_localParts_of_evalBivarXRingHom_ne_zero hP β
  rw [hA, hC, one_mul, mul_one] at hassoc
  exact isSplitOutput_iff_associated.mpr ⟨1, localPartD P α β, by simp [hA], hassoc, by simp⟩

/-- Lifting a valid split from `P.primPart` to `P` for any nonzero `P : F[X][Y]`. -/
theorem isSplitOutput_primPart {P : F[X][Y]} (hP : P ≠ 0) {α β : F} {P₁ P₂ : F[X][Y]}
    (hsplit : IsSplitOutput P.primPart α β P₁ P₂) : IsSplitOutput P α β P₁ P₂ := by
  rcases isSplitOutput_iff.mp hsplit with ⟨R₁, R₂, h₁, h₂, hdvd⟩
  rw [localPartA_primPart hP] at h₁; rw [localPartB_primPart hP] at h₂
  exact isSplitOutput_iff.mpr ⟨R₁, R₂, h₁, h₂, hdvd.trans (localPartD_primPart_dvd hP α β)⟩

/-- Correctness of combining splits across a nonzero factorization `P = g * g'`. -/
theorem isSplitOutput_combine {P g g' : F[X][Y]} (hP : P ≠ 0) (hfact : P = g * g')
    {α β : F} {g₁ g₂ g₁' g₂' : F[X][Y]}
    (hg : IsSplitOutput g α β g₁ g₂) (hg' : IsSplitOutput g' α β g₁' g₂') :
    IsSplitOutput P α β (g₁ * g₁') (g₂ * g₂') := by
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hfact ▸ hP)
  have hg'0 : g' ≠ 0 := right_ne_zero_of_mul (hfact ▸ hP)
  rcases isSplitOutput_iff.mp hg with ⟨R₁, R₂, rfl, rfl, hdvd⟩
  rcases isSplitOutput_iff.mp hg' with ⟨R₁', R₂', rfl, rfl, hdvd'⟩
  refine isSplitOutput_iff.mpr ⟨R₁ * R₁', R₂ * R₂', ?_, ?_, ?_⟩
  · rw [hfact, localPartA_mul hg0 hg'0]; ring
  · rw [hfact, localPartB_mul hg0 hg'0]; ring
  · rw [hfact, localPartD_mul hg0 hg'0,
      show (R₁ * R₁') * (R₂ * R₂') = (R₁ * R₂) * (R₁' * R₂') by ring]
    exact mul_dvd_mul hdvd hdvd'

private lemma split_remainder_natDegree_le {P R₁ R₂ : F[X][Y]} {α β : F}
    (hdvd : R₁ * R₂ ∣ localPartD P α β) :
    R₁ ≠ 0 ∧ R₂ ≠ 0 ∧ R₁.natDegree + R₂.natDegree ≤ (localPartD P α β).natDegree := by
  have hD0 := localPartD_ne_zero P α β
  have hR₁₂ : R₁ * R₂ ≠ 0 := ne_zero_of_dvd_ne_zero hD0 hdvd
  have hR₁ := left_ne_zero_of_mul hR₁₂; have hR₂ := right_ne_zero_of_mul hR₁₂
  exact ⟨hR₁, hR₂, (natDegree_mul hR₁ hR₂).symm.trans_le (natDegree_le_of_dvd hdvd hD0)⟩

/-- Additive `Y`-degree bound `deg_Y P₁ + deg_Y P₂ ≤ deg_Y P` when `P(α, Y) ≠ 0`. -/
theorem natDegree_add_le_of_isSplitOutput {P : F[X][Y]} {α : F} (hP : evalBivarXRingHom α P ≠ 0)
    {β : F} {P₁ P₂ : F[X][Y]} (hsplit : IsSplitOutput P α β P₁ P₂) :
    P₁.natDegree + P₂.natDegree ≤ P.natDegree := by
  rcases isSplitOutput_iff.mp hsplit with ⟨R₁, R₂, rfl, rfl, hdvd⟩
  obtain ⟨hR₁, hR₂, hRdeg⟩ := split_remainder_natDegree_le hdvd
  rw [natDegree_mul (localPartA_ne_zero P α β) hR₁,
    natDegree_mul (localPartB_ne_zero P α β) hR₂,
    natDegree_eq_sum_localParts_of_evalBivarXRingHom_ne_zero hP β]; omega

/-- Strict left `Y`-degree drop `deg_Y P₁ < deg_Y P` when `1 ≤ deg P(α, Y)` and `¬ IsStableAt`. -/
theorem natDegree_lt_left_of_not_isStableAt {P : F[X][Y]} {α β : F}
    (hdeg : 1 ≤ (evalBivarXRingHom α P).natDegree) (hunst : ¬ IsStableAt P α β)
    {P₁ P₂ : F[X][Y]} (hsplit : IsSplitOutput P α β P₁ P₂) :
    P₁.natDegree < P.natDegree := by
  have hP : evalBivarXRingHom α P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnotA : ¬ IsStableTypeA P α β := fun hA ↦ hunst (isStableAt_iff.mpr (Or.inl hA))
  rw [isStableTypeA_iff_localParts] at hnotA
  have hBC_pos : 1 ≤ (localPartB P α β).natDegree + (localPartC P α β).natDegree := by
    by_cases hB : localPartB P α β = 1
    · rcases localPartC_eq_one_or_isClassC P α β with hC1 | hC_cls
      · exact absurd ⟨hdeg, hB, hC1⟩ hnotA
      · have := hC_cls.two_le_natDegree_evalBivarXRingHom
        have : (evalBivarXRingHom α (localPartC P α β)).natDegree ≤
          (localPartC P α β).natDegree := natDegree_map_le
        omega
    · rcases localPartB_eq_one_or_isClassB P α β with hB1 | hB_cls
      · exact absurd hB1 hB
      · have := (isClassB_iff.mp hB_cls).2
        have : (evalBivarXRingHom α (localPartB P α β)).natDegree ≤
          (localPartB P α β).natDegree := natDegree_map_le
        omega
  rcases isSplitOutput_iff.mp hsplit with ⟨R₁, R₂, rfl, _, hdvd⟩
  obtain ⟨hR₁, _, hRdeg⟩ := split_remainder_natDegree_le hdvd
  rw [natDegree_mul (localPartA_ne_zero P α β) hR₁,
    natDegree_eq_sum_localParts_of_evalBivarXRingHom_ne_zero hP β]; omega

/-- Strict right `Y`-degree drop `deg_Y P₂ < deg_Y P` when `1 ≤ deg P(α, Y)` and `¬ IsStableAt`. -/
theorem natDegree_lt_right_of_not_isStableAt {P : F[X][Y]} {α β : F}
    (hdeg : 1 ≤ (evalBivarXRingHom α P).natDegree) (hunst : ¬ IsStableAt P α β)
    {P₁ P₂ : F[X][Y]} (hsplit : IsSplitOutput P α β P₁ P₂) :
    P₂.natDegree < P.natDegree := by
  have hP : evalBivarXRingHom α P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnotB : ¬ IsStableTypeB P α β := fun hB ↦ hunst (isStableAt_iff.mpr (Or.inr hB))
  rw [isStableTypeB_iff_localParts] at hnotB
  have hAC_pos : 1 ≤ (localPartA P α β).natDegree + (localPartC P α β).natDegree := by
    by_cases hA : localPartA P α β = 1
    · rcases localPartC_eq_one_or_isClassC P α β with hC1 | hC_cls
      · exact absurd ⟨hdeg, hA, hC1⟩ hnotB
      · have := hC_cls.two_le_natDegree_evalBivarXRingHom
        have : (evalBivarXRingHom α (localPartC P α β)).natDegree ≤
          (localPartC P α β).natDegree := natDegree_map_le
        omega
    · rcases localPartA_eq_one_or_isClassA P α β with hA1 | hA_cls
      · exact absurd hA1 hA
      · have := (isClassA_iff.mp hA_cls).1
        have : (evalBivarXRingHom α (localPartA P α β)).natDegree ≤
          (localPartA P α β).natDegree := natDegree_map_le
        omega
  rcases isSplitOutput_iff.mp hsplit with ⟨R₁, R₂, _, rfl, hdvd⟩
  obtain ⟨_, hR₂, hRdeg⟩ := split_remainder_natDegree_le hdvd
  rw [natDegree_mul (localPartB_ne_zero P α β) hR₂,
    natDegree_eq_sum_localParts_of_evalBivarXRingHom_ne_zero hP β]; omega

/-- Combined degree guarantees on unstable inputs: `deg_Y P₁ < deg_Y P`, `deg_Y P₂ < deg_Y P`,
and `deg_Y P₁ + deg_Y P₂ ≤ deg_Y P`. -/
theorem natDegree_lt_and_add_le_of_not_isStableAt {P : F[X][Y]} {α β : F}
    (hdeg : 1 ≤ (evalBivarXRingHom α P).natDegree) (hunst : ¬ IsStableAt P α β)
    {P₁ P₂ : F[X][Y]} (hsplit : IsSplitOutput P α β P₁ P₂) :
    P₁.natDegree < P.natDegree ∧
      P₂.natDegree < P.natDegree ∧
      P₁.natDegree + P₂.natDegree ≤ P.natDegree :=
  ⟨natDegree_lt_left_of_not_isStableAt hdeg hunst hsplit,
    natDegree_lt_right_of_not_isStableAt hdeg hunst hsplit,
    natDegree_add_le_of_isSplitOutput (fun h0 ↦ by simp [h0] at hdeg) hsplit⟩

end StabilityAndLocalSplit

section NonVacuityWitnesses

variable {F : Type*} [Field F]

/-- Non-vacuity witness: over every field `F`, `bivarX * Y + 1 = X Y + 1 ∈ F[X][Y]` is primitive
of `Y`-degree `1`, lies in `IsClassD 0 0` (and `IsUselessAt · 0`), and does not lie in
`IsClassB 0 0`. -/
theorem isClassD_and_isUselessAt_bivarX_mul_Y_add_one :
    (bivarX * Y + 1 : F[X][Y]).IsPrimitive ∧
      IsClassD (0 : F) 0 (bivarX * Y + 1 : F[X][Y]) ∧
      IsUselessAt (bivarX * Y + 1 : F[X][Y]) 0 ∧
      ¬ IsClassB (0 : F) 0 (bivarX * Y + 1 : F[X][Y]) := by
  have hspec : evalBivarXRingHom (0 : F) (bivarX * Y + 1 : F[X][Y]) = 1 := by simp
  have heval : (bivarX * Y + 1 : F[X][Y]).evalEval 0 0 = 1 := by simp
  have hprim : (bivarX * Y + 1 : F[X][Y]).IsPrimitive :=
    isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨q, hq⟩ ↦ .of_mul_eq_one (q.coeff 0) (by
      have hc := congr_arg (fun p : F[X][Y] ↦ p.coeff 0) hq
      simpa [bivarX_def, coeff_C_mul] using hc.symm)
  have hD : IsClassD (0 : F) 0 (bivarX * Y + 1 : F[X][Y]) := by
    rw [isClassD_iff, heval, hspec, natDegree_one]; exact ⟨one_ne_zero, rfl⟩
  refine ⟨hprim, hD, ?_, fun hB ↦ hB.not_isClassD hD⟩
  rw [isUselessAt_iff, hspec, natDegree_one]; exact ⟨rfl, one_ne_zero⟩

/-- Non-vacuity witness for unstable splitting: over every field `F`, `P = Y * (Y - 1) ∈ F[X][Y]`
is monic (hence primitive) of `Y`-degree `2`, satisfies `1 ≤ deg P(0, Y)` and `¬ IsStableAt P 0 0`,
and admits the split `(Y, Y - 1)` satisfying `IsSplitOutput P 0 0 Y (Y - 1)`. -/
theorem exists_unstable_isSplitOutput :
    let P : F[X][Y] := Y * (Y - 1)
    P.IsPrimitive ∧
      1 ≤ (evalBivarXRingHom (0 : F) P).natDegree ∧
      ¬ IsStableAt P 0 0 ∧
      IsSplitOutput P 0 0 Y (Y - 1) := by
  dsimp only
  have hmonic : (Y * (Y - 1) : F[X][Y]).Monic := monic_X.mul (monic_X_sub_C 1)
  have hspec : evalBivarXRingHom (0 : F) (Y * (Y - 1) : F[X][Y]) = X * (X - C 1) := by simp
  have hdeg : (evalBivarXRingHom (0 : F) (Y * (Y - 1) : F[X][Y])).natDegree = 2 := by
    rw [hspec, natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]
  have hunst : ¬ IsStableAt (Y * (Y - 1) : F[X][Y]) 0 0 := by
    rw [isStableAt_iff, isStableTypeA_iff, isStableTypeB_iff]
    rintro (⟨_, γ, _, hγ, _, hfact⟩ | ⟨_, hne⟩)
    · rw [hspec] at hfact
      have h1 : (X * (X - C 1) : F[X]).eval 1 = 0 := by simp
      rw [hfact] at h1; simp [hγ] at h1
    · exact hne (by simp)
  have hY_stab : IsStableTypeA (Y : F[X][Y]) 0 0 := by
    rw [isStableTypeA_iff_isClassA]
    simpa using (isClassA_Y_sub_C_iff (α := (0 : F)) (β := 0) (f := 0)).mpr (by simp)
  have hY1_stab : IsStableTypeB (Y - 1 : F[X][Y]) 0 0 := by
    rw [isStableTypeB_iff_isClassB]
    simpa using (isClassB_Y_sub_C_iff (α := (0 : F)) (β := 0) (f := 1)).mpr (by simp)
  have hsplit : IsSplitOutput (Y * (Y - 1) : F[X][Y]) 0 0 Y (Y - 1) := by
    simpa using isSplitOutput_combine hmonic.ne_zero rfl
      (isSplitOutput_self_one_of_isStableTypeA hY_stab)
      (isSplitOutput_one_self_of_isStableTypeB hY1_stab)
  exact ⟨hmonic.isPrimitive, by omega, hunst, hsplit⟩

end NonVacuityWitnesses

end Papers.arxiv_2511_05176
