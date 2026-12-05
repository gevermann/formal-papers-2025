module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00156.MacaulayMatrix

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Monomial Perturbations and ODEbase Case Studies

Formalization of elementary monomial perturbations of Laurent polynomial systems and the explicit
`ODEbase` case studies (`BIOMD0000000629` and `BIOMD0000000405`) from Sections 3.1 and 3.2 of
Oliver Daisey, Yue Ren, and Yuvraj Singh, *Embedding polynomial systems into vertically
parametrised families: A case study on ODEbase* (`arXiv:2501.00156v1`).

## Main declarations

- **Elementary monomial perturbations**: `perturbSystem`, `perturbSystem_def`,
  `perturbSystem_apply`, `perturbSystem_apply_self`, `perturbSystem_apply_of_ne`,
  `perturbSystem_zero`, `perturbSystem_perturbSystem_neg`, `IsPerturbation`, `isPerturbation_iff`,
  `isPerturbation_refl`, `IsPerturbation.symm`, `span_range_perturbSystem`,
  `span_range_eq_of_isPerturbation`, `scoreS_macaulayMatrix`,
  `scoreS_macaulayMatrix_of_support_card`.
- **Two-embedding perturbation relation**: `embeddingSysG_eq_perturb_embeddingSysF`.
- **`BIOMD0000000629` case study**: `biomd629FullSystem`, `biomd629System`,
  `biomd629Constraints`, `eval_biomd629Constraints_eq_zero_iff`, `eval_biomd629Constraints_unique`,
  `span_range_biomd629FullSystem_eq`, `span_biomd629FullSystem_union_constraints_eq`,
  `biomd629Supp`, `biomd629PerturbSupp`, `injective_biomd629Supp`, `injective_biomd629PerturbSupp`,
  `isPerturbation_biomd629`, `systemSupport_biomd629_card`, `systemSupport_perturb_biomd629_card`,
  `range_biomd629Supp`, `range_biomd629PerturbSupp`, `scoreS_biomd629_lt_perturb`.
- **`BIOMD0000000405` case study**: `biomd405System`, `biomd405Supp`, `injective_biomd405Supp`,
  `systemSupport_biomd405_card`, `range_biomd405Supp`, `systemSupport_perturb_biomd405_card`,
  `scoreS_perturb_biomd405_eq`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 3.1, Definition 3.4 (`\label{def:perturbation}`, `\label{eq:perturbation}`):
  `perturbSystem`, `IsPerturbation`, `span_range_perturbSystem`,
  `span_range_eq_of_isPerturbation` (the source display swaps index bounds $j \in [k], i \in [n]$
  and writes $f_n$; we use $i \in \mathrm{Fin}\,k$, $j \in \mathrm{Fin}\,n$).
- Section 3.1, Example 2.6 / 3.2 (`\label{ex:embedding}`, `\label{ex:embeddingScores}`):
  `embeddingSysG_eq_perturb_embeddingSysF`.
- Section 3.2 (`\label{exp:features}`): `biomd629FullSystem`, `biomd629System`,
  `biomd629Constraints`, `eval_biomd629Constraints_eq_zero_iff`, `eval_biomd629Constraints_unique`,
  `span_range_biomd629FullSystem_eq`, `span_biomd629FullSystem_union_constraints_eq`,
  `scoreS_biomd629_lt_perturb`, `biomd405System`, `scoreS_perturb_biomd405_eq`.
-/

public section

namespace Papers.arxiv_2501_00156

open AddMonoidAlgebra Finset

/-! ### Elementary monomial perturbations -/

section Perturb

variable {K : Type*} [CommSemiring K] {k n : ℕ}

/-- Perturb the `i`-th polynomial of `F` by multiplying by `x_j^s`. -/
noncomputable def perturbSystem (F : Fin k → MvLaurent n K) (i : Fin k)
    (j : Fin n) (s : ℤ) : Fin k → MvLaurent n K :=
  Function.update F i (MvLaurent.monomial (Pi.single j s) (1 : K) * F i)

theorem perturbSystem_def (F : Fin k → MvLaurent n K) (i : Fin k) (j : Fin n) (s : ℤ) :
    perturbSystem F i j s =
      Function.update F i (MvLaurent.monomial (Pi.single j s) (1 : K) * F i) := by rfl

theorem perturbSystem_apply (F : Fin k → MvLaurent n K) (i : Fin k) (j : Fin n) (s : ℤ)
    (r : Fin k) :
    perturbSystem F i j s r =
      Function.update F i (MvLaurent.monomial (Pi.single j s) (1 : K) * F i) r := by rfl

@[simp]
theorem perturbSystem_apply_self (F : Fin k → MvLaurent n K) (i : Fin k) (j : Fin n) (s : ℤ) :
    perturbSystem F i j s i = MvLaurent.monomial (Pi.single j s) (1 : K) * F i := by
  simp [perturbSystem]

@[simp]
theorem perturbSystem_apply_of_ne (F : Fin k → MvLaurent n K) {i r : Fin k} (h : r ≠ i)
    (j : Fin n) (s : ℤ) :
    perturbSystem F i j s r = F r := by
  simp [perturbSystem, h]

@[simp]
theorem perturbSystem_zero (F : Fin k → MvLaurent n K) (i : Fin k) (j : Fin n) :
    perturbSystem F i j 0 = F := by
  simp [perturbSystem]

/-- Perturbing `(i, j)` by `s` and then `-s` recovers `F`. -/
theorem perturbSystem_perturbSystem_neg (F : Fin k → MvLaurent n K) (i : Fin k)
    (j : Fin n) (s : ℤ) :
    perturbSystem (perturbSystem F i j s) i j (-s) = F := by
  ext r
  by_cases hr : r = i
  · subst hr
    simp [perturbSystem, ← mul_assoc, ← Pi.single_add]
  · simp [perturbSystem, hr]

/-- `F'` is an elementary monomial perturbation of `F` if it is obtained by multiplying a single
polynomial `F i` by `x_j^s` for some `s ∈ {-1, 0, 1}`. -/
def IsPerturbation (F F' : Fin k → MvLaurent n K) : Prop :=
  ∃ i j s, s ∈ ({-1, 0, 1} : Finset ℤ) ∧ F' = perturbSystem F i j s

theorem isPerturbation_iff (F F' : Fin k → MvLaurent n K) :
    IsPerturbation F F' ↔
      ∃ i j s, s ∈ ({-1, 0, 1} : Finset ℤ) ∧ F' = perturbSystem F i j s := by rfl

/-- Reflexivity of `IsPerturbation` for nonempty systems in nonzero dimension. -/
theorem isPerturbation_refl [NeZero k] [NeZero n] (F : Fin k → MvLaurent n K) :
    IsPerturbation F F :=
  ⟨0, 0, 0, by decide, (perturbSystem_zero F 0 0).symm⟩

/-- Symmetry of `IsPerturbation`. -/
theorem IsPerturbation.symm {F F' : Fin k → MvLaurent n K} (h : IsPerturbation F F') :
    IsPerturbation F' F := by
  rcases h with ⟨i, j, s, hs, rfl⟩
  refine ⟨i, j, -s, ?_, (perturbSystem_perturbSystem_neg F i j s).symm⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl <;> decide

/-- Multiplying one polynomial of `F` by a Laurent monomial preserves the generated ideal. -/
theorem span_range_perturbSystem (F : Fin k → MvLaurent n K) (i : Fin k) (j : Fin n) (s : ℤ) :
    Ideal.span (Set.range (perturbSystem F i j s)) = Ideal.span (Set.range F) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨r, rfl⟩
    by_cases hr : r = i
    · subst hr
      rw [perturbSystem_apply_self]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
    · rw [perturbSystem_apply_of_ne F hr]
      exact Ideal.subset_span ⟨r, rfl⟩
  · rintro _ ⟨r, rfl⟩
    by_cases hr : r = i
    · subst hr
      have hmul :
          MvLaurent.monomial (Pi.single j (-s)) (1 : K) * perturbSystem F r j s r = F r := by
        simp [perturbSystem_apply_self, ← mul_assoc, ← Pi.single_add]
      rw [← hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
    · rw [show F r = perturbSystem F i j s r from (perturbSystem_apply_of_ne F hr j s).symm]
      exact Ideal.subset_span ⟨r, rfl⟩

/-- Elementary perturbations preserve the generated Laurent ideal. -/
theorem span_range_eq_of_isPerturbation {F F' : Fin k → MvLaurent n K} (h : IsPerturbation F F') :
    Ideal.span (Set.range F') = Ideal.span (Set.range F) := by
  rcases h with ⟨i, j, s, _, rfl⟩
  exact span_range_perturbSystem F i j s

/-- `scoreS` of `macaulayMatrix S F` equals `-(m.choose k)`. -/
theorem scoreS_macaulayMatrix {m : ℕ} (S : Fin m → Fin n → ℤ) (F : Fin k → MvLaurent n K) :
    scoreS (macaulayMatrix S F) = -(m.choose k : ℤ) := by
  rw [scoreS_def, numMinors_eq_choose]

/-- When `S` enumerates `systemSupport F` injectively, `scoreS` equals
`-((systemSupport F).card.choose k)`. -/
theorem scoreS_macaulayMatrix_of_support_card {m : ℕ} {S : Fin m → Fin n → ℤ}
    {F : Fin k → MvLaurent n K} (hS : Function.Injective S)
    (hcov : Set.range S = (systemSupport F : Set (Fin n → ℤ))) :
    scoreS (macaulayMatrix S F) = -((systemSupport F).card.choose k : ℤ) := by
  have hfin : systemSupport F = Finset.univ.image S := by
    ext x
    have hx : x ∈ (systemSupport F : Set (Fin n → ℤ)) ↔ x ∈ Set.range S := by rw [hcov]
    simpa using hx
  rw [scoreS_macaulayMatrix, hfin, Finset.card_image_of_injective _ hS, Finset.card_fin]

end Perturb

/-- `embeddingSysG K` is a monomial perturbation of `embeddingSysF K` (`x₂ * f₂`). -/
theorem embeddingSysG_eq_perturb_embeddingSysF (K : Type*) [CommRing K] :
    embeddingSysG K = perturbSystem (embeddingSysF K) 1 1 1 := by
  funext r
  fin_cases r
  · simp
  · simp only [Fin.mk_one, embeddingSysG_one, perturbSystem_apply_self, embeddingSysF_one,
      mul_add, MvLaurent.monomial_mul_monomial, one_mul]
    congr 2 <;> congr 1 <;> ext a <;> fin_cases a <;> decide

private lemma support_add_monomial_of_notMem {K : Type*} [CommSemiring K] {n : ℕ}
    {f : MvLaurent n K} {a : Fin n → ℤ} {c : K} (ha : a ∉ f.coeff.support) (hc : c ≠ 0) :
    (f + MvLaurent.monomial a c).coeff.support = insert a f.coeff.support := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.mem_support_iff, Finsupp.add_apply,
    MvLaurent.coeff_monomial, Finset.mem_insert]
  by_cases hma : m = a
  · subst hma; simp [Finsupp.notMem_support_iff.mp ha, hc]
  · simp [hma, Ne.symm hma]

private lemma support_two_monomial {K : Type*} [CommSemiring K] {n : ℕ} {a₀ a₁ : Fin n → ℤ}
    (h01 : a₁ ∉ ({a₀} : Finset (Fin n → ℤ))) {c₀ c₁ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    (MvLaurent.monomial a₀ c₀ + MvLaurent.monomial a₁ c₁).coeff.support = {a₁, a₀} := by
  have hs0 : (MvLaurent.monomial a₀ c₀).coeff.support = {a₀} := by
    rw [MvLaurent.monomial_def, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc₀]
  rw [support_add_monomial_of_notMem (hs0 ▸ h01) hc₁, hs0]

private lemma support_three_monomial {K : Type*} [CommSemiring K] {n : ℕ} {a₀ a₁ a₂ : Fin n → ℤ}
    (h1 : a₁ ∉ ({a₀} : Finset (Fin n → ℤ))) (h2 : a₂ ∉ ({a₁, a₀} : Finset (Fin n → ℤ)))
    {c₀ c₁ c₂ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (MvLaurent.monomial a₀ c₀ + MvLaurent.monomial a₁ c₁ +
      MvLaurent.monomial a₂ c₂).coeff.support = {a₂, a₁, a₀} := by
  have hs := support_two_monomial h1 hc₀ hc₁
  rw [support_add_monomial_of_notMem (hs ▸ h2) hc₂, hs]

private lemma support_four_monomial {K : Type*} [CommSemiring K] {n : ℕ}
    {a₀ a₁ a₂ a₃ : Fin n → ℤ} (h1 : a₁ ∉ ({a₀} : Finset (Fin n → ℤ)))
    (h2 : a₂ ∉ ({a₁, a₀} : Finset (Fin n → ℤ)))
    (h3 : a₃ ∉ ({a₂, a₁, a₀} : Finset (Fin n → ℤ)))
    {c₀ c₁ c₂ c₃ : K} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (MvLaurent.monomial a₀ c₀ + MvLaurent.monomial a₁ c₁ +
      MvLaurent.monomial a₂ c₂ + MvLaurent.monomial a₃ c₃).coeff.support =
      {a₃, a₂, a₁, a₀} := by
  have hs := support_three_monomial h1 h2 hc₀ hc₁ hc₂
  rw [support_add_monomial_of_notMem (hs ▸ h3) hc₃, hs]

/-! ### ODEbase case studies: `BIOMD0000000629` and `BIOMD0000000405` -/

/-- Full ODE polynomial system `{f₁, f₂, f₃, f₄, f₅}` of `BIOMD0000000629` in 5 variables
`x₁, ..., x₅`. -/
noncomputable def biomd629FullSystem {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    Fin 5 → MvLaurent 5 K
  | 0 => MvLaurent.monomial ![1, 0, 1, 0, 0] (-κ₂) + MvLaurent.monomial ![0, 1, 0, 0, 0] κ₃
  | 1 => MvLaurent.monomial ![1, 0, 1, 0, 0] κ₂ + MvLaurent.monomial ![0, 1, 0, 1, 0] (-κ₄) +
      MvLaurent.monomial ![0, 1, 0, 0, 0] (-κ₃) + MvLaurent.monomial ![0, 0, 0, 0, 1] κ₅
  | 2 => MvLaurent.monomial ![1, 0, 1, 0, 0] (-κ₂) + MvLaurent.monomial ![0, 1, 0, 0, 0] κ₃
  | 3 => MvLaurent.monomial ![0, 1, 0, 1, 0] (-κ₄) + MvLaurent.monomial ![0, 0, 0, 0, 1] κ₅
  | 4 => MvLaurent.monomial ![0, 1, 0, 1, 0] κ₄ + MvLaurent.monomial ![0, 0, 0, 0, 1] (-κ₅)

/-- Necessary ODE polynomials `{f₃, f₅}` of `BIOMD0000000629` in 5 variables `x₁, ..., x₅`. -/
noncomputable def biomd629System {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    Fin 2 → MvLaurent 5 K
  | 0 => MvLaurent.monomial ![1, 0, 1, 0, 0] (-κ₂) + MvLaurent.monomial ![0, 1, 0, 0, 0] κ₃
  | 1 => MvLaurent.monomial ![0, 1, 0, 1, 0] κ₄ + MvLaurent.monomial ![0, 0, 0, 0, 1] (-κ₅)

@[simp]
theorem biomd629System_zero {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    biomd629System κ₂ κ₃ κ₄ κ₅ 0 =
      MvLaurent.monomial ![1, 0, 1, 0, 0] (-κ₂) + MvLaurent.monomial ![0, 1, 0, 0, 0] κ₃ := by rfl

@[simp]
theorem biomd629System_one {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    biomd629System κ₂ κ₃ κ₄ κ₅ 1 =
      MvLaurent.monomial ![0, 1, 0, 1, 0] κ₄ + MvLaurent.monomial ![0, 0, 0, 0, 1] (-κ₅) := by rfl

private lemma neg_monomial {K : Type*} [CommRing K] {n : ℕ} (α : Fin n → ℤ) (r : K) :
    -(MvLaurent.monomial α r) = MvLaurent.monomial α (-r) := by
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [← MvLaurent.monomial_add, neg_add_cancel, MvLaurent.monomial_zero]

/-- The full five-equation ODE system of `BIOMD0000000629` generates the same Laurent ideal as
the reduced two-equation system `{f₃, f₅}`. -/
theorem span_range_biomd629FullSystem_eq {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    Ideal.span (Set.range (biomd629FullSystem κ₂ κ₃ κ₄ κ₅)) =
      Ideal.span (Set.range (biomd629System κ₂ κ₃ κ₄ κ₅)) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨r, rfl⟩
    fin_cases r
    · exact Ideal.subset_span ⟨0, rfl⟩
    · have hf2 : biomd629FullSystem κ₂ κ₃ κ₄ κ₅ 1 =
          -(biomd629System κ₂ κ₃ κ₄ κ₅ 0) + -(biomd629System κ₂ κ₃ κ₄ κ₅ 1) := by
        simp only [biomd629FullSystem, biomd629System, neg_add, neg_monomial, neg_neg]
        abel
      change biomd629FullSystem κ₂ κ₃ κ₄ κ₅ 1 ∈ _
      rw [hf2]
      exact Ideal.add_mem _ (Submodule.neg_mem _ (Ideal.subset_span ⟨0, rfl⟩))
        (Submodule.neg_mem _ (Ideal.subset_span ⟨1, rfl⟩))
    · exact Ideal.subset_span ⟨0, rfl⟩
    · have hf4 : biomd629FullSystem κ₂ κ₃ κ₄ κ₅ 3 = -(biomd629System κ₂ κ₃ κ₄ κ₅ 1) := by
        simp only [biomd629FullSystem, biomd629System, neg_add, neg_monomial, neg_neg]
      change biomd629FullSystem κ₂ κ₃ κ₄ κ₅ 3 ∈ _
      rw [hf4]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨1, rfl⟩)
    · exact Ideal.subset_span ⟨1, rfl⟩
  · rintro _ ⟨r, rfl⟩
    fin_cases r
    · exact Ideal.subset_span ⟨2, rfl⟩
    · exact Ideal.subset_span ⟨4, rfl⟩

/-- The three linear conservation constraints of `BIOMD0000000629` in `K[x₁±, ..., x₅±]`:
`κ₁ x₁ + κ₁ x₂ + κ₁ x₅ - κ₁ κ₆`, `κ₁ x₂ + κ₁ x₃ + κ₁ x₅ - κ₁ κ₇`, and
`κ₁ x₄ + κ₁ x₅ - κ₁ κ₈`. -/
noncomputable def biomd629Constraints {K : Type*} [CommRing K] (κ₁ κ₆ κ₇ κ₈ : K) :
    Fin 3 → MvLaurent 5 K
  | 0 => MvLaurent.monomial ![1, 0, 0, 0, 0] κ₁ + MvLaurent.monomial ![0, 1, 0, 0, 0] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 1] κ₁ + MvLaurent.monomial ![0, 0, 0, 0, 0] (-(κ₁ * κ₆))
  | 1 => MvLaurent.monomial ![0, 1, 0, 0, 0] κ₁ + MvLaurent.monomial ![0, 0, 1, 0, 0] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 1] κ₁ + MvLaurent.monomial ![0, 0, 0, 0, 0] (-(κ₁ * κ₇))
  | 2 => MvLaurent.monomial ![0, 0, 0, 1, 0] κ₁ + MvLaurent.monomial ![0, 0, 0, 0, 1] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 0] (-(κ₁ * κ₈))

@[simp]
theorem biomd629Constraints_zero {K : Type*} [CommRing K] (κ₁ κ₆ κ₇ κ₈ : K) :
    biomd629Constraints κ₁ κ₆ κ₇ κ₈ 0 =
      MvLaurent.monomial ![1, 0, 0, 0, 0] κ₁ + MvLaurent.monomial ![0, 1, 0, 0, 0] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 1] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 0] (-(κ₁ * κ₆)) := by rfl

@[simp]
theorem biomd629Constraints_one {K : Type*} [CommRing K] (κ₁ κ₆ κ₇ κ₈ : K) :
    biomd629Constraints κ₁ κ₆ κ₇ κ₈ 1 =
      MvLaurent.monomial ![0, 1, 0, 0, 0] κ₁ + MvLaurent.monomial ![0, 0, 1, 0, 0] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 1] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 0] (-(κ₁ * κ₇)) := by rfl

@[simp]
theorem biomd629Constraints_two {K : Type*} [CommRing K] (κ₁ κ₆ κ₇ κ₈ : K) :
    biomd629Constraints κ₁ κ₆ κ₇ κ₈ 2 =
      MvLaurent.monomial ![0, 0, 0, 1, 0] κ₁ + MvLaurent.monomial ![0, 0, 0, 0, 1] κ₁ +
      MvLaurent.monomial ![0, 0, 0, 0, 0] (-(κ₁ * κ₈)) := by rfl

/-- Over an integral domain with `κ₁ ≠ 0`, a torus point `x : Fin 5 → Kˣ` satisfies the three
conservation constraints of `BIOMD0000000629` if and only if `x₁`, `x₂`, and `x₄` are given by
`x₁ = κ₆ - κ₇ + x₃`, `x₂ = κ₇ - x₃ - x₅`, and `x₄ = κ₈ - x₅`. -/
theorem eval_biomd629Constraints_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    {κ₁ κ₆ κ₇ κ₈ : K} (hκ₁ : κ₁ ≠ 0) (x : Fin 5 → Kˣ) :
    (∀ i : Fin 3, MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ i) = 0) ↔
      (x 0 : K) = κ₆ - κ₇ + (x 2 : K) ∧
      (x 1 : K) = κ₇ - (x 2 : K) - (x 4 : K) ∧
      (x 3 : K) = κ₈ - (x 4 : K) := by
  have he0 : MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ 0) =
      κ₁ * ((x 0 : K) + (x 1 : K) + (x 4 : K) - κ₆) := by
    simp [Fin.prod_univ_five]; ring
  have he1 : MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ 1) =
      κ₁ * ((x 1 : K) + (x 2 : K) + (x 4 : K) - κ₇) := by
    simp [Fin.prod_univ_five]; ring
  have he2 : MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ 2) =
      κ₁ * ((x 3 : K) + (x 4 : K) - κ₈) := by
    simp [Fin.prod_univ_five]; ring
  constructor
  · intro hall
    have h0 : (x 0 : K) + (x 1 : K) + (x 4 : K) - κ₆ = 0 :=
      (mul_eq_zero.mp (he0.symm.trans (hall 0))).resolve_left hκ₁
    have h1 : (x 1 : K) + (x 2 : K) + (x 4 : K) - κ₇ = 0 :=
      (mul_eq_zero.mp (he1.symm.trans (hall 1))).resolve_left hκ₁
    have h2 : (x 3 : K) + (x 4 : K) - κ₈ = 0 :=
      (mul_eq_zero.mp (he2.symm.trans (hall 2))).resolve_left hκ₁
    refine ⟨?_, ?_, ?_⟩
    · calc (x 0 : K) = ((x 0 : K) + (x 1 : K) + (x 4 : K) - κ₆) -
          ((x 1 : K) + (x 2 : K) + (x 4 : K) - κ₇) + (κ₆ - κ₇ + (x 2 : K)) := by ring
        _ = κ₆ - κ₇ + (x 2 : K) := by rw [h0, h1]; ring
    · calc (x 1 : K) = ((x 1 : K) + (x 2 : K) + (x 4 : K) - κ₇) +
          (κ₇ - (x 2 : K) - (x 4 : K)) := by ring
        _ = κ₇ - (x 2 : K) - (x 4 : K) := by rw [h1]; ring
    · calc (x 3 : K) = ((x 3 : K) + (x 4 : K) - κ₈) + (κ₈ - (x 4 : K)) := by ring
        _ = κ₈ - (x 4 : K) := by rw [h2]; ring
  · rintro ⟨hx0, hx1, hx3⟩ i
    fin_cases i
    · change MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ 0) = 0; rw [he0, hx0, hx1]; ring
    · change MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ 1) = 0; rw [he1, hx1]; ring
    · change MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ 2) = 0; rw [he2, hx3]; ring

/-- Over an integral domain with `κ₁ ≠ 0`, any two torus solutions of the `BIOMD0000000629`
conservation constraints that agree on `x₃` and `x₅` must coincide on all five coordinates. -/
theorem eval_biomd629Constraints_unique {K : Type*} [CommRing K] [IsDomain K]
    {κ₁ κ₆ κ₇ κ₈ : K} (hκ₁ : κ₁ ≠ 0) {x y : Fin 5 → Kˣ}
    (hx : ∀ i : Fin 3, MvLaurent.eval x (biomd629Constraints κ₁ κ₆ κ₇ κ₈ i) = 0)
    (hy : ∀ i : Fin 3, MvLaurent.eval y (biomd629Constraints κ₁ κ₆ κ₇ κ₈ i) = 0)
    (h2 : x 2 = y 2) (h4 : x 4 = y 4) : x = y := by
  obtain ⟨hx0, hx1, hx3⟩ := (eval_biomd629Constraints_eq_zero_iff hκ₁ x).mp hx
  obtain ⟨hy0, hy1, hy3⟩ := (eval_biomd629Constraints_eq_zero_iff hκ₁ y).mp hy
  funext j
  fin_cases j
  · exact Units.ext (by change (x 0 : K) = (y 0 : K); rw [hx0, hy0, h2])
  · exact Units.ext (by change (x 1 : K) = (y 1 : K); rw [hx1, hy1, h2, h4])
  · exact h2
  · exact Units.ext (by change (x 3 : K) = (y 3 : K); rw [hx3, hy3, h4])
  · exact h4

/-- Together with the three conservation constraints, the full five-equation ODE system of
`BIOMD0000000629` generates the same Laurent ideal as `{f₃, f₅}` together with the constraints. -/
theorem span_biomd629FullSystem_union_constraints_eq {K : Type*} [CommRing K]
    (κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ κ₇ κ₈ : K) :
    Ideal.span (Set.range (biomd629FullSystem κ₂ κ₃ κ₄ κ₅) ∪
        Set.range (biomd629Constraints κ₁ κ₆ κ₇ κ₈)) =
      Ideal.span (Set.range (biomd629System κ₂ κ₃ κ₄ κ₅) ∪
        Set.range (biomd629Constraints κ₁ κ₆ κ₇ κ₈)) := by
  rw [Ideal.span_union, Ideal.span_union, span_range_biomd629FullSystem_eq]

/-- Support enumeration for `biomd629System`. -/
def biomd629Supp : Fin 4 → Fin 5 → ℤ
  | 0 => ![1, 0, 1, 0, 0]
  | 1 => ![0, 1, 0, 0, 0]
  | 2 => ![0, 1, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, 1]

/-- Support enumeration for the perturbation `{x₄ * f₃, f₅}` of `biomd629System`. -/
def biomd629PerturbSupp : Fin 3 → Fin 5 → ℤ
  | 0 => ![1, 0, 1, 1, 0]
  | 1 => ![0, 1, 0, 1, 0]
  | 2 => ![0, 0, 0, 0, 1]

/-- `biomd629Supp` is injective. -/
theorem injective_biomd629Supp : Function.Injective biomd629Supp := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [biomd629Supp]

/-- `biomd629PerturbSupp` is injective. -/
theorem injective_biomd629PerturbSupp : Function.Injective biomd629PerturbSupp := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [biomd629PerturbSupp]

/-- `{x₄ * f₃, f₅}` is an elementary perturbation of `biomd629System`. -/
theorem isPerturbation_biomd629 {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    IsPerturbation (biomd629System κ₂ κ₃ κ₄ κ₅)
      (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1) :=
  ⟨0, 3, 1, by decide, rfl⟩

section Biomd629

variable {K : Type*} [CommRing K] {κ₂ κ₃ κ₄ κ₅ : K}

private lemma systemSupport_biomd629_eq (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) : systemSupport (biomd629System κ₂ κ₃ κ₄ κ₅) =
      {![1, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 1, 0], ![0, 0, 0, 0, 1]} := by
  have heq : systemSupport (biomd629System κ₂ κ₃ κ₄ κ₅) =
      (biomd629System κ₂ κ₃ κ₄ κ₅ 0).coeff.support ∪
      (biomd629System κ₂ κ₃ κ₄ κ₅ 1).coeff.support := by
    ext x
    simp [Fin.exists_fin_two]
  rw [heq,
    show (biomd629System κ₂ κ₃ κ₄ κ₅ 0).coeff.support = {![0, 1, 0, 0, 0], ![1, 0, 1, 0, 0]} from
      support_two_monomial (by decide) (neg_ne_zero.mpr hκ₂) hκ₃,
    show (biomd629System κ₂ κ₃ κ₄ κ₅ 1).coeff.support = {![0, 0, 0, 0, 1], ![0, 1, 0, 1, 0]} from
      support_two_monomial (by decide) hκ₄ (neg_ne_zero.mpr hκ₅)]
  decide

/-- The support of `biomd629System` has cardinality `4`. -/
theorem systemSupport_biomd629_card (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) : (systemSupport (biomd629System κ₂ κ₃ κ₄ κ₅)).card = 4 := by
  rw [systemSupport_biomd629_eq hκ₂ hκ₃ hκ₄ hκ₅]; decide

private lemma systemSupport_perturb_biomd629_eq (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) : systemSupport (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1) =
      {![1, 0, 1, 1, 0], ![0, 1, 0, 1, 0], ![0, 0, 0, 0, 1]} := by
  have heq : systemSupport (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1) =
      (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1 0).coeff.support ∪
      (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1 1).coeff.support := by
    ext x
    simp [Fin.exists_fin_two]
  have hf0 : (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1 0).coeff.support =
      {![0, 1, 0, 1, 0], ![1, 0, 1, 1, 0]} := by
    simp only [perturbSystem_apply_self, biomd629System_zero, mul_add,
      MvLaurent.monomial_mul_monomial, one_mul,
      show (Pi.single (3 : Fin 5) (1 : ℤ) + ![1, 0, 1, 0, 0] : Fin 5 → ℤ) =
        ![1, 0, 1, 1, 0] by decide,
      show (Pi.single (3 : Fin 5) (1 : ℤ) + ![0, 1, 0, 0, 0] : Fin 5 → ℤ) =
        ![0, 1, 0, 1, 0] by decide]
    exact support_two_monomial (by decide) (neg_ne_zero.mpr hκ₂) hκ₃
  have hf1 : (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1 1).coeff.support =
      {![0, 0, 0, 0, 1], ![0, 1, 0, 1, 0]} := by
    rw [perturbSystem_apply_of_ne _ (by decide : (1 : Fin 2) ≠ 0), biomd629System_one]
    exact support_two_monomial (by decide) hκ₄ (neg_ne_zero.mpr hκ₅)
  rw [heq, hf0, hf1]; decide

/-- The perturbed support `{x₄ * f₃, f₅}` in `BIOMD0000000629` has cardinality `3`. -/
theorem systemSupport_perturb_biomd629_card (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) :
    (systemSupport (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1)).card = 3 := by
  rw [systemSupport_perturb_biomd629_eq hκ₂ hκ₃ hκ₄ hκ₅]; decide

/-- `biomd629Supp` enumerates `systemSupport (biomd629System κ₂ κ₃ κ₄ κ₅)`. -/
theorem range_biomd629Supp (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0) (hκ₅ : κ₅ ≠ 0) :
    Set.range biomd629Supp = (systemSupport (biomd629System κ₂ κ₃ κ₄ κ₅) : Set (Fin 5 → ℤ)) := by
  rw [systemSupport_biomd629_eq hκ₂ hκ₃ hκ₄ hκ₅]
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, biomd629Supp]
  tauto

/-- `biomd629PerturbSupp` enumerates `systemSupport` of `{x₄ * f₃, f₅}`. -/
theorem range_biomd629PerturbSupp (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0) (hκ₅ : κ₅ ≠ 0) :
    Set.range biomd629PerturbSupp =
      (systemSupport (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1) : Set (Fin 5 → ℤ)) := by
  rw [systemSupport_perturb_biomd629_eq hκ₂ hκ₃ hκ₄ hκ₅]
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, biomd629PerturbSupp]
  tauto

/-- The perturbation `{x₄ * f₃, f₅}` of `BIOMD0000000629` strictly improves the score `S`. -/
theorem scoreS_biomd629_lt_perturb (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0) (hκ₅ : κ₅ ≠ 0)
    {m m' : ℕ} {S : Fin m → Fin 5 → ℤ} {S' : Fin m' → Fin 5 → ℤ} (hS : Function.Injective S)
    (hcov : Set.range S = (systemSupport (biomd629System κ₂ κ₃ κ₄ κ₅) : Set (Fin 5 → ℤ)))
    (hS' : Function.Injective S')
    (hcov' : Set.range S' =
      (systemSupport (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1) : Set (Fin 5 → ℤ))) :
    scoreS (macaulayMatrix S (biomd629System κ₂ κ₃ κ₄ κ₅)) <
      scoreS (macaulayMatrix S' (perturbSystem (biomd629System κ₂ κ₃ κ₄ κ₅) 0 3 1)) := by
  rw [scoreS_macaulayMatrix_of_support_card hS hcov,
    scoreS_macaulayMatrix_of_support_card hS' hcov',
    systemSupport_biomd629_card hκ₂ hκ₃ hκ₄ hκ₅,
    systemSupport_perturb_biomd629_card hκ₂ hκ₃ hκ₄ hκ₅]
  decide

end Biomd629

/-- Necessary ODE polynomials `{f₂, f₃, f₄, f₅}` of `BIOMD0000000405` in 5 variables. -/
noncomputable def biomd405System {K : Type*} [CommRing K] (κ₂ κ₃ κ₄ κ₅ : K) :
    Fin 4 → MvLaurent 5 K
  | 0 => MvLaurent.monomial ![0, 1, 0, 0, 1] (-κ₄) + MvLaurent.monomial ![0, 1, 0, 0, 0] (-κ₅) +
      MvLaurent.monomial ![0, 0, 0, 0, 0] κ₂
  | 1 => MvLaurent.monomial ![1, 0, 0, 0, 1] κ₄ + MvLaurent.monomial ![0, 0, 1, 0, 0] (-κ₃)
  | 2 => MvLaurent.monomial ![0, 1, 0, 0, 1] κ₄ + MvLaurent.monomial ![0, 0, 0, 1, 0] (-κ₃)
  | 3 => MvLaurent.monomial ![1, 0, 0, 0, 1] (-κ₄) + MvLaurent.monomial ![0, 1, 0, 0, 1] (-κ₄) +
      MvLaurent.monomial ![0, 0, 1, 0, 0] κ₃ + MvLaurent.monomial ![0, 0, 0, 1, 0] κ₃

/-- Support enumeration for `biomd405System`. -/
def biomd405Supp : Fin 6 → Fin 5 → ℤ
  | 0 => ![0, 1, 0, 0, 1]
  | 1 => ![0, 1, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 0]
  | 3 => ![1, 0, 0, 0, 1]
  | 4 => ![0, 0, 1, 0, 0]
  | 5 => ![0, 0, 0, 1, 0]

/-- `biomd405Supp` is injective. -/
theorem injective_biomd405Supp : Function.Injective biomd405Supp := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [biomd405Supp]

section Biomd405

variable {K : Type*} [CommRing K] {κ₂ κ₃ κ₄ κ₅ : K}

private lemma systemSupport_fin_four (F : Fin 4 → MvLaurent 5 K) :
    systemSupport F = (F 0).coeff.support ∪ ((F 1).coeff.support ∪
      (F 2).coeff.support ∪ (F 3).coeff.support) := by
  ext x
  simp only [mem_systemSupport, mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, ?_⟩
  rintro (h | ((h | h) | h))
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

private lemma biomd405_tail_support (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0) :
    (biomd405System κ₂ κ₃ κ₄ κ₅ 1).coeff.support ∪
      (biomd405System κ₂ κ₃ κ₄ κ₅ 2).coeff.support ∪
      (biomd405System κ₂ κ₃ κ₄ κ₅ 3).coeff.support =
      {![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]} := by
  rw [show (biomd405System κ₂ κ₃ κ₄ κ₅ 1).coeff.support = {![0, 0, 1, 0, 0], ![1, 0, 0, 0, 1]} from
      support_two_monomial (by decide) hκ₄ (neg_ne_zero.mpr hκ₃),
    show (biomd405System κ₂ κ₃ κ₄ κ₅ 2).coeff.support = {![0, 0, 0, 1, 0], ![0, 1, 0, 0, 1]} from
      support_two_monomial (by decide) hκ₄ (neg_ne_zero.mpr hκ₃),
    show (biomd405System κ₂ κ₃ κ₄ κ₅ 3).coeff.support =
        {![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 1], ![1, 0, 0, 0, 1]} from
      support_four_monomial (by decide) (by decide) (by decide)
        (neg_ne_zero.mpr hκ₄) (neg_ne_zero.mpr hκ₄) hκ₃ hκ₃]
  decide

private lemma systemSupport_biomd405_eq (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) : systemSupport (biomd405System κ₂ κ₃ κ₄ κ₅) =
      {![0, 1, 0, 0, 1], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 0],
       ![1, 0, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]} := by
  rw [systemSupport_fin_four, biomd405_tail_support hκ₃ hκ₄,
    show (biomd405System κ₂ κ₃ κ₄ κ₅ 0).coeff.support =
      {![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 0, 1]} from
      support_three_monomial (by decide) (by decide)
        (neg_ne_zero.mpr hκ₄) (neg_ne_zero.mpr hκ₅) hκ₂]
  decide

/-- The support of `biomd405System` has cardinality `6`. -/
theorem systemSupport_biomd405_card (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) : (systemSupport (biomd405System κ₂ κ₃ κ₄ κ₅)).card = 6 := by
  rw [systemSupport_biomd405_eq hκ₂ hκ₃ hκ₄ hκ₅]; decide

/-- `biomd405Supp` enumerates `systemSupport (biomd405System κ₂ κ₃ κ₄ κ₅)`. -/
theorem range_biomd405Supp (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0) (hκ₅ : κ₅ ≠ 0) :
    Set.range biomd405Supp = (systemSupport (biomd405System κ₂ κ₃ κ₄ κ₅) : Set (Fin 5 → ℤ)) := by
  rw [systemSupport_biomd405_eq hκ₂ hκ₃ hκ₄ hκ₅]
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, biomd405Supp]
  tauto

/-- Multiplying `f₂` of `BIOMD0000000405` by `x₃`, `x₄`, or `x₅` preserves support size `6`. -/
theorem systemSupport_perturb_biomd405_card (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0)
    (hκ₅ : κ₅ ≠ 0) {j : Fin 5} (hj : j ∈ ({2, 3, 4} : Finset (Fin 5))) :
    (systemSupport (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1)).card = 6 := by
  have htail :
      (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1 1).coeff.support ∪
      (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1 2).coeff.support ∪
      (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1 3).coeff.support =
      {![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]} := by
    simpa [perturbSystem] using biomd405_tail_support (κ₂ := κ₂) (κ₅ := κ₅) hκ₃ hκ₄
  have hf0 : (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1 0).coeff.support =
      {Pi.single j (1 : ℤ) + ![0, 0, 0, 0, 0], Pi.single j (1 : ℤ) + ![0, 1, 0, 0, 0],
        Pi.single j (1 : ℤ) + ![0, 1, 0, 0, 1]} := by
    simp only [perturbSystem_apply_self, biomd405System, mul_add,
      MvLaurent.monomial_mul_monomial, one_mul]
    exact support_three_monomial
      (by simp only [Finset.mem_singleton]; exact fun h ↦ absurd (add_left_cancel h) (by decide))
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨fun h ↦ absurd (add_left_cancel h) (by decide),
         fun h ↦ absurd (add_left_cancel h) (by decide)⟩)
      (neg_ne_zero.mpr hκ₄) (neg_ne_zero.mpr hκ₅) hκ₂
  rw [systemSupport_fin_four, htail, hf0]
  fin_cases hj <;> decide

/-- Multiplying `f₂` of `BIOMD0000000405` by `x₃`, `x₄`, or `x₅` preserves `scoreS`. -/
theorem scoreS_perturb_biomd405_eq (hκ₂ : κ₂ ≠ 0) (hκ₃ : κ₃ ≠ 0) (hκ₄ : κ₄ ≠ 0) (hκ₅ : κ₅ ≠ 0)
    {j : Fin 5} (hj : j ∈ ({2, 3, 4} : Finset (Fin 5)))
    {m m' : ℕ} {S : Fin m → Fin 5 → ℤ} {S' : Fin m' → Fin 5 → ℤ} (hS : Function.Injective S)
    (hcov : Set.range S = (systemSupport (biomd405System κ₂ κ₃ κ₄ κ₅) : Set (Fin 5 → ℤ)))
    (hS' : Function.Injective S')
    (hcov' : Set.range S' =
      (systemSupport (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1) : Set (Fin 5 → ℤ))) :
    scoreS (macaulayMatrix S' (perturbSystem (biomd405System κ₂ κ₃ κ₄ κ₅) 0 j 1)) =
      scoreS (macaulayMatrix S (biomd405System κ₂ κ₃ κ₄ κ₅)) := by
  rw [scoreS_macaulayMatrix_of_support_card hS' hcov',
    scoreS_macaulayMatrix_of_support_card hS hcov,
    systemSupport_perturb_biomd405_card hκ₂ hκ₃ hκ₄ hκ₅ hj,
    systemSupport_biomd405_card hκ₂ hκ₃ hκ₄ hκ₅]

end Biomd405

end Papers.arxiv_2501_00156
