module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral Hyperplane Arrangements Modulo `q` and Deletion-Restriction

Formalizes integral affine hyperplanes modulo overall sign `±1`, their rational affine loci and
parallelism relation, their mod-`q` reductions over `ZMod q`, mod-`q` complements and flat
restrictions, and the mod-`q` deletion-restriction identities from Section 1 and Section 3 of
Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi Ono,
*Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type D*
(`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.IntegralHyperplane`: integral affine hyperplane equation
  `(α, b) ∈ Dual ℤ (Fin m → ℤ) × ℤ` modulo overall sign `±1`.
- `Papers.arxiv_2509_02043.IntegralHyperplane.ratHyperplane`, `direction`, `IsParallel`:
  rational affine locus in `Fin m → ℚ`, direction subspace, and strict affine parallelism.
- `Papers.arxiv_2509_02043.modHyperplaneSet`, `modComplementSet`, `modRestrictionSet`,
  `modHypRestrictionSet`, `charQuasiPoly`, `resCharQuasiPoly`, `flatResCharQuasiPoly`:
  mod-`q` reductions over `ZMod q` and complement/restriction cardinalities.
- `Papers.arxiv_2509_02043.charQuasiPoly_erase_eq_add_resCharQuasiPoly`,
  `charQuasiPoly_eq_sub_resCharQuasiPoly`, `charQuasiPoly_sdiff_pair_eq_add`,
  `resCharQuasiPoly_eq_insert_add_flatRes`: mod-`q` deletion-restriction formulas.

## Source correspondence

- `main.tex` lines 80–95: mod-`q` hyperplane `H[q]`, complement
  `M(A_q)`, and characteristic quasi-polynomial `|M(A_q)|`.
- `main.tex` lines 175–180 and lines
  1322–1324, 1493–1495, 1730–1734: deletion-restriction formulas.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset Module

/-! ### 1. Integral affine hyperplanes up to overall sign -/

private def signOrbitRel (m : ℕ) (p q : Dual ℤ (Fin m → ℤ) × ℤ) : Prop :=
  p = q ∨ p = -q

private lemma signOrbitRel_refl (m : ℕ) (p : Dual ℤ (Fin m → ℤ) × ℤ) :
    signOrbitRel m p p := Or.inl rfl

private lemma signOrbitRel_symm {m : ℕ} {p q : Dual ℤ (Fin m → ℤ) × ℤ}
    (h : signOrbitRel m p q) : signOrbitRel m q p := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg q).symm

private lemma signOrbitRel_trans {m : ℕ} {p q r : Dual ℤ (Fin m → ℤ) × ℤ}
    (hpq : signOrbitRel m p q) (hqr : signOrbitRel m q r) : signOrbitRel m p r := by
  rcases hpq with rfl | rfl <;> rcases hqr with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg r)

private def integralHyperplaneSetoid (m : ℕ) : Setoid (Dual ℤ (Fin m → ℤ) × ℤ) where
  r := signOrbitRel m
  iseqv := ⟨signOrbitRel_refl m, signOrbitRel_symm, signOrbitRel_trans⟩

/-- An integral affine hyperplane equation `(α, b)` on `Fin m → ℤ` modulo overall sign `±1`,
retaining integer multiplicities (distinguishing e.g. `2 x_i = 0` from `x_i = 0` modulo even `q`)
while identifying `(α, b)` with `(-α, -b)`. -/
def IntegralHyperplane (m : ℕ) : Type :=
  Quotient (integralHyperplaneSetoid m)

/-- Constructs an `IntegralHyperplane m` from a `ℤ`-linear form `α` on `Fin m → ℤ` and constant
term `b : ℤ`. -/
def mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ) : IntegralHyperplane m :=
  Quotient.mk (integralHyperplaneSetoid m) (α, b)

/-- Equality criterion for two `mkHyperplane` representatives. -/
@[simp] theorem mkHyperplane_eq_iff {m : ℕ} {α₁ α₂ : Dual ℤ (Fin m → ℤ)} {b₁ b₂ : ℤ} :
    mkHyperplane α₁ b₁ = mkHyperplane α₂ b₂ ↔
      (α₁ = α₂ ∧ b₁ = b₂) ∨ (α₁ = -α₂ ∧ b₁ = -b₂) := by
  change Quotient.mk (integralHyperplaneSetoid m) (α₁, b₁) =
    Quotient.mk (integralHyperplaneSetoid m) (α₂, b₂) ↔ _
  rw [Quotient.eq]
  change (α₁, b₁) = (α₂, b₂) ∨ (α₁, b₁) = -(α₂, b₂) ↔ _
  simp [Prod.ext_iff]

@[simp] theorem mkHyperplane_neg {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ) :
    mkHyperplane (-α) (-b) = mkHyperplane α b :=
  mkHyperplane_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- Induction principle for `IntegralHyperplane m`. -/
theorem IntegralHyperplane.ind {m : ℕ} {P : IntegralHyperplane m → Prop}
    (h : ∀ (α : Dual ℤ (Fin m → ℤ)) (b : ℤ), P (mkHyperplane α b))
    (H : IntegralHyperplane m) : P H :=
  Quotient.ind (fun p ↦ h p.1 p.2) H

/-- Predicate that an integral affine hyperplane equation has a nonzero linear functional. -/
def IntegralHyperplane.IsNonzeroLinear {m : ℕ} (H : IntegralHyperplane m) : Prop :=
  Quotient.liftOn H (fun p ↦ p.1 ≠ 0) fun p q hpq ↦ propext <| by
    rcases hpq with rfl | rfl
    · rfl
    · exact neg_ne_zero

@[simp] theorem isNonzeroLinear_mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ) :
    (mkHyperplane α b).IsNonzeroLinear ↔ α ≠ 0 := by rfl

/-- Rational affine locus `{x ∈ ℚ^m | ∑_r α(e_r) x_r = b}` of an `IntegralHyperplane m`. -/
def IntegralHyperplane.ratHyperplane {m : ℕ} (H : IntegralHyperplane m) : Set (Fin m → ℚ) :=
  Quotient.liftOn H
    (fun p ↦ {x : Fin m → ℚ | (∑ r : Fin m, (p.1 (Pi.single r 1) : ℚ) * x r) = (p.2 : ℚ)})
    fun p q hpq ↦ by
      rcases hpq with rfl | rfl
      · rfl
      · ext x
        simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, LinearMap.neg_apply, Int.cast_neg,
          neg_mul, Finset.sum_neg_distrib, neg_inj]

@[simp] theorem mem_ratHyperplane_mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ)
    (x : Fin m → ℚ) :
    x ∈ (mkHyperplane α b).ratHyperplane ↔
      (∑ r : Fin m, (α (Pi.single r 1) : ℚ) * x r) = (b : ℚ) := by rfl

/-- Rational direction subspace `{v ∈ ℚ^m | ∑_r α(e_r) v_r = 0}` of an `IntegralHyperplane m`. -/
def IntegralHyperplane.direction {m : ℕ} (H : IntegralHyperplane m) :
    Submodule ℚ (Fin m → ℚ) :=
  Quotient.liftOn H
    (fun p ↦ LinearMap.ker
      (∑ r : Fin m, (p.1 (Pi.single r 1) : ℚ) •
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin m ↦ ℚ) r))
    fun p q hpq ↦ by
      rcases hpq with rfl | rfl
      · rfl
      · ext v
        simp only [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul, Prod.fst_neg, LinearMap.neg_apply, Int.cast_neg,
          neg_mul, Finset.sum_neg_distrib, neg_eq_zero]

@[simp] theorem mem_direction_mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ)
    (v : Fin m → ℚ) :
    v ∈ (mkHyperplane α b).direction ↔
      (∑ r : Fin m, (α (Pi.single r 1) : ℚ) * v r) = 0 := by
  change v ∈ LinearMap.ker _ ↔ _
  simp [LinearMap.mem_ker]

/-- Two integral hyperplanes `H, H'` are *parallel* (`IsParallel H H'`) if both have nonzero
linear parts, share the same rational direction subspace, and have disjoint rational loci. -/
def IntegralHyperplane.IsParallel {m : ℕ} (H H' : IntegralHyperplane m) : Prop :=
  H.IsNonzeroLinear ∧ H'.IsNonzeroLinear ∧
    H.direction = H'.direction ∧ Disjoint H.ratHyperplane H'.ratHyperplane

/-- Unfolding lemma for `IntegralHyperplane.IsParallel`. -/
theorem IntegralHyperplane.isParallel_def {m : ℕ} (H H' : IntegralHyperplane m) :
    H.IsParallel H' ↔ H.IsNonzeroLinear ∧ H'.IsNonzeroLinear ∧
      H.direction = H'.direction ∧ Disjoint H.ratHyperplane H'.ratHyperplane := by rfl

/-- Symmetry of `IntegralHyperplane.IsParallel`. -/
theorem IntegralHyperplane.IsParallel.symm {m : ℕ} {H H' : IntegralHyperplane m}
    (h : H.IsParallel H') : H'.IsParallel H :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

private lemma exists_single_ne_zero_of_ne_zero {m : ℕ} {α : Dual ℤ (Fin m → ℤ)} (hα : α ≠ 0) :
    ∃ r : Fin m, α (Pi.single r 1) ≠ 0 := by
  by_contra h0
  push Not at h0
  apply hα
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ r : Fin m, x r • Pi.single r (1 : ℤ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [map_smul, h0 r, smul_zero]

/-- Every integral hyperplane with nonzero linear functional has a nonempty rational locus. -/
theorem IntegralHyperplane.ratHyperplane_nonempty {m : ℕ} {H : IntegralHyperplane m}
    (hH : H.IsNonzeroLinear) : H.ratHyperplane.Nonempty := by
  induction H using IntegralHyperplane.ind with
  | h α b =>
    obtain ⟨r₀, hr₀⟩ := exists_single_ne_zero_of_ne_zero
      ((isNonzeroLinear_mkHyperplane α b).mp hH)
    have hq : (α (Pi.single r₀ 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr₀
    refine ⟨Pi.single r₀ ((b : ℚ) / (α (Pi.single r₀ 1) : ℚ)), ?_⟩
    rw [mem_ratHyperplane_mkHyperplane, Finset.sum_eq_single r₀]
    · simp [Pi.single_eq_same, mul_div_cancel₀ _ hq]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact (h (Finset.mem_univ r₀)).elim

/-- Parallel integral hyperplanes are distinct. -/
theorem IntegralHyperplane.IsParallel.ne {m : ℕ} {H H' : IntegralHyperplane m}
    (h : H.IsParallel H') : H ≠ H' := by
  rintro rfl
  obtain ⟨x, hx⟩ := H.ratHyperplane_nonempty h.1
  exact Set.disjoint_left.mp h.2.2.2 hx hx

/-- Linear-algebraic criterion for rational hyperplane inclusion: if `α₁ ≠ 0`, then
`ratHyperplane (mkHyperplane α₁ b₁) ⊆ ratHyperplane (mkHyperplane α₂ b₂)` iff `(α₂, b₂)` is a
rational scalar multiple of `(α₁, b₁)`. -/
theorem ratHyperplane_subset_iff_exists_rat {m : ℕ} {α₁ α₂ : Dual ℤ (Fin m → ℤ)}
    (hα₁ : α₁ ≠ 0) {b₁ b₂ : ℤ} :
    (mkHyperplane α₁ b₁).ratHyperplane ⊆ (mkHyperplane α₂ b₂).ratHyperplane ↔
      ∃ c : ℚ, (∀ r : Fin m, (α₂ (Pi.single r 1) : ℚ) = c * (α₁ (Pi.single r 1) : ℚ)) ∧
        (b₂ : ℚ) = c * (b₁ : ℚ) := by
  constructor
  · intro hsub
    obtain ⟨r₀, hr₀⟩ := exists_single_ne_zero_of_ne_zero hα₁
    set a₀ : ℚ := (α₁ (Pi.single r₀ 1) : ℚ)
    have ha₀ : a₀ ≠ 0 := Int.cast_ne_zero.mpr hr₀
    set x₀ : Fin m → ℚ := Pi.single r₀ ((b₁ : ℚ) / a₀)
    have hx₀₁ : x₀ ∈ (mkHyperplane α₁ b₁).ratHyperplane := by
      rw [mem_ratHyperplane_mkHyperplane, Finset.sum_eq_single r₀]
      · simp [x₀, a₀, Pi.single_eq_same, mul_div_cancel₀ _ ha₀]
      · intro r _ hr; simp [x₀, Pi.single_eq_of_ne hr]
      · intro h; exact (h (Finset.mem_univ r₀)).elim
    have hx₀₂ : (α₂ (Pi.single r₀ 1) : ℚ) * ((b₁ : ℚ) / a₀) = (b₂ : ℚ) := by
      have h := (mem_ratHyperplane_mkHyperplane α₂ b₂ x₀).mp (hsub hx₀₁)
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [x₀, Pi.single_eq_of_ne hr])
        (fun h' ↦ (h' (Finset.mem_univ r₀)).elim)] at h
      simpa [x₀] using h
    refine ⟨(α₂ (Pi.single r₀ 1) : ℚ) / a₀, fun r ↦ ?_, ?_⟩
    · by_cases hrr₀ : r = r₀
      · subst hrr₀; exact (div_mul_cancel₀ _ ha₀).symm
      · let v : Fin m → ℚ :=
          Pi.single r 1 - Pi.single r₀ ((α₁ (Pi.single r 1) : ℚ) / a₀)
        have hxv₁ : x₀ + v ∈ (mkHyperplane α₁ b₁).ratHyperplane := by
          rw [mem_ratHyperplane_mkHyperplane]
          have hv0 : ∑ s : Fin m, (α₁ (Pi.single s 1) : ℚ) * v s = 0 := by
            simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
              (fun h' ↦ (h' (Finset.mem_univ r)).elim),
              Finset.sum_eq_single r₀ (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
              (fun h' ↦ (h' (Finset.mem_univ r₀)).elim)]
            simp [Pi.single_eq_same, a₀, mul_div_cancel₀ _ ha₀]
          have hx₁ := (mem_ratHyperplane_mkHyperplane α₁ b₁ x₀).mp hx₀₁
          simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx₁, hv0]
        have hxv₂ := (mem_ratHyperplane_mkHyperplane α₂ b₂ (x₀ + v)).mp (hsub hxv₁)
        have hx₂ := (mem_ratHyperplane_mkHyperplane α₂ b₂ x₀).mp (hsub hx₀₁)
        have hv₂ : ∑ s : Fin m, (α₂ (Pi.single s 1) : ℚ) * v s = 0 := by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx₂] at hxv₂
          linarith
        simp only [v, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hv₂
        rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
          (fun h' ↦ (h' (Finset.mem_univ r)).elim),
          Finset.sum_eq_single r₀ (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
          (fun h' ↦ (h' (Finset.mem_univ r₀)).elim),
          Pi.single_eq_same, Pi.single_eq_same, mul_one, sub_eq_zero] at hv₂
        rw [hv₂]; ring
    · rw [← hx₀₂]; ring
  · rintro ⟨c, hα, hb⟩ x hx
    rw [mem_ratHyperplane_mkHyperplane] at hx ⊢
    calc ∑ r : Fin m, (α₂ (Pi.single r 1) : ℚ) * x r
        = ∑ r : Fin m, c * ((α₁ (Pi.single r 1) : ℚ) * x r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hα r, mul_assoc]
      _ = c * ∑ r : Fin m, (α₁ (Pi.single r 1) : ℚ) * x r := (Finset.mul_sum ..).symm
      _ = (b₂ : ℚ) := by rw [hx, hb]

/-- Linear-algebraic criterion for equality of rational direction subspaces. -/
theorem direction_eq_iff_exists_rat {m : ℕ} {α₁ α₂ : Dual ℤ (Fin m → ℤ)}
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {b₁ b₂ : ℤ} :
    (mkHyperplane α₁ b₁).direction = (mkHyperplane α₂ b₂).direction ↔
      ∃ c : ℚ, c ≠ 0 ∧ ∀ r : Fin m, (α₂ (Pi.single r 1) : ℚ) = c * (α₁ (Pi.single r 1) : ℚ) := by
  have hdir : ∀ (α : Dual ℤ (Fin m → ℤ)) (b : ℤ),
      (↑(mkHyperplane α b).direction : Set (Fin m → ℚ)) = (mkHyperplane α 0).ratHyperplane := by
    intro α b; ext v; simp
  constructor
  · intro heq
    have hsub : (mkHyperplane α₁ 0).ratHyperplane ⊆ (mkHyperplane α₂ 0).ratHyperplane := by
      rw [← hdir α₁ b₁, ← hdir α₂ b₂, heq]
    obtain ⟨c, hc, -⟩ := (ratHyperplane_subset_iff_exists_rat hα₁).mp hsub
    refine ⟨c, ?_, hc⟩
    rintro rfl
    obtain ⟨r₀, hr₀⟩ := exists_single_ne_zero_of_ne_zero hα₂
    have hr₀q : (α₂ (Pi.single r₀ 1) : ℚ) = 0 := by simpa using hc r₀
    exact Int.cast_ne_zero.mpr hr₀ hr₀q
  · rintro ⟨c, hc0, hc⟩
    ext v
    rw [mem_direction_mkHyperplane, mem_direction_mkHyperplane]
    have hsum : ∑ r : Fin m, (α₂ (Pi.single r 1) : ℚ) * v r =
        c * ∑ r : Fin m, (α₁ (Pi.single r 1) : ℚ) * v r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hc r, mul_assoc]
    rw [hsum, mul_eq_zero, or_iff_right hc0]

/-- If `H₁` and `H₂` have nonzero linear functionals and `H₁.ratHyperplane ⊆ H₂.ratHyperplane`,
then `H₁.direction = H₂.direction`. -/
theorem direction_eq_of_ratHyperplane_subset {m : ℕ} {H₁ H₂ : IntegralHyperplane m}
    (h₁ : H₁.IsNonzeroLinear) (h₂ : H₂.IsNonzeroLinear)
    (hsub : H₁.ratHyperplane ⊆ H₂.ratHyperplane) : H₁.direction = H₂.direction := by
  induction H₁ using IntegralHyperplane.ind with
  | h α₁ b₁ =>
    induction H₂ using IntegralHyperplane.ind with
    | h α₂ b₂ =>
      have hα₁ : α₁ ≠ 0 := (isNonzeroLinear_mkHyperplane α₁ b₁).mp h₁
      have hα₂ : α₂ ≠ 0 := (isNonzeroLinear_mkHyperplane α₂ b₂).mp h₂
      obtain ⟨c, hc, -⟩ := (ratHyperplane_subset_iff_exists_rat hα₁).mp hsub
      refine (direction_eq_iff_exists_rat hα₁ hα₂).mpr ⟨c, ?_, hc⟩
      rintro rfl
      obtain ⟨r₀, hr₀⟩ := exists_single_ne_zero_of_ne_zero hα₂
      have hr₀q : (α₂ (Pi.single r₀ 1) : ℚ) = 0 := by simpa using hc r₀
      exact Int.cast_ne_zero.mpr hr₀ hr₀q

/-! ### 2. Reduction modulo `q`, complements, restrictions, and deletion-restriction -/

/-- Mod-`q` hyperplane locus `H[q] = {x ∈ (ZMod q)^m | ∑_r [α(e_r)]_q x_r = [b]_q}`. -/
def modHyperplaneSet {m : ℕ} (H : IntegralHyperplane m) (q : ℕ) : Set (Fin m → ZMod q) :=
  Quotient.liftOn H
    (fun p ↦ {x : Fin m → ZMod q |
      (∑ r : Fin m, (p.1 (Pi.single r 1) : ZMod q) * x r) = (p.2 : ZMod q)})
    fun p p' hpq ↦ by
      rcases hpq with rfl | rfl
      · rfl
      · ext x
        simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, LinearMap.neg_apply, Int.cast_neg,
          neg_mul, Finset.sum_neg_distrib, neg_inj]

@[simp] theorem mem_modHyperplaneSet_mkHyperplane {m : ℕ} (α : Dual ℤ (Fin m → ℤ)) (b : ℤ)
    (q : ℕ) (x : Fin m → ZMod q) :
    x ∈ modHyperplaneSet (mkHyperplane α b) q ↔
      (∑ r : Fin m, (α (Pi.single r 1) : ZMod q) * x r) = (b : ZMod q) := by rfl

/-- Mod-`q` complement `M(A_q) = (ZMod q)^m \ ⋃_{H ∈ A} H[q]` of an integral arrangement `A`. -/
def modComplementSet {m : ℕ} (A : Finset (IntegralHyperplane m)) (q : ℕ) :
    Set (Fin m → ZMod q) :=
  {x : Fin m → ZMod q | ∀ H ∈ A, x ∉ modHyperplaneSet H q}

@[simp] theorem mem_modComplementSet_iff {m : ℕ} {A : Finset (IntegralHyperplane m)} {q : ℕ}
    {x : Fin m → ZMod q} :
    x ∈ modComplementSet A q ↔ ∀ H ∈ A, x ∉ modHyperplaneSet H q := by rfl

/-- Set-complement formulation `M(A_q) = (⋃_{H ∈ A} H[q])ᶜ`. -/
theorem modComplementSet_eq_compl_biUnion {m : ℕ} (A : Finset (IntegralHyperplane m)) (q : ℕ) :
    modComplementSet A q = (⋃ H ∈ A, modHyperplaneSet H q)ᶜ := by
  ext x; simp

/-- Mod-`q` complement `M((A^S)_q)` of the restriction of `A` to the flat cut out by `S`,
consisting of points in `⋂_{H ∈ S} H[q]` avoiding `H'[q]` for every `H' ∈ A` whose rational
hyperplane does not contain `⋂_{H ∈ S} H.ratHyperplane`. -/
def modRestrictionSet {m : ℕ} (A S : Finset (IntegralHyperplane m)) (q : ℕ) :
    Set (Fin m → ZMod q) :=
  {x : Fin m → ZMod q | (∀ H ∈ S, x ∈ modHyperplaneSet H q) ∧
    ∀ H' ∈ A, ¬ (⋂ H ∈ S, H.ratHyperplane ⊆ H'.ratHyperplane) → x ∉ modHyperplaneSet H' q}

@[simp] theorem mem_modRestrictionSet_iff {m : ℕ} {A S : Finset (IntegralHyperplane m)} {q : ℕ}
    {x : Fin m → ZMod q} :
    x ∈ modRestrictionSet A S q ↔ (∀ H ∈ S, x ∈ modHyperplaneSet H q) ∧
      ∀ H' ∈ A, ¬ (⋂ H ∈ S, H.ratHyperplane ⊆ H'.ratHyperplane) →
        x ∉ modHyperplaneSet H' q := by rfl

/-- Mod-`q` complement `M((A^H)_q)` of the restriction of `A` to a single hyperplane `H`. -/
def modHypRestrictionSet {m : ℕ} (A : Finset (IntegralHyperplane m)) (H : IntegralHyperplane m)
    (q : ℕ) : Set (Fin m → ZMod q) :=
  modRestrictionSet A {H} q

/-- Unfolding lemma for `modHypRestrictionSet`. -/
theorem modHypRestrictionSet_def {m : ℕ} (A : Finset (IntegralHyperplane m))
    (H : IntegralHyperplane m) (q : ℕ) :
    modHypRestrictionSet A H q = modRestrictionSet A {H} q := by rfl

@[simp] theorem mem_modHypRestrictionSet_iff {m : ℕ} {A : Finset (IntegralHyperplane m)}
    {H : IntegralHyperplane m} {q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet A H q ↔ x ∈ modHyperplaneSet H q ∧
      ∀ H' ∈ A, ¬ (H.ratHyperplane ⊆ H'.ratHyperplane) → x ∉ modHyperplaneSet H' q := by
  simp [modHypRestrictionSet_def]

/-- Simplified membership in `modHypRestrictionSet A H q` when no other hyperplane of `A` contains
`H.ratHyperplane`. -/
theorem mem_modHypRestrictionSet_iff_of_irred {m : ℕ} {A : Finset (IntegralHyperplane m)}
    {H : IntegralHyperplane m}
    (hirr : ∀ H' ∈ A, H' ≠ H → ¬ (H.ratHyperplane ⊆ H'.ratHyperplane))
    {q : ℕ} {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet A H q ↔
      x ∈ modHyperplaneSet H q ∧ ∀ H' ∈ A, H' ≠ H → x ∉ modHyperplaneSet H' q := by
  rw [mem_modHypRestrictionSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h H' hH' hne ↦ h H' hH' (hirr H' hH' hne),
    fun h H' hH' hnsub ↦ h H' hH' fun heq ↦ hnsub (heq ▸ Set.Subset.rfl)⟩

/-- Cardinality `|M(A_q)|` of the mod-`q` complement, i.e. the characteristic quasi-polynomial
function of `A` evaluated at `q`. -/
noncomputable def charQuasiPoly {m : ℕ} (A : Finset (IntegralHyperplane m)) (q : ℕ) : ℕ :=
  Nat.card (modComplementSet A q)

/-- Unfolding lemma for `charQuasiPoly`. -/
theorem charQuasiPoly_def {m : ℕ} (A : Finset (IntegralHyperplane m)) (q : ℕ) :
    charQuasiPoly A q = Nat.card (modComplementSet A q) := by rfl

/-- Cardinality `|M((A^H)_q)|` of the mod-`q` complement of the restriction `A^H`. -/
noncomputable def resCharQuasiPoly {m : ℕ} (A : Finset (IntegralHyperplane m))
    (H : IntegralHyperplane m) (q : ℕ) : ℕ :=
  Nat.card (modHypRestrictionSet A H q)

/-- Unfolding lemma for `resCharQuasiPoly`. -/
theorem resCharQuasiPoly_def {m : ℕ} (A : Finset (IntegralHyperplane m))
    (H : IntegralHyperplane m) (q : ℕ) :
    resCharQuasiPoly A H q = Nat.card (modHypRestrictionSet A H q) := by rfl

/-- Cardinality `|M((A^S)_q)|` of the mod-`q` complement of the flat restriction `A^S`. -/
noncomputable def flatResCharQuasiPoly {m : ℕ} (A S : Finset (IntegralHyperplane m)) (q : ℕ) : ℕ :=
  Nat.card (modRestrictionSet A S q)

/-- Unfolding lemma for `flatResCharQuasiPoly`. -/
theorem flatResCharQuasiPoly_def {m : ℕ} (A S : Finset (IntegralHyperplane m)) (q : ℕ) :
    flatResCharQuasiPoly A S q = Nat.card (modRestrictionSet A S q) := by rfl

private lemma natCard_union_disjoint_zmod {m q : ℕ} (hq : 0 < q)
    {s t : Set (Fin m → ZMod q)} (hd : Disjoint s t) :
    Nat.card ↑(s ∪ t) = Nat.card s + Nat.card t := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_union_eq hd

/-- Mod-`q` deletion-restriction identity in additive form: for any `H ∈ A` whose rational
hyperplane is not contained in any other hyperplane of `A`, and any `q > 0`,
`|M((A \ {H})_q)| = |M(A_q)| + |M((A^H)_q)|`. -/
theorem charQuasiPoly_erase_eq_add_resCharQuasiPoly {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {A : Finset (IntegralHyperplane m)} {H : IntegralHyperplane m} (hH : H ∈ A)
    (hirr : ∀ H' ∈ A, H' ≠ H → ¬ (H.ratHyperplane ⊆ H'.ratHyperplane))
    {q : ℕ} (hq : 0 < q) :
    charQuasiPoly (A.erase H) q = charQuasiPoly A q + resCharQuasiPoly A H q := by
  have hunion : modComplementSet (A.erase H) q =
      modComplementSet A q ∪ modHypRestrictionSet A H q := by
    ext x
    rw [mem_modComplementSet_iff, Set.mem_union, mem_modComplementSet_iff,
      mem_modHypRestrictionSet_iff_of_irred hirr]
    constructor
    · intro hx
      by_cases hxH : x ∈ modHyperplaneSet H q
      · exact Or.inr ⟨hxH, fun H' hH' hne ↦ hx H' (Finset.mem_erase.mpr ⟨hne, hH'⟩)⟩
      · exact Or.inl fun H' hH' ↦
          if hne : H' = H then hne ▸ hxH else hx H' (Finset.mem_erase.mpr ⟨hne, hH'⟩)
    · rintro (hx | ⟨_, hx⟩) H' hH'
      · exact hx H' (Finset.erase_subset H A hH')
      · exact hx H' (Finset.erase_subset H A hH') (Finset.ne_of_mem_erase hH')
  have hdisj : Disjoint (modComplementSet A q) (modHypRestrictionSet A H q) :=
    Set.disjoint_left.mpr fun x hxA hxR ↦ hxA H hH (mem_modHypRestrictionSet_iff.mp hxR).1
  rw [charQuasiPoly_def, hunion, natCard_union_disjoint_zmod hq hdisj,
    ← charQuasiPoly_def, ← resCharQuasiPoly_def]

/-- Mod-`q` deletion-restriction formula (`|M(A_q)| = |M((A \ {H})_q)| - |M((A^H)_q)|`). -/
theorem charQuasiPoly_eq_sub_resCharQuasiPoly {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {A : Finset (IntegralHyperplane m)} {H : IntegralHyperplane m} (hH : H ∈ A)
    (hirr : ∀ H' ∈ A, H' ≠ H → ¬ (H.ratHyperplane ⊆ H'.ratHyperplane))
    {q : ℕ} (hq : 0 < q) :
    (charQuasiPoly A q : ℤ) =
      (charQuasiPoly (A.erase H) q : ℤ) - (resCharQuasiPoly A H q : ℤ) := by
  have h := charQuasiPoly_erase_eq_add_resCharQuasiPoly hH hirr hq
  omega

/-- Parallel double-deletion identity: if `H, H' ∈ A` have disjoint mod-`q` loci (hence `H ≠ H'`)
and neither rational hyperplane is contained in another hyperplane of `A`, then
`|M((A \ {H, H'})_q)| = |M(A_q)| + |M((A^H)_q)| + |M((A^{H'})_q)|`. -/
theorem charQuasiPoly_sdiff_pair_eq_add {m q : ℕ} [DecidableEq (IntegralHyperplane m)]
    {A : Finset (IntegralHyperplane m)} {H H' : IntegralHyperplane m}
    (hH : H ∈ A) (hH' : H' ∈ A) (hne : H ≠ H')
    (hdisjMod : Disjoint (modHyperplaneSet H q) (modHyperplaneSet H' q))
    (hirrH : ∀ G ∈ A, G ≠ H → ¬ (H.ratHyperplane ⊆ G.ratHyperplane))
    (hirrH' : ∀ G ∈ A, G ≠ H' → ¬ (H'.ratHyperplane ⊆ G.ratHyperplane))
    (hq : 0 < q) :
    charQuasiPoly (A \ {H, H'}) q =
      charQuasiPoly A q + resCharQuasiPoly A H q + resCharQuasiPoly A H' q := by
  have hsdiff : A \ {H, H'} = (A.erase H).erase H' := by
    ext G; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
  have hH'erase : H' ∈ A.erase H := Finset.mem_erase.mpr ⟨hne.symm, hH'⟩
  have hirrH'erase : ∀ G ∈ A.erase H, G ≠ H' → ¬ (H'.ratHyperplane ⊆ G.ratHyperplane) :=
    fun G hG ↦ hirrH' G (Finset.erase_subset H A hG)
  have hresEq : modHypRestrictionSet (A.erase H) H' q = modHypRestrictionSet A H' q := by
    ext x
    rw [mem_modHypRestrictionSet_iff_of_irred hirrH'erase,
      mem_modHypRestrictionSet_iff_of_irred hirrH']
    refine and_congr_right fun hxH' ↦ ⟨fun hx G hGA hGH' ↦ ?_,
      fun hx G hG hGH' ↦ hx G (Finset.erase_subset H A hG) hGH'⟩
    by_cases hGH : G = H
    · subst hGH; exact Set.disjoint_right.mp hdisjMod hxH'
    · exact hx G (Finset.mem_erase.mpr ⟨hGH, hGA⟩) hGH'
  have hcardEq : resCharQuasiPoly (A.erase H) H' q = resCharQuasiPoly A H' q := by
    rw [resCharQuasiPoly_def, resCharQuasiPoly_def, hresEq]
  rw [hsdiff, charQuasiPoly_erase_eq_add_resCharQuasiPoly hH'erase hirrH'erase hq,
    charQuasiPoly_erase_eq_add_resCharQuasiPoly hH hirrH hq, hcardEq]

/-- Two-step deletion-restriction identity on a restricted hyperplane `H₁`: adding a new hyperplane
`H₂ ∉ A` partitions `M((A^{H₁})_q)` into `M(((A ∪ {H₂})^{H₁})_q)` and
`M(((A ∪ {H₂})^{H₁, H₂})_q)`. -/
theorem resCharQuasiPoly_eq_insert_add_flatRes {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {A : Finset (IntegralHyperplane m)} {H₁ H₂ : IntegralHyperplane m}
    (hH₁ : H₁ ∈ A) (hH₂ : H₂ ∉ A)
    (hirr₁ : ∀ G ∈ insert H₂ A, G ≠ H₁ → ¬ (H₁.ratHyperplane ⊆ G.ratHyperplane))
    (hirr₁₂ : ∀ G ∈ A, G ≠ H₁ → ¬ (H₁.ratHyperplane ∩ H₂.ratHyperplane ⊆ G.ratHyperplane))
    {q : ℕ} (hq : 0 < q) :
    resCharQuasiPoly A H₁ q =
      resCharQuasiPoly (insert H₂ A) H₁ q + flatResCharQuasiPoly (insert H₂ A) {H₁, H₂} q := by
  have hirrA : ∀ G ∈ A, G ≠ H₁ → ¬ (H₁.ratHyperplane ⊆ G.ratHyperplane) :=
    fun G hG ↦ hirr₁ G (Finset.mem_insert_of_mem hG)
  have hne₁₂ : H₂ ≠ H₁ := fun h ↦ hH₂ (h ▸ hH₁)
  have hunion : modHypRestrictionSet A H₁ q =
      modHypRestrictionSet (insert H₂ A) H₁ q ∪ modRestrictionSet (insert H₂ A) {H₁, H₂} q := by
    ext x
    rw [mem_modHypRestrictionSet_iff_of_irred hirrA, Set.mem_union,
      mem_modHypRestrictionSet_iff_of_irred hirr₁, mem_modRestrictionSet_iff]
    constructor
    · rintro ⟨hx₁, hxA⟩
      by_cases hx₂ : x ∈ modHyperplaneSet H₂ q
      · refine Or.inr ⟨fun G hG ↦ ?_, fun G hG hnsub ↦ ?_⟩
        · rcases Finset.mem_insert.mp hG with rfl | hG'
          · exact hx₁
          · rw [Finset.mem_singleton.mp hG']; exact hx₂
        · rcases Finset.mem_insert.mp hG with hGH₂ | hGA
          · subst hGH₂
            exact (hnsub fun y hy ↦ Set.mem_iInter₂.mp hy G (by simp)).elim
          · by_cases hGH₁ : G = H₁
            · subst hGH₁
              exact (hnsub fun y hy ↦ Set.mem_iInter₂.mp hy G (by simp)).elim
            · exact hxA G hGA hGH₁
      · refine Or.inl ⟨hx₁, fun G hG hGH₁ ↦ ?_⟩
        rcases Finset.mem_insert.mp hG with rfl | hGA
        · exact hx₂
        · exact hxA G hGA hGH₁
    · rintro (⟨hx₁, hxIns⟩ | ⟨hxS, hxIns⟩)
      · exact ⟨hx₁, fun G hGA ↦ hxIns G (Finset.mem_insert_of_mem hGA)⟩
      · refine ⟨hxS H₁ (by simp), fun G hGA hGH₁ ↦ hxIns G (Finset.mem_insert_of_mem hGA) ?_⟩
        intro hsub
        apply hirr₁₂ G hGA hGH₁
        intro y hy
        exact hsub (Set.mem_iInter₂.mpr fun H hH ↦ by
          rcases Finset.mem_insert.mp hH with rfl | hH'
          · exact hy.1
          · rw [Finset.mem_singleton.mp hH']; exact hy.2)
  have hdisj : Disjoint (modHypRestrictionSet (insert H₂ A) H₁ q)
      (modRestrictionSet (insert H₂ A) {H₁, H₂} q) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      ((mem_modHypRestrictionSet_iff_of_irred hirr₁).mp hx₁).2 H₂
        (Finset.mem_insert_self H₂ A) hne₁₂
        ((mem_modRestrictionSet_iff.mp hx₂).1 H₂ (by simp))
  rw [resCharQuasiPoly_def, hunion, natCard_union_disjoint_zmod hq hdisj,
    ← resCharQuasiPoly_def, ← flatResCharQuasiPoly_def]

end Papers.arxiv_2509_02043
