module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Cyrusian, Nathan Kaplan,
   "Ordinarization numbers of numerical semigroups", arXiv:2506.10222 (v2),
   https://arxiv.org/abs/2506.10222, DOI: https://doi.org/10.1080/00927872.2026.2615092.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomialDegree
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2506_10222.Factorizations

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Ordinarization Numbers of Numerical Semigroups with Embedding Dimension `2`

This module formalizes the Frobenius number, genus, symmetry, Betti elements, lattice-triangle
ordinarization formula, sharp rational bounds, linear quasi-polynomial structure, explicit small-`a`
formulas, Barlow–Popoviciu formula, and asymptotic ordinarization-to-genus ratio `1 / 4` for
numerical semigroups `⟨a, b⟩` of embedding dimension `2` from Sections 4 and 5 of Sogol Cyrusian
and Nathan Kaplan, *Ordinarization numbers of numerical semigroups* (`arXiv:2506.10222v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.10222».isNumericalSemigroup_closure_pair`,
  `Papers.«arxiv-2506.10222».minimalGenerators_closure_pair`,
  `Papers.«arxiv-2506.10222».embeddingDimension_closure_pair`,
  `Papers.«arxiv-2506.10222».isSymmetricNumerical_closure_pair`,
  `Papers.«arxiv-2506.10222».multiFactorizationElements_closure_pair`,
  `Papers.«arxiv-2506.10222».smallestBettiElement_closure_pair`.
- `Papers.«arxiv-2506.10222».numericalFrobenius_closure_pair`,
  `Papers.«arxiv-2506.10222».numericalFrobenius_of_isNumericalSemigroup_closure_pair`,
  `Papers.«arxiv-2506.10222».numericalGenus_closure_pair`,
  `Papers.«arxiv-2506.10222».two_mul_numericalGenus_of_isNumericalSemigroup_closure_pair`,
  `Papers.«arxiv-2506.10222».numericalGenus_of_isNumericalSemigroup_closure_pair`,
  `Papers.«arxiv-2506.10222».numericalGenus_rat_of_isNumericalSemigroup_closure_pair`.
- `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_pair_eq_triangle`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_pair_eq_sum_floor`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_pair_eq_div_add_sum_range`.
- `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_pair_bounds_of_odd`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_pair_bounds_of_even`.
- `Papers.«arxiv-2506.10222».ordinarizationQuasiPolynomial`,
  `isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial`,
  `isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial_of_odd`,
  `ordinarizationNumber_closure_pair_eq_quasiPolynomial`,
  `exists_quasiPolynomial_ordinarizationNumber_closure_pair`.
- `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_two`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_three`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_four`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_five`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_six`.
- `Papers.«arxiv-2506.10222».ncard_factorizations_closure_pair_eq_barlowPopoviciu`,
  `Papers.«arxiv-2506.10222».ncard_factorizations_closure_pair_eq_barlowPopoviciu_fract`,
  `Papers.«arxiv-2506.10222».ordinarizationNumber_closure_pair_eq_sum_barlowPopoviciu`.
- `Papers.«arxiv-2506.10222».tendsto_ordinarizationNumber_div_genus_closure_pair`,
  `Papers.«arxiv-2506.10222».tendsto_ordinarizationNumber_div_genus_closure_pair_of_strictMono`.

## Source correspondence

Specification file: `arXiv:2506.10222`
`Cyrusian_Kaplan_Ordinarization_Numbers_of_Numerical_Semigroups_arXiv_v2.tex`.

- `\label{FG_2gen}` (lines 560–566): `numericalFrobenius_closure_pair`,
  `numericalFrobenius_of_isNumericalSemigroup_closure_pair`, `numericalGenus_closure_pair`,
  `two_mul_numericalGenus_of_isNumericalSemigroup_closure_pair`,
  `numericalGenus_of_isNumericalSemigroup_closure_pair`,
  `numericalGenus_rat_of_isNumericalSemigroup_closure_pair`.
- `\label{cor:count_int_triangle}` (lines 599–604):
  `ordinarizationNumber_closure_pair_eq_triangle`.
- `\label{2genO}` (lines 607–617): `ordinarizationNumber_closure_pair_eq_sum_floor`,
  `ordinarizationNumber_closure_pair_eq_div_add_sum_range`.
- `\label{thm:ord_e2}` and `\eqref{eqn:floor}` (lines 620–633, 693–757):
  `genus_div_right_of_odd`, `genus_div_right_of_even`,
  `ordinarizationNumber_closure_pair_bounds_of_odd`,
  `ordinarizationNumber_closure_pair_bounds_of_even`.
- `\label{prop:ord_e2_quasi}` (lines 636–642, 760–778): `ordinarizationQuasiPolynomial`,
  `isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial`,
  `isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial_of_odd`,
  `ordinarizationNumber_closure_pair_eq_quasiPolynomial`,
  `exists_quasiPolynomial_ordinarizationNumber_closure_pair`.
- Example 4.9 (lines 645–690): `ordinarizationNumber_closure_two`,
  `ordinarizationNumber_closure_three`, `ordinarizationNumber_closure_four`,
  `ordinarizationNumber_closure_five`, `ordinarizationNumber_closure_six`.
- Remark 4.10(2), Barlow–Popoviciu formula (lines 789–805):
  `ncard_factorizations_closure_pair_eq_barlowPopoviciu`,
  `ncard_factorizations_closure_pair_eq_barlowPopoviciu_fract`,
  `ordinarizationNumber_closure_pair_eq_sum_barlowPopoviciu`.
- Section 5 embedding-dimension-`2` ratio limit (lines 834–837):
  `tendsto_ordinarizationNumber_div_genus_closure_pair`,
  `tendsto_ordinarizationNumber_div_genus_closure_pair_of_strictMono`.
-/

public section

namespace Papers.arxiv_2506_10222

open Finset Polynomial

/-! ### Frobenius number, genus, minimal generators, symmetry, and Betti elements -/

private lemma mod_ne_zero_of_coprime_dvd {p a b : ℕ} (hp : 1 < p) (hpa : p ∣ a)
    (hcop : Nat.Coprime a b) : b % p ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd one_pos (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (Nat.dvd_of_mod_eq_zero h0))
  omega
private lemma odd_of_coprime_even {a b : ℕ} (hcop : Nat.Coprime a b) (hev : Even a) : Odd b := by
  obtain ⟨k, rfl⟩ := hev
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 2) ⟨k, by omega⟩ hcop
  exact Nat.odd_iff.mpr (by omega)

/-- For coprime `a, b : ℕ`, `⟨a, b⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_pair {a b : ℕ} (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hcop

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, the minimal generating set of `⟨a, b⟩` is `{a, b}`. -/
theorem minimalGenerators_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators = {a, b} := by
  apply Set.Subset.antisymm (AddSubmonoid.minimalGenerators_subset_of_closure_eq rfl)
  intro x hx; rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
  refine ⟨AddSubmonoid.subset_closure hx, by rcases hx with rfl | rfl <;> omega,
    fun u hu v hv hu0 hv0 hsum ↦ ?_⟩
  obtain ⟨p₁, q₁, rfl⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp hu
  obtain ⟨p₂, q₂, rfl⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp hv
  simp only [smul_eq_mul] at hu0 hv0 hsum
  rcases hx with rfl | rfl <;> (obtain rfl : q₁ = 0 := by nlinarith) <;>
    (obtain rfl : q₂ = 0 := by nlinarith)
  · nlinarith [show 1 ≤ p₁ by nlinarith, show 1 ≤ p₂ by nlinarith]
  · have := Nat.le_of_dvd one_pos (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ⟨p₁ + p₂, by linarith⟩)
    omega

private lemma pairVec_injective {a b : ℕ} (hab : a < b) : Function.Injective ![a, b] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hab.ne']
private lemma pairVec_range {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    Set.range ![a, b] = (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators := by
  rw [minimalGenerators_closure_pair ha hab hcop]; ext x; simp [eq_comm, or_comm]

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `⟨a, b⟩` has embedding dimension `2`. -/
theorem embeddingDimension_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : embeddingDimension (AddSubmonoid.closure ({a, b} : Set ℕ)) = 2 := by
  rw [embeddingDimension_def, minimalGenerators_closure_pair ha hab hcop, Set.ncard_pair hab.ne]

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `F(⟨a, b⟩) = ((a * b - a - b : ℕ) : ℤ)`. -/
theorem numericalFrobenius_closure_pair_nat {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = ((a * b - a - b : ℕ) : ℤ) := by
  rw [AddSubmonoid.numericalFrobenius_eq_natCast_iff]
  simpa using frobeniusNumber_iff.mp (frobeniusNumber_pair hcop (by omega) (by omega))

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `F(⟨a, b⟩) = (a : ℤ) * b - a - b`. -/
theorem numericalFrobenius_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  rw [numericalFrobenius_closure_pair_nat ha hab hcop]
  have := Nat.add_le_mul (by omega : 1 < a) (by omega : 1 < b); omega

private lemma conductor_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = (a - 1) * (b - 1) := by
  have := numericalFrobenius_closure_pair ha hab hcop
  have := AddSubmonoid.numericalFrobenius_add_one (AddSubmonoid.closure ({a, b} : Set ℕ))
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; linarith
private lemma dvd_sub_of_mod_eq {x y a : ℕ} (hle : x ≤ y) (hmod : x % a = y % a) : a ∣ y - x := by
  have := Nat.div_add_mod x a; have := Nat.div_add_mod y a
  exact ⟨y / a - x / a, by rw [Nat.mul_sub_left_distrib]; omega⟩
private lemma eq_of_lt_of_mul_mod_eq {a b x y : ℕ} (hcop : Nat.Coprime a b) (hx : x < a)
    (hy : y < a) (hmod : (x * b) % a = (y * b) % a) : x = y := by
  wlog hle : x ≤ y generalizing x y; · exact (this hy hx hmod.symm (by omega)).symm
  have hd := hcop.dvd_of_dvd_mul_right
    (Nat.sub_mul y x b ▸ dvd_sub_of_mod_eq (Nat.mul_le_mul_right b hle) hmod)
  rcases eq_or_ne (y - x) 0 with _ | hne <;> [omega;
    (have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd; omega)]
private lemma exists_mul_mod_eq_of_coprime {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (r : ℕ) : ∃ y < a, (y * b) % a = r % a := by
  have hinj : Set.InjOn (fun y : ℕ ↦ (y * b) % a) (Finset.range a) := fun y₁ h₁ y₂ h₂ hm ↦
    eq_of_lt_of_mul_mod_eq hcop (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) hm
  have hsub : (Finset.range a).image (fun y ↦ (y * b) % a) ⊆ Finset.range a := fun z hz ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_range.mpr (Nat.mod_lt _ ha)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr (Nat.mod_lt r ha))
  exact ⟨y, Finset.mem_range.mp hy, hy_eq⟩

/-- Every two-generator numerical semigroup `⟨a, b⟩` (`2 ≤ a < b`, `gcd(a, b) = 1`) is symmetric. -/
theorem isSymmetricNumerical_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical := by
  have hS := isNumericalSemigroup_closure_pair hcop; have hc := conductor_closure_pair ha hab hcop
  have hne : AddSubmonoid.closure ({a, b} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have hF := numericalFrobenius_closure_pair ha hab hcop
    rw [htop, AddSubmonoid.numericalFrobenius_top] at hF; nlinarith
  rw [AddSubmonoid.isSymmetricNumerical_iff_forall_mem_iff_notMem hS]
  refine fun n hn ↦ ⟨fun hnS ↦ (AddSubmonoid.mem_numericalGaps _).mp
    (AddSubmonoid.mapsTo_sub_numericalConductor_sub_one hS hne ⟨hnS, hn⟩), fun hnot ↦ ?_⟩
  by_contra hnS; obtain ⟨y, hy_lt, hymod⟩ := exists_mul_mod_eq_of_coprime (by omega) hcop n
  have hlt_yb : n < y * b := by
    by_contra! hle; obtain ⟨x, hx⟩ := dvd_sub_of_mod_eq hle hymod
    exact hnS ((AddSubmonoid.mem_closure_pair _ _ _).mpr
      ⟨x, y, by simp only [smul_eq_mul, mul_comm x a]; omega⟩)
  obtain ⟨q, hq⟩ := dvd_sub_of_mod_eq hlt_yb.le hymod.symm
  have hq1 : 1 ≤ q := by have := Nat.le_of_dvd (by omega) ⟨q, hq⟩; nlinarith
  refine hnot ((AddSubmonoid.mem_closure_pair _ _ _).mpr ⟨q - 1, a - 1 - y, ?_⟩)
  simp only [smul_eq_mul]; rw [hc] at hn ⊢
  zify [hq1, show y ≤ a - 1 by omega, show 1 ≤ a by omega, show 1 ≤ b by omega,
    show 1 ≤ (a - 1) * (b - 1) by nlinarith, show n ≤ (a - 1) * (b - 1) - 1 by omega,
    hlt_yb.le] at hq ⊢; linarith
private lemma two_mul_genus_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    2 * (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) := by
  have hsym := ((AddSubmonoid.isSymmetricNumerical_iff _).mp
    (isSymmetricNumerical_closure_pair ha hab hcop)).2
  rw [conductor_closure_pair ha hab hcop] at hsym; exact hsym.symm

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `g(⟨a, b⟩) = (a - 1) * (b - 1) / 2`. -/
theorem numericalGenus_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) / 2 := by
  rw [← two_mul_genus_closure_pair ha hab hcop, Nat.mul_div_right _ (by omega)]

private lemma eq_top_of_one_mem {S : AddSubmonoid ℕ} (h1 : 1 ∈ S) : S = ⊤ := by
  ext n; simp only [AddSubmonoid.mem_top, iff_true]; simpa using S.nsmul_mem h1 n

private lemma closure_pair_eq_top_of_le_one {a b : ℕ} (hcop : Nat.Coprime a b)
    (h : a ≤ 1 ∨ b ≤ 1) :
    AddSubmonoid.closure ({a, b} : Set ℕ) = ⊤ ∧ (a : ℤ) * b - a - b = -1 ∧
      (a - 1) * (b - 1) = 0 := by
  have h1 : (a = 0 ∧ b = 1) ∨ a = 1 ∨ (a = 1 ∧ b = 0) ∨ b = 1 := by
    rcases h with ha | hb
    · interval_cases a
      · exact Or.inl ⟨rfl, by simpa using hcop.gcd_eq_one⟩
      · exact Or.inr (Or.inl rfl)
    · interval_cases b
      · exact Or.inr (Or.inr (Or.inl ⟨by simpa using hcop.gcd_eq_one, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨eq_top_of_one_mem (AddSubmonoid.subset_closure ?_), ?_, ?_⟩
  · rcases h1 with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩ | rfl <;> simp
  · rcases h1 with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩ | rfl <;> ring
  · rcases h1 with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩ | rfl <;> simp

private lemma ne_of_two_le_coprime {a b : ℕ} (ha : 2 ≤ a) (hcop : Nat.Coprime a b) : a ≠ b :=
  fun hEq ↦ by subst hEq; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega

/-- Whenever `⟨a, b⟩` is a numerical semigroup, `F(⟨a, b⟩) = (a : ℤ) * b - a - b`. -/
theorem numericalFrobenius_of_isNumericalSemigroup_closure_pair {a b : ℕ}
    (hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  have hcop := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mp hS
  by_cases h1 : a ≤ 1 ∨ b ≤ 1
  · obtain ⟨htop, hF, _⟩ := closure_pair_eq_top_of_le_one hcop h1
    rw [htop, AddSubmonoid.numericalFrobenius_top, hF]
  · have ha : 2 ≤ a := by omega
    have hb : 2 ≤ b := by omega
    rcases lt_or_gt_of_ne (ne_of_two_le_coprime ha hcop) with hab | hba
    · exact numericalFrobenius_closure_pair ha hab hcop
    · rw [Set.pair_comm, numericalFrobenius_closure_pair hb hba hcop.symm]; ring

/-- Whenever `⟨a, b⟩` is a numerical semigroup, `2 * g(⟨a, b⟩) = (a : ℤ) * b - a - b + 1`. -/
theorem two_mul_numericalGenus_of_isNumericalSemigroup_closure_pair {a b : ℕ}
    (hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup) :
    2 * ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℤ) =
      (a : ℤ) * b - a - b + 1 := by
  have hcop := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mp hS
  by_cases h1 : a ≤ 1 ∨ b ≤ 1
  · obtain ⟨htop, hF, _⟩ := closure_pair_eq_top_of_le_one hcop h1
    rw [htop, ← AddSubmonoid.ordinaryNumericalSemigroup_zero,
      AddSubmonoid.numericalGenus_ordinaryNumericalSemigroup]; omega
  · have ha : 2 ≤ a := by omega
    have hb : 2 ≤ b := by omega
    rcases lt_or_gt_of_ne (ne_of_two_le_coprime ha hcop) with hab | hba
    · have h2 := congrArg (Nat.cast (R := ℤ)) (two_mul_genus_closure_pair ha hab hcop)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
      push_cast at h2; linarith
    · rw [Set.pair_comm]
      have h2 := congrArg (Nat.cast (R := ℤ)) (two_mul_genus_closure_pair hb hba hcop.symm)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
      push_cast at h2; linarith

/-- Whenever `⟨a, b⟩` is a numerical semigroup, `g(⟨a, b⟩) = (a - 1) * (b - 1) / 2`. -/
theorem numericalGenus_of_isNumericalSemigroup_closure_pair {a b : ℕ}
    (hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) / 2 := by
  have hcop := (AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mp hS
  by_cases h1 : a ≤ 1 ∨ b ≤ 1
  · obtain ⟨htop, _, hg⟩ := closure_pair_eq_top_of_le_one hcop h1
    rw [htop, ← AddSubmonoid.ordinaryNumericalSemigroup_zero,
      AddSubmonoid.numericalGenus_ordinaryNumericalSemigroup, hg]
  · have ha : 2 ≤ a := by omega
    have hb : 2 ≤ b := by omega
    rcases lt_or_gt_of_ne (ne_of_two_le_coprime ha hcop) with hab | hba
    · exact numericalGenus_closure_pair ha hab hcop
    · rw [Set.pair_comm, numericalGenus_closure_pair hb hba hcop.symm, mul_comm]

/-- Whenever `⟨a, b⟩` is a numerical semigroup,
`(g(⟨a, b⟩) : ℚ) = ((a : ℚ) * b - a - b + 1) / 2`. -/
theorem numericalGenus_rat_of_isNumericalSemigroup_closure_pair {a b : ℕ}
    (hS : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) * b - a - b + 1) / 2 := by
  have h := congrArg (Int.cast (R := ℚ))
    (two_mul_numericalGenus_of_isNumericalSemigroup_closure_pair hS)
  push_cast at h; linarith

/-- `n ∈ multiFactorizationElements ⟨a, b⟩` iff `a b ≤ n` and `n - a b ∈ ⟨a, b⟩`. -/
theorem multiFactorizationElements_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    multiFactorizationElements (AddSubmonoid.closure ({a, b} : Set ℕ)) =
      {n : ℕ | a * b ≤ n ∧ n - a * b ∈ AddSubmonoid.closure ({a, b} : Set ℕ)} := by
  ext n; rw [mem_multiFactorizationElements_iff, Set.mem_ofPred_eq,
    ncard_factorizations_eq_tupleFactorizations (pairVec_injective hab) (pairVec_range ha hab hcop)]
  have hfin : (tupleFactorizations ![a, b] n).Finite :=
    (Finset.finite_toSet (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Iic n)).subset fun w hw ↦ by
      rw [mem_tupleFactorizations_iff, Fin.sum_univ_two] at hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Iic]
      intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith
  rw [Set.one_lt_ncard_iff hfin]; constructor
  · rintro ⟨_, u, v, hu, hv, huv⟩
    rw [mem_tupleFactorizations_iff, Fin.sum_univ_two] at hu hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu hv
    have hne1 : u 1 ≠ v 1 := fun h1 ↦ huv (by
      have h0 : u 0 = v 0 := by nlinarith
      ext i; fin_cases i <;> simp [h0, h1])
    wlog hlt1 : u 1 < v 1 generalizing u v
    · exact this v u hv hu huv.symm hne1.symm (by omega)
    have heq : (v 1 - u 1) * b = a * (u 0 - v 0) := by
      zify [hlt1.le, show v 0 ≤ u 0 by nlinarith]; linarith
    have ha_le : a ≤ v 1 :=
      (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right ⟨u 0 - v 0, heq⟩)).trans (Nat.sub_le _ _)
    refine ⟨by nlinarith, (AddSubmonoid.mem_closure_pair _ _ _).mpr ⟨v 0, v 1 - a, ?_⟩⟩
    simp only [smul_eq_mul]; zify [ha_le, show a * b ≤ n by nlinarith]; linarith
  · rintro ⟨hge, hsub⟩
    obtain ⟨p, q, hpq⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp hsub
    simp only [smul_eq_mul] at hpq; have : n = p * a + q * b + a * b := by omega
    refine ⟨(AddSubmonoid.mem_closure_pair _ _ _).mpr ⟨p + b, q, by simp [smul_eq_mul]; linarith⟩,
      ![p + b, q], ![p, q + a], ?_, ?_, fun hEq ↦ by
        have h0 := congr_fun hEq 0; simp at h0; omega⟩ <;>
      (rw [mem_tupleFactorizations_iff, Fin.sum_univ_two]; simp; linarith)

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `smallestBettiElement ⟨a, b⟩ = a b`. -/
theorem smallestBettiElement_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    smallestBettiElement (AddSubmonoid.closure ({a, b} : Set ℕ)) = a * b := by
  have hmem : a * b ∈ multiFactorizationElements (AddSubmonoid.closure ({a, b} : Set ℕ)) := by
    rw [multiFactorizationElements_closure_pair ha hab hcop, Set.mem_ofPred_eq]
    exact ⟨le_rfl, by simp⟩
  refine le_antisymm (smallestBettiElement_le hmem) ?_
  have hsInf := smallestBettiElement_def (AddSubmonoid.closure ({a, b} : Set ℕ)) ▸
    Nat.sInf_mem ⟨a * b, hmem⟩
  rw [multiFactorizationElements_closure_pair ha hab hcop, Set.mem_ofPred_eq] at hsInf
  exact hsInf.1

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `g(⟨a, b⟩) < smallestBettiElement ⟨a, b⟩`. -/
theorem numericalGenus_lt_smallestBettiElement_closure_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus <
      smallestBettiElement (AddSubmonoid.closure ({a, b} : Set ℕ)) := by
  rw [numericalGenus_closure_pair ha hab hcop, smallestBettiElement_closure_pair ha hab hcop]
  have : (a - 1) * (b - 1) < a * b := by zify [show 1 ≤ a by omega, show 1 ≤ b by omega]; nlinarith
  omega

/-! ### Lattice-triangle and floor-sum formulas for `r(⟨a, b⟩)` -/

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `r(⟨a, b⟩) + 1` equals the number of integer lattice
points in `rightAngledSimplex ![a, b] g` where `g = (a - 1)(b - 1) / 2`. -/
theorem ordinarizationNumber_closure_pair_eq_triangle {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber + 1 =
      {z : Fin 2 → ℤ | (fun i ↦ (z i : ℝ)) ∈
        rightAngledSimplex ![a, b] (((a - 1) * (b - 1) / 2 : ℕ) : ℝ)}.ncard := by
  rw [ordinarizationNumber_eq_sum_ncard_factorizations_of_lt_smallestBetti
      (isNumericalSemigroup_closure_pair hcop)
      (numericalGenus_lt_smallestBettiElement_closure_pair ha hab hcop),
    ← sum_ncard_factorizations_le_eq_ncard_rightAngledSimplex (pairVec_injective hab)
      (pairVec_range ha hab hcop), ← numericalGenus_closure_pair ha hab hcop]
  set g := (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus
  rw [show Finset.Iic g = insert 0 (Finset.Icc 1 g) by ext n; simp; omega,
    Finset.sum_insert (by simp), factorizations_zero, Set.ncard_singleton, add_comm]

private lemma ncard_rightAngledSimplex_pair_eq_sum {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) :
    {z : Fin 2 → ℤ | (fun i ↦ (z i : ℝ)) ∈ rightAngledSimplex ![a, b] (N : ℝ)}.ncard =
      ∑ k ∈ Finset.Icc 0 (N / b), ((N - k * b) / a + 1) := by
  have hg_pos : ∀ i : Fin 2, 0 < (![a, b] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  let T := (Finset.Icc 0 (N / b)).sigma fun k ↦ Finset.Icc 0 ((N - k * b) / a)
  rw [← show (T : Set (Σ _ : ℕ, ℕ)).ncard = ∑ k ∈ Finset.Icc 0 (N / b), ((N - k * b) / a + 1) by
    rw [Set.ncard_coe_finset]; simp [T, Finset.card_sigma]]
  refine Set.ncard_congr (fun z _ ↦ ⟨(z 1).toNat, (z 0).toNat⟩) (fun z hz ↦ ?_)
    (fun z₁ z₂ hz₁ hz₂ hEq ↦ ?_) (fun p hp ↦ ?_)
  · rw [Set.mem_ofPred_eq, mem_rightAngledSimplex_iff hg_pos (Nat.cast_nonneg N),
      Fin.sum_univ_two] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
    have h0 : ((z 0).toNat : ℝ) = z 0 := by
      exact_mod_cast Int.toNat_of_nonneg (a := z 0) (by exact_mod_cast hz.1 0)
    have h1 : ((z 1).toNat : ℝ) = z 1 := by
      exact_mod_cast Int.toNat_of_nonneg (a := z 1) (by exact_mod_cast hz.1 1)
    have hsum : (z 0).toNat * a + (z 1).toNat * b ≤ N :=
      Nat.cast_le (α := ℝ).mp (by push_cast; rw [h0, h1]; linarith [hz.2])
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and]
    exact ⟨(Nat.le_div_iff_mul_le hb).mpr (by omega), (Nat.le_div_iff_mul_le ha).mpr (by omega)⟩
  · rw [Set.mem_ofPred_eq, mem_rightAngledSimplex_iff hg_pos (Nat.cast_nonneg N)] at hz₁ hz₂
    obtain ⟨hk, hx⟩ := Sigma.mk.inj_iff.mp hEq; have hx' := eq_of_heq hx
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [← Int.toNat_of_nonneg (a := z₁ 0) (by exact_mod_cast hz₁.1 0),
        ← Int.toNat_of_nonneg (a := z₂ 0) (by exact_mod_cast hz₂.1 0), hx']
    · rw [← Int.toNat_of_nonneg (a := z₁ 1) (by exact_mod_cast hz₁.1 1),
        ← Int.toNat_of_nonneg (a := z₂ 1) (by exact_mod_cast hz₂.1 1), hk]
  · simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, zero_le, true_and] at hp
    have := (Nat.le_div_iff_mul_le hb).mp hp.1; have := (Nat.le_div_iff_mul_le ha).mp hp.2
    refine ⟨![(p.2 : ℤ), (p.1 : ℤ)], ?_, by cases p; simp⟩
    rw [Set.mem_ofPred_eq, mem_rightAngledSimplex_iff hg_pos (Nat.cast_nonneg N), Fin.sum_univ_two]
    refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
    have hc : ((p.2 * a + p.1 * b : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hc; linarith

/-- Horizontal-line lattice-point sum for `r(⟨a, b⟩)` when `2 ≤ a < b` and `gcd(a, b) = 1`. -/
theorem ordinarizationNumber_closure_pair_eq_sum_floor {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber =
      (∑ k ∈ Finset.Icc 0 (((a - 1) * (b - 1) / 2) / b),
        ((((a - 1) * (b - 1) / 2) - k * b) / a + 1)) - 1 := by
  have h := ordinarizationNumber_closure_pair_eq_triangle ha hab hcop
  rw [ncard_rightAngledSimplex_pair_eq_sum (by omega) (by omega)] at h; omega

/-- Floor-sum formula `r(⟨a, b⟩) = ⌊g / b⌋ + ∑_{n=0}^{⌊g / b⌋} ⌊(g - n b) / a⌋` for `2 ≤ a < b`
coprime, with `g = (a - 1)(b - 1) / 2`. -/
theorem ordinarizationNumber_closure_pair_eq_div_add_sum_range {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber =
      ((a - 1) * (b - 1) / 2) / b + ∑ n ∈ Finset.range (((a - 1) * (b - 1) / 2) / b + 1),
        (((a - 1) * (b - 1) / 2) - n * b) / a := by
  have h := ordinarizationNumber_closure_pair_eq_triangle ha hab hcop
  rw [ncard_rightAngledSimplex_pair_eq_sum (by omega) (by omega), ← Nat.range_succ_eq_Icc_zero,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h; omega

/-! ### Sharp rational bounds on `r(⟨a, b⟩)` -/

/-- For odd `a` with `2 ≤ a < b`, `((a - 1)(b - 1) / 2) / b = (a - 3) / 2`. -/
theorem genus_div_right_of_odd {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hodd : Odd a) :
    ((a - 1) * (b - 1) / 2) / b = (a - 3) / 2 := by
  obtain ⟨k, rfl⟩ := hodd
  rw [show 2 * k + 1 - 1 = 2 * k by omega, mul_assoc, Nat.mul_div_right _ (by omega),
    show (2 * k + 1 - 3) / 2 = k - 1 by omega]
  refine Nat.div_eq_of_lt_le ?_ ?_ <;> (zify [show 1 ≤ k by omega, show 1 ≤ b by omega]; nlinarith)

/-- For even `a` with `2 ≤ a < b` and `gcd(a, b) = 1`, `((a - 1)(b - 1) / 2) / b = (a - 2) / 2`. -/
theorem genus_div_right_of_even {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    (heven : Even a) : ((a - 1) * (b - 1) / 2) / b = (a - 2) / 2 := by
  obtain ⟨m, rfl⟩ := odd_of_coprime_even hcop heven; obtain ⟨k, rfl⟩ := heven
  rw [show k + k = 2 * k by omega, show 2 * m + 1 - 1 = 2 * m by omega,
    show (2 * k - 1) * (2 * m) = 2 * ((2 * k - 1) * m) by ring, Nat.mul_div_right _ (by omega),
    show (2 * k - 2) / 2 = k - 1 by omega]
  refine Nat.div_eq_of_lt_le ?_ ?_ <;>
    (zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega]; nlinarith)

private lemma genus_div_right_add_one {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : ((a - 1) * (b - 1) / 2) / b + 1 = a / 2 := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [genus_div_right_of_even ha hab hcop ⟨k, rfl⟩]; omega
  · rw [genus_div_right_of_odd ha hab ⟨k, rfl⟩]; omega
private lemma orderEmb_sub_le {M : ℕ} (e : Fin M ↪o ℕ) :
    ∀ {i j : ℕ} (hj : j < M) (hij : i ≤ j), e ⟨i, lt_of_le_of_lt hij hj⟩ + (j - i) ≤ e ⟨j, hj⟩
  | i, 0, _, hij => by cases Nat.eq_zero_of_le_zero hij; exact (Nat.add_zero _).trans_le le_rfl
  | i, j + 1, hj, hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have ih := orderEmb_sub_le e (Nat.lt_of_succ_lt hj) (Nat.le_of_lt_succ hlt)
      have : e ⟨j, Nat.lt_of_succ_lt hj⟩ < e ⟨j + 1, hj⟩ := e.strictMono (Nat.lt_succ_self j); omega
private lemma sum_subset_range_bounds {a : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range a) :
    (∑ i ∈ Finset.range S.card, i) ≤ ∑ x ∈ S, x ∧
      (∑ x ∈ S, x) ≤ (∑ i ∈ Finset.range S.card, i) + S.card * (a - S.card) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hMpos : 0 < S.card := Finset.card_pos.mpr hne
    have he_lb : ∀ i : Fin S.card, i.val ≤ S.orderEmbOfFin rfl i := fun ⟨i, hi⟩ ↦ by
      have := orderEmb_sub_le (S.orderEmbOfFin rfl) hi (Nat.zero_le i); dsimp only; omega
    have he_ub : ∀ i : Fin S.card, S.orderEmbOfFin rfl i ≤ i.val + (a - S.card) := fun ⟨i, hi⟩ ↦ by
      have := orderEmb_sub_le (S.orderEmbOfFin rfl) (Nat.sub_lt hMpos one_pos)
        (Nat.le_pred_of_lt hi)
      have := Finset.mem_range.mp (hsub (S.orderEmbOfFin_mem rfl ⟨S.card - 1, by omega⟩))
      dsimp only; omega
    have hsum : ∑ x ∈ S, x = ∑ i : Fin S.card, S.orderEmbOfFin rfl i := by
      conv_lhs => rw [← show Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S by ext x; simp]
      rw [Finset.sum_map]; rfl
    rw [hsum, ← Fin.sum_univ_eq_sum_range (fun j ↦ j) S.card]
    refine ⟨Finset.sum_le_sum fun i _ ↦ he_lb i, (Finset.sum_le_sum fun i _ ↦ he_ub i).trans_eq ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
private lemma two_mul_sum_range (M : ℕ) : 2 * (∑ i ∈ Finset.range M, i) = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
private lemma ordinarization_rat_master {a b S_mod : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b)
    (hS_eq : S_mod = ∑ n ∈ Finset.range (a / 2), (((a - 1) * (b - 1) / 2) - n * b) % a) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) =
        (((a / 2 : ℕ) : ℚ) * ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) / (2 * a)) * (b : ℚ) +
          ((((a / 2 : ℕ) : ℚ) - 1) - ((a / 2 : ℕ) : ℚ) * ((a : ℚ) - 1) / (2 * a) -
            (S_mod : ℚ) / a) ∧
      ((a / 2 : ℕ) : ℚ) * (((a / 2 : ℕ) : ℚ) - 1) ≤ 2 * (S_mod : ℚ) ∧
      2 * (S_mod : ℚ) ≤ ((a / 2 : ℕ) : ℚ) * (((a / 2 : ℕ) : ℚ) - 1) +
        2 * ((a / 2 : ℕ) : ℚ) * ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) := by
  set g := (a - 1) * (b - 1) / 2; set M := a / 2
  have hM : g / b + 1 = M := genus_div_right_add_one ha hab hcop
  have h1M : 1 ≤ M := by omega
  have hMa : M ≤ a := Nat.div_le_self a 2
  have h2g : 2 * g = (a - 1) * (b - 1) := by
    have := two_mul_genus_closure_pair ha hab hcop
    rwa [numericalGenus_closure_pair ha hab hcop] at this
  have hMg : ∀ n < M, n * b ≤ g := fun n hn ↦
    (Nat.mul_le_mul_right b (by omega : n ≤ g / b)).trans (Nat.div_mul_le_self g b)
  set S_div := ∑ n ∈ Finset.range M, (g - n * b) / a
  set S_tot := ∑ n ∈ Finset.range M, (g - n * b); set S_rng := ∑ n ∈ Finset.range M, n
  have hr : (AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber = (M - 1) + S_div := by
    have h := ordinarizationNumber_closure_pair_eq_div_add_sum_range ha hab hcop
    change _ = g / b + ∑ n ∈ Finset.range (g / b + 1), (g - n * b) / a at h
    rwa [hM, show g / b = M - 1 by omega] at h
  have hdiv_mod : a * S_div + S_mod = S_tot := by
    rw [hS_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ Nat.div_add_mod (g - n * b) a
  have htot : S_tot + S_rng * b = M * g := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun n hn ↦
      Nat.sub_add_cancel (hMg n (Finset.mem_range.mp hn)), Finset.sum_const, Finset.card_range,
      smul_eq_mul]
  let f : ℕ → ℕ := fun n ↦ (g - n * b) % a
  have hinj : Set.InjOn f (Finset.range M) := fun n₁ hn₁ n₂ hn₂ hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at hn₁ hn₂; dsimp only [f] at hEq
    wlog hle : n₁ ≤ n₂ generalizing n₁ n₂; · exact (this n₂ hn₂ n₁ hn₁ hEq.symm (by omega)).symm
    have hdiff : (g - n₁ * b) - (g - n₂ * b) = (n₂ - n₁) * b := by
      have := hMg n₁ hn₁; have := hMg n₂ hn₂; rw [Nat.sub_mul]; omega
    have hdn := hcop.dvd_of_dvd_mul_right (hdiff ▸ dvd_sub_of_mod_eq
      (by have := Nat.mul_le_mul_right b hle; omega) hEq.symm)
    rcases eq_or_ne (n₂ - n₁) 0 with _ | hne <;> [omega;
      (have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdn; omega)]
  have hbds := sum_subset_range_bounds (a := a) (S := (Finset.range M).image f) fun x hx ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.sum_image hinj] at hbds
  dsimp only [f] at hbds; rw [← hS_eq, show (∑ i ∈ Finset.range M, i) = S_rng from rfl] at hbds
  have hsr_n : 2 * S_rng = M * (M - 1) := two_mul_sum_range M
  generalize S_rng = sr at htot hbds hsr_n
  have hr_q : ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      (M : ℚ) - 1 + S_div := by
    have hc := congrArg (Nat.cast (R := ℚ)) hr
    rwa [Nat.cast_add, Nat.cast_sub h1M, Nat.cast_one] at hc
  have hdiv_q : (a : ℚ) * S_div + S_mod = S_tot := by exact_mod_cast hdiv_mod
  have htot_q : (S_tot : ℚ) + sr * b = M * g := by exact_mod_cast htot
  have hsr_q : 2 * (sr : ℚ) = M * (M - 1) := by
    have hc := congrArg (Nat.cast (R := ℚ)) hsr_n
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1M] at hc; simpa using hc
  have h2g_q : 2 * (g : ℚ) = (a - 1) * (b - 1) := by
    have hc := congrArg (Nat.cast (R := ℚ)) h2g
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hc
    simpa using hc
  have hlb_q : (sr : ℚ) ≤ S_mod := Nat.cast_le.mpr hbds.1
  have hub_q : (S_mod : ℚ) ≤ sr + M * (a - M) := by
    have hc := Nat.cast_le (α := ℚ).mpr hbds.2
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hMa] at hc
  have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_2ar : 2 * (a : ℚ) * ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      2 * a * (M - 1) + M * (2 * g) - (2 * sr) * b - 2 * S_mod := by
    linear_combination 2 * (a : ℚ) * hr_q + 2 * hdiv_q + 2 * htot_q
  rw [h2g_q, hsr_q] at h_2ar; exact ⟨by field_simp [ha_ne]; linarith, by linarith, by linarith⟩

/-- Sharp rational lower and upper bounds on `r(⟨a, b⟩)` for odd `a` with `2 ≤ a < b` coprime. -/
theorem ordinarizationNumber_closure_pair_bounds_of_odd {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hodd : Odd a) :
    0 ≤ ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) -
        (((a : ℚ) * b - a - 4) / 8 - (b + 3) / (8 * a)) ∧
      ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) -
        (((a : ℚ) * b - a - 4) / 8 - (b + 3) / (8 * a)) ≤ (a : ℚ) / 4 - 1 / (4 * a) := by
  obtain ⟨hr, hlb, hub⟩ := ordinarization_rat_master ha hab hcop rfl
  have hMq : ((a / 2 : ℕ) : ℚ) = ((a : ℚ) - 1) / 2 := by
    have h2 : 2 * (a / 2) + 1 = a := by obtain ⟨k, rfl⟩ := hodd; omega
    have hc := congrArg (Nat.cast (R := ℚ)) h2; push_cast at hc; linarith
  rw [hMq] at hr hlb hub; have ha_pos : (0 : ℚ) < a := Nat.cast_pos.mpr (by omega)
  generalize (∑ n ∈ Finset.range (a / 2),
    (((a - 1) * (b - 1) / 2) - n * b) % a : ℕ) = S_mod at hr hlb hub
  rw [hr]; exact ⟨by field_simp [ha_pos.ne']; linarith,
    by rw [← sub_nonneg (a := (a : ℚ) / 4 - 1 / (4 * a))]; field_simp [ha_pos.ne']; linarith⟩

/-- Sharp rational lower and upper bounds on `r(⟨a, b⟩)` for even `a` with `2 ≤ a < b` coprime. -/
theorem ordinarizationNumber_closure_pair_bounds_of_even {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (heven : Even a) :
    0 ≤ ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) -
        ((a : ℚ) * b - a - 4) / 8 ∧
      ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) -
        ((a : ℚ) * b - a - 4) / 8 ≤ (a : ℚ) / 4 := by
  obtain ⟨hr, hlb, hub⟩ := ordinarization_rat_master ha hab hcop rfl
  have hMq : ((a / 2 : ℕ) : ℚ) = (a : ℚ) / 2 := by
    have h2 : 2 * (a / 2) = a := by obtain ⟨k, rfl⟩ := heven; omega
    have hc := congrArg (Nat.cast (R := ℚ)) h2; push_cast at hc; linarith
  rw [hMq] at hr hlb hub; have ha_pos : (0 : ℚ) < a := Nat.cast_pos.mpr (by omega)
  generalize (∑ n ∈ Finset.range (a / 2),
    (((a - 1) * (b - 1) / 2) - n * b) % a : ℕ) = S_mod at hr hlb hub
  rw [hr]; exact ⟨by field_simp [ha_pos.ne']; linarith,
    by rw [← sub_nonneg (a := (a : ℚ) / 4)]; field_simp [ha_pos.ne']; linarith⟩

/-! ### Linear quasi-polynomial structure for fixed `a` and small-`a` formulas -/

private noncomputable def quasiConst (a b : ℕ) : ℚ :=
  (((a / 2 : ℕ) : ℚ) - 1) - ((a / 2 : ℕ) : ℚ) * ((a : ℚ) - 1) / (2 * a) -
    (∑ n ∈ Finset.range (a / 2),
      ((((((a : ℤ) - 1) * ((b : ℤ) - 1)) / 2 - (n : ℤ) * (b : ℤ)) % (a : ℤ) : ℤ) : ℚ)) / a

/-- Linear quasi-polynomial `Q_a : ℕ → ℚ` agreeing with `r(⟨a, b⟩)` for `b > a` coprime to `a`. -/
noncomputable def ordinarizationQuasiPolynomial (a b : ℕ) : ℚ :=
  (((a / 2 : ℕ) : ℚ) * ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) / (2 * a)) * (b : ℚ) + quasiConst a b

private lemma quasiConst_mod_odd {a : ℕ} (hodd : Odd a) (b : ℕ) :
    quasiConst a b = quasiConst a (b % a) := by
  dsimp only [quasiConst]; congr 2
  refine Finset.sum_congr rfl fun n _ ↦ congrArg (Int.cast (R := ℚ)) ?_
  obtain ⟨k, ha_k⟩ := hodd
  have hg_z : ∀ x : ℤ, (((a : ℤ) - 1) * (x - 1)) / 2 = (k : ℤ) * (x - 1) := fun x ↦ by
    rw [show ((a : ℤ) - 1) * (x - 1) = ((k : ℤ) * (x - 1)) * 2 by subst ha_k; push_cast; ring,
      Int.mul_ediv_cancel _ (by decide)]
  have hdiv : (b : ℤ) = (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod b a).symm
  rw [hg_z (b : ℤ), hg_z ((b % a : ℕ) : ℤ), show (k : ℤ) * ((b : ℤ) - 1) - (n : ℤ) * (b : ℤ) =
      ((k : ℤ) * (((b % a : ℕ) : ℤ) - 1) - (n : ℤ) * ((b % a : ℕ) : ℤ)) +
        ((k : ℤ) - (n : ℤ)) * ((b / a : ℕ) : ℤ) * (a : ℤ) by (conv_lhs => rw [hdiv]); ring,
    Int.add_mul_emod_self_right]
private lemma quasiConst_mod_two_mul (a b : ℕ) : quasiConst a b = quasiConst a (b % (2 * a)) := by
  dsimp only [quasiConst]; congr 2
  refine Finset.sum_congr rfl fun n _ ↦ congrArg (Int.cast (R := ℚ)) ?_
  set q := b / (2 * a); set r := b % (2 * a)
  have hdiv : (b : ℤ) = 2 * (a : ℤ) * (q : ℤ) + (r : ℤ) := by
    exact_mod_cast (Nat.div_add_mod b (2 * a)).symm
  have hg_z : (((a : ℤ) - 1) * ((b : ℤ) - 1)) / 2 =
      (((a : ℤ) - 1) * ((r : ℤ) - 1)) / 2 + ((a : ℤ) - 1) * (q : ℤ) * (a : ℤ) := by
    rw [show ((a : ℤ) - 1) * ((b : ℤ) - 1) =
        ((a : ℤ) - 1) * ((r : ℤ) - 1) + (((a : ℤ) - 1) * (q : ℤ) * (a : ℤ)) * 2 by
      (conv_lhs => rw [hdiv]); ring, Int.add_mul_ediv_right _ _ (by decide)]
  rw [hg_z, show (((a : ℤ) - 1) * ((r : ℤ) - 1)) / 2 + ((a : ℤ) - 1) * (q : ℤ) * (a : ℤ) -
      (n : ℤ) * (b : ℤ) = ((((a : ℤ) - 1) * ((r : ℤ) - 1)) / 2 - (n : ℤ) * (r : ℤ)) +
        (((a : ℤ) - 1) * (q : ℤ) - 2 * (n : ℤ) * (q : ℤ)) * (a : ℤ) by
    (conv_lhs => rw [hdiv]); ring, Int.add_mul_emod_self_right]
private lemma isQuasiPoly_of_quasiConst_mod {a T : ℕ} (ha : 2 ≤ a) (hT : 0 < T)
    (hc : ∀ b : ℕ, quasiConst a b = quasiConst a (b % T)) :
    Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ T 1 (ordinarizationQuasiPolynomial a) := by
  set m : ℚ := ((a / 2 : ℕ) : ℚ) * ((a : ℚ) - ((a / 2 : ℕ) : ℚ)) / (2 * a)
  have hm_ne : m ≠ 0 := by
    have h1 : (1 : ℚ) ≤ ((a / 2 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ a / 2 by omega)
    have h2 : ((a / 2 : ℕ) : ℚ) + 1 ≤ (a : ℚ) := by exact_mod_cast (show a / 2 + 1 ≤ a by omega)
    exact div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by positivity)
  have hdeg : ∀ c : ℚ, (C m * X + C c).degree = (1 : WithBot ℕ) := fun c ↦ by
    have hd1 : (C m * X).degree = 1 := by rw [degree_mul, degree_C hm_ne, degree_X, zero_add]
    rw [degree_add_eq_left_of_degree_lt
      (hd1 ▸ degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr zero_lt_one)), hd1]
  refine ⟨hT, fun r ↦ C m * X + C (quasiConst a r.val), fun _ ↦ (hdeg _).le,
    ⟨⟨0, hT⟩, hdeg _⟩, fun b ↦ by rw [ordinarizationQuasiPolynomial, hc b]; simp [m]⟩

/-- For odd `a ≥ 2`, `ordinarizationQuasiPolynomial a` has period `a` and exact degree `1`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial_of_odd {a : ℕ}
    (ha : 2 ≤ a) (hodd : Odd a) :
    Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ a 1 (ordinarizationQuasiPolynomial a) :=
  isQuasiPoly_of_quasiConst_mod ha (by omega) (quasiConst_mod_odd hodd)

/-- For every `a ≥ 2`, `ordinarizationQuasiPolynomial a` has period `2 a` and exact degree `1`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial {a : ℕ} (ha : 2 ≤ a) :
    Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ (2 * a) 1
      (ordinarizationQuasiPolynomial a) :=
  isQuasiPoly_of_quasiConst_mod ha (by omega) (quasiConst_mod_two_mul a)

/-- For `2 ≤ a < b` with `gcd(a, b) = 1`, `r(⟨a, b⟩) = ordinarizationQuasiPolynomial a b`. -/
theorem ordinarizationNumber_closure_pair_eq_quasiPolynomial {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      ordinarizationQuasiPolynomial a b := by
  obtain ⟨hr, _, _⟩ := ordinarization_rat_master ha hab hcop rfl
  rw [hr, ordinarizationQuasiPolynomial, quasiConst]; congr 3; rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hM := genus_div_right_add_one ha hab hcop
  have hle := (Nat.mul_le_mul_right b (show n ≤ ((a - 1) * (b - 1) / 2) / b by
    have := Finset.mem_range.mp hn; omega)).trans (Nat.div_mul_le_self _ b)
  have hg_cast : (((a : ℤ) - 1) * ((b : ℤ) - 1)) / 2 = (((a - 1) * (b - 1) / 2 : ℕ) : ℤ) := by
    rw [← show (((a - 1) * (b - 1) : ℕ) : ℤ) = ((a : ℤ) - 1) * ((b : ℤ) - 1) by
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega]]
    exact (Int.natCast_ediv _ 2).symm
  rw [hg_cast, show (((a - 1) * (b - 1) / 2 : ℕ) : ℤ) - (n : ℤ) * (b : ℤ) =
    (((a - 1) * (b - 1) / 2 - n * b : ℕ) : ℤ) by zify [hle], ← Int.natCast_emod, Int.cast_natCast]

/-- For every `a ≥ 2`, there exists a linear quasi-polynomial `Q : ℕ → ℚ` of period `2 a` (and of
period `a` when `a` is odd) agreeing with `r(⟨a, b⟩)` for all `b > a` coprime to `a`. -/
theorem exists_quasiPolynomial_ordinarizationNumber_closure_pair {a : ℕ} (ha : 2 ≤ a) :
    ∃ Q : ℕ → ℚ, Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ (2 * a) 1 Q ∧
      (Odd a → Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ a 1 Q) ∧
      (Even a → Combinatorics.IsQuasiPolynomialOfPeriodAndDegree ℚ (2 * a) 1 Q) ∧
      (∀ b > a, Nat.Coprime a b →
        ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) = Q b) :=
  ⟨ordinarizationQuasiPolynomial a,
    isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial ha,
    isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial_of_odd ha,
    fun _ ↦ isQuasiPolynomialOfPeriodAndDegree_ordinarizationQuasiPolynomial ha,
    fun _ hb hcop ↦ ordinarizationNumber_closure_pair_eq_quasiPolynomial ha hb hcop⟩

/-- Explicit linear quasi-polynomial formula for `r(⟨2, b⟩)` when `2 < b` and `gcd(2, b) = 1`. -/
theorem ordinarizationNumber_closure_two {b : ℕ} (hb : 2 < b) (hcop : Nat.Coprime 2 b) :
    ((AddSubmonoid.closure ({2, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      if b % 4 = 1 then (1 / 4 : ℚ) * (b - 1) else (1 / 4 : ℚ) * (b - 3) := by
  rw [ordinarizationNumber_closure_pair_eq_quasiPolynomial (by decide) hb hcop,
    ordinarizationQuasiPolynomial, quasiConst_mod_two_mul 2]
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 2) dvd_rfl hcop
  rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with h | h <;>
    (rw [show 2 * 2 = 4 from rfl, h]; unfold quasiConst; norm_num [Finset.sum_range_succ]; ring)

/-- Explicit linear quasi-polynomial formula for `r(⟨3, b⟩)` when `3 < b` and `gcd(3, b) = 1`. -/
theorem ordinarizationNumber_closure_three {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    ((AddSubmonoid.closure ({3, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      if b % 3 = 1 then (1 / 3 : ℚ) * (b - 1) else (1 / 3 : ℚ) * (b - 2) := by
  rw [ordinarizationNumber_closure_pair_eq_quasiPolynomial (by decide) hb hcop,
    ordinarizationQuasiPolynomial, quasiConst_mod_odd (by decide)]
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 3) dvd_rfl hcop
  rcases (show b % 3 = 1 ∨ b % 3 = 2 by omega) with h | h <;>
    (rw [h]; unfold quasiConst; norm_num [Finset.sum_range_succ]; ring)

/-- Explicit linear formula for `r(⟨4, b⟩)` when `4 < b` and `gcd(4, b) = 1`. -/
theorem ordinarizationNumber_closure_four {b : ℕ} (hb : 4 < b) (hcop : Nat.Coprime 4 b) :
    ((AddSubmonoid.closure ({4, b} : Set ℕ)).ordinarizationNumber : ℚ) = (1 / 2 : ℚ) * (b - 1) := by
  rw [ordinarizationNumber_closure_pair_eq_quasiPolynomial (by decide) hb hcop,
    ordinarizationQuasiPolynomial, quasiConst_mod_two_mul 4]
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 2) (by decide : 2 ∣ 4) hcop
  rcases (show b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 by omega) with h | h | h | h <;>
    (rw [show 2 * 4 = 8 from rfl, h]; unfold quasiConst; norm_num [Finset.sum_range_succ]; ring)

/-- Explicit linear quasi-polynomial formula for `r(⟨5, b⟩)` when `5 < b` and `gcd(5, b) = 1`. -/
theorem ordinarizationNumber_closure_five {b : ℕ} (hb : 5 < b) (hcop : Nat.Coprime 5 b) :
    ((AddSubmonoid.closure ({5, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      if b % 5 = 1 then (3 / 5 : ℚ) * (b - 1) else if b % 5 = 2 then (3 / 5 : ℚ) * (b - 1 / 3)
      else if b % 5 = 3 then (3 / 5 : ℚ) * (b - 4 / 3) else (3 / 5 : ℚ) * (b - 2 / 3) := by
  rw [ordinarizationNumber_closure_pair_eq_quasiPolynomial (by decide) hb hcop,
    ordinarizationQuasiPolynomial, quasiConst_mod_odd (by decide)]
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 5) dvd_rfl hcop
  rcases (show b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 by omega) with h | h | h | h <;>
    (rw [h]; unfold quasiConst; norm_num [Finset.sum_range_succ]; ring)

/-- Explicit linear quasi-polynomial formula for `r(⟨6, b⟩)` when `6 < b` and `gcd(6, b) = 1`. -/
theorem ordinarizationNumber_closure_six {b : ℕ} (hb : 6 < b) (hcop : Nat.Coprime 6 b) :
    ((AddSubmonoid.closure ({6, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      if b % 12 = 1 ∨ b % 12 = 5 then (3 / 4 : ℚ) * (b - 1) else (3 / 4 : ℚ) * (b - 1 / 3) := by
  rw [ordinarizationNumber_closure_pair_eq_quasiPolynomial (by decide) hb hcop,
    ordinarizationQuasiPolynomial, quasiConst_mod_two_mul 6]
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 2) (by decide : 2 ∣ 6) hcop
  have := mod_ne_zero_of_coprime_dvd (by decide : 1 < 3) (by decide : 3 ∣ 6) hcop
  rcases (show b % 12 = 1 ∨ b % 12 = 5 ∨ b % 12 = 7 ∨ b % 12 = 11 by omega) with h | h | h | h <;>
    (rw [show 2 * 6 = 12 from rfl, h]; unfold quasiConst; norm_num [Finset.sum_range_succ]; ring)

/-! ### Barlow–Popoviciu formula and asymptotic ratio limit `1 / 4` -/

/-- Existence of `u < m` satisfying `(u * x) % m = 1` when `1 < m` and `gcd(x, m) = 1`. -/
theorem exists_mod_inv_of_coprime {x m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime x m) :
    ∃ u < m, (u * x) % m = 1 := by
  obtain ⟨u, hu_lt, humod⟩ := exists_mul_mod_eq_of_coprime (by omega) hcop.symm 1
  exact ⟨u, hu_lt, by rwa [Nat.mod_eq_of_lt hm] at humod⟩

private lemma rat_fract_nat_div (m : ℕ) {d : ℕ} (hd : 0 < d) :
    Int.fract ((m : ℚ) / (d : ℚ)) = ((m % d : ℕ) : ℚ) / (d : ℚ) := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hfl : ⌊(m : ℚ) / (d : ℚ)⌋ = ((m / d : ℕ) : ℤ) := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self m d),
     (div_lt_iff₀ hd_pos).mpr (by
       have := Nat.div_add_mod m d; have := Nat.mod_lt m hd
       exact_mod_cast (show m < (m / d + 1) * d by rw [add_mul, one_mul, mul_comm]; omega))⟩
  rw [Int.fract, hfl, Int.cast_natCast]
  have hdiv : (m : ℚ) = (d : ℚ) * ((m / d : ℕ) : ℚ) + ((m % d : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod m d).symm
  field_simp [hd_pos.ne']; linarith
private lemma ncard_tupleFactorizations_of_decomp {a b n x₀ y₀ k : ℕ} (ha : 2 ≤ a)
    (hcop : Nat.Coprime a b) (hx₀ : x₀ < b) (hy₀ : y₀ < a) (hyb : (y₀ * b) % a = n % a)
    (heq : n + a * b = k * (a * b) + a * x₀ + b * y₀) :
    (tupleFactorizations ![a, b] n).ncard = k := by
  have hcoord : ∀ {u : Fin 2 → ℕ}, u ∈ tupleFactorizations ![a, b] n →
      u 1 = (u 1 / a) * a + y₀ ∧ u 0 + (u 1 / a + 1) * b = k * b + x₀ := fun {u} hu ↦ by
    rw [mem_tupleFactorizations_iff, Fin.sum_univ_two] at hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu
    have hm1 : ((u 1 % a) * b) % a = (y₀ * b) % a := by
      rw [Nat.mod_mul_mod, hyb, ← hu, mul_comm (u 0) a, Nat.mul_add_mod_self_left]
    have hu1 : u 1 = (u 1 / a) * a + y₀ := by
      have := (Nat.div_add_mod (u 1) a).symm
      rwa [eq_of_lt_of_mul_mod_eq hcop (Nat.mod_lt _ (by omega)) hy₀ hm1, mul_comm] at this
    exact ⟨hu1, Nat.eq_of_mul_eq_mul_left (by omega : 0 < a)
      (by have : u 0 * a + ((u 1 / a) * a + y₀) * b = n := hu1 ▸ hu; linarith)⟩
  rw [← show (Finset.range k : Set ℕ).ncard = k by rw [Set.ncard_coe_finset, Finset.card_range]]
  refine Set.ncard_congr (fun u _ ↦ u 1 / a) (fun u hu ↦ ?_) (fun u₁ u₂ hu₁ hu₂ hEq ↦ ?_)
    (fun j hj ↦ ?_)
  · obtain ⟨_, hu0⟩ := hcoord hu; rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
    have hmul := Nat.mul_le_mul_right b (show k + 1 ≤ u 1 / a + 1 by omega)
    rw [add_mul, one_mul] at hmul; omega
  · obtain ⟨h1₁, h0₁⟩ := hcoord hu₁; obtain ⟨h1₂, h0₂⟩ := hcoord hu₂
    rw [hEq] at h1₁ h0₁; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  · rw [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨![(k - 1 - j) * b + x₀, j * a + y₀], ?_, ?_⟩
    · rw [mem_tupleFactorizations_iff, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      zify [show j ≤ k - 1 by omega, show 1 ≤ k by omega] at heq ⊢; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy₀, zero_add]
private lemma inv_mul_mod_eq (m x inv n : ℕ) (hinv : (inv * x) % m = 1) :
    (((inv * n) % m) * x) % m = n % m := by
  calc (((inv * n) % m) * x) % m = (inv * n * x) % m := Nat.mod_mul_mod _ _ _
    _ = ((inv * x) * n) % m := by ring_nf
    _ = (((inv * x) % m) * n) % m := (Nat.mod_mul_mod _ _ _).symm
    _ = n % m := by rw [hinv, one_mul]
private lemma dvd_barlow_sub (m x u v n : ℕ) (hmod : (v * x) % m = n % m) :
    (m : ℤ) ∣ (n : ℤ) + (m : ℤ) * x - (m : ℤ) * u - (x : ℤ) * v := by
  have hz : (((x * v : ℕ) : ℤ)) % (m : ℤ) = (n : ℤ) % (m : ℤ) := by
    rw [mul_comm x v]; exact_mod_cast hmod
  rw [show (n : ℤ) + m * x - m * u - x * v = (n - ↑(x * v)) + m * (x - u) by push_cast; ring]
  exact dvd_add (Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hz, sub_self, Int.zero_emod]))
    (dvd_mul_right _ _)
private lemma barlowPopoviciu_mul_eq {a b b_inv a_inv : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hb_inv : (b_inv * b) % a = 1) (ha_inv : (a_inv * a) % b = 1) (n : ℕ) :
    (factorizations (AddSubmonoid.closure ({a, b} : Set ℕ)) n).ncard * (a * b) =
        n + a * b - a * ((a_inv * n) % b) - b * ((b_inv * n) % a) ∧
      a * ((a_inv * n) % b) + b * ((b_inv * n) % a) ≤ n + a * b := by
  set x₀ := (a_inv * n) % b; set y₀ := (b_inv * n) % a
  have hx₀_lt : x₀ < b := Nat.mod_lt _ (by omega); have hy₀_lt : y₀ < a := Nat.mod_lt _ (by omega)
  have hyb_mod := inv_mul_mod_eq a b b_inv n hb_inv
  have hdvd_b : (b : ℤ) ∣ (n : ℤ) + (a : ℤ) * b - (a : ℤ) * x₀ - (b : ℤ) * y₀ := by
    have h := dvd_barlow_sub b a y₀ x₀ n (inv_mul_mod_eq b a a_inv n ha_inv)
    rwa [show (n : ℤ) + b * a - b * y₀ - a * x₀ = n + a * b - a * x₀ - b * y₀ by ring] at h
  obtain ⟨q, hq⟩ := ((Int.isCoprime_iff_nat_coprime (a := (a : ℤ)) (b := (b : ℤ))).mpr
    (by simpa using hcop)).mul_dvd (dvd_barlow_sub a b x₀ y₀ n hyb_mod) hdvd_b
  have hgt_neg : -((a : ℤ) * b) < (n : ℤ) + (a : ℤ) * b - (a : ℤ) * x₀ - (b : ℤ) * y₀ := by
    nlinarith [show (x₀ : ℤ) ≤ b - 1 by omega, show (y₀ : ℤ) ≤ a - 1 by omega,
      show (2 : ℤ) ≤ a by omega, show (2 : ℤ) ≤ b by omega]
  have hq_nn : 0 ≤ q := by nlinarith [mul_pos (by omega : (0 : ℤ) < a) (by omega : (0 : ℤ) < b)]
  have hk_eq : (n : ℤ) + (a : ℤ) * b - (a : ℤ) * x₀ - (b : ℤ) * y₀ =
      (q.toNat : ℤ) * ((a : ℤ) * b) := by rw [hq, Int.toNat_of_nonneg hq_nn, mul_comm]
  generalize q.toNat = k at hk_eq; have hk_nn : 0 ≤ (k : ℤ) * ((a : ℤ) * b) := by positivity
  have hle_nat : a * x₀ + b * y₀ ≤ n + a * b := by zify; linarith [hk_eq, hk_nn]
  have heq_nat : n + a * b = k * (a * b) + a * x₀ + b * y₀ := by zify; linarith [hk_eq]
  rw [ncard_factorizations_eq_tupleFactorizations (pairVec_injective hab)
    (pairVec_range ha hab hcop) n, ncard_tupleFactorizations_of_decomp ha hcop hx₀_lt hy₀_lt
    hyb_mod heq_nat]; exact ⟨by omega, hle_nat⟩

/-- Barlow–Popoviciu formula (exact `ℕ` division form) for the number of factorizations of `n` in
`⟨a, b⟩` when `2 ≤ a < b` are coprime, `(b_inv * b) % a = 1`, and `(a_inv * a) % b = 1`. -/
theorem ncard_factorizations_closure_pair_eq_barlowPopoviciu {a b b_inv a_inv : ℕ} (ha : 2 ≤ a)
    (hab : a < b) (hcop : Nat.Coprime a b) (hb_inv : (b_inv * b) % a = 1)
    (ha_inv : (a_inv * a) % b = 1) (n : ℕ) :
    (factorizations (AddSubmonoid.closure ({a, b} : Set ℕ)) n).ncard =
      (n + a * b - a * ((a_inv * n) % b) - b * ((b_inv * n) % a)) / (a * b) := by
  obtain ⟨hmul, _⟩ := barlowPopoviciu_mul_eq ha hab hcop hb_inv ha_inv n
  rw [← hmul, Nat.mul_div_left _ (Nat.mul_pos (by omega) (by omega))]

/-- Barlow–Popoviciu formula (fractional-part form over `ℚ`) for the number of factorizations of
`n` in `⟨a, b⟩` when `2 ≤ a < b` are coprime, `(b_inv * b) % a = 1`, and `(a_inv * a) % b = 1`. -/
theorem ncard_factorizations_closure_pair_eq_barlowPopoviciu_fract {a b b_inv a_inv : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) (hb_inv : (b_inv * b) % a = 1)
    (ha_inv : (a_inv * a) % b = 1) (n : ℕ) :
    ((factorizations (AddSubmonoid.closure ({a, b} : Set ℕ)) n).ncard : ℚ) =
      (n : ℚ) / ((a : ℚ) * b) - Int.fract (((b_inv * n : ℕ) : ℚ) / a) -
        Int.fract (((a_inv * n : ℕ) : ℚ) / b) + 1 := by
  obtain ⟨hmul, hle⟩ := barlowPopoviciu_mul_eq ha hab hcop hb_inv ha_inv n
  rw [rat_fract_nat_div (b_inv * n) (by omega), rat_fract_nat_div (a_inv * n) (by omega)]
  have hcast := congrArg (Nat.cast (R := ℚ)) hmul
  rw [Nat.sub_sub, Nat.cast_mul, Nat.cast_sub hle] at hcast; push_cast at hcast
  have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [ha_ne, hb_ne]; linarith

/-- Barlow–Popoviciu sum representation of `(r(⟨a, b⟩) : ℚ)` over `n ∈ [1, (a - 1)(b - 1) / 2]`
when `2 ≤ a < b` are coprime, `(b_inv * b) % a = 1`, and `(a_inv * a) % b = 1`. -/
theorem ordinarizationNumber_closure_pair_eq_sum_barlowPopoviciu {a b b_inv a_inv : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) (hb_inv : (b_inv * b) % a = 1)
    (ha_inv : (a_inv * a) % b = 1) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) =
      ∑ n ∈ Finset.Icc 1 ((a - 1) * (b - 1) / 2),
        ((n : ℚ) / ((a : ℚ) * b) - Int.fract (((b_inv * n : ℕ) : ℚ) / a) -
          Int.fract (((a_inv * n : ℕ) : ℚ) / b) + 1) := by
  rw [ordinarizationNumber_eq_sum_ncard_factorizations_of_lt_smallestBetti
      (isNumericalSemigroup_closure_pair hcop)
      (numericalGenus_lt_smallestBettiElement_closure_pair ha hab hcop),
    numericalGenus_closure_pair ha hab hcop, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    ncard_factorizations_closure_pair_eq_barlowPopoviciu_fract ha hab hcop hb_inv ha_inv n

private lemma ordinarizationNumber_div_genus_sandwich_real {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (1 / 4 : ℝ) - 2 / (a : ℝ) ≤
        ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℝ) /
          ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℝ) ∧
      ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℝ) /
          ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℝ) ≤
        (1 / 4 : ℝ) + 2 / (a : ℝ) := by
  have h2g : 2 * ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℝ) =
       ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (two_mul_genus_closure_pair ha hab hcop)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simpa using h
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hab_r : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have ha_pos : (0 : ℝ) < a := by linarith
  have hr_q : (((a : ℚ) * b - a - 4) / 8 - (b + 3) / (8 * a)) ≤
        ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) ∧
      ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℚ) ≤
        ((a : ℚ) * b + a - 4) / 8 := by
    have : (0 : ℚ) ≤ ((b : ℚ) + 3) / (8 * a) := by positivity
    have : (0 : ℚ) ≤ 1 / (4 * (a : ℚ)) := by positivity
    rcases Nat.even_or_odd a with hev | hod
    · obtain ⟨hl, hu⟩ := ordinarizationNumber_closure_pair_bounds_of_even ha hab hcop hev
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨hl, hu⟩ := ordinarizationNumber_closure_pair_bounds_of_odd ha hab hcop hod
      exact ⟨by linarith, by linarith⟩
  have h1 := Rat.cast_le (K := ℝ).mpr hr_q.1; have h2 := Rat.cast_le (K := ℝ).mpr hr_q.2
  push_cast at h1 h2
  generalize ((AddSubmonoid.closure ({a, b} : Set ℕ)).ordinarizationNumber : ℝ) = r at h1 h2 ⊢
  generalize ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℝ) = g at h2g ⊢
  have hg_pos : (0 : ℝ) < g := by nlinarith
  have hba : 0 ≤ ((a : ℝ) - 1) * ((b : ℝ) - (a : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  exact ⟨by rw [le_div_iff₀ hg_pos]; field_simp [ha_pos.ne'] at h1 ⊢; nlinarith,
    by rw [div_le_iff₀ hg_pos]; field_simp [ha_pos.ne']; nlinarith⟩

/-- For coprime pairs `2 ≤ a_i < b_i` with `a_i → ∞`, `r(⟨a_i, b_i⟩) / g(⟨a_i, b_i⟩) → 1 / 4`. -/
theorem tendsto_ordinarizationNumber_div_genus_closure_pair {a b : ℕ → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hab : ∀ i, a i < b i) (hcop : ∀ i, Nat.Coprime (a i) (b i))
    (htend : Filter.Tendsto a Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i ↦ ((AddSubmonoid.closure ({a i, b i} : Set ℕ)).ordinarizationNumber : ℝ) /
      ((AddSubmonoid.closure ({a i, b i} : Set ℕ)).numericalGenus : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have hlt : ∀ {k N : ℕ} {ε : ℝ}, 2 / ε < N → 0 < ε → N ≤ k → 2 / (k : ℝ) < ε :=
    fun {k N ε} hN hε hNk ↦ by
      have hlt_k : 2 / ε < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hNk)
      rw [div_lt_iff₀ (lt_of_le_of_lt (by positivity) hlt_k)]; linarith [(div_lt_iff₀ hε).mp hlt_k]
  rw [tendsto_order]; constructor
  · intro l hl; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ((1 / 4 : ℝ) - l))
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop N)] with i hi
    linarith [(ordinarizationNumber_div_genus_sandwich_real (ha i) (hab i) (hcop i)).1,
      hlt hN (sub_pos.mpr hl) hi]
  · intro u hu; obtain ⟨N, hN⟩ := exists_nat_gt (2 / (u - (1 / 4 : ℝ)))
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop N)] with i hi
    linarith [(ordinarizationNumber_div_genus_sandwich_real (ha i) (hab i) (hcop i)).2,
      hlt hN (sub_pos.mpr hu) hi]

/-- For coprime pairs `2 ≤ a_i < b_i` with `StrictMono a`,
`r(⟨a_i, b_i⟩) / g(⟨a_i, b_i⟩) → 1 / 4`. -/
theorem tendsto_ordinarizationNumber_div_genus_closure_pair_of_strictMono {a b : ℕ → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hab : ∀ i, a i < b i) (hcop : ∀ i, Nat.Coprime (a i) (b i))
    (hmono : StrictMono a) :
    Filter.Tendsto (fun i ↦ ((AddSubmonoid.closure ({a i, b i} : Set ℕ)).ordinarizationNumber : ℝ) /
      ((AddSubmonoid.closure ({a i, b i} : Set ℕ)).numericalGenus : ℝ))
      Filter.atTop (nhds (1 / 4 : ℝ)) :=
  tendsto_ordinarizationNumber_div_genus_closure_pair ha hab hcop hmono.tendsto_atTop

end Papers.arxiv_2506_10222
