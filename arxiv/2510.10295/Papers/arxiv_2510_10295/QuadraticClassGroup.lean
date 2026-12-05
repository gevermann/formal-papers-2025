module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2510_10295.OcticTower
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Ambiguous.Narrow
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.Different.Derivative

/-!
# Quadratic Class Group and Fundamental Unit for $\mathbb{Q}(\sqrt{2p})$

This module formalizes the class-group and narrow-class-group foundations for
$k = \mathbb{Q}(\sqrt{2p})$ in Section 1 of `arXiv:2510.10295v1`, including:
* The canonical integral generator $\sqrt{2p} \in \mathcal{O}_k$ and ramified primes $\{2, p\}$.
* Existence, uniqueness, and norm dichotomy of the canonical fundamental unit
  $\varepsilon_{2p} > 1$ of $\mathcal{O}_k^\times$, and the exact relation between $h^+(k)$ and
  $h(k)$.
* Narrow $2$-rank $1$, $2$-torsion cardinality $2$, cyclic $2$-Sylow subgroups of $\mathrm{Cl}^+(k)$
  and $\mathrm{Cl}(k)$, and Hilbert / narrow Hilbert class field divisibility and uniqueness
  bridges.

## Main declarations

* `thetaBaseInt`, `minpoly_thetaBaseInt`, `adjoin_thetaBaseInt`, `squarefree_two_mul_prime`,
  `ramifiedPrimes_baseField`: integral generator and ramified primes of $k = \mathbb{Q}(\sqrt{2p})$.
* `fundamentalUnit2p`, `fundamentalUnit2p_spec`, `norm_fundamentalUnit2p_dichotomy`,
  `norm_fundamentalUnit2p_eq_neg_one_iff`, `norm_fundamentalUnit2p_eq_one_iff`,
  `card_narrowClassGroup_eq_classNumber_iff`, `card_narrowClassGroup_eq_two_mul_classNumber_iff`:
  canonical fundamental unit $\varepsilon_{2p}$ and narrow vs. ordinary class numbers.
* `narrowTwoRank_baseField`, `card_twoTorsion_narrowClassGroup`,
  `isCyclic_sylow_two_narrowClassGroup`, `isCyclic_sylow_two_classGroup`,
  `isUnramifiedAt_of_forall_isUnramifiedIn`, `isUnramifiedAtInfinitePlaces_iff_isTotallyReal`,
  `finrank_dvd_narrowClassNumber_of_unramified`, `finrank_dvd_classNumber_of_unramified`,
  `two_pow_dvd_narrowClassNumber_iff_exists_cyclic_subfield`, `subfield_le_iff_two_pow_dvd_finrank`,
  `isUnramifiedAtInfinitePlaces_iff_two_pow_dvd_classNumber`: $2$-rank, cyclic $2$-Sylow subgroups,
  and class-field bridges.

## Source correspondence

* `Hcf-2p.tex`: Section 1 (`\label{HC2}`, L126–130, L132–177,
  L241–265) and Section 2 (L272–275).
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField

/-! ### 1. Integral generator and ramified primes of $k = \mathbb{Q}(\sqrt{2p})$ -/

private noncomputable def thetaBase (p : ℕ) : baseField p :=
  ⟨sqrtTwoPrimeC p, by rw [baseField_def]; exact mem_adjoin_simple_self ℚ _⟩

private lemma thetaBase_sq (p : ℕ) :
    (thetaBase p) ^ 2 = algebraMap ℤ (baseField p) (2 * (p : ℤ)) := by
  apply Subtype.ext
  change (sqrtTwoPrimeC p) ^ 2 = _
  rw [sqrtTwoPrimeC_sq]
  push_cast
  rfl

/-- The canonical integral generator $\sqrt{2p} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2p})}$. -/
noncomputable def thetaBaseInt (p : ℕ) : 𝓞 (baseField p) :=
  NumberField.integralSqrt (thetaBase_sq p)

/-- In $\mathbb{C}$, `thetaBaseInt p` coerces to `sqrtTwoPrimeC p`. -/
@[simp] theorem thetaBaseInt_coe_complex (p : ℕ) :
    (((thetaBaseInt p : 𝓞 (baseField p)) : baseField p) : ℂ) = sqrtTwoPrimeC p := by
  change (algebraMap (𝓞 (baseField p)) (baseField p) (thetaBaseInt p) : ℂ) = sqrtTwoPrimeC p
  rw [thetaBaseInt, NumberField.algebraMap_integralSqrt]
  rfl

/-- For any odd prime $p$, $2p \in \mathbb{Z}$ is squarefree. -/
theorem squarefree_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Squarefree (2 * (p : ℤ)) := by
  have h2 : Prime (2 : ℤ) := Int.prime_two
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd : ¬ (2 : ℤ) ∣ (p : ℤ) := fun hdvd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Int.natCast_dvd_natCast.mp hdvd)).symm
  exact squarefree_mul_iff.mpr
    ⟨(h2.coprime_iff_not_dvd.mpr hndvd).isRelPrime, h2.squarefree, hpZ.squarefree⟩

/-- For any odd prime $p$, the minimal polynomial of `thetaBaseInt p` over $\mathbb{Z}$ is
$X^2 - 2p$. -/
theorem minpoly_thetaBaseInt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    minpoly ℤ (thetaBaseInt p) = X ^ 2 - C (2 * (p : ℤ)) := by
  have hsf := squarefree_two_mul_prime hp hp2
  have hnsq : ¬ IsSquare (((2 * (p : ℤ) : ℤ) : ℚ)) :=
    not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega)
  exact NumberField.minpoly_integralSqrt (thetaBase_sq p) hnsq

/-- `thetaBaseInt p` generates `baseField p` as a $\mathbb{Q}$-algebra. -/
theorem adjoin_thetaBaseInt (p : ℕ) :
    Algebra.adjoin ℚ {(thetaBaseInt p : baseField p)} = ⊤ := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _)]
  have htop : IntermediateField.adjoin ℚ {(thetaBaseInt p : baseField p)} = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by
      rw [← baseField_def]; exact y.2
    have hmap :
        (IntermediateField.adjoin ℚ {(thetaBaseInt p : baseField p)}).map (baseField p).val =
          IntermediateField.adjoin ℚ {sqrtTwoPrimeC p} := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      have hval : (baseField p).val (thetaBaseInt p : baseField p) = sqrtTwoPrimeC p :=
        thetaBaseInt_coe_complex p
      rw [hval]
    have hyM :
        y.1 ∈ (IntermediateField.adjoin ℚ {(thetaBaseInt p : baseField p)}).map (baseField p).val :=
      hmap.symm ▸ hyC
    rw [IntermediateField.mem_map] at hyM
    obtain ⟨w, hw, hwy⟩ := hyM
    exact (Subtype.ext hwy : w = y) ▸ hw
  exact congrArg IntermediateField.toSubalgebra htop

/-- For any odd prime $p$, the ramified rational primes in $k = \mathbb{Q}(\sqrt{2p})$ are
$\{2, p\}$, of cardinality $2$. -/
theorem ramifiedPrimes_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    NumberField.ramifiedPrimes (baseField p) = {2, p} ∧
      (NumberField.ramifiedPrimes (baseField p)).ncard = 2 := by
  have hfd : TauCeti.Multiquadratic.fundamentalDiscriminant (2 * (p : ℤ)) = 8 * (p : ℤ) := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; ring
  have hset : NumberField.ramifiedPrimes (baseField p) = {2, p} := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq_mem
      have hq : q.Prime := NumberField.prime_of_mem_ramifiedPrimes hq_mem
      have hdvd : (q : ℤ) ∣ 8 * (p : ℤ) := by
        rw [← hfd]
        exact (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
          (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p)
          (squarefree_two_mul_prime hp hp2) hq).mp hq_mem
      have hdvdN : q ∣ 8 * p := by exact_mod_cast hdvd
      rcases hq.dvd_mul.mp hdvdN with hq8 | hqp
      · have hq2 : q ∣ 2 ^ 3 := hq8
        left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2)
      · right; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    · rintro (rfl | rfl)
      · refine (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
          (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p)
          (squarefree_two_mul_prime hp hp2) Nat.prime_two).mpr ?_
        rw [hfd]; exact ⟨4 * (p : ℤ), by ring⟩
      · refine (TauCeti.Multiquadratic.mem_ramifiedPrimes_iff_dvd_fundamentalDiscriminant
          (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt q)
          (squarefree_two_mul_prime hp hp2) hp).mpr ?_
        rw [hfd]; exact ⟨8, by ring⟩
  exact ⟨hset, by rw [hset, Set.ncard_pair hp2.symm]⟩

/-! ### 2. Canonical fundamental unit $\varepsilon_{2p}$ and narrow vs. ordinary class numbers -/

private lemma im_eq_zero_baseField (p : ℕ) (x : baseField p) : (x : ℂ).im = 0 := by
  let Rfix : IntermediateField ℚ ℂ := (Complex.ofRealAm.fieldRange).restrictScalars ℚ
  have hle : baseField p ≤ Rfix := by
    rw [baseField_def, adjoin_le_iff, Set.singleton_subset_iff]
    change sqrtTwoPrimeC p ∈ Complex.ofRealAm.fieldRange
    rw [sqrtTwoPrimeC_def, sqrtTwoC_def, sqrtPrimeC_def, ← Complex.ofReal_mul]
    exact ⟨Real.sqrt 2 * Real.sqrt p, rfl⟩
  obtain ⟨r, hr⟩ := hle x.2
  rw [← hr]
  exact Complex.ofReal_im r

private lemma ofReal_re_baseField (p : ℕ) (x : baseField p) :
    (((x : ℂ).re : ℝ) : ℂ) = (x : ℂ) := by
  apply Complex.ext <;> simp [im_eq_zero_baseField p x]

private noncomputable def baseFieldReHom (p : ℕ) : baseField p →+* ℝ where
  toFun x := (x : ℂ).re
  map_one' := Complex.one_re
  map_mul' x y := Complex.ofReal_injective (by
    rw [Complex.ofReal_mul, ofReal_re_baseField p (x * y), ofReal_re_baseField p x,
      ofReal_re_baseField p y]
    rfl)
  map_zero' := Complex.zero_re
  map_add' x y := Complex.add_re x y

private lemma baseFieldReHom_injective (p : ℕ) : Function.Injective (baseFieldReHom p) := by
  intro x y hxy
  apply Subtype.ext
  rw [← ofReal_re_baseField p x, ← ofReal_re_baseField p y]
  exact congrArg Complex.ofReal hxy

private noncomputable def unitReHom (p : ℕ) : (𝓞 (baseField p))ˣ →* ℝˣ :=
  Units.map ((baseFieldReHom p).comp (algebraMap (𝓞 (baseField p)) (baseField p))).toMonoidHom

private lemma unitReHom_coe (p : ℕ) (u : (𝓞 (baseField p))ˣ) :
    ((unitReHom p u : ℝˣ) : ℝ) = (((u : 𝓞 (baseField p)) : baseField p) : ℂ).re := rfl

private lemma unitReHom_injective (p : ℕ) : Function.Injective (unitReHom p) := by
  intro u v huv
  apply Units.ext
  apply FaithfulSMul.algebraMap_injective (𝓞 (baseField p)) (baseField p)
  apply baseFieldReHom_injective p
  exact congrArg Units.val huv

/-- For every $p$, $k = \mathbb{Q}(\sqrt{2p})$ is totally real. -/
instance instIsTotallyRealBaseField (p : ℕ) : IsTotallyReal (baseField p) := by
  refine NumberField.isTotallyReal_of_sq_ratCast_of_nonneg
    (x := (thetaBaseInt p : baseField p)) (r := 2 * (p : ℚ)) ?_ ?_ (by positivity)
  · apply Subtype.ext
    change (((thetaBaseInt p : 𝓞 (baseField p)) : baseField p) : ℂ) ^ 2 = _
    rw [thetaBaseInt_coe_complex, sqrtTwoPrimeC_sq]; push_cast; rfl
  · exact adjoin_thetaBaseInt p

private lemma units_rank_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    NumberField.Units.rank (baseField p) = 1 :=
  NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal (finrank_baseField hp hp2)
    (IsTotallyReal.isReal (InfinitePlace.mk (baseField p).val.toRingHom))

private noncomputable def rawFundUnit2p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (𝓞 (baseField p))ˣ :=
  NumberField.Units.fundSystem (baseField p) ⟨0, by rw [units_rank_baseField hp hp2]; decide⟩

/-- The canonical fundamental unit $\varepsilon_{2p} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2p})}^\times$
for an odd prime $p$, uniquely normalized by $\varepsilon_{2p} > 1$ under the canonical real
embedding into $\mathbb{C}$. -/
noncomputable def fundamentalUnit2p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (𝓞 (baseField p))ˣ :=
  let g₀ := rawFundUnit2p p hp hp2
  let g₁ := if 0 < (((g₀ : 𝓞 (baseField p)) : baseField p) : ℂ).re then g₀ else -g₀
  if 1 < (((g₁ : 𝓞 (baseField p)) : baseField p) : ℂ).re then g₁ else g₁⁻¹

private lemma neg_zpow_eq_or_neg {G : Type*} [CommGroup G] [HasDistribNeg G] (x : G) (m : ℤ) :
    (-x) ^ m = x ^ m ∨ (-x) ^ m = -(x ^ m) := by
  have hneg : -x = (-1 : G) * x := by simp
  rw [hneg, mul_zpow]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have h1 : (-1 : G) ^ (k + k) = (((-1 : G) ^ (2 : ℤ)) ^ k) := by
      rw [← zpow_mul]; congr 1; omega
    rw [h1, show (-1 : G) ^ (2 : ℤ) = 1 by simp, one_zpow, one_mul]
  · right
    have h1 : (-1 : G) ^ (2 * k + 1) = (((-1 : G) ^ (2 : ℤ)) ^ k) * (-1 : G) := by
      rw [zpow_add, zpow_mul, zpow_one]
    rw [h1, show (-1 : G) ^ (2 : ℤ) = 1 by simp, one_zpow, one_mul, neg_one_mul]

/-- Existence, generation modulo $\{\pm 1\}$, and uniqueness of the canonical fundamental unit
$\varepsilon_{2p} > 1$ of $\mathcal{O}_{\mathbb{Q}(\sqrt{2p})}^\times$. -/
theorem fundamentalUnit2p_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 < (((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) : ℂ).re ∧
      (∀ u : (𝓞 (baseField p))ˣ,
        ∃ n : ℤ, u = fundamentalUnit2p p hp hp2 ^ n ∨ u = -(fundamentalUnit2p p hp hp2 ^ n)) ∧
      (∀ ε' : (𝓞 (baseField p))ˣ,
        1 < (((ε' : 𝓞 (baseField p)) : baseField p) : ℂ).re →
        (∀ u : (𝓞 (baseField p))ˣ, ∃ n : ℤ, u = ε' ^ n ∨ u = -(ε' ^ n)) →
        ε' = fundamentalUnit2p p hp hp2) := by
  let i₀ : Fin (NumberField.Units.rank (baseField p)) :=
    ⟨0, by rw [units_rank_baseField hp hp2]; decide⟩
  let g₀ := rawFundUnit2p p hp hp2
  let g₁ : (𝓞 (baseField p))ˣ :=
    if 0 < (((g₀ : 𝓞 (baseField p)) : baseField p) : ℂ).re then g₀ else -g₀
  have hg₀_ntors : g₀ ∉ NumberField.Units.torsion (baseField p) :=
    NumberField.Units.fundSystem_notMem_torsion i₀
  have h1_tors : (1 : (𝓞 (baseField p))ˣ) ∈ NumberField.Units.torsion (baseField p) :=
    Subgroup.one_mem _
  have hneg1_tors : (-1 : (𝓞 (baseField p))ˣ) ∈ NumberField.Units.torsion (baseField p) :=
    (CommGroup.mem_torsion (-1 : (𝓞 (baseField p))ˣ)).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by norm_num⟩)
  have hg₀_ne1 : g₀ ≠ 1 := fun h => hg₀_ntors (h ▸ h1_tors)
  have hg₀_neneg1 : g₀ ≠ -1 := fun h => hg₀_ntors (h ▸ hneg1_tors)
  have hg₀_re_ne0 : (((g₀ : 𝓞 (baseField p)) : baseField p) : ℂ).re ≠ 0 := by
    rw [← unitReHom_coe]; exact Units.ne_zero (unitReHom p g₀)
  have hneg_re : ∀ u : (𝓞 (baseField p))ˣ,
      (((-u : (𝓞 (baseField p))ˣ) : baseField p) : ℂ).re =
        -(((u : 𝓞 (baseField p)) : baseField p) : ℂ).re := by
    intro u; change baseFieldReHom p (-((u : 𝓞 (baseField p)) : baseField p)) = _
    exact map_neg (baseFieldReHom p) _
  have hg₁_pos : 0 < (((g₁ : 𝓞 (baseField p)) : baseField p) : ℂ).re := by
    dsimp [g₁]
    split_ifs with h
    · exact h
    · rw [hneg_re]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hg₀_re_ne0)
  have hg₁_ne1 : (((g₁ : 𝓞 (baseField p)) : baseField p) : ℂ).re ≠ 1 := by
    intro hre1
    have hu1 : unitReHom p g₁ = 1 := Units.ext hre1
    have hg₁_eq1 : g₁ = 1 := unitReHom_injective p (hu1.trans (map_one _).symm)
    dsimp [g₁] at hg₁_eq1
    split_ifs at hg₁_eq1 with h
    · exact hg₀_ne1 hg₁_eq1
    · exact hg₀_neneg1 (neg_eq_iff_eq_neg.mp hg₁_eq1)
  have hε_def : fundamentalUnit2p p hp hp2 =
      if 1 < (((g₁ : 𝓞 (baseField p)) : baseField p) : ℂ).re then g₁ else g₁⁻¹ := rfl
  have hε_gt1 : 1 < (((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) : ℂ).re := by
    rw [hε_def]
    split_ifs with h
    · exact h
    · have hlt1 : (((g₁ : 𝓞 (baseField p)) : baseField p) : ℂ).re < 1 :=
        lt_of_le_of_ne (le_of_not_gt h) hg₁_ne1
      have hinv : (((g₁⁻¹ : (𝓞 (baseField p))ˣ) : baseField p) : ℂ).re =
          (((g₁ : 𝓞 (baseField p)) : baseField p) : ℂ).re⁻¹ := by
        rw [← unitReHom_coe, map_inv, Units.val_inv_eq_inv_val, unitReHom_coe]
      rw [hinv]
      exact one_lt_inv₀ hg₁_pos |>.mpr hlt1
  have hg₁_from_ε : ∃ s : ℤ, g₁ = fundamentalUnit2p p hp hp2 ^ s := by
    rw [hε_def]
    split_ifs
    · exact ⟨1, (zpow_one _).symm⟩
    · exact ⟨-1, by simp⟩
  have hg₀_from_ε : ∃ s : ℤ, g₀ = fundamentalUnit2p p hp hp2 ^ s ∨
      g₀ = -(fundamentalUnit2p p hp hp2 ^ s) := by
    obtain ⟨s, hs⟩ := hg₁_from_ε
    refine ⟨s, ?_⟩
    dsimp [g₁] at hs
    split_ifs at hs
    · exact Or.inl hs
    · exact Or.inr (neg_eq_iff_eq_neg.mp hs)
  have hgen : ∀ u : (𝓞 (baseField p))ˣ,
      ∃ n : ℤ, u = fundamentalUnit2p p hp hp2 ^ n ∨ u = -(fundamentalUnit2p p hp hp2 ^ n) := by
    intro u
    let eqv := NumberField.unitsMulEquivTorsionProdMultiplicative (baseField p)
    rcases heqv : eqv u with ⟨ζ, e⟩
    have hu_eq : u = (ζ : (𝓞 (baseField p))ˣ) *
        ∏ i, NumberField.Units.fundSystem (baseField p) i ^ Multiplicative.toAdd e i := by
      have hsymm := eqv.symm_apply_apply u
      rw [heqv] at hsymm
      rw [← hsymm]
      exact NumberField.unitsMulEquivTorsionProdMultiplicative_symm_apply (baseField p) ζ e
    have hprod : (∏ i, NumberField.Units.fundSystem (baseField p) i ^ Multiplicative.toAdd e i) =
        g₀ ^ (Multiplicative.toAdd e i₀) := by
      refine Finset.prod_eq_single i₀ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ i₀)).elim)
      exfalso; apply hj; apply Fin.ext
      have hj2 := j.2
      have hr1 := units_rank_baseField hp hp2
      change j.1 = 0
      omega
    rw [hprod] at hu_eq
    have hζ : (ζ : (𝓞 (baseField p))ˣ) = 1 ∨ (ζ : (𝓞 (baseField p))ˣ) = -1 :=
      TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
        (IsTotallyReal.isReal (InfinitePlace.mk (baseField p).val.toRingHom)) ζ
    obtain ⟨s, hs | hs⟩ := hg₀_from_ε
    · refine ⟨s * Multiplicative.toAdd e i₀, ?_⟩
      have hpow : g₀ ^ (Multiplicative.toAdd e i₀) =
          fundamentalUnit2p p hp hp2 ^ (s * Multiplicative.toAdd e i₀) := by
        rw [hs, zpow_mul]
      rcases hζ with hζ1 | hζ1 <;> rw [hu_eq, hζ1, hpow] <;> simp
    · refine ⟨s * Multiplicative.toAdd e i₀, ?_⟩
      have hpow : g₀ ^ (Multiplicative.toAdd e i₀) =
          fundamentalUnit2p p hp hp2 ^ (s * Multiplicative.toAdd e i₀) ∨
          g₀ ^ (Multiplicative.toAdd e i₀) =
            -(fundamentalUnit2p p hp hp2 ^ (s * Multiplicative.toAdd e i₀)) := by
        rw [hs]
        rcases neg_zpow_eq_or_neg (fundamentalUnit2p p hp hp2 ^ s)
            (Multiplicative.toAdd e i₀) with hp1 | hp1
        · left; rw [hp1, ← zpow_mul]
        · right; rw [hp1, ← zpow_mul]
      rcases hpow with hp1 | hp1 <;> rcases hζ with hζ1 | hζ1 <;> rw [hu_eq, hζ1, hp1] <;> simp
  refine ⟨hε_gt1, hgen, ?_⟩
  intro ε' hε'_gt1 hε'_gen
  have hzpow_pos : ∀ (v : (𝓞 (baseField p))ˣ) (m : ℤ),
      1 < (((v : 𝓞 (baseField p)) : baseField p) : ℂ).re →
      (1 < (((v ^ m : (𝓞 (baseField p))ˣ) : baseField p) : ℂ).re → 0 < m) ∧
      0 < (((v ^ m : (𝓞 (baseField p))ˣ) : baseField p) : ℂ).re := by
    intro v m hv
    have hval : (((v ^ m : (𝓞 (baseField p))ˣ) : baseField p) : ℂ).re =
        ((((v : 𝓞 (baseField p)) : baseField p) : ℂ).re) ^ m := by
      rw [← unitReHom_coe, map_zpow, Units.val_zpow_eq_zpow_val, unitReHom_coe]
    rw [hval]
    refine ⟨fun h1 => ?_, zpow_pos (by linarith) m⟩
    by_contra hm
    have hle1 : ((((v : 𝓞 (baseField p)) : baseField p) : ℂ).re) ^ m ≤ 1 :=
      zpow_le_one_of_nonpos₀ hv.le (le_of_not_gt hm)
    linarith
  obtain ⟨m, hm | hm⟩ := hgen ε'
  · have hm_pos : 0 < m := (hzpow_pos _ m hε_gt1).1 (hm ▸ hε'_gt1)
    obtain ⟨k, hk | hk⟩ := hε'_gen (fundamentalUnit2p p hp hp2)
    · have hk_pos : 0 < k := (hzpow_pos _ k hε'_gt1).1 (hk ▸ hε_gt1)
      have hre_eq : ((((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) : ℂ).re) ^
          (m * k) =
          ((((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) : ℂ).re) ^
            (1 : ℤ) := by
        rw [zpow_one, ← unitReHom_coe]
        calc ((((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) : ℂ).re) ^ (m * k)
            = ((unitReHom p (fundamentalUnit2p p hp hp2 ^ (m * k)) : ℝˣ) : ℝ) := by
                rw [map_zpow, Units.val_zpow_eq_zpow_val, unitReHom_coe]
          _ = ((unitReHom p (fundamentalUnit2p p hp hp2) : ℝˣ) : ℝ) := by
                rw [zpow_mul, ← hm, ← hk]
      have hmk1 : m * k = 1 :=
        zpow_right_injective₀ (by linarith) hε_gt1.ne' hre_eq
      have hm1 : m = 1 := by nlinarith
      rw [hm, hm1, zpow_one]
    · have hpos := (hzpow_pos _ k hε'_gt1).2
      rw [hk, hneg_re] at hε_gt1
      linarith
  · have hpos := (hzpow_pos _ m hε_gt1).2
    rw [hm, hneg_re] at hε'_gt1
    linarith

private lemma norm_unit_eq_one_or_neg_one (p : ℕ) (u : (𝓞 (baseField p))ˣ) :
    Algebra.norm ℚ ((u : 𝓞 (baseField p)) : baseField p) = 1 ∨
      Algebra.norm ℚ ((u : 𝓞 (baseField p)) : baseField p) = -1 := by
  have hmul : Algebra.norm ℤ (u : 𝓞 (baseField p)) *
      Algebra.norm ℤ ((u⁻¹ : (𝓞 (baseField p))ˣ) : 𝓞 (baseField p)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h1, _⟩ | ⟨h1, _⟩
  · left; rw [← Algebra.coe_norm_int, h1]; norm_num
  · right; rw [← Algebra.coe_norm_int, h1]; norm_num

/-- Dichotomy for the norm of the fundamental unit: $N(\varepsilon_{2p}) \in \{1, -1\}$. -/
theorem norm_fundamentalUnit2p_dichotomy {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 ∨
      Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1 :=
  norm_unit_eq_one_or_neg_one p (fundamentalUnit2p p hp hp2)

private lemma norm_zpow_unit (p : ℕ) (v : (𝓞 (baseField p))ˣ) (n : ℤ) :
    Algebra.norm ℚ (((v ^ n : (𝓞 (baseField p))ˣ) : 𝓞 (baseField p)) : baseField p) =
      (Algebra.norm ℚ ((v : 𝓞 (baseField p)) : baseField p)) ^ n := by
  let φ : (𝓞 (baseField p))ˣ →* ℚˣ :=
    Units.map ((Algebra.norm ℚ).comp
      (algebraMap (𝓞 (baseField p)) (baseField p)).toMonoidHom)
  change ((φ (v ^ n) : ℚˣ) : ℚ) = (((φ v : ℚˣ) : ℚ)) ^ n
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

private lemma norm_neg_unit {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v : (𝓞 (baseField p))ˣ) :
    Algebra.norm ℚ (((-v : (𝓞 (baseField p))ˣ) : 𝓞 (baseField p)) : baseField p) =
      Algebra.norm ℚ ((v : 𝓞 (baseField p)) : baseField p) := by
  have hneg : (((-v : (𝓞 (baseField p))ˣ) : 𝓞 (baseField p)) : baseField p) =
      (-1 : baseField p) * ((v : 𝓞 (baseField p)) : baseField p) := by
    simp
  rw [hneg, map_mul]
  have hn1 : Algebra.norm ℚ (-1 : baseField p) = 1 := by
    rw [show (-1 : baseField p) = algebraMap ℚ (baseField p) (-1) by simp,
      Algebra.norm_algebraMap, finrank_baseField hp hp2]
    norm_num
  rw [hn1, one_mul]

/-- $N(\varepsilon_{2p}) = -1$ if and only if $\mathcal{O}_{\mathbb{Q}(\sqrt{2p})}^\times$ contains
some unit of norm $-1$. -/
theorem norm_fundamentalUnit2p_eq_neg_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1 ↔
      ∃ u : (𝓞 (baseField p))ˣ, Algebra.norm ℚ ((u : 𝓞 (baseField p)) : baseField p) = -1 := by
  refine ⟨fun h => ⟨fundamentalUnit2p p hp hp2, h⟩, ?_⟩
  rintro ⟨u, hu⟩
  rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hneg1
  · obtain ⟨n, rfl | rfl⟩ := (fundamentalUnit2p_spec hp hp2).2.1 u
    · rw [norm_zpow_unit, h1, one_zpow] at hu; norm_num at hu
    · rw [norm_neg_unit hp hp2, norm_zpow_unit, h1, one_zpow] at hu; norm_num at hu
  · exact hneg1

/-- $N(\varepsilon_{2p}) = 1$ if and only if every unit in
$\mathcal{O}_{\mathbb{Q}(\sqrt{2p})}^\times$ has norm $1$. -/
theorem norm_fundamentalUnit2p_eq_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 ↔
      ∀ u : (𝓞 (baseField p))ˣ, Algebra.norm ℚ ((u : 𝓞 (baseField p)) : baseField p) = 1 := by
  refine ⟨fun h1 u => ?_, fun hall => hall (fundamentalUnit2p p hp hp2)⟩
  obtain ⟨n, rfl | rfl⟩ := (fundamentalUnit2p_spec hp hp2).2.1 u
  · rw [norm_zpow_unit, h1, one_zpow]
  · rw [norm_neg_unit hp hp2, norm_zpow_unit, h1, one_zpow]

/-- The narrow class number $h^+(k)$ equals the ordinary class number $h(k)$ if and only if
$N(\varepsilon_{2p}) = -1$. -/
theorem card_narrowClassGroup_eq_classNumber_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (NarrowClassGroup (baseField p)) = NumberField.classNumber (baseField p) ↔
      Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = -1 := by
  have hcls : NumberField.classNumber (baseField p) = Nat.card (ClassGroup (𝓞 (baseField p))) := by
    rw [NumberField.classNumber, Nat.card_eq_fintype_card]
  have hd_pos : 0 < 2 * (p : ℤ) := by have := hp.pos; positivity
  rw [hcls, NumberField.NarrowClassGroup.card_eq_card_classGroup_iff_exists_norm_eq_neg_one
    (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p) hd_pos,
    norm_fundamentalUnit2p_eq_neg_one_iff hp hp2]

/-- The narrow class number $h^+(k)$ equals $2 h(k)$ if and only if $N(\varepsilon_{2p}) = 1$. -/
theorem card_narrowClassGroup_eq_two_mul_classNumber_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (NarrowClassGroup (baseField p)) = 2 * NumberField.classNumber (baseField p) ↔
      Algebra.norm ℚ ((fundamentalUnit2p p hp hp2 : 𝓞 (baseField p)) : baseField p) = 1 := by
  have hcls : NumberField.classNumber (baseField p) = Nat.card (ClassGroup (𝓞 (baseField p))) := by
    rw [NumberField.classNumber, Nat.card_eq_fintype_card]
  have hd_pos : 0 < 2 * (p : ℤ) := by have := hp.pos; positivity
  constructor
  · intro h2
    rcases norm_fundamentalUnit2p_dichotomy hp hp2 with h1 | hneg1
    · exact h1
    · have heq := (card_narrowClassGroup_eq_classNumber_iff hp hp2).mpr hneg1
      have hpos : 0 < NumberField.classNumber (baseField p) := NumberField.classNumber_pos _
      omega
  · intro h1
    rw [hcls]
    have hfn :=
      TauCeti.NumberField.NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
        (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p) hd_pos
    apply hfn
    intro u
    rw [(norm_fundamentalUnit2p_eq_one_iff hp hp2).mp h1 u]
    norm_num

/-! ### 3. Narrow $2$-rank $1$, cyclic $2$-Sylow subgroups, and Hilbert class field bridges -/

/-- The narrow class group of $k = \mathbb{Q}(\sqrt{2p})$ has $2$-rank $1$ for every odd prime
$p$. -/
theorem narrowTwoRank_baseField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    NumberField.NarrowClassGroup.twoRank (baseField p) = 1 := by
  rw [TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one
    (minpoly_thetaBaseInt hp hp2) (adjoin_thetaBaseInt p) (squarefree_two_mul_prime hp hp2),
    (ramifiedPrimes_baseField hp hp2).2]

private lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma isCyclic_of_card_eq_two_pow_of_twoTorsion_le :
    ∀ (k : ℕ) {P : Type*} [CommGroup P] [Finite P],
      Nat.card P = 2 ^ k → Nat.card {x : P // x ^ 2 = 1} ≤ 2 → IsCyclic P
  | 0, P, _, _, hk, _ => by
      have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hk.le
      exact isCyclic_of_subsingleton
  | 1, P, _, _, hk, _ => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact isCyclic_of_prime_card hk
  | k + 2, P, _, _, hk, h2 => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let sqHom : P →* P :=
        { toFun := fun x => x ^ 2, map_one' := one_pow 2, map_mul' := fun x y => mul_pow x y 2 }
      have hker_le : Nat.card sqHom.ker ≤ 2 :=
        (Nat.card_le_card_of_injective (fun x : sqHom.ker => (⟨x.1, x.2⟩ : {x : P // x ^ 2 = 1}))
          fun a b hab => by ext; exact congrArg Subtype.val hab).trans h2
      obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 2
        (by rw [hk]; exact dvd_pow_self 2 (by omega))
      have hc_ne1 : c ≠ 1 := fun h => by rw [h, orderOf_one] at hc; omega
      have hc_ker : c ∈ sqHom.ker := by change c ^ 2 = 1; rw [← hc, pow_orderOf_eq_one]
      have hker_gt1 : 1 < Nat.card sqHom.ker := by
        have : Nontrivial sqHom.ker :=
          ⟨⟨1, sqHom.ker.one_mem⟩, ⟨c, hc_ker⟩, fun h => hc_ne1 (congrArg Subtype.val h).symm⟩
        exact Finite.one_lt_card
      have hker_eq : Nat.card sqHom.ker = 2 := by omega
      have hrange_card : Nat.card sqHom.range = 2 ^ (k + 1) := by
        have hmul := Subgroup.card_mul_index sqHom.ker
        have hind : sqHom.ker.index = Nat.card sqHom.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
        rw [hker_eq, hind, hk, pow_succ' 2 (k + 1)] at hmul; omega
      have hrange_tors : Nat.card {y : sqHom.range // y ^ 2 = 1} ≤ 2 :=
        (Nat.card_le_card_of_injective
          (fun y : {y : sqHom.range // y ^ 2 = 1} =>
            (⟨y.1.1, congrArg Subtype.val y.2⟩ : {x : P // x ^ 2 = 1}))
          fun a b hab => Subtype.ext (Subtype.ext (congrArg (·.1) hab))).trans h2
      have : IsCyclic sqHom.range :=
        isCyclic_of_card_eq_two_pow_of_twoTorsion_le (k + 1) hrange_card hrange_tors
      obtain ⟨y₀, hy₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := sqHom.range)
      rw [hrange_card] at hy₀
      obtain ⟨g, hg⟩ := y₀.2
      have hg2_ord : orderOf (g ^ 2) = 2 ^ (k + 1) := by
        have hcoe : (y₀ : P) = g ^ 2 := hg.symm
        rw [← hcoe, Subgroup.orderOf_coe, hy₀]
      obtain ⟨j, hj_le, hj_eq⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp (hk ▸ orderOf_dvd_natCard g)
      have hj_gt : k + 1 < j := by
        by_contra hle; push Not at hle
        have hg_pow : g ^ (2 ^ (k + 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hj_eq ▸ pow_dvd_pow 2 hle)
        have hg2_pow : (g ^ 2) ^ (2 ^ k) = 1 := by rw [← pow_mul, ← pow_succ' 2 k, hg_pow]
        have hdvd_k := orderOf_dvd_iff_pow_eq_one.mpr hg2_pow
        rw [hg2_ord] at hdvd_k
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        exact absurd (Nat.le_of_dvd (by positivity) hdvd_k) (by omega)
      exact isCyclic_of_orderOf_eq_card g (by rw [hj_eq, show j = k + 2 by omega, hk])

private lemma isCyclic_sylow_two_of_twoTorsion_le {G : Type*} [CommGroup G] [Finite G]
    (h2G : Nat.card {g : G // g ^ 2 = 1} ≤ 2) (P : Sylow 2 G) : IsCyclic P := by
  have h2P : Nat.card {x : P // x ^ 2 = 1} ≤ 2 :=
    (Nat.card_le_card_of_injective
      (fun x : {x : P // x ^ 2 = 1} => (⟨x.1.1, congrArg Subtype.val x.2⟩ : {g : G // g ^ 2 = 1}))
      fun a b hab => Subtype.ext (Subtype.ext (congrArg (·.1) hab))).trans h2G
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  exact isCyclic_of_card_eq_two_pow_of_twoTorsion_le k hk h2P

/-- The $2$-torsion subgroup $\{C \in \mathrm{Cl}^+(\mathbb{Q}(\sqrt{2p})) \mid C^2 = 1\}$ has
exact cardinality $2$ for every odd prime $p$. -/
theorem card_twoTorsion_narrowClassGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {C : NarrowClassGroup (baseField p) // C ^ 2 = 1} = 2 := by
  rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion]
  change Nat.card (NumberField.NarrowClassGroup.ElementaryTwoQuotient (baseField p)) = 2
  rw [NumberField.NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank,
    narrowTwoRank_baseField hp hp2, pow_one]

/-- Every $2$-Sylow subgroup of $\mathrm{Cl}^+(\mathbb{Q}(\sqrt{2p}))$ is cyclic. -/
theorem isCyclic_sylow_two_narrowClassGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Sylow 2 (NarrowClassGroup (baseField p))) : IsCyclic P :=
  isCyclic_sylow_two_of_twoTorsion_le (card_twoTorsion_narrowClassGroup hp hp2).le P

/-- Every $2$-Sylow subgroup of $\mathrm{Cl}(\mathbb{Q}(\sqrt{2p}))$ is cyclic
(`Hcf-2p.tex:126`). -/
theorem isCyclic_sylow_two_classGroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P : Sylow 2 (ClassGroup (𝓞 (baseField p)))) : IsCyclic P := by
  have h2 : Nat.card {C : ClassGroup (𝓞 (baseField p)) // C ^ 2 = 1} ≤ 2 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      ClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank]
    have hle := (NumberField.NarrowClassGroup.classGroupTwoRank_le_twoRank (baseField p)).trans
      (narrowTwoRank_baseField hp hp2).le
    exact (Nat.pow_le_pow_right (by decide) hle).trans (by norm_num)
  exact isCyclic_sylow_two_of_twoTorsion_le h2 P

private lemma coprime_two_pow_sylow_index {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (n : ℕ) : Nat.Coprime (2 ^ n) P.index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr P.not_dvd_index).pow_left n

private noncomputable def sylowTwoRetract {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) : G →* P :=
  let b : ℤ := Nat.gcdB (Nat.card P) P.index
  have hmem : ∀ x : G, x ^ ((P.index : ℤ) * b) ∈ P.toSubgroup := fun x => by
    have hxP : x ^ P.index ∈ P.toSubgroup := by
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' P.toSubgroup (x ^ P.index)) = 1
      rw [map_pow]; exact pow_natCard_eq_one _
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem P.toSubgroup hxP b
  { toFun := fun x => ⟨x ^ ((P.index : ℤ) * b), hmem x⟩
    map_one' := Subtype.ext (one_zpow _)
    map_mul' := fun x y => Subtype.ext (mul_zpow x y _) }

private lemma sylowTwoRetract_coe {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (y : P) : sylowTwoRetract P (y : G) = y := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop : Nat.Coprime (Nat.card P) P.index := hk ▸ coprime_two_pow_sylow_index P k
  have hbez := Nat.gcd_eq_gcd_ab (Nat.card P) P.index
  rw [hcop.gcd_eq_one] at hbez
  push_cast at hbez
  apply Subtype.ext
  change (y : G) ^ ((P.index : ℤ) * Nat.gcdB (Nat.card P) P.index) = (y : G)
  have hexp : (P.index : ℤ) * Nat.gcdB (Nat.card P) P.index =
      1 - (Nat.card P : ℤ) * Nat.gcdA (Nat.card P) P.index := by linarith
  have hy1 : (y : G) ^ (Nat.card P) = 1 := by
    rw [← Subgroup.coe_pow, pow_natCard_eq_one, Subgroup.coe_one]
  rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hy1, one_zpow]
  simp

private lemma pow_sylow_index_of_mul_retract_inv {G : Type*} [CommGroup G] [Finite G]
    (P : Sylow 2 G) (x : G) : (x * ((sylowTwoRetract P x : P) : G)⁻¹) ^ P.index = 1 := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop : Nat.Coprime (Nat.card P) P.index := hk ▸ coprime_two_pow_sylow_index P k
  have hbez := Nat.gcd_eq_gcd_ab (Nat.card P) P.index
  rw [hcop.gcd_eq_one] at hbez
  push_cast at hbez
  let a := Nat.gcdA (Nat.card P) P.index
  let b := Nat.gcdB (Nat.card P) P.index
  have hxa : x * ((sylowTwoRetract P x : P) : G)⁻¹ = x ^ ((Nat.card P : ℤ) * a) := by
    change x * (x ^ ((P.index : ℤ) * b))⁻¹ = x ^ ((Nat.card P : ℤ) * a)
    rw [← zpow_neg]
    nth_rw 1 [← zpow_one x]
    rw [← zpow_add]
    congr 1; linarith
  rw [hxa, ← zpow_natCast, ← zpow_mul]
  have hmul : (Nat.card P : ℤ) * a * (P.index : ℤ) = (Nat.card G : ℤ) * a := by
    have hG := Subgroup.card_mul_index P.toSubgroup
    have hGZ : (Nat.card P : ℤ) * (P.index : ℤ) = (Nat.card G : ℤ) := by exact_mod_cast hG
    linear_combination a * hGZ
  rw [hmul, zpow_mul, zpow_natCast, pow_natCard_eq_one, one_zpow]

private lemma cyclic_subgroup_eq_zpowers {P : Type*} [CommGroup P] [Finite P]
    {g : P} (hg_ord : orderOf g = Nat.card P) (B : Subgroup P) :
    B = Subgroup.zpowers (g ^ B.index) := by
  have hmem : g ^ B.index ∈ B := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' B (g ^ B.index)) = 1
    rw [map_pow]; exact pow_natCard_eq_one _
  have hle : Subgroup.zpowers (g ^ B.index) ≤ B := Subgroup.zpowers_le.mpr hmem
  have hdvd : B.index ∣ Nat.card P := Subgroup.index_dvd_card B
  have hcard_z : Nat.card (Subgroup.zpowers (g ^ B.index)) = Nat.card B := by
    rw [Nat.card_zpowers, orderOf_pow, hg_ord, Nat.gcd_eq_right hdvd]
    have hmul := Subgroup.card_mul_index B
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero B.index_ne_zero_of_finite) hmul.symm
  exact (@Subgroup.eq_of_le_of_card_ge _ _ (Subgroup.zpowers (g ^ B.index)) B _
    hle hcard_z.symm.le).symm

private lemma exists_subgroup_index_two_pow_cyclic_quotient {G : Type*} [CommGroup G] [Finite G]
    (h2G : Nat.card {g : G // g ^ 2 = 1} ≤ 2) {m : ℕ} (hdvd : 2 ^ m ∣ Nat.card G) :
    ∃ K : Subgroup G, K.index = 2 ^ m ∧ IsCyclic (G ⧸ K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have _ : IsCyclic P := isCyclic_sylow_two_of_twoTorsion_le h2G P
  have hdvdP : 2 ^ m ∣ Nat.card P := by
    have hG := Subgroup.card_mul_index P.toSubgroup
    rw [← hG] at hdvd
    exact (coprime_two_pow_sylow_index P m).dvd_of_dvd_mul_right hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  let S : Subgroup P := Subgroup.zpowers (g ^ (2 ^ m))
  have _ : IsCyclic (P ⧸ S) :=
    isCyclic_of_surjective (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective S)
  have hS_ind : S.index = 2 ^ m := by
    have hcardS : Nat.card S = Nat.card P / 2 ^ m := by
      rw [Nat.card_zpowers, orderOf_pow, hg, Nat.gcd_eq_right hdvdP]
    have hmul := Subgroup.card_mul_index S
    have hpos : 0 < Nat.card P / 2 ^ m :=
      Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvdP) (by positivity)
    rw [hcardS] at hmul
    have hP_eq := Nat.div_mul_cancel hdvdP
    nlinarith
  let π := sylowTwoRetract P
  have hπ_surj : Function.Surjective π := fun y => ⟨y, sylowTwoRetract_coe P y⟩
  let φ : G →* P ⧸ S := (QuotientGroup.mk' S).comp π
  have hφ_surj : Function.Surjective φ := (QuotientGroup.mk'_surjective S).comp hπ_surj
  have hker : φ.ker = S.comap π := by ext x; simp [φ, QuotientGroup.eq_one_iff]
  let eqv : G ⧸ S.comap π ≃* P ⧸ S :=
    (QuotientGroup.congr (S.comap π) φ.ker (MulEquiv.refl G)
      (by simpa [Subgroup.map_id] using hker.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  refine ⟨S.comap π, ?_, isCyclic_of_surjective eqv.symm eqv.symm.surjective⟩
  change Nat.card (G ⧸ S.comap π) = 2 ^ m
  rw [Nat.card_congr eqv.toEquiv]; exact hS_ind

private lemma subgroup_le_iff_two_pow_dvd_index {G : Type*} [CommGroup G] [Finite G]
    (h2G : Nat.card {g : G // g ^ 2 = 1} ≤ 2) {m : ℕ} {K₁ : Subgroup G}
    (hK₁ : K₁.index = 2 ^ m) (K₂ : Subgroup G) : K₂ ≤ K₁ ↔ 2 ^ m ∣ K₂.index := by
  refine ⟨fun h => by rw [← Subgroup.relIndex_mul_index h, hK₁]; exact dvd_mul_left _ _, ?_⟩
  intro hdvd₂
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have _ : IsCyclic P := isCyclic_sylow_two_of_twoTorsion_le h2G P
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  let A : Subgroup P := K₂.subgroupOf P.toSubgroup
  let B : Subgroup P := K₁.subgroupOf P.toSubgroup
  have hB_dvd : B.index ∣ 2 ^ m := by
    let ψ : P →* G ⧸ K₁ := (QuotientGroup.mk' K₁).comp P.toSubgroup.subtype
    have hker : ψ.ker = B := by
      ext z; simp [ψ, B, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hinj : Function.Injective (QuotientGroup.kerLift ψ) := QuotientGroup.kerLift_injective ψ
    have hdvd_q : Nat.card (P ⧸ ψ.ker) ∣ Nat.card (G ⧸ K₁) :=
      Subgroup.card_dvd_of_injective (QuotientGroup.kerLift ψ) hinj
    rwa [hker, show Nat.card (G ⧸ K₁) = K₁.index from rfl, hK₁] at hdvd_q
  have hA_dvd : 2 ^ m ∣ A.index := by
    have hA_eq : (K₂ ⊓ P.toSubgroup).subgroupOf P.toSubgroup = A := by
      ext z; simp [A, Subgroup.mem_subgroupOf]
    have hcardA_inf : Nat.card A = Nat.card ↥(K₂ ⊓ P.toSubgroup) := by
      rw [← hA_eq]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
    obtain ⟨c, hc⟩ : Nat.card A ∣ Nat.card K₂ := by
      rw [hcardA_inf]; exact Subgroup.card_dvd_of_le inf_le_left
    have h1 := Subgroup.card_mul_index K₂
    have h2 := Subgroup.card_mul_index P.toSubgroup
    have h3 := Subgroup.card_mul_index A
    have hrel : Nat.card A * (c * K₂.index) = Nat.card A * (A.index * P.index) := by
      calc Nat.card A * (c * K₂.index)
          = (Nat.card A * c) * K₂.index := by ring
        _ = Nat.card K₂ * K₂.index := by rw [← hc]
        _ = Nat.card G := h1
        _ = Nat.card P * P.index := h2.symm
        _ = Nat.card A * (A.index * P.index) := by rw [← h3]; ring
    have hcancel : c * K₂.index = A.index * P.index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos hrel
    have hdvd_prod : 2 ^ m ∣ P.index * A.index := by
      rw [mul_comm, ← hcancel]; exact dvd_mul_of_dvd_right hdvd₂ c
    exact (coprime_two_pow_sylow_index P m).dvd_of_dvd_mul_left hdvd_prod
  have hAB : A ≤ B := by
    rw [cyclic_subgroup_eq_zpowers hg A, cyclic_subgroup_eq_zpowers hg B, Subgroup.zpowers_le]
    obtain ⟨q, hq⟩ := hB_dvd.trans hA_dvd
    rw [hq, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) q
  intro x hx
  let y := x * ((sylowTwoRetract P x : P) : G)⁻¹
  have hy_K₁ : y ∈ K₁ := by
    rw [← QuotientGroup.eq_one_iff]
    have hy1 : (QuotientGroup.mk y : G ⧸ K₁) ^ P.index = 1 := by
      change (QuotientGroup.mk' K₁ y) ^ P.index = 1
      rw [← map_pow, pow_sylow_index_of_mul_retract_inv P x, map_one]
    have hy2 : (QuotientGroup.mk y : G ⧸ K₁) ^ (2 ^ m) = 1 := by
      have hcard : Nat.card (G ⧸ K₁) = 2 ^ m := hK₁
      rw [← hcard]; exact pow_natCard_eq_one _
    have hcop := (coprime_two_pow_sylow_index P m).symm
    have hbez := Nat.gcd_eq_gcd_ab P.index (2 ^ m)
    rw [hcop.gcd_eq_one] at hbez
    have hbezZ : (1 : ℤ) = (P.index : ℤ) * Nat.gcdA P.index (2 ^ m) +
        ((2 ^ m : ℕ) : ℤ) * Nat.gcdB P.index (2 ^ m) := by exact_mod_cast hbez
    calc (QuotientGroup.mk y : G ⧸ K₁)
        = (QuotientGroup.mk y : G ⧸ K₁) ^ (1 : ℤ) := (zpow_one _).symm
      _ = (QuotientGroup.mk y : G ⧸ K₁) ^
            ((P.index : ℤ) * Nat.gcdA P.index (2 ^ m) +
              ((2 ^ m : ℕ) : ℤ) * Nat.gcdB P.index (2 ^ m)) := by rw [← hbezZ]
      _ = 1 := by
            rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, hy1, one_zpow, one_mul,
              zpow_natCast, hy2, one_zpow]
  have hπ_K₂ : sylowTwoRetract P x ∈ A := by
    change ((sylowTwoRetract P x : P) : G) ∈ K₂
    exact Subgroup.zpow_mem K₂ hx _
  have hx_eq : x = y * ((sylowTwoRetract P x : P) : G) := by simp [y]
  exact hx_eq ▸ Subgroup.mul_mem K₁ hy_K₁ (hAB hπ_K₂)

/-- Finite-prime unramifiedness bridge from `Algebra.IsUnramifiedIn` on nonzero primes of
$\mathcal{O}_K$ to `Algebra.IsUnramifiedAt` on `HeightOneSpectrum (𝓞 L)`. -/
theorem isUnramifiedAt_of_forall_isUnramifiedIn
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 L) 𝔭)
    (w : HeightOneSpectrum (𝓞 L)) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  let 𝔭 : Ideal (𝓞 K) := w.asIdeal.under (𝓞 K)
  have hne : 𝔭 ≠ ⊥ := fun hbot => Ideal.IsIntegral.under_ne_bot (R := 𝓞 K) w.ne_bot hbot
  have hlo : w.asIdeal.LiesOver 𝔭 := ⟨rfl⟩
  exact (h 𝔭 inferInstance hne) w.asIdeal w.isPrime hlo

private lemma isTotallyReal_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (h1 : IsTotallyReal F₁) : IsTotallyReal F₂ where
  isReal w := by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    ext y
    let φ : F₁ →+* ℂ := w.embedding.comp e.toRingHom
    have hreal : ComplexEmbedding.IsReal φ :=
      (InfinitePlace.isReal_mk_iff).mp (h1.isReal (InfinitePlace.mk φ))
    have hconj := congrFun (congrArg DFunLike.coe hreal) (e.symm y)
    simpa [φ] using hconj

/-- An intermediate field $E \supseteq \mathbb{Q}(\sqrt{2p})$ in $\mathbb{C}$ is unramified at all
infinite places over $\mathbb{Q}(\sqrt{2p})$ if and only if $E$ is totally real. -/
theorem isUnramifiedAtInfinitePlaces_iff_isTotallyReal {p : ℕ}
    (E : IntermediateField ℚ ℂ) (h : baseField p ≤ E) :
    IsUnramifiedAtInfinitePlaces (baseField p) (IntermediateField.extendScalars h) ↔
      IsTotallyReal E := by
  rw [NumberField.isUnramifiedAtInfinitePlaces_iff_isTotallyReal]
  let e : E ≃+* IntermediateField.extendScalars h :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  exact ⟨isTotallyReal_of_ringEquiv e.symm, isTotallyReal_of_ringEquiv e⟩

private lemma finrank_le_subfield_dvd {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : IntermediateField F E} (h : M ≤ N) :
    Module.finrank F M ∣ Module.finrank F N := by
  let _ : Algebra M N := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨Module.finrank M N, (Module.finrank_mul_finrank F M N).symm⟩

private noncomputable def algEquivFieldRange {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (ι : L →ₐ[K] M) : L ≃ₐ[K] ↥ι.fieldRange :=
  IntermediateField.topEquiv.symm.trans
    ((IntermediateField.equivMap (⊤ : IntermediateField K L) ι).trans
      (IntermediateField.equivOfEq (by ext x; simp [IntermediateField.mem_map])))

private lemma isAbelianGalois_of_algEquiv {K L L' : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] [hAb : IsAbelianGalois K L] (eL : L ≃ₐ[K] L') :
    IsAbelianGalois K L' :=
  { toIsGalois := eL.transfer_galois.mp hAb.toIsGalois
    is_comm := ⟨fun σ τ => (AlgEquiv.autCongr eL.symm).injective (by
      simpa only [map_mul] using
        hAb.is_comm.comm (AlgEquiv.autCongr eL.symm σ) (AlgEquiv.autCongr eL.symm τ))⟩ }

private lemma isUnramifiedAt_of_algEquiv {K L L' : Type*} [Field K]
    [Field L] [Algebra K L] [Field L'] [Algebra K L']
    (eL : L ≃ₐ[K] L')
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (w' : HeightOneSpectrum (𝓞 L')) :
    Algebra.IsUnramifiedAt (𝓞 K) w'.asIdeal := by
  let eO : 𝓞 L ≃ₐ[𝓞 K] 𝓞 L' := NumberField.RingOfIntegers.mapAlgEquiv eL
  let _ : Algebra (𝓞 L) (𝓞 L') := eO.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 L') :=
    IsScalarTower.of_algebraMap_eq fun x => (eO.commutes x).symm
  let pL : Ideal (𝓞 L) := w'.asIdeal.comap eO.toRingEquiv.toRingHom
  have _ : pL.IsPrime := Ideal.comap_isPrime eO.toRingEquiv.toRingHom w'.asIdeal
  have hpL_ne : pL ≠ ⊥ := by
    intro hbot
    have hmap : pL.map eO.toRingEquiv.toRingHom = w'.asIdeal :=
      Ideal.map_comap_of_surjective eO.toRingEquiv.toRingHom eO.surjective w'.asIdeal
    rw [hbot, Ideal.map_bot] at hmap
    exact w'.ne_bot hmap.symm
  let wL : HeightOneSpectrum (𝓞 L) := ⟨pL, inferInstance, hpL_ne⟩
  have _ : Algebra.IsUnramifiedAt (𝓞 K) pL := hunr wL
  have _ : w'.asIdeal.LiesOver pL := ⟨rfl⟩
  let eOL : 𝓞 L ≃ₐ[𝓞 L] 𝓞 L' := { eO.toRingEquiv with commutes' := fun _ => rfl }
  have _ : Algebra.FormallyUnramified (𝓞 L) (𝓞 L') := Algebra.FormallyUnramified.of_equiv eOL
  have _ : Algebra.FormallyUnramified (𝓞 L') (Localization.AtPrime w'.asIdeal) :=
    Algebra.FormallyUnramified.of_isLocalization w'.asIdeal.primeCompl
  have _ : Algebra.IsUnramifiedAt (𝓞 L) w'.asIdeal :=
    Algebra.FormallyUnramified.comp (𝓞 L) (𝓞 L') (Localization.AtPrime w'.asIdeal)
  exact Algebra.IsUnramifiedAt.comp (R := 𝓞 K) pL w'.asIdeal

private lemma fieldRange_le_narrowHilbert_of_unramified {K : Type} [Field K] [NumberField K]
    (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (ι : L →ₐ[K] SeparableClosure K)
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    ι.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField K := by
  let eL : L ≃ₐ[K] ↥ι.fieldRange := algEquivFieldRange ι
  have _ : FiniteDimensional K ↥ι.fieldRange := Module.Finite.equiv eL.toLinearEquiv
  have _ : NumberField ↥ι.fieldRange := { to_finiteDimensional := Module.Finite.trans K _ }
  have _ : IsAbelianGalois K ↥ι.fieldRange := isAbelianGalois_of_algEquiv eL
  have hfr_eq : (ι.fieldRange.val).fieldRange = ι.fieldRange := by
    ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← hfr_eq]
  exact (TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff ι.fieldRange.val).mpr
    (isUnramifiedAt_of_algEquiv eL hunr)

private lemma isUnramifiedAtInfinitePlaces_iff_fieldRange_le_hilbert {K : Type} [Field K]
    [NumberField K] [IsTotallyReal K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    IsUnramifiedAtInfinitePlaces K L ↔
      ι.fieldRange ≤ TauCeti.ClassFieldTheory.hilbertClassField K := by
  let eL : L ≃ₐ[K] ↥ι.fieldRange := algEquivFieldRange ι
  have _ : FiniteDimensional K ↥ι.fieldRange := Module.Finite.equiv eL.toLinearEquiv
  have _ : NumberField ↥ι.fieldRange := { to_finiteDimensional := Module.Finite.trans K _ }
  have _ : IsAbelianGalois K ↥ι.fieldRange := isAbelianGalois_of_algEquiv eL
  have hunr0 := isUnramifiedAt_of_algEquiv eL hunr
  have hfr_eq : (ι.fieldRange.val).fieldRange = ι.fieldRange := by
    ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hinf_iff : IsUnramifiedAtInfinitePlaces K L ↔
      IsUnramifiedAtInfinitePlaces K ↥ι.fieldRange := by
    rw [NumberField.isUnramifiedAtInfinitePlaces_iff_isTotallyReal,
      NumberField.isUnramifiedAtInfinitePlaces_iff_isTotallyReal]
    exact ⟨isTotallyReal_of_ringEquiv eL.toRingEquiv,
      isTotallyReal_of_ringEquiv eL.symm.toRingEquiv⟩
  have h1 := TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff ι.fieldRange.val
  rw [hfr_eq] at h1
  rw [hinf_iff, h1]
  exact ⟨fun h => ⟨hunr0, h⟩, fun h => h.2⟩

/-- Every finite abelian extension $L / \mathbb{Q}(\sqrt{2p})$ unramified at all finite primes has
degree dividing $h^+(\mathbb{Q}(\sqrt{2p}))$. -/
theorem finrank_dvd_narrowClassNumber_of_unramified {p : ℕ} (L : Type*) [Field L]
    [NumberField L] [Algebra (baseField p) L] [IsAbelianGalois (baseField p) L]
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal) :
    Module.finrank (baseField p) L ∣ Nat.card (NarrowClassGroup (baseField p)) := by
  let ι : L →ₐ[baseField p] SeparableClosure (baseField p) := IsSepClosed.lift
  have hle := fieldRange_le_narrowHilbert_of_unramified L ι hunr
  rw [← (algEquivFieldRange ι).toLinearEquiv.finrank_eq.symm,
    ← TauCeti.ClassFieldTheory.finrank_narrowHilbertClassField (K := baseField p)]
  exact finrank_le_subfield_dvd hle

/-- Every finite abelian extension $L / \mathbb{Q}(\sqrt{2p})$ unramified at all finite and infinite
places has degree dividing $h(\mathbb{Q}(\sqrt{2p}))$. -/
theorem finrank_dvd_classNumber_of_unramified {p : ℕ} (L : Type*) [Field L]
    [NumberField L] [Algebra (baseField p) L] [IsAbelianGalois (baseField p) L]
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces (baseField p) L] :
    Module.finrank (baseField p) L ∣ NumberField.classNumber (baseField p) := by
  let ι : L →ₐ[baseField p] SeparableClosure (baseField p) := IsSepClosed.lift
  have hle := (isUnramifiedAtInfinitePlaces_iff_fieldRange_le_hilbert L ι hunr).mp inferInstance
  rw [← (algEquivFieldRange ι).toLinearEquiv.finrank_eq.symm,
    ← TauCeti.ClassFieldTheory.finrank_hilbertClassField (K := baseField p)]
  exact finrank_le_subfield_dvd hle

private lemma exists_cyclic_subfield_of_artinEquiv {F Ω G : Type*} [Field F] [Field Ω]
    [Algebra F Ω] (E : IntermediateField F Ω) [FiniteDimensional F E] [IsGalois F E]
    [CommGroup G] [Finite G] (artin : G ≃* (E ≃ₐ[F] E))
    (h2G : Nat.card {g : G // g ^ 2 = 1} ≤ 2) {m : ℕ} (hdvd : 2 ^ m ∣ Nat.card G) :
    ∃ M : IntermediateField F Ω,
      M ≤ E ∧ IsGalois F M ∧ IsCyclic (M ≃ₐ[F] M) ∧ Module.finrank F M = 2 ^ m := by
  obtain ⟨K₀, hK₀_ind, hK₀_cyc⟩ := exists_subgroup_index_two_pow_cyclic_quotient h2G hdvd
  let K : Subgroup (E ≃ₐ[F] E) := K₀.map artin.toMonoidHom
  have _ : K.Normal := Subgroup.Normal.map inferInstance artin.toMonoidHom artin.surjective
  let eqvQ : G ⧸ K₀ ≃* (E ≃ₐ[F] E) ⧸ K := QuotientGroup.congr K₀ K artin rfl
  have _ : IsCyclic ((E ≃ₐ[F] E) ⧸ K) := isCyclic_of_surjective eqvQ eqvQ.surjective
  have hK_ind : K.index = 2 ^ m := (Nat.card_congr eqvQ.symm.toEquiv).trans hK₀_ind
  let M₀ : IntermediateField F E := IntermediateField.fixedField K
  have _ : IsGalois F M₀ := IsGalois.of_fixedField_normal_subgroup K
  have hM₀_cyc : IsCyclic (M₀ ≃ₐ[F] M₀) :=
    isCyclic_of_surjective (IsGalois.normalAutEquivQuotient K)
      (IsGalois.normalAutEquivQuotient K).surjective
  have hM₀_deg : Module.finrank F M₀ = 2 ^ m := by
    have h1 := Module.finrank_mul_finrank F M₀ E
    rw [IntermediateField.finrank_fixedField_eq_card K] at h1
    have h2 := Subgroup.card_mul_index K
    rw [mul_comm (Nat.card K), hK_ind, IsGalois.card_aut_eq_finrank F E] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
  let M : IntermediateField F Ω := M₀.map E.val
  let eM : M₀ ≃ₐ[F] M := IntermediateField.equivMap M₀ E.val
  exact ⟨M, fun _ ⟨y, _, hy⟩ => hy ▸ y.2, eM.transfer_galois.mp inferInstance,
    isCyclic_of_surjective (AlgEquiv.autCongr eM) (AlgEquiv.autCongr eM).surjective,
    eM.toLinearEquiv.finrank_eq.symm.trans hM₀_deg⟩

private lemma subfield_le_iff_two_pow_dvd_of_artinEquiv {F Ω G : Type*} [Field F] [Field Ω]
    [Algebra F Ω] {E : IntermediateField F Ω} [FiniteDimensional F E] [IsGalois F E]
    [CommGroup G] [Finite G] (artin : G ≃* (E ≃ₐ[F] E))
    (h2G : Nat.card {g : G // g ^ 2 = 1} ≤ 2)
    {M₁ M₂ : IntermediateField F Ω} (hM₁ : M₁ ≤ E) (hM₂ : M₂ ≤ E)
    {m : ℕ} (hdeg₁ : Module.finrank F M₁ = 2 ^ m) :
    M₁ ≤ M₂ ↔ 2 ^ m ∣ Module.finrank F M₂ := by
  let N₁ : IntermediateField F E := M₁.comap E.val
  let N₂ : IntermediateField F E := M₂.comap E.val
  have hmap : ∀ (M : IntermediateField F Ω), M ≤ E → (M.comap E.val).map E.val = M := by
    intro M hM; ext x
    simp only [IntermediateField.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hM hx⟩, hx, rfl⟩⟩
  have hle_iff : M₁ ≤ M₂ ↔ N₁ ≤ N₂ :=
    ⟨fun h y hy => h hy, fun h x hx => h (show (⟨x, hM₁ hx⟩ : E) ∈ N₁ from hx)⟩
  have hfin_eq : ∀ (M : IntermediateField F Ω) (hM : M ≤ E),
      Module.finrank F (M.comap E.val) = Module.finrank F M := fun M hM => by
    have heq := (IntermediateField.equivMap (M.comap E.val) E.val).toLinearEquiv.finrank_eq
    rwa [hmap M hM] at heq
  have hind_comap : ∀ (N : IntermediateField F E),
      (N.fixingSubgroup.comap artin.toMonoidHom).index = Module.finrank F N := fun N => by
    have _ : IsGalois N E := IsGalois.tower_top_of_isGalois F N E
    have hmc : (N.fixingSubgroup.comap artin.toMonoidHom).map artin.toMonoidHom =
        N.fixingSubgroup := Subgroup.map_comap_eq_self_of_surjective artin.surjective _
    have _ : N.fixingSubgroup.Normal :=
      hmc ▸ Subgroup.Normal.map inferInstance artin.toMonoidHom artin.surjective
    let eqvQ := QuotientGroup.congr (N.fixingSubgroup.comap artin.toMonoidHom)
      N.fixingSubgroup artin hmc
    have hind_eq : (N.fixingSubgroup.comap artin.toMonoidHom).index = N.fixingSubgroup.index :=
      Nat.card_congr eqvQ.toEquiv
    rw [hind_eq]
    have h1 := Module.finrank_mul_finrank F N E
    have hfix : IntermediateField.fixedField N.fixingSubgroup = N :=
      IsGalois.fixedField_fixingSubgroup N
    have hcard : Module.finrank N E = Nat.card N.fixingSubgroup := by
      have hc := IntermediateField.finrank_fixedField_eq_card N.fixingSubgroup
      rwa [hfix] at hc
    rw [hcard] at h1
    have h2 := Subgroup.card_mul_index N.fixingSubgroup
    rw [mul_comm (Nat.card N.fixingSubgroup), IsGalois.card_aut_eq_finrank F E] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2.trans h1.symm)
  have hN_gal : N₁ ≤ N₂ ↔
      N₂.fixingSubgroup.comap artin.toMonoidHom ≤
        N₁.fixingSubgroup.comap artin.toMonoidHom := by
    have _ : IsGalois N₁ E := IsGalois.tower_top_of_isGalois F N₁ E
    have _ : IsGalois N₂ E := IsGalois.tower_top_of_isGalois F N₂ E
    have hcomap_le : N₂.fixingSubgroup.comap artin.toMonoidHom ≤
        N₁.fixingSubgroup.comap artin.toMonoidHom ↔ N₂.fixingSubgroup ≤ N₁.fixingSubgroup :=
      ⟨fun h σ hσ => by obtain ⟨c, rfl⟩ := artin.surjective σ; exact h hσ, fun h _ hc => h hc⟩
    rw [hcomap_le]
    refine ⟨fun h σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (h hx), fun h => ?_⟩
    rw [← IsGalois.fixedField_fixingSubgroup N₁, ← IsGalois.fixedField_fixingSubgroup N₂]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    exact fun σ hσ => hx σ (h hσ)
  rw [hle_iff, hN_gal,
    subgroup_le_iff_two_pow_dvd_index h2G (by rw [hind_comap N₁, hfin_eq M₁ hM₁, hdeg₁])
      (N₂.fixingSubgroup.comap artin.toMonoidHom),
    hind_comap N₂, hfin_eq M₂ hM₂]

/-- $2^m \mid h^+(\mathbb{Q}(\sqrt{2p}))$ if and only if the narrow Hilbert class field contains a
cyclic Galois subextension of degree $2^m$ over $\mathbb{Q}(\sqrt{2p})$ unramified at all finite
primes. -/
theorem two_pow_dvd_narrowClassNumber_iff_exists_cyclic_subfield {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (m : ℕ) :
    2 ^ m ∣ Nat.card (NarrowClassGroup (baseField p)) ↔
      ∃ M : IntermediateField (baseField p) (SeparableClosure (baseField p)),
        M ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) ∧
          IsGalois (baseField p) M ∧
          IsCyclic (M ≃ₐ[baseField p] M) ∧
          Module.finrank (baseField p) M = 2 ^ m ∧
          ∀ w : HeightOneSpectrum (𝓞 M),
            Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal := by
  constructor
  · intro hdvd
    obtain ⟨M, hM_le, hM_gal, hM_cyc, hM_deg⟩ :=
      exists_cyclic_subfield_of_artinEquiv
        (TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p))
        (TauCeti.ClassFieldTheory.narrowHilbertClassArtinEquiv (baseField p))
        (card_twoTorsion_narrowClassGroup hp hp2).le hdvd
    have _ : FiniteDimensional (baseField p) M := .of_finrank_pos (by rw [hM_deg]; positivity)
    have _ : NumberField M := { to_finiteDimensional := Module.Finite.trans (baseField p) M }
    have _ : IsAbelianGalois (baseField p) M := @IsAbelianGalois.of_isCyclic _ _ _ _ _ hM_gal hM_cyc
    have hunr : ∀ w : HeightOneSpectrum (𝓞 M),
        Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal := by
      have hfr : (M.val : M →ₐ[baseField p] SeparableClosure (baseField p)).fieldRange ≤
          TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p) := by
        rintro _ ⟨y, rfl⟩; exact hM_le y.2
      exact (TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff M.val).mp hfr
    exact ⟨M, hM_le, hM_gal, hM_cyc, hM_deg, hunr⟩
  · rintro ⟨M, hM_le, _, _, hM_deg, _⟩
    rw [← hM_deg, ← TauCeti.ClassFieldTheory.finrank_narrowHilbertClassField (K := baseField p)]
    exact finrank_le_subfield_dvd hM_le

/-- Inside `narrowHilbertClassField (baseField p)`, a subextension $M_1$ of $2$-power degree $2^m$
lies in another subextension $M_2$ if and only if $2^m \mid [M_2 : \mathbb{Q}(\sqrt{2p})]$. -/
theorem subfield_le_iff_two_pow_dvd_finrank {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {M₁ M₂ : IntermediateField (baseField p) (SeparableClosure (baseField p))}
    (hM₁ : M₁ ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p))
    (hM₂ : M₂ ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField (baseField p))
    {m : ℕ} (hdeg₁ : Module.finrank (baseField p) M₁ = 2 ^ m) :
    M₁ ≤ M₂ ↔ 2 ^ m ∣ Module.finrank (baseField p) M₂ :=
  subfield_le_iff_two_pow_dvd_of_artinEquiv
    (TauCeti.ClassFieldTheory.narrowHilbertClassArtinEquiv (baseField p))
    (card_twoTorsion_narrowClassGroup hp hp2).le hM₁ hM₂ hdeg₁

/-- Because the $2$-Sylow subgroup of $\mathrm{Cl}^+(\mathbb{Q}(\sqrt{2p}))$ is cyclic, any finite
abelian extension $L / \mathbb{Q}(\sqrt{2p})$ of degree $2^m$ unramified at all finite primes is
unramified at all infinite places if and only if $2^m \mid h(\mathbb{Q}(\sqrt{2p}))$. -/
theorem isUnramifiedAtInfinitePlaces_iff_two_pow_dvd_classNumber {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (L : Type*) [Field L] [NumberField L] [Algebra (baseField p) L]
    [IsAbelianGalois (baseField p) L] {m : ℕ} (hdeg : Module.finrank (baseField p) L = 2 ^ m)
    (hunr : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 (baseField p)) w.asIdeal) :
    IsUnramifiedAtInfinitePlaces (baseField p) L ↔
      2 ^ m ∣ NumberField.classNumber (baseField p) := by
  let ι : L →ₐ[baseField p] SeparableClosure (baseField p) := IsSepClosed.lift
  have hle_narrow := fieldRange_le_narrowHilbert_of_unramified L ι hunr
  have hdeg_range : Module.finrank (baseField p) ι.fieldRange = 2 ^ m :=
    (algEquivFieldRange ι).toLinearEquiv.finrank_eq.symm.trans hdeg
  rw [isUnramifiedAtInfinitePlaces_iff_fieldRange_le_hilbert L ι hunr,
    subfield_le_iff_two_pow_dvd_finrank hp hp2 hle_narrow
      (TauCeti.ClassFieldTheory.hilbertClassField_le_narrowHilbertClassField (baseField p))
      hdeg_range,
    TauCeti.ClassFieldTheory.finrank_hilbertClassField]

end Papers.arxiv_2510_10295

end
