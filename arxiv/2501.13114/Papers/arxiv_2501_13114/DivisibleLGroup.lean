module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/

public import PaperLib.Algebra.Order.LatticeGroup.Basic
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Logic.NonClassical.MVAlgebra
public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2501_13114.ContinuousAlgebra

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Divisible $\ell u$-Groups, the $\Gamma(G, u, *)$ Functor, and Chang Groups

This module formalizes $2$-divisible lattice-ordered abelian groups with strong unit
($\ell u$-groups) and their correspondence with continuous algebras under standard Lean axioms:

1. **$\ell u$-groups and $2$-divisible groups**: equivalence between the join-translation identity
   `(x ⊔ y) + z = (x + z) ⊔ (y + z)` on an abelian lattice-ordered group and `IsOrderedAddMonoid G`
   (`sup_add_eq_iff_isOrderedAddMonoid`), equivalence between `Order.IsStrongOrderUnit u` and
   positive-multiple domination of `|x|` (`isStrongOrderUnit_iff_exists_pos_nsmul_abs`), and
   $2$-divisibility (`IsTwoDivisible`).
2. **Examples and non-examples**:
   - $2$-divisible $\ell u$-groups: $(\mathbb{R}, +, -, 0, \max, \min, 1)$,
     $(\mathbb{Q}, +, -, 0, \max, \min, 1)$, and the positive real multiplicative group
     $(\mathbb{R}_{>0}, \times, {}^{-1}, 1, \max, \min, 2)$ modeled additively on
     `Additive {x : ℝ // 0 < x}`.
   - Non-$2$-divisible $\ell u$-groups and torsion counterexample: the positive rational
     multiplicative group $(\mathbb{Q}_{>0}, \times, {}^{-1}, 1, \max, \min, 2)$ on
     `Additive {q : ℚ // 0 < q}`, non-existence of any $\ell$-group structure on `ZMod 2` due to
     $2$-torsion (`not_exists_lGroup_zmod_two`), and the integer $\ell u$-group
     $(\mathbb{Z}, +, -, 0, \max, \min, 1)$ (`isStrongOrderUnit_one_int'`,
     `not_isTwoDivisible_int`).
3. **Order cancellation and orthogonal decomposition**: `b + b ≤ a + a → b ≤ a`
   (`le_of_add_self_le_add_self`, `lt_of_add_self_lt_add_self`) and `g = (g ⊔ 0) + (g ⊓ 0)`
   (`eq_sup_zero_add_inf_zero`).
4. **Characterization of $2$-divisible $\ell u$-groups and uniqueness of ${}^*$**: four-way
   `List.TFAE` (`twoDivisible_lGroup_tfae`) equating `IsTwoDivisible G`, existence of
   `star : Set.Icc (0 : G) u → G` with `star g + star g = u + g`, bijectivity of doubling
   `g ↦ g + g`, and existence of an $\ell$-group automorphism `G ≃+o G` given by `g ↦ g + g`;
   uniqueness of halves (`halfElem`, `halfElem_unique`) and of the interval operation `unitStar`
   (`eq_unitStar_of_add_self`).
5. **Unit-interval continuous algebra $\Gamma(G, u, *)$**: strict monotonicity of ${}^*$ on both
   `Set.Icc (0 : G) u` and `G` (`star_lt_star_iff`, `globalStar_lt_globalStar_iff`), construction of
   the continuous algebra `gammaContinuousAlgebraOfStar` / `gammaContinuousAlgebra` on
   `Set.Icc (0 : G) u`, and agreement on $(\mathbb{R}, 1)$ with `instContinuousAlgebraUnitInterval`.
6. **Chang group $G_A$ of a continuous algebra**: `ChangGroup A`, its canonical $\ell u$-group
   structure with strong unit `changGroupUnit A`, unit-interval bijection `changGroupEquivIcc A` /
   embedding `changGroupEmbed A`, interval operator `changGroupStar`, $2$-divisibility of
   `ChangGroup A` (`isTwoDivisible_changGroup`), continuous-algebra isomorphism
   $A \simeq \Gamma(G_A, u_A, *)$, total ordering when $A$ is a chain (`changGroupLinearOrder`),
   and universal morphism lifting (`changGroupLiftUnitalHom`).

## Main declarations

- `Papers.arxiv_2501_13114.sup_add_eq_iff_isOrderedAddMonoid`,
  `Papers.arxiv_2501_13114.isStrongOrderUnit_iff_exists_pos_nsmul_abs`,
  `Papers.arxiv_2501_13114.IsTwoDivisible`.
- `Papers.arxiv_2501_13114.isStrongOrderUnit_one_real`,
  `Papers.arxiv_2501_13114.isTwoDivisible_real`,
  `Papers.arxiv_2501_13114.isStrongOrderUnit_one_rat`,
  `Papers.arxiv_2501_13114.isTwoDivisible_rat`,
  `Papers.arxiv_2501_13114.isStrongOrderUnit_two_additive_posReal`,
  `Papers.arxiv_2501_13114.isTwoDivisible_additive_posReal`,
  `Papers.arxiv_2501_13114.isStrongOrderUnit_two_additive_posRat`,
  `Papers.arxiv_2501_13114.not_isTwoDivisible_additive_posRat`,
  `Papers.arxiv_2501_13114.not_exists_lGroup_zmod_two`,
  `Papers.arxiv_2501_13114.not_isTwoDivisible_zmod_two`,
  `Papers.arxiv_2501_13114.not_isTwoDivisible_int`.
- `Papers.arxiv_2501_13114.le_of_add_self_le_add_self`,
  `Papers.arxiv_2501_13114.lt_of_add_self_lt_add_self`,
  `Papers.arxiv_2501_13114.eq_sup_zero_add_inf_zero`.
- `Papers.arxiv_2501_13114.doubleAddMonoidHom`,
  `Papers.arxiv_2501_13114.doubleLatticeHom`,
  `Papers.arxiv_2501_13114.twoDivisible_lGroup_tfae`,
  `Papers.arxiv_2501_13114.doubleOrderIso`,
  `Papers.arxiv_2501_13114.halfElem`,
  `Papers.arxiv_2501_13114.unitStar`,
  `Papers.arxiv_2501_13114.eq_unitStar_of_add_self`,
  `Papers.arxiv_2501_13114.globalStar`.
- `Papers.arxiv_2501_13114.GammaContinuous`,
  `Papers.arxiv_2501_13114.star_lt_star_iff`,
  `Papers.arxiv_2501_13114.globalStar_lt_globalStar_iff`,
  `Papers.arxiv_2501_13114.gammaContinuousAlgebraOfStar`,
  `Papers.arxiv_2501_13114.gammaContinuousAlgebra`,
  `Papers.arxiv_2501_13114.gammaContinuousAlgebra_real_eq_unitInterval`.
- `Papers.arxiv_2501_13114.ChangGroup`,
  `Papers.arxiv_2501_13114.changGroupUnit`,
  `Papers.arxiv_2501_13114.isStrongOrderUnit_changGroupUnit`,
  `Papers.arxiv_2501_13114.changGroupEquivIcc`,
  `Papers.arxiv_2501_13114.changGroupEmbed`,
  `Papers.arxiv_2501_13114.changGroupStar`,
  `Papers.arxiv_2501_13114.isTwoDivisible_changGroup`,
  `Papers.arxiv_2501_13114.changGroupLinearOrder`,
  `Papers.arxiv_2501_13114.changGroupLiftUnitalHom`.

## Source correspondence

Corresponds to Section 4 (lines 649–832) of
`Continuous_algebra_1.tex`:
- Definition 4.1 (lines 652–667): `sup_add_eq_iff_isOrderedAddMonoid`,
  `isStrongOrderUnit_iff_exists_pos_nsmul_abs`, `Order.IsStrongOrderUnit`.
- Definition 4.2 (lines 668–670): `IsTwoDivisible`, `isTwoDivisible_def`, `isTwoDivisible_iff`,
  `isTwoDivisible_iff_surjective_two_nsmul`.
- Example 4.1 (lines 675–681): `isStrongOrderUnit_one_real`, `isTwoDivisible_real`,
  `isStrongOrderUnit_one_rat`, `isTwoDivisible_rat`, `posRealTwo`,
  `isStrongOrderUnit_two_additive_posReal`, `isTwoDivisible_additive_posReal`.
- Example 4.2 (lines 683–688): `posRatTwo`, `isStrongOrderUnit_two_additive_posRat`,
  `not_isTwoDivisible_additive_posRat`, `not_isOrderedAddMonoid_zmod_two`,
  `not_exists_lGroup_zmod_two`, `not_isTwoDivisible_zmod_two`, `isStrongOrderUnit_one_int'`,
  `not_isTwoDivisible_int`.
- Proposition 4.1 (`\label{propositionbirkoff}`, lines 689–692): `le_of_add_self_le_add_self`,
  `add_self_le_add_self_iff`, `lt_of_add_self_lt_add_self`, `add_self_lt_add_self_iff`.
- Proposition 4.2 (`\label{propdecomp}`, lines 693–695): `eq_sup_zero_add_inf_zero`.
- Theorem 4.1 and Uniqueness Remark (lines 696–764): `doubleAddMonoidHom`,
  `doubleLatticeHom`, `twoDivisible_lGroup_tfae`, `isTwoDivisible_iff_exists_star`,
  `isTwoDivisible_iff_bijective_double`, `isTwoDivisible_iff_exists_double_orderAddMonoidIso`,
  `doubleOrderIso`, `halfElem`, `halfElem_unique`, `unitStar`, `unitStar_add_self`,
  `existsUnique_add_self_eq_unit_add`, `star_unique`, `eq_unitStar_of_add_self`.
- Definition 4.3 (`\label{d4.3}`, lines 765–769): `GammaContinuous`,
  `gammaContinuousAlgebraOfStar`, `gammaContinuousAlgebra`.
- Proposition 4.3 (`\label{lem*preservesorder}`, lines 770–777): `star_le_star_iff`,
  `star_lt_star_iff`, `unitStar_lt_unitStar_iff`, `globalStar`, `globalStar_lt_globalStar_iff`,
  `lt_iff_halfElem_unit_add_lt`.
- Theorem 4.2 (lines 778–826): `star_mem_icc`, `gammaContinuousAlgebraOfStar`,
  `gammaContinuousAlgebra`, `gammaContinuousAlgebra_real_eq_unitInterval`.
- Chang group of a continuous algebra (lines 827–832): `ChangGroup`, `changGroupUnit`,
  `isStrongOrderUnit_changGroupUnit`, `changGroupEquivIcc`, `changGroupEmbed`, `changGroupStar`,
  `changGroupStar_add_self`, `isTwoDivisible_changGroup`, `changGroupEquivIcc_kappa`.

## Formalization Notes

- **Example 4.2(2) (line 686 of `Continuous_algebra_1.tex`, `arXiv:2501.13114`)**: The text lists
  $(\mathbb{Z}/2\mathbb{Z}, +, -, 0, \max, \min, 1)$ as an example of an $\ell u$-group that is not
  a $2$-divisible $\ell u$-group. While $(\mathbb{Z}/2\mathbb{Z}, +)$ is indeed not $2$-divisible
  (`not_isTwoDivisible_zmod_two`), every lattice-ordered group is torsion-free, whereas in
  `ZMod 2` we have $(1 : \mathrm{ZMod}\ 2) \neq 0$ and $(1 : \mathrm{ZMod}\ 2) + 1 = 0$. Hence
  `ZMod 2` admits no lattice structure satisfying `(x ⊔ y) + z = (x + z) ⊔ (y + z)`
  (`not_exists_lGroup_zmod_two`, `not_isOrderedAddMonoid_zmod_two`). Replacing
  $\mathbb{Z}/2\mathbb{Z}$ by the integer group $(\mathbb{Z}, +, -, 0, \max, \min, 1)$ gives a
  valid $\ell u$-group that is not $2$-divisible (`isStrongOrderUnit_one_int'`,
  `not_isTwoDivisible_int`).
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

/-! ### Section 1: $\ell u$-Group Axioms and $2$-Divisible Groups -/

section Definitions

/-- On an abelian group equipped with a lattice structure, right-translation distributivity over
binary joins `(x ⊔ y) + z = (x + z) ⊔ (y + z)` is equivalent to `IsOrderedAddMonoid G`. -/
theorem sup_add_eq_iff_isOrderedAddMonoid {G : Type*} [AddCommGroup G] [Lattice G] :
    (∀ x y z : G, (x ⊔ y) + z = (x + z) ⊔ (y + z)) ↔ IsOrderedAddMonoid G := by
  refine ⟨fun h ↦
    { add_le_add_left := fun a b hab c ↦ ?_
      add_le_add_right := fun a b hab c ↦ ?_ },
    fun _ x y z ↦ sup_add x y z⟩
  · have hsup : (a + c) ⊔ (b + c) = b + c := by
      rw [← h a b c, sup_eq_right.mpr hab]
    exact sup_eq_right.mp hsup
  · have hsup : (a + c) ⊔ (b + c) = b + c := by
      rw [← h a b c, sup_eq_right.mpr hab]
    rw [add_comm c a, add_comm c b]
    exact sup_eq_right.mp hsup

/-- In an abelian $\ell$-group, `Order.IsStrongOrderUnit u` (`0 ≤ u` and `∀ g, ∃ n, |g| ≤ n • u`)
is equivalent to every element `x` being bounded in absolute value by a positive natural multiple
`n • u` (`1 ≤ n`). -/
theorem isStrongOrderUnit_iff_exists_pos_nsmul_abs {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} :
    Order.IsStrongOrderUnit u ↔ ∀ x : G, ∃ n : ℕ, 1 ≤ n ∧ |x| ≤ n • u := by
  refine ⟨fun ⟨hu0, h⟩ x ↦ ?_, fun h ↦ ⟨?_, fun g ↦ let ⟨n, _, hn⟩ := h g; ⟨n, hn⟩⟩⟩
  · obtain ⟨n, hn⟩ := h x
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_nsmul] at hn
      exact ⟨1, le_rfl, hn.trans (by rwa [one_nsmul])⟩
    · exact ⟨n, hpos, hn⟩
  · obtain ⟨n, hn1, hn0⟩ := h 0
    rw [abs_zero] at hn0
    exact (nsmul_nonneg_iff_of_pos hn1).mp hn0

/-- An additive group or magma `G` is *$2$-divisible* if every element `g : G` can be written as
`g = h + h` for some `h : G`. -/
def IsTwoDivisible (G : Type*) [Add G] : Prop :=
  ∀ g : G, ∃ h : G, g = h + h

/-- Definitional equality for `IsTwoDivisible`. -/
theorem isTwoDivisible_def (G : Type*) [Add G] :
    IsTwoDivisible G = (∀ g : G, ∃ h : G, g = h + h) := rfl

/-- Pointwise characterization of `IsTwoDivisible`. -/
@[simp, grind =]
theorem isTwoDivisible_iff {G : Type*} [Add G] :
    IsTwoDivisible G ↔ ∀ g : G, ∃ h : G, g = h + h := Iff.rfl

/-- In an additive monoid, `IsTwoDivisible G` is equivalent to surjectivity of `2 • · : G → G`. -/
theorem isTwoDivisible_iff_surjective_two_nsmul {G : Type*} [AddMonoid G] :
    IsTwoDivisible G ↔ Function.Surjective (2 • · : G → G) := by
  simp only [IsTwoDivisible, Function.Surjective, two_nsmul, eq_comm]

end Definitions

/-! ### Section 2: Examples, Non-Examples, and the `ZMod 2` Torsion Counterexample -/

section ExamplesAndNonExamples

private lemma nsmul_ofMul_eq_ofMul_pow {M : Type*} [Monoid M] (x : M) :
    ∀ n : ℕ, n • Additive.ofMul x = Additive.ofMul (x ^ n)
  | 0 => by simp
  | n + 1 => by rw [succ_nsmul, nsmul_ofMul_eq_ofMul_pow x n, ← ofMul_mul, pow_succ]

/-- `1 : ℝ` is a strong order unit of the additive $\ell$-group `ℝ`. -/
theorem isStrongOrderUnit_one_real : Order.IsStrongOrderUnit (1 : ℝ) := by
  refine ⟨zero_le_one, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact ⟨n, by simpa using hn⟩

/-- The additive group `ℝ` is $2$-divisible. -/
theorem isTwoDivisible_real : IsTwoDivisible ℝ :=
  fun x ↦ ⟨x / 2, (add_halves x).symm⟩

/-- `1 : ℚ` is a strong order unit of the additive $\ell$-group `ℚ`. -/
theorem isStrongOrderUnit_one_rat : Order.IsStrongOrderUnit (1 : ℚ) := by
  refine ⟨zero_le_one, fun q ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge |q|
  exact ⟨n, by simpa using hn⟩

/-- The additive group `ℚ` is $2$-divisible. -/
theorem isTwoDivisible_rat : IsTwoDivisible ℚ :=
  fun q ↦ ⟨q / 2, (add_halves q).symm⟩

/-- Distinguished strong order unit `2` in the additive view `Additive {x : ℝ // 0 < x}` of the
positive real multiplicative group $(\mathbb{R}_{>0}, \times, {}^{-1}, 1, \max, \min, 2)$. -/
def posRealTwo : Additive {x : ℝ // 0 < x} :=
  Additive.ofMul ⟨2, by norm_num⟩

/-- Definitional unfolding of `posRealTwo`. -/
theorem posRealTwo_def :
    posRealTwo = Additive.ofMul (⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) := rfl

/-- `2` (`Additive.ofMul ⟨2, _⟩`) is a strong order unit of `Additive {x : ℝ // 0 < x}`. -/
theorem isStrongOrderUnit_two_additive_posReal :
    Order.IsStrongOrderUnit (Additive.ofMul (⟨2, by norm_num⟩ : {x : ℝ // 0 < x})) := by
  rw [Order.isStrongOrderUnit_iff_nonneg]
  refine ⟨by change (1 : ℝ) ≤ 2; norm_num, fun g _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge g.toMul.1
  refine ⟨n, ?_⟩
  rw [nsmul_ofMul_eq_ofMul_pow]
  change g.toMul.1 ≤ (2 : ℝ) ^ n
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact hn.trans hpow

/-- `posRealTwo` is a strong order unit of `Additive {x : ℝ // 0 < x}`. -/
theorem isStrongOrderUnit_posRealTwo : Order.IsStrongOrderUnit posRealTwo :=
  isStrongOrderUnit_two_additive_posReal

/-- The multiplicative group of positive reals `Additive {x : ℝ // 0 < x}` is $2$-divisible via
`Real.sqrt`. -/
theorem isTwoDivisible_additive_posReal : IsTwoDivisible (Additive {x : ℝ // 0 < x}) := by
  intro g
  refine ⟨Additive.ofMul ⟨Real.sqrt g.toMul.1, Real.sqrt_pos.mpr g.toMul.2⟩, ?_⟩
  rw [← ofMul_mul]
  change Additive.ofMul g.toMul = _
  congr 1
  exact Subtype.ext (Real.mul_self_sqrt g.toMul.2.le).symm

/-- Distinguished strong order unit `2` in the additive view `Additive {q : ℚ // 0 < q}` of the
positive rational multiplicative group $(\mathbb{Q}_{>0}, \times, {}^{-1}, 1, \max, \min, 2)$. -/
def posRatTwo : Additive {q : ℚ // 0 < q} :=
  Additive.ofMul ⟨2, by norm_num⟩

/-- Definitional unfolding of `posRatTwo`. -/
theorem posRatTwo_def :
    posRatTwo = Additive.ofMul (⟨2, by norm_num⟩ : {q : ℚ // 0 < q}) := rfl

/-- `2` (`Additive.ofMul ⟨2, _⟩`) is a strong order unit of `Additive {q : ℚ // 0 < q}`. -/
theorem isStrongOrderUnit_two_additive_posRat :
    Order.IsStrongOrderUnit (Additive.ofMul (⟨2, by norm_num⟩ : {q : ℚ // 0 < q})) := by
  rw [Order.isStrongOrderUnit_iff_nonneg]
  refine ⟨by change (1 : ℚ) ≤ 2; norm_num, fun g _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge g.toMul.1
  refine ⟨n, ?_⟩
  rw [nsmul_ofMul_eq_ofMul_pow]
  change g.toMul.1 ≤ (2 : ℚ) ^ n
  have hpow : (n : ℚ) ≤ (2 : ℚ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact hn.trans hpow

/-- `posRatTwo` is a strong order unit of `Additive {q : ℚ // 0 < q}`. -/
theorem isStrongOrderUnit_posRatTwo : Order.IsStrongOrderUnit posRatTwo :=
  isStrongOrderUnit_two_additive_posRat

private lemma rat_sq_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hmul : ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) = 2 := by
    rwa [Rat.num_div_den q]
  have hclear : (q.num : ℚ) * (q.num : ℚ) = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by
    field_simp [hd_ne] at hmul; linarith
  have hint : q.num * q.num = 2 * ((q.den : ℤ) * (q.den : ℤ)) := by exact_mod_cast hclear
  have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h1 := congrArg Int.natAbs hint
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
    simpa using h1
  have hdvd2 : ∀ m : ℕ, 2 ∣ m * m → 2 ∣ m := fun m ⟨r, hr⟩ ↦ by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · exact ⟨k, rfl⟩
    · have hodd : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
      omega
  obtain ⟨k, hk⟩ := hdvd2 q.num.natAbs ⟨q.den * q.den, hnat⟩
  have hd_sq : q.den * q.den = 2 * (k * k) := by
    rw [hk, show (2 * k) * (2 * k) = 2 * (2 * (k * k)) by ring] at hnat; omega
  have hdvd_d : 2 ∣ q.den := hdvd2 q.den ⟨k * k, hd_sq⟩
  have hdvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_d
  rw [q.reduced] at hdvd_gcd; omega

/-- The positive rational multiplicative group `Additive {q : ℚ // 0 < q}` is an $\ell u$-group
that is not $2$-divisible, because no rational `q` satisfies `q * q = 2`. -/
theorem not_isTwoDivisible_additive_posRat :
    ¬ IsTwoDivisible (Additive {q : ℚ // 0 < q}) := by
  intro hdiv
  obtain ⟨h, hh⟩ := hdiv posRatTwo
  have hval : (2 : ℚ) = h.toMul.1 * h.toMul.1 :=
    congrArg (fun z : Additive {q : ℚ // 0 < q} ↦ z.toMul.1) hh
  exact rat_sq_ne_two h.toMul.1 hval.symm

/-- For any lattice structure on `ZMod 2`, `ZMod 2` cannot satisfy `IsOrderedAddMonoid` because
every $\ell$-group is torsion-free whereas `(1 : ZMod 2) ≠ 0` and `(1 : ZMod 2) + 1 = 0`. -/
theorem not_isOrderedAddMonoid_zmod_two (L : Lattice (ZMod 2)) :
    ¬ @IsOrderedAddMonoid (ZMod 2) inferInstance L.toPartialOrder.toPreorder := by
  intro hOrd
  have h2 : 2 • (1 : ZMod 2) = 0 := by decide
  have h10 : (1 : ZMod 2) = 0 :=
    (@nsmul_eq_zero_iff_of_pos (ZMod 2) _ L hOrd.toAddLeftMono hOrd.toAddRightMono 2
      Nat.zero_lt_two 1).mp h2
  exact (by decide : (1 : ZMod 2) ≠ 0) h10

/-- Counterexample for the $\mathbb{Z}/2\mathbb{Z}$ entry: there exists no `Lattice (ZMod 2)` for
which addition distributes over binary joins `(x ⊔ y) + z = (x + z) ⊔ (y + z)`. -/
theorem not_exists_lGroup_zmod_two :
    ¬ ∃ L : Lattice (ZMod 2), ∀ x y z : ZMod 2, L.sup x y + z = L.sup (x + z) (y + z) := by
  rintro ⟨L, hdist⟩
  exact not_isOrderedAddMonoid_zmod_two L
    (@sup_add_eq_iff_isOrderedAddMonoid (ZMod 2) _ L |>.mp hdist)

/-- The additive group `ZMod 2` is not $2$-divisible, since `h + h = 0 ≠ 1` for all `h : ZMod 2`. -/
theorem not_isTwoDivisible_zmod_two : ¬ IsTwoDivisible (ZMod 2) := by
  intro hdiv
  obtain ⟨h, hh⟩ := hdiv 1
  revert h
  decide

/-- Repaired integer $\ell u$-group witness: `1 : ℤ` is a strong order unit of `ℤ`. -/
theorem isStrongOrderUnit_one_int' : Order.IsStrongOrderUnit (1 : ℤ) :=
  Order.isStrongOrderUnit_one_int

/-- Repaired integer non-$2$-divisibility witness: the additive $\ell u$-group `ℤ` is not
$2$-divisible. -/
theorem not_isTwoDivisible_int : ¬ IsTwoDivisible ℤ := by
  rw [isTwoDivisible_iff_surjective_two_nsmul]
  exact not_surjective_two_nsmul_int

end ExamplesAndNonExamples

/-! ### Section 3: Doubling Cancellation and Orthogonal Decomposition in $\ell$-Groups -/

section CancellationAndDecomposition

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- In any abelian $\ell$-group, `b + b ≤ a + a` implies `b ≤ a`. -/
theorem le_of_add_self_le_add_self {a b : G} (h : b + b ≤ a + a) : b ≤ a := by
  rw [← two_nsmul, ← two_nsmul] at h
  exact ((AddCommute.all b a).nsmul_le_nsmul_iff Nat.zero_lt_two).mp h

/-- Order-embedding equivalence `b + b ≤ a + a ↔ b ≤ a` in an abelian $\ell$-group. -/
@[simp, grind =]
theorem add_self_le_add_self_iff {a b : G} : b + b ≤ a + a ↔ b ≤ a :=
  ⟨le_of_add_self_le_add_self, fun h ↦ add_le_add h h⟩

/-- Injectivity equivalence `a + a = b + b ↔ a = b` in an abelian $\ell$-group. -/
@[simp, grind =]
theorem add_self_eq_add_self_iff {a b : G} : a + a = b + b ↔ a = b :=
  ⟨fun h ↦ le_antisymm (le_of_add_self_le_add_self h.le) (le_of_add_self_le_add_self h.ge),
   fun h ↦ congrArg (fun x ↦ x + x) h⟩

/-- Strict order-reflection `b + b < a + a → b < a` in an abelian $\ell$-group. -/
theorem lt_of_add_self_lt_add_self {a b : G} (h : b + b < a + a) : b < a := by
  rw [lt_iff_le_not_ge] at h ⊢
  exact ⟨le_of_add_self_le_add_self h.1, fun hge ↦ h.2 (add_le_add hge hge)⟩

/-- Strict order-embedding equivalence `b + b < a + a ↔ b < a` in an abelian $\ell$-group. -/
@[simp, grind =]
theorem add_self_lt_add_self_iff {a b : G} : b + b < a + a ↔ b < a :=
  ⟨lt_of_add_self_lt_add_self, fun h ↦ add_lt_add h h⟩

/-- Every element `g` of an abelian $\ell$-group decomposes as `g = (g ⊔ 0) + (g ⊓ 0)`. -/
theorem eq_sup_zero_add_inf_zero (g : G) : g = (g ⊔ 0) + (g ⊓ 0) := by
  simpa using (sup_sub_add_inf g 0).symm

end CancellationAndDecomposition

/-! ### Section 4: Equivalent Characterizations of $2$-Divisible $\ell u$-Groups and Uniqueness -/

section TwoDivisibleTFAE

/-- The doubling additive group endomorphism `g ↦ g + g` on an `AddCommGroup G`. -/
def doubleAddMonoidHom (G : Type*) [AddCommGroup G] : G →+ G where
  toFun g := g + g
  map_zero' := add_zero 0
  map_add' g h := by abel

/-- Definitional evaluation of `doubleAddMonoidHom G`. -/
@[simp, grind =]
theorem doubleAddMonoidHom_apply {G : Type*} [AddCommGroup G] (g : G) :
    doubleAddMonoidHom G g = g + g := rfl

/-- Doubling `g ↦ g + g` is a bundled $\ell$-group endomorphism (`LatticeAddMonoidHom G G`) on
every abelian $\ell$-group. -/
def doubleLatticeHom (G : Type*) [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    LatticeAddMonoidHom G G where
  toAddMonoidHom := doubleAddMonoidHom G
  map_sup' a b := by
    change (a ⊔ b) + (a ⊔ b) = (a + a) ⊔ (b + b)
    simpa only [two_nsmul] using (AddCommute.all a b).nsmul_sup 2
  map_inf' a b := by
    change (a ⊓ b) + (a ⊓ b) = (a + a) ⊓ (b + b)
    simpa only [two_nsmul] using (AddCommute.all a b).nsmul_inf 2

/-- Definitional evaluation of `doubleLatticeHom G`. -/
@[simp, grind =]
theorem doubleLatticeHom_apply {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (g : G) : doubleLatticeHom G g = g + g := rfl

/-- Doubling `g ↦ g + g` is injective on every abelian $\ell$-group. -/
theorem doubleAddMonoidHom_injective {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] : Function.Injective (fun g : G ↦ g + g) :=
  fun _ _ h ↦ add_self_eq_add_self_iff.mp h

private lemma isTwoDivisible_of_exists_star {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} (hu : Order.IsStrongOrderUnit u)
    {star : Set.Icc (0 : G) u → G} (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1) :
    IsTwoDivisible G := by
  let z0 : Set.Icc (0 : G) u := ⟨0, le_rfl, hu.nonneg⟩
  have hu_mem : u ∈ (doubleAddMonoidHom G).range :=
    ⟨star z0, by simpa [z0] using hstar z0⟩
  have hicc_mem : ∀ x : G, 0 ≤ x → x ≤ u → x ∈ (doubleAddMonoidHom G).range :=
    fun x hx0 hxu ↦ ⟨star ⟨x, hx0, hxu⟩ - star z0, by
      change (star ⟨x, hx0, hxu⟩ - star z0) + (star ⟨x, hx0, hxu⟩ - star z0) = x
      have hx_eq := hstar ⟨x, hx0, hxu⟩
      have h0_eq : star z0 + star z0 = u := by simpa [z0] using hstar z0
      calc (star ⟨x, hx0, hxu⟩ - star z0) + (star ⟨x, hx0, hxu⟩ - star z0)
          = (star ⟨x, hx0, hxu⟩ + star ⟨x, hx0, hxu⟩) - (star z0 + star z0) := by abel
        _ = (u + x) - u := by rw [hx_eq, h0_eq]
        _ = x := by abel⟩
  have hnonneg_mem : ∀ g : G, 0 ≤ g → g ∈ (doubleAddMonoidHom G).range := fun g hg ↦ by
    obtain ⟨n, hn⟩ := (Order.isStrongOrderUnit_iff_nonneg.mp hu).2 g hg
    obtain ⟨l, _, hl_mem, hl_sum⟩ := exists_list_sum_eq_of_le_nsmul hu.nonneg hg hn
    rw [← hl_sum]
    exact (doubleAddMonoidHom G).range.toAddSubmonoid.list_sum_mem
      fun x hx ↦ hicc_mem x (hl_mem x hx).1 (hl_mem x hx).2
  intro g
  have hg_mem : g ∈ (doubleAddMonoidHom G).range := by
    rw [← posPart_sub_negPart g]
    exact (doubleAddMonoidHom G).range.sub_mem
      (hnonneg_mem g⁺ (posPart_nonneg g)) (hnonneg_mem g⁻ (negPart_nonneg g))
  obtain ⟨h, hh⟩ := hg_mem
  exact ⟨h, hh.symm⟩

/-- Equivalence of $2$-divisibility conditions for an $\ell u$-group `(G, u)`:
1. `G` is $2$-divisible (`IsTwoDivisible G`);
2. there exists `star : Set.Icc (0 : G) u → G` with `star g + star g = u + g.1`;
3. doubling `g ↦ g + g` is bijective on `G`;
4. doubling `g ↦ g + g` is an $\ell$-group automorphism (`G ≃+o G`). -/
theorem twoDivisible_lGroup_tfae {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {u : G} (hu : Order.IsStrongOrderUnit u) :
    [IsTwoDivisible G,
     ∃ star : Set.Icc (0 : G) u → G, ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1,
     Function.Bijective (fun g : G ↦ g + g),
     ∃ e : G ≃+o G, ∀ g : G, e g = g + g].TFAE := by
  tfae_have 1 → 2 := fun hdiv ↦ by
    choose half hhalf using hdiv
    exact ⟨fun g ↦ half (u + g.1), fun g ↦ (hhalf (u + g.1)).symm⟩
  tfae_have 2 → 3 := fun ⟨star, hstar⟩ ↦ by
    have hdiv := isTwoDivisible_of_exists_star hu hstar
    exact ⟨doubleAddMonoidHom_injective, fun g ↦ let ⟨h, hh⟩ := hdiv g; ⟨h, hh.symm⟩⟩
  tfae_have 3 → 4 := fun hbij ↦
    ⟨(doubleLatticeHom G).toOrderAddMonoidIso hbij, fun _ ↦ rfl⟩
  tfae_have 4 → 1 := fun ⟨e, he⟩ g ↦
    ⟨e.symm g, ((he (e.symm g)).symm.trans (e.apply_symm_apply g)).symm⟩
  tfae_finish

section HalfAndStarAPI

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- In an $\ell u$-group `(G, u)`, `IsTwoDivisible G` holds if and only if `[0, u]` admits an
operation `star` satisfying `star g + star g = u + g.1`. -/
theorem isTwoDivisible_iff_exists_star {u : G} (hu : Order.IsStrongOrderUnit u) :
    IsTwoDivisible G ↔
      ∃ star : Set.Icc (0 : G) u → G, ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1 :=
  (twoDivisible_lGroup_tfae hu).out 1 2

/-- In any abelian $\ell$-group `G`, `IsTwoDivisible G` holds if and only if `g ↦ g + g` is
bijective. -/
theorem isTwoDivisible_iff_bijective_double :
    IsTwoDivisible G ↔ Function.Bijective (fun g : G ↦ g + g) :=
  ⟨fun hdiv ↦ ⟨doubleAddMonoidHom_injective, fun g ↦ let ⟨h, hh⟩ := hdiv g; ⟨h, hh.symm⟩⟩,
   fun ⟨_, hsurj⟩ g ↦ let ⟨h, hh⟩ := hsurj g; ⟨h, hh.symm⟩⟩

/-- In any abelian $\ell$-group `G`, `IsTwoDivisible G` holds if and only if `g ↦ g + g` defines
an $\ell$-group automorphism `G ≃+o G`. -/
theorem isTwoDivisible_iff_exists_double_orderAddMonoidIso :
    IsTwoDivisible G ↔ ∃ e : G ≃+o G, ∀ g : G, e g = g + g :=
  ⟨fun hdiv ↦ ⟨(doubleLatticeHom G).toOrderAddMonoidIso
      (isTwoDivisible_iff_bijective_double.mp hdiv), fun _ ↦ rfl⟩,
   fun ⟨e, he⟩ g ↦ ⟨e.symm g, ((he (e.symm g)).symm.trans (e.apply_symm_apply g)).symm⟩⟩

/-- Bundled $\ell$-group automorphism `G ≃+o G` given by doubling `g ↦ g + g` on a $2$-divisible
abelian $\ell$-group. -/
noncomputable def doubleOrderIso (hdiv : IsTwoDivisible G) : G ≃+o G :=
  (doubleLatticeHom G).toOrderAddMonoidIso (isTwoDivisible_iff_bijective_double.mp hdiv)

/-- Evaluation of `doubleOrderIso hdiv` on `g : G`. -/
@[simp, grind =]
theorem doubleOrderIso_apply (hdiv : IsTwoDivisible G) (g : G) :
    doubleOrderIso hdiv g = g + g := rfl

/-- Canonical halving automorphism `f⁻¹ : G → G` on a $2$-divisible abelian $\ell$-group. -/
noncomputable def halfElem (hdiv : IsTwoDivisible G) (g : G) : G :=
  (doubleOrderIso hdiv).symm g

/-- Definitional unfolding of `halfElem`. -/
theorem halfElem_def (hdiv : IsTwoDivisible G) (g : G) :
    halfElem hdiv g = (doubleOrderIso hdiv).symm g := rfl

/-- `halfElem hdiv g + halfElem hdiv g = g` for every `g : G`. -/
@[simp, grind =]
theorem halfElem_add_self (hdiv : IsTwoDivisible G) (g : G) :
    halfElem hdiv g + halfElem hdiv g = g :=
  (doubleOrderIso hdiv).apply_symm_apply g

/-- `2 • halfElem hdiv g = g` for every `g : G`. -/
@[simp, grind =]
theorem two_nsmul_halfElem (hdiv : IsTwoDivisible G) (g : G) : 2 • halfElem hdiv g = g := by
  rw [two_nsmul, halfElem_add_self]

/-- Halving cancels doubling: `halfElem hdiv (g + g) = g`. -/
@[simp, grind =]
theorem halfElem_double (hdiv : IsTwoDivisible G) (g : G) : halfElem hdiv (g + g) = g :=
  (doubleOrderIso hdiv).symm_apply_apply g

/-- Uniqueness of halves: if `h + h = g`, then `h = halfElem hdiv g`. -/
theorem halfElem_unique (hdiv : IsTwoDivisible G) {g h : G} (hh : h + h = g) :
    h = halfElem hdiv g := by
  rw [← hh, halfElem_double]

@[simp, grind =]
theorem halfElem_zero (hdiv : IsTwoDivisible G) : halfElem hdiv (0 : G) = 0 :=
  map_zero (doubleOrderIso hdiv).symm

@[simp, grind =]
theorem halfElem_add (hdiv : IsTwoDivisible G) (a b : G) :
    halfElem hdiv (a + b) = halfElem hdiv a + halfElem hdiv b :=
  map_add (doubleOrderIso hdiv).symm a b

@[simp, grind =]
theorem halfElem_neg (hdiv : IsTwoDivisible G) (a : G) :
    halfElem hdiv (-a) = -halfElem hdiv a :=
  map_neg (doubleOrderIso hdiv).symm a

@[simp, grind =]
theorem halfElem_sub (hdiv : IsTwoDivisible G) (a b : G) :
    halfElem hdiv (a - b) = halfElem hdiv a - halfElem hdiv b :=
  map_sub (doubleOrderIso hdiv).symm a b

@[simp, grind =]
theorem halfElem_sup (hdiv : IsTwoDivisible G) (a b : G) :
    halfElem hdiv (a ⊔ b) = halfElem hdiv a ⊔ halfElem hdiv b :=
  map_sup (doubleOrderIso hdiv).symm a b

@[simp, grind =]
theorem halfElem_inf (hdiv : IsTwoDivisible G) (a b : G) :
    halfElem hdiv (a ⊓ b) = halfElem hdiv a ⊓ halfElem hdiv b :=
  map_inf (doubleOrderIso hdiv).symm a b

@[simp, grind =]
theorem halfElem_le_halfElem_iff (hdiv : IsTwoDivisible G) {a b : G} :
    halfElem hdiv a ≤ halfElem hdiv b ↔ a ≤ b :=
  map_le_map_iff (doubleOrderIso hdiv).symm

@[simp, grind =]
theorem halfElem_lt_halfElem_iff (hdiv : IsTwoDivisible G) {a b : G} :
    halfElem hdiv a < halfElem hdiv b ↔ a < b :=
  map_lt_map_iff (doubleOrderIso hdiv).symm

/-- Canonical interval operation `g ↦ g^* = f⁻¹(u + g)` on `Set.Icc (0 : G) u` in a $2$-divisible
abelian $\ell$-group. -/
noncomputable def unitStar (u : G) (hdiv : IsTwoDivisible G) (g : Set.Icc (0 : G) u) : G :=
  halfElem hdiv (u + g.1)

/-- Definitional unfolding of `unitStar`. -/
theorem unitStar_def (u : G) (hdiv : IsTwoDivisible G) (g : Set.Icc (0 : G) u) :
    unitStar u hdiv g = halfElem hdiv (u + g.1) := rfl

/-- Fundamental identity `unitStar u hdiv g + unitStar u hdiv g = u + g.1`. -/
@[simp, grind =]
theorem unitStar_add_self (u : G) (hdiv : IsTwoDivisible G) (g : Set.Icc (0 : G) u) :
    unitStar u hdiv g + unitStar u hdiv g = u + g.1 :=
  halfElem_add_self hdiv (u + g.1)

/-- For each `g ∈ [0, u]`, the solution set `X_g = {h : G | h + h = u + g}` has a unique element,
namely `unitStar u hdiv g`. -/
theorem existsUnique_add_self_eq_unit_add (u : G) (hdiv : IsTwoDivisible G)
    (g : Set.Icc (0 : G) u) : ∃! h : G, h + h = u + g.1 :=
  ⟨unitStar u hdiv g, unitStar_add_self u hdiv g, fun _ hh ↦ halfElem_unique hdiv hh⟩

/-- Pointwise uniqueness of any two interval maps `ρ₁, ρ₂ : Set.Icc (0 : G) u → G` satisfying
`ρᵢ g + ρᵢ g = u + g.1`. -/
theorem star_unique {u : G} {ρ₁ ρ₂ : Set.Icc (0 : G) u → G}
    (h₁ : ∀ g : Set.Icc (0 : G) u, ρ₁ g + ρ₁ g = u + g.1)
    (h₂ : ∀ g : Set.Icc (0 : G) u, ρ₂ g + ρ₂ g = u + g.1) : ρ₁ = ρ₂ :=
  funext fun g ↦ add_self_eq_add_self_iff.mp ((h₁ g).trans (h₂ g).symm)

/-- Uniqueness of `unitStar`: any function `ρ : Set.Icc (0 : G) u → G` satisfying
`ρ g + ρ g = u + g.1` for all `g ∈ [0, u]` equals `unitStar u hdiv`. -/
theorem eq_unitStar_of_add_self {u : G} (hdiv : IsTwoDivisible G) {ρ : Set.Icc (0 : G) u → G}
    (hρ : ∀ g : Set.Icc (0 : G) u, ρ g + ρ g = u + g.1) :
    ρ = unitStar u hdiv :=
  star_unique hρ (unitStar_add_self u hdiv)

/-- Any function `star : Set.Icc (0 : G) u → G` satisfying `star g + star g = u + g.1` maps
`Set.Icc (0 : G) u` into `Set.Icc (0 : G) u`. -/
theorem star_mem_icc {u : G} {star : Set.Icc (0 : G) u → G}
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1)
    (g : Set.Icc (0 : G) u) :
    star g ∈ Set.Icc (0 : G) u := by
  have hu0 : 0 ≤ u := g.2.1.trans g.2.2
  refine ⟨le_of_add_self_le_add_self ?_, le_of_add_self_le_add_self ?_⟩
  · rw [add_zero, hstar g]
    exact add_nonneg hu0 g.2.1
  · rw [hstar g]
    exact add_le_add_right g.2.2 u

/-- `unitStar u hdiv` maps `Set.Icc (0 : G) u` into `Set.Icc (0 : G) u`. -/
theorem unitStar_mem_icc (u : G) (hdiv : IsTwoDivisible G) (g : Set.Icc (0 : G) u) :
    unitStar u hdiv g ∈ Set.Icc (0 : G) u :=
  star_mem_icc (unitStar_add_self u hdiv) g

end HalfAndStarAPI

/-- On `Additive {x : ℝ // 0 < x}`, `halfElem` corresponds to taking the positive square root
`Real.sqrt`. -/
theorem toMul_val_halfElem_additive_posReal (g : Additive {x : ℝ // 0 < x}) :
    ((halfElem isTwoDivisible_additive_posReal g).toMul : ℝ) = Real.sqrt (g.toMul : ℝ) := by
  have hsq : Additive.ofMul ⟨Real.sqrt g.toMul.1, Real.sqrt_pos.mpr g.toMul.2⟩ +
      Additive.ofMul ⟨Real.sqrt g.toMul.1, Real.sqrt_pos.mpr g.toMul.2⟩ = g := by
    rw [← ofMul_mul]
    change _ = Additive.ofMul g.toMul
    congr 1
    exact Subtype.ext (Real.mul_self_sqrt g.toMul.2.le)
  exact (congrArg (fun z : Additive {x : ℝ // 0 < x} ↦ z.toMul.1)
    (halfElem_unique isTwoDivisible_additive_posReal hsq)).symm

end TwoDivisibleTFAE

/-! ### Section 5: Order Preservation of ${}^*$ and the Continuous Algebra $\Gamma(G, u, *)$ -/

section GammaContinuousAlgebra

/-- Carrier `Set.Icc (0 : G) u` of the unit-interval continuous algebra $\Gamma(G, u, *)$. -/
abbrev GammaContinuous (G : Type*) [Zero G] [Preorder G] (u : G) : Type _ :=
  Set.Icc (0 : G) u

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- Any map `star : Set.Icc (0 : G) u → G` with `star g + star g = u + g.1` reflects and preserves
`≤` on `Set.Icc (0 : G) u`. -/
theorem star_le_star_iff {u : G} {star : Set.Icc (0 : G) u → G}
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1)
    {g h : Set.Icc (0 : G) u} :
    star h ≤ star g ↔ h ≤ g := by
  rw [← add_self_le_add_self_iff, hstar h, hstar g, add_le_add_iff_left, Subtype.mk_le_mk]

/-- Any map `star : Set.Icc (0 : G) u → G` with `star g + star g = u + g.1` reflects and preserves
strict inequality `<` on `Set.Icc (0 : G) u`. -/
theorem star_lt_star_iff {u : G} {star : Set.Icc (0 : G) u → G}
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1)
    {g h : Set.Icc (0 : G) u} :
    star h < star g ↔ h < g := by
  rw [← add_self_lt_add_self_iff, hstar h, hstar g, add_lt_add_iff_left, Subtype.mk_lt_mk]

/-- `unitStar u hdiv` reflects and preserves `≤` on `Set.Icc (0 : G) u`. -/
@[simp, grind =]
theorem unitStar_le_unitStar_iff {u : G} (hdiv : IsTwoDivisible G)
    {g h : Set.Icc (0 : G) u} :
    unitStar u hdiv h ≤ unitStar u hdiv g ↔ h ≤ g :=
  star_le_star_iff (unitStar_add_self u hdiv)

/-- `unitStar u hdiv` reflects and preserves `<` on `Set.Icc (0 : G) u`. -/
@[simp, grind =]
theorem unitStar_lt_unitStar_iff {u : G} (hdiv : IsTwoDivisible G)
    {g h : Set.Icc (0 : G) u} :
    unitStar u hdiv h < unitStar u hdiv g ↔ h < g :=
  star_lt_star_iff (unitStar_add_self u hdiv)

/-- Ambient operation `g ↦ g^* = f⁻¹(u + g)` on all of `G` in a $2$-divisible abelian
$\ell$-group, extending `unitStar` from `[0, u]` to `G`. -/
noncomputable def globalStar (u : G) (hdiv : IsTwoDivisible G) (g : G) : G :=
  halfElem hdiv (u + g)

/-- Definitional unfolding of `globalStar`. -/
theorem globalStar_def (u : G) (hdiv : IsTwoDivisible G) (g : G) :
    globalStar u hdiv g = halfElem hdiv (u + g) := rfl

/-- Fundamental identity `globalStar u hdiv g + globalStar u hdiv g = u + g` on `G`. -/
@[simp, grind =]
theorem globalStar_add_self (u : G) (hdiv : IsTwoDivisible G) (g : G) :
    globalStar u hdiv g + globalStar u hdiv g = u + g :=
  halfElem_add_self hdiv (u + g)

/-- On elements `g ∈ [0, u]`, `globalStar` agrees with `unitStar`. -/
@[simp, grind =]
theorem globalStar_coe (u : G) (hdiv : IsTwoDivisible G) (g : Set.Icc (0 : G) u) :
    globalStar u hdiv g.1 = unitStar u hdiv g := rfl

/-- Order-embedding equivalence `globalStar u hdiv h ≤ globalStar u hdiv g ↔ h ≤ g` on all of
`G`. -/
@[simp, grind =]
theorem globalStar_le_globalStar_iff (u : G) (hdiv : IsTwoDivisible G) {g h : G} :
    globalStar u hdiv h ≤ globalStar u hdiv g ↔ h ≤ g := by
  rw [globalStar_def, globalStar_def, halfElem_le_halfElem_iff, add_le_add_iff_left]

/-- Strict order-embedding equivalence `globalStar u hdiv h < globalStar u hdiv g ↔ h < g` on all
of `G`. -/
@[simp, grind =]
theorem globalStar_lt_globalStar_iff (u : G) (hdiv : IsTwoDivisible G) {g h : G} :
    globalStar u hdiv h < globalStar u hdiv g ↔ h < g := by
  rw [globalStar_def, globalStar_def, halfElem_lt_halfElem_iff, add_lt_add_iff_left]

/-- Direct `halfElem` form of strict order preservation on `G`:
`h < g ↔ halfElem hdiv (u + h) < halfElem hdiv (u + g)`. -/
theorem lt_iff_halfElem_unit_add_lt (u : G) (hdiv : IsTwoDivisible G) {g h : G} :
    h < g ↔ halfElem hdiv (u + h) < halfElem hdiv (u + g) :=
  (globalStar_lt_globalStar_iff u hdiv).symm

private lemma gammaStar_c7 {u : G} [Fact (0 ≤ u)] {star : Set.Icc (0 : G) u → G}
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1)
    (g : Set.Icc (0 : G) u) :
    (⟨star g, star_mem_icc hstar g⟩ : Set.Icc (0 : G) u) =
      MVAlgebra.mvAdd g (MVAlgebra.mvNeg ⟨star g, star_mem_icc hstar g⟩) := by
  apply Subtype.ext
  rw [coe_mvAdd_icc, coe_mvNeg_icc]
  change star g = (g.1 + (u - star g)) ⊓ u
  have hsum : g.1 + (u - star g) = star g := by
    calc g.1 + (u - star g) = (u + g.1) - star g := by abel
      _ = (star g + star g) - star g := by rw [hstar g]
      _ = star g := by abel
  rw [hsum, inf_eq_left.mpr (star_mem_icc hstar g).2]

/-- The unit-interval continuous algebra $\Gamma(G, u, *)$ on `Set.Icc (0 : G) u` associated to any
function `star : Set.Icc (0 : G) u → G` satisfying `star g + star g = u + g.1`, sharing
`MVAlgebra.instMVAlgebraIcc u` (`x ⊕ y = (x + y) ⊓ u`, `¬x = u - x`, `0`) with `κ x = star x`. -/
@[instance_reducible]
def gammaContinuousAlgebraOfStar (u : G) [Fact (0 ≤ u)]
    (star : Set.Icc (0 : G) u → G)
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1) :
    ContinuousAlgebra (Set.Icc (0 : G) u) :=
  ContinuousAlgebra.ofC7
    (fun g ↦ ⟨star g, star_mem_icc hstar g⟩)
    (by exact gammaStar_c7 hstar)

/-- Evaluation of `ContinuousAlgebra.kappa` in `gammaContinuousAlgebraOfStar u star hstar`. -/
@[simp]
theorem val_kappa_gammaContinuousAlgebraOfStar (u : G) [Fact (0 ≤ u)]
    (star : Set.Icc (0 : G) u → G)
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1)
    (g : Set.Icc (0 : G) u) :
    (@ContinuousAlgebra.kappa (Set.Icc (0 : G) u)
      (gammaContinuousAlgebraOfStar u star hstar) g).1 = star g := rfl

/-- Canonical unit-interval continuous algebra $\Gamma(G, u, *)$ on `Set.Icc (0 : G) u` for a
$2$-divisible abelian $\ell$-group `G`, sharing `MVAlgebra.instMVAlgebraIcc u` with
`(κ x).1 = unitStar u hdiv x = halfElem hdiv (u + x.1)`. -/
@[instance_reducible]
noncomputable def gammaContinuousAlgebra (u : G) [Fact (0 ≤ u)] (hdiv : IsTwoDivisible G) :
    ContinuousAlgebra (Set.Icc (0 : G) u) :=
  gammaContinuousAlgebraOfStar u (unitStar u hdiv) (unitStar_add_self u hdiv)

/-- Evaluation of `ContinuousAlgebra.kappa` in `gammaContinuousAlgebra u hdiv` as `unitStar`. -/
@[simp]
theorem val_kappa_gammaContinuousAlgebra (u : G) [Fact (0 ≤ u)] (hdiv : IsTwoDivisible G)
    (g : Set.Icc (0 : G) u) :
    (@ContinuousAlgebra.kappa (Set.Icc (0 : G) u)
      (gammaContinuousAlgebra u hdiv) g).1 = unitStar u hdiv g := rfl

/-- Evaluation of `ContinuousAlgebra.kappa` in `gammaContinuousAlgebra u hdiv` via `halfElem`. -/
theorem val_kappa_gammaContinuousAlgebra_eq_halfElem (u : G) [Fact (0 ≤ u)]
    (hdiv : IsTwoDivisible G) (g : Set.Icc (0 : G) u) :
    (@ContinuousAlgebra.kappa (Set.Icc (0 : G) u)
      (gammaContinuousAlgebra u hdiv) g).1 = halfElem hdiv (u + g.1) := rfl

/-- `gammaContinuousAlgebraOfStar` is independent of the choice of `star` and coincides with
`gammaContinuousAlgebra u hdiv`. -/
theorem gammaContinuousAlgebraOfStar_eq (u : G) [Fact (0 ≤ u)] (hdiv : IsTwoDivisible G)
    (star : Set.Icc (0 : G) u → G)
    (hstar : ∀ g : Set.Icc (0 : G) u, star g + star g = u + g.1) :
    gammaContinuousAlgebraOfStar u star hstar = gammaContinuousAlgebra u hdiv :=
  ContinuousAlgebra.ext_of_toMVAlgebra_eq rfl

/-- When the ambient $2$-divisible $\ell$-group `G` is linearly ordered, $\Gamma(G, u, *)$ is a
continuous chain. -/
theorem isContinuousChain_gammaContinuousAlgebra {L : Type*} [AddCommGroup L] [LinearOrder L]
    [IsOrderedAddMonoid L] (u : L) [Fact (0 ≤ u)] (hdiv : IsTwoDivisible L) :
    @IsContinuousChain (Set.Icc (0 : L) u) (gammaContinuousAlgebra u hdiv) := fun x y ↦ by
  let _ : ContinuousAlgebra (Set.Icc (0 : L) u) := gammaContinuousAlgebra u hdiv
  rw [mvLe_icc_iff, mvLe_icc_iff]
  exact le_total x y

/-- Explicit formula `unitStar 1 isTwoDivisible_real x = (x + 1) / 2` on `[0, 1] ⊆ ℝ`. -/
theorem unitStar_one_real (x : Set.Icc (0 : ℝ) 1) :
    unitStar (1 : ℝ) isTwoDivisible_real x = (x.1 + 1) / 2 :=
  (halfElem_unique isTwoDivisible_real (by ring)).symm

/-- For `(G, u) = (ℝ, 1)`, `gammaContinuousAlgebra (1 : ℝ) isTwoDivisible_real` coincides with the
standard real unit-interval continuous algebra `instContinuousAlgebraUnitInterval`. -/
theorem gammaContinuousAlgebra_real_eq_unitInterval :
    gammaContinuousAlgebra (1 : ℝ) isTwoDivisible_real = instContinuousAlgebraUnitInterval :=
  ContinuousAlgebra.ext_of_toMVAlgebra_eq rfl

end GammaContinuousAlgebra

/-! ### Section 6: Chang Group $G_A$ of an MV-Algebra and of a Continuous Algebra -/

section ChangGroup

/-- Chang's universal $\ell u$-group $G_A$ associated to an `MVAlgebra A` (and in particular to any
`ContinuousAlgebra A`). -/
def ChangGroup (A : Type*) [MVAlgebra A] : Type _ :=
  @PseudoMVAlgebra.UniversalGroup A (MVAlgebra.toPseudoMVAlgebra A)

/-- Canonical `AddCommGroup` structure on `ChangGroup A`. -/
noncomputable instance instAddCommGroupChangGroup (A : Type*) [MVAlgebra A] :
    AddCommGroup (ChangGroup A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  PseudoMVAlgebra.UniversalGroup.toAddCommGroup MVAlgebra.mvAdd_comm

/-- Canonical `Lattice` structure on `ChangGroup A`. -/
noncomputable instance instLatticeChangGroup (A : Type*) [MVAlgebra A] :
    Lattice (ChangGroup A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  PseudoMVAlgebra.UniversalGroup.instLattice

/-- Canonical translation-invariant order (`IsOrderedAddMonoid`) on `ChangGroup A`. -/
instance instIsOrderedAddMonoidChangGroup (A : Type*) [MVAlgebra A] :
    IsOrderedAddMonoid (ChangGroup A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  { add_le_add_left := fun _ _ h c ↦
      (inferInstance : AddRightMono (PseudoMVAlgebra.UniversalGroup A)).elim c h
    add_le_add_right := fun _ _ h c ↦
      (inferInstance : AddLeftMono (PseudoMVAlgebra.UniversalGroup A)).elim c h }

/-- Distinguished strong order unit $u_A = \langle(\bar{1}), (\bar{0})\rangle$ of `ChangGroup A`. -/
noncomputable def changGroupUnit (A : Type*) [MVAlgebra A] : ChangGroup A :=
  @PseudoMVAlgebra.universalUnit A (MVAlgebra.toPseudoMVAlgebra A)

/-- `0 ≤ changGroupUnit A` in `ChangGroup A`. -/
theorem changGroupUnit_nonneg (A : Type*) [MVAlgebra A] :
    (0 : ChangGroup A) ≤ changGroupUnit A :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  PseudoMVAlgebra.universalUnit_nonneg A

/-- Typeclass witness `Fact (0 ≤ changGroupUnit A)` equipping
`Set.Icc (0 : ChangGroup A) (changGroupUnit A)` with `MVAlgebra.instMVAlgebraIcc`. -/
instance instFactChangGroupUnitNonneg (A : Type*) [MVAlgebra A] :
    Fact ((0 : ChangGroup A) ≤ changGroupUnit A) :=
  ⟨changGroupUnit_nonneg A⟩

/-- `changGroupUnit A` is a strong order unit of `ChangGroup A`. -/
theorem isStrongOrderUnit_changGroupUnit (A : Type*) [MVAlgebra A] :
    Order.IsStrongOrderUnit (changGroupUnit A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  PseudoMVAlgebra.isStrongOrderUnit_universalUnit A

/-- Canonical bijection `A ≃ Set.Icc (0 : ChangGroup A) (changGroupUnit A)` sending `a : A` to
`[a] = ⟨(a), (0)⟩`. -/
noncomputable def changGroupEquivIcc (A : Type*) [MVAlgebra A] :
    A ≃ Set.Icc (0 : ChangGroup A) (changGroupUnit A) :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  (PseudoMVAlgebra.universalUnitIntervalEquiv A).toEquiv.trans UnitIntervalPseudoMV.iccEquiv

/-- Canonical interval embedding `a ↦ [a]` from `A` onto
`Set.Icc (0 : ChangGroup A) (changGroupUnit A)`. -/
noncomputable def changGroupEmbed (A : Type*) [MVAlgebra A] (a : A) :
    Set.Icc (0 : ChangGroup A) (changGroupUnit A) :=
  changGroupEquivIcc A a

/-- Definitional relation `changGroupEmbed A a = changGroupEquivIcc A a`. -/
theorem changGroupEmbed_def (A : Type*) [MVAlgebra A] (a : A) :
    changGroupEmbed A a = changGroupEquivIcc A a := rfl

/-- `changGroupEmbed A` is bijective onto `Set.Icc (0 : ChangGroup A) (changGroupUnit A)`. -/
theorem changGroupEmbed_bijective (A : Type*) [MVAlgebra A] :
    Function.Bijective (changGroupEmbed A) :=
  (changGroupEquivIcc A).bijective

/-- `changGroupEmbed A` is injective. -/
theorem changGroupEmbed_injective (A : Type*) [MVAlgebra A] :
    Function.Injective (changGroupEmbed A) :=
  (changGroupEquivIcc A).injective

/-- `changGroupEmbed A` is surjective onto `Set.Icc (0 : ChangGroup A) (changGroupUnit A)`. -/
theorem changGroupEmbed_surjective (A : Type*) [MVAlgebra A] :
    Function.Surjective (changGroupEmbed A) :=
  (changGroupEquivIcc A).surjective

/-- Injectivity of the ambient-group embedding `a ↦ (changGroupEmbed A a).1` into `ChangGroup A`. -/
theorem val_changGroupEmbed_injective (A : Type*) [MVAlgebra A] :
    Function.Injective (fun a : A ↦ (changGroupEmbed A a).1) :=
  Subtype.val_injective.comp (changGroupEmbed_injective A)

/-- `changGroupEmbed A` maps `mvZero` to `mvZero`. -/
@[simp, grind =]
theorem changGroupEmbed_mvZero (A : Type*) [MVAlgebra A] :
    changGroupEmbed A (MVAlgebra.mvZero : A) = MVAlgebra.mvZero := by
  apply Subtype.ext
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  change (PseudoMVAlgebra.universalUnitIntervalEquiv A 0).val = 0
  rw [map_zero, UnitIntervalPseudoMV.val_zero]

/-- Ambient value `[0] = 0` in `ChangGroup A`. -/
@[grind =]
theorem val_changGroupEmbed_mvZero (A : Type*) [MVAlgebra A] :
    (changGroupEmbed A (MVAlgebra.mvZero : A)).1 = 0 := by
  rw [changGroupEmbed_mvZero, coe_mvZero_icc]

/-- `changGroupEmbed A` maps `mvNeg` to `mvNeg`. -/
@[simp, grind =]
theorem changGroupEmbed_mvNeg {A : Type*} [MVAlgebra A] (a : A) :
    changGroupEmbed A (MVAlgebra.mvNeg a) = MVAlgebra.mvNeg (changGroupEmbed A a) := by
  apply Subtype.ext
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let ev := PseudoMVAlgebra.universalUnitIntervalEquiv A
  have hneg : ev (PseudoMVAlgebra.pNegL a) = PseudoMVAlgebra.pNegL (ev a) := ev.map_pNegL' a
  change (ev (PseudoMVAlgebra.pNegL a)).val = PseudoMVAlgebra.universalUnit A - (ev a).val
  rw [hneg, UnitIntervalPseudoMV.val_pNegL]

/-- Ambient value `[¬a] = u_A - [a]` in `ChangGroup A`. -/
@[grind =]
theorem val_changGroupEmbed_mvNeg {A : Type*} [MVAlgebra A] (a : A) :
    (changGroupEmbed A (MVAlgebra.mvNeg a)).1 =
      changGroupUnit A - (changGroupEmbed A a).1 := by
  rw [changGroupEmbed_mvNeg, coe_mvNeg_icc]

/-- `changGroupEmbed A` maps `mvOne` to `mvOne`. -/
@[simp, grind =]
theorem changGroupEmbed_mvOne (A : Type*) [MVAlgebra A] :
    changGroupEmbed A (MVAlgebra.mvOne : A) = MVAlgebra.mvOne := by
  rw [MVAlgebra.mvOne_def, changGroupEmbed_mvNeg, changGroupEmbed_mvZero, ← MVAlgebra.mvOne_def]

/-- Ambient value `[1] = u_A` in `ChangGroup A`. -/
@[grind =]
theorem val_changGroupEmbed_mvOne (A : Type*) [MVAlgebra A] :
    (changGroupEmbed A (MVAlgebra.mvOne : A)).1 = changGroupUnit A := by
  rw [changGroupEmbed_mvOne, coe_mvOne_icc]

/-- `changGroupEmbed A` maps `mvAdd` (`⊕`) to `mvAdd`. -/
@[simp, grind =]
theorem changGroupEmbed_mvAdd {A : Type*} [MVAlgebra A] (a b : A) :
    changGroupEmbed A (MVAlgebra.mvAdd a b) =
      MVAlgebra.mvAdd (changGroupEmbed A a) (changGroupEmbed A b) := by
  apply Subtype.ext
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  change (PseudoMVAlgebra.universalUnitIntervalEquiv A (a + b)).val =
    ((PseudoMVAlgebra.universalUnitIntervalEquiv A a).val +
      (PseudoMVAlgebra.universalUnitIntervalEquiv A b).val) ⊓
      PseudoMVAlgebra.universalUnit A
  rw [map_add, UnitIntervalPseudoMV.val_add]

/-- Ambient value `[a ⊕ b] = ([a] + [b]) ⊓ u_A` in `ChangGroup A`. -/
@[grind =]
theorem val_changGroupEmbed_mvAdd {A : Type*} [MVAlgebra A] (a b : A) :
    (changGroupEmbed A (MVAlgebra.mvAdd a b)).1 =
      ((changGroupEmbed A a).1 + (changGroupEmbed A b).1) ⊓ changGroupUnit A := by
  rw [changGroupEmbed_mvAdd, coe_mvAdd_icc]

/-- Bundled `MVHom` version of `changGroupEmbed A`. -/
noncomputable def changGroupMVHom (A : Type*) [MVAlgebra A] :
    MVHom A (Set.Icc (0 : ChangGroup A) (changGroupUnit A)) where
  toFun := changGroupEmbed A
  map_mvZero' := changGroupEmbed_mvZero A
  map_mvNeg' := changGroupEmbed_mvNeg
  map_mvAdd' := changGroupEmbed_mvAdd

@[simp, grind =]
theorem changGroupMVHom_apply {A : Type*} [MVAlgebra A] (a : A) :
    changGroupMVHom A a = changGroupEmbed A a := rfl

/-- Ambient value `[a ∨ b] = [a] ⊔ [b]` in `ChangGroup A`. -/
@[simp, grind =]
theorem val_changGroupEmbed_mvSup {A : Type*} [MVAlgebra A] (a b : A) :
    (changGroupEmbed A (MVAlgebra.mvSup a b)).1 =
      (changGroupEmbed A a).1 ⊔ (changGroupEmbed A b).1 := by
  rw [← changGroupMVHom_apply, MVHom.map_mvSup, changGroupMVHom_apply, changGroupMVHom_apply,
    coe_mvSup_icc]

/-- Ambient value `[a ∧ b] = [a] ⊓ [b]` in `ChangGroup A`. -/
@[simp, grind =]
theorem val_changGroupEmbed_mvInf {A : Type*} [MVAlgebra A] (a b : A) :
    (changGroupEmbed A (MVAlgebra.mvInf a b)).1 =
      (changGroupEmbed A a).1 ⊓ (changGroupEmbed A b).1 := by
  rw [← changGroupMVHom_apply, MVHom.map_mvInf, changGroupMVHom_apply, changGroupMVHom_apply,
    coe_mvInf_icc]

/-- `changGroupEmbed A` reflects and preserves the induced MV-order:
`changGroupEmbed A a ≤ changGroupEmbed A b ↔ MVAlgebra.mvLe a b`. -/
@[simp, grind =]
theorem changGroupEmbed_le_iff {A : Type*} [MVAlgebra A] {a b : A} :
    changGroupEmbed A a ≤ changGroupEmbed A b ↔ MVAlgebra.mvLe a b := by
  rw [← mvLe_icc_iff, MVAlgebra.mvLe_def, MVAlgebra.mvLe_def,
    ← (changGroupEmbed_injective A).eq_iff, changGroupEmbed_mvAdd, changGroupEmbed_mvNeg,
    changGroupEmbed_mvOne]

/-- Ambient order characterization
`(changGroupEmbed A a).1 ≤ (changGroupEmbed A b).1 ↔ MVAlgebra.mvLe a b`. -/
@[grind =]
theorem val_changGroupEmbed_le_iff {A : Type*} [MVAlgebra A] {a b : A} :
    (changGroupEmbed A a).1 ≤ (changGroupEmbed A b).1 ↔ MVAlgebra.mvLe a b :=
  changGroupEmbed_le_iff

/-- Strict order characterization `(changGroupEmbed A a).1 < (changGroupEmbed A b).1` in
`ChangGroup A`. -/
theorem val_changGroupEmbed_lt_iff {A : Type*} [MVAlgebra A] {a b : A} :
    (changGroupEmbed A a).1 < (changGroupEmbed A b).1 ↔ MVAlgebra.mvLe a b ∧ a ≠ b := by
  rw [lt_iff_le_and_ne, val_changGroupEmbed_le_iff, ne_eq,
    (val_changGroupEmbed_injective A).eq_iff]

/-- `ChangGroup A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivialChangGroup (A : Type*) [MVAlgebra A] [Nontrivial A] :
    Nontrivial (ChangGroup A) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact ⟨⟨(changGroupEmbed A x).1, (changGroupEmbed A y).1,
    (val_changGroupEmbed_injective A).ne hxy⟩⟩

/-- When `A` is nontrivial, `0 < changGroupUnit A` in `ChangGroup A`. -/
theorem changGroupUnit_pos (A : Type*) [MVAlgebra A] [Nontrivial A] :
    (0 : ChangGroup A) < changGroupUnit A :=
  (isStrongOrderUnit_changGroupUnit A).pos

/-- Reinterpret an `MVHom A (Set.Icc (0 : H) v)` as a `PseudoMVHom` into `UnitIntervalPseudoMV H v`.
-/
def iccMVHomToPseudoMVHom {A H : Type*} [MVAlgebra A]
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] {v : H} [Fact (0 ≤ v)]
    (φ : MVHom A (Set.Icc (0 : H) v)) :
    @PseudoMVHom A (UnitIntervalPseudoMV H v) (MVAlgebra.toPseudoMVAlgebra A) _ :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  { toFun x := ⟨(φ x).1, (φ x).2.1, (φ x).2.2⟩
    map_zero' := by
      apply UnitIntervalPseudoMV.ext
      change (φ MVAlgebra.mvZero).1 = 0
      rw [φ.map_mvZero, coe_mvZero_icc]
    map_add' x y := by
      apply UnitIntervalPseudoMV.ext
      change (φ (MVAlgebra.mvAdd x y)).1 = ((φ x).1 + (φ y).1) ⊓ v
      rw [φ.map_mvAdd, coe_mvAdd_icc]
    map_pNegL' x := by
      apply UnitIntervalPseudoMV.ext
      change (φ (MVAlgebra.mvNeg x)).1 = v - (φ x).1
      rw [φ.map_mvNeg, coe_mvNeg_icc]
    map_pNegR' x := by
      apply UnitIntervalPseudoMV.ext
      change (φ (MVAlgebra.mvNeg x)).1 = -(φ x).1 + v
      rw [φ.map_mvNeg, coe_mvNeg_icc]
      abel }

/-- Universal lifting of any MV-homomorphism `φ : MVHom A (Set.Icc (0 : H) v)` to a bundled unital
$\ell$-group homomorphism `UnitalLGroupHom (ChangGroup A) H (changGroupUnit A) v`. -/
noncomputable def changGroupLiftUnitalHom {A H : Type*} [MVAlgebra A]
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] {v : H} [Fact (0 ≤ v)]
    (φ : MVHom A (Set.Icc (0 : H) v)) :
    UnitalLGroupHom (ChangGroup A) H (changGroupUnit A) v :=
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  UnitalLatticeAddMonoidHom.equivUnitalLGroupHom
    (PseudoMVAlgebra.UniversalGroup.liftUnitalHom (iccMVHomToPseudoMVHom φ))

/-- `changGroupLiftUnitalHom φ` extends `φ` along `changGroupEmbed A`. -/
@[simp, grind =]
theorem changGroupLiftUnitalHom_changGroupEmbed {A H : Type*} [MVAlgebra A]
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] {v : H} [Fact (0 ≤ v)]
    (φ : MVHom A (Set.Icc (0 : H) v)) (a : A) :
    changGroupLiftUnitalHom φ (changGroupEmbed A a).1 = (φ a).1 := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  exact PseudoMVAlgebra.UniversalGroup.liftUnitalHom_universalUnitIntervalEquiv
    (iccMVHomToPseudoMVHom φ) a

/-- Uniqueness of `changGroupLiftUnitalHom φ`: any unital $\ell$-group homomorphism agreeing with
`φ` on `[a]` equals `changGroupLiftUnitalHom φ`. -/
theorem changGroupLiftUnitalHom_unique {A H : Type*} [MVAlgebra A]
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] {v : H} [Fact (0 ≤ v)]
    (φ : MVHom A (Set.Icc (0 : H) v))
    {ψ : UnitalLGroupHom (ChangGroup A) H (changGroupUnit A) v}
    (hψ : ∀ a : A, ψ (changGroupEmbed A a).1 = (φ a).1) :
    ψ = changGroupLiftUnitalHom φ := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  have huniq := PseudoMVAlgebra.UniversalGroup.liftUnitalHom_unique (iccMVHomToPseudoMVHom φ)
    (ψ := UnitalLatticeAddMonoidHom.equivUnitalLGroupHom.symm ψ) hψ
  exact UnitalLatticeAddMonoidHom.equivUnitalLGroupHom.symm_apply_eq.mp huniq

/-- If `A` is an `MVAlgebra.IsMVChain`, the order on `ChangGroup A` is total. -/
theorem changGroup_le_total_of_isMVChain {A : Type*} [MVAlgebra A]
    (hchain : MVAlgebra.IsMVChain A) (g h : ChangGroup A) : g ≤ h ∨ h ≤ g := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  have hpc : PseudoMVAlgebra.IsPseudoMVChain A :=
    (MVAlgebra.isPseudoMVChain_toPseudoMVAlgebra_iff A).mpr hchain
  exact (PseudoMVAlgebra.UniversalGroup.nontrivial_and_total_of_isPseudoMVChain hpc).2.total g h

/-- Upgrade `ChangGroup A` to a `LinearOrder` when `A` is an `MVAlgebra.IsMVChain` (sharing the
exact `Lattice` operations of `instLatticeChangGroup A`). -/
@[instance_reducible]
noncomputable def changGroupLinearOrderOfIsMVChain {A : Type*} [MVAlgebra A]
    (hchain : MVAlgebra.IsMVChain A) : LinearOrder (ChangGroup A) :=
  @Lattice.toLinearOrder (ChangGroup A) (instLatticeChangGroup A)
    (Classical.decEq _) (Classical.decRel _) (Classical.decRel _)
    ⟨changGroup_le_total_of_isMVChain hchain⟩

/-- Interval `${}^*$-operation on `Set.Icc (0 : ChangGroup A) (changGroupUnit A)` for a continuous
algebra `A`, sending `[a] = ⟨(a), (0)⟩` to `[κ a] = ⟨(κ a), (0)⟩`. -/
noncomputable def changGroupStar {A : Type*} [ContinuousAlgebra A]
    (x : Set.Icc (0 : ChangGroup A) (changGroupUnit A)) : ChangGroup A :=
  (changGroupEmbed A (ContinuousAlgebra.kappa ((changGroupEquivIcc A).symm x))).1

/-- Definitional unfolding of `changGroupStar`. -/
theorem changGroupStar_def {A : Type*} [ContinuousAlgebra A]
    (x : Set.Icc (0 : ChangGroup A) (changGroupUnit A)) :
    changGroupStar x =
      (changGroupEmbed A (ContinuousAlgebra.kappa ((changGroupEquivIcc A).symm x))).1 := rfl

/-- Evaluation of `changGroupStar` on `[a]`: `([a])^* = [κ a]`. -/
@[simp, grind =]
theorem changGroupStar_changGroupEmbed {A : Type*} [ContinuousAlgebra A] (a : A) :
    changGroupStar (changGroupEmbed A a) = (changGroupEmbed A (ContinuousAlgebra.kappa a)).1 := by
  rw [changGroupStar_def, changGroupEmbed_def A a, (changGroupEquivIcc A).symm_apply_apply]

/-- Fundamental doubling identity `x^* + x^* = u_A + x` for `changGroupStar` on
`Set.Icc (0 : ChangGroup A) (changGroupUnit A)`. -/
@[simp, grind =]
theorem changGroupStar_add_self {A : Type*} [ContinuousAlgebra A]
    (x : Set.Icc (0 : ChangGroup A) (changGroupUnit A)) :
    changGroupStar x + changGroupStar x = changGroupUnit A + x.1 := by
  obtain ⟨a, rfl⟩ := changGroupEmbed_surjective A x
  rw [changGroupStar_changGroupEmbed]
  exact universalUnitIntervalEquiv_val_add_self_of_c7
    (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa a)

/-- The Chang group `ChangGroup A` of any continuous algebra `A` is a $2$-divisible $\ell u$-group.
-/
theorem isTwoDivisible_changGroup (A : Type*) [ContinuousAlgebra A] :
    IsTwoDivisible (ChangGroup A) :=
  (isTwoDivisible_iff_exists_star (isStrongOrderUnit_changGroupUnit A)).mpr
    ⟨changGroupStar, changGroupStar_add_self⟩

/-- `changGroupStar` coincides with the canonical `unitStar` of the $2$-divisible $\ell u$-group
`ChangGroup A`. -/
theorem changGroupStar_eq_unitStar (A : Type*) [ContinuousAlgebra A] :
    changGroupStar (A := A) = unitStar (changGroupUnit A) (isTwoDivisible_changGroup A) :=
  eq_unitStar_of_add_self (isTwoDivisible_changGroup A) changGroupStar_add_self

/-- Under `changGroupEmbed A`, `[κ a]` equals `unitStar u_A _ [a]`. -/
@[simp, grind =]
theorem val_changGroupEmbed_kappa {A : Type*} [ContinuousAlgebra A] (a : A) :
    (changGroupEmbed A (ContinuousAlgebra.kappa a)).1 =
      unitStar (changGroupUnit A) (isTwoDivisible_changGroup A) (changGroupEmbed A a) := by
  rw [← changGroupStar_changGroupEmbed, changGroupStar_eq_unitStar]

/-- Under `changGroupEmbed A`, `[κ a] = halfElem _ (u_A + [a])` in `ChangGroup A`. -/
theorem val_changGroupEmbed_kappa_eq_halfElem {A : Type*} [ContinuousAlgebra A] (a : A) :
    (changGroupEmbed A (ContinuousAlgebra.kappa a)).1 =
      halfElem (isTwoDivisible_changGroup A)
        (changGroupUnit A + (changGroupEmbed A a).1) :=
  val_changGroupEmbed_kappa a

/-- `changGroupEquivIcc A` preserves `ContinuousAlgebra.kappa` into
`gammaContinuousAlgebra (changGroupUnit A) (isTwoDivisible_changGroup A)`, exhibiting every
continuous algebra `A` as canonically isomorphic to $\Gamma(G_A, u_A, *)$. -/
@[simp]
theorem changGroupEquivIcc_kappa {A : Type*} [ContinuousAlgebra A] (a : A) :
    changGroupEquivIcc A (ContinuousAlgebra.kappa a) =
      @ContinuousAlgebra.kappa (Set.Icc (0 : ChangGroup A) (changGroupUnit A))
        (gammaContinuousAlgebra (changGroupUnit A) (isTwoDivisible_changGroup A))
        (changGroupEquivIcc A a) :=
  Subtype.ext (val_changGroupEmbed_kappa a)

@[simp, grind =]
theorem changGroupEquivIcc_mvZero (A : Type*) [MVAlgebra A] :
    changGroupEquivIcc A MVAlgebra.mvZero = MVAlgebra.mvZero :=
  changGroupEmbed_mvZero A

@[simp, grind =]
theorem changGroupEquivIcc_mvNeg {A : Type*} [MVAlgebra A] (a : A) :
    changGroupEquivIcc A (MVAlgebra.mvNeg a) = MVAlgebra.mvNeg (changGroupEquivIcc A a) :=
  changGroupEmbed_mvNeg a

@[simp, grind =]
theorem changGroupEquivIcc_mvAdd {A : Type*} [MVAlgebra A] (a b : A) :
    changGroupEquivIcc A (MVAlgebra.mvAdd a b) =
      MVAlgebra.mvAdd (changGroupEquivIcc A a) (changGroupEquivIcc A b) :=
  changGroupEmbed_mvAdd a b

/-- For any continuous chain `A` (whether trivial or nontrivial), the order on `ChangGroup A` is
total. -/
theorem changGroup_le_total_of_isContinuousChain {A : Type*} [ContinuousAlgebra A]
    (hchain : IsContinuousChain A) (g h : ChangGroup A) : g ≤ h ∨ h ≤ g := by
  by_cases hnt : Nontrivial A
  · exact changGroup_le_total_of_isMVChain
      ((isMVChain_iff_nontrivial_and_isContinuousChain A).mpr ⟨hnt, hchain⟩) g h
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hu0 : changGroupUnit A = 0 := by
      rw [← val_changGroupEmbed_mvOne A, Subsingleton.elim (MVAlgebra.mvOne : A) MVAlgebra.mvZero,
        val_changGroupEmbed_mvZero]
    have hall0 : ∀ x : ChangGroup A, x = 0 := fun x ↦ by
      obtain ⟨n, hn⟩ := (isStrongOrderUnit_changGroupUnit A).2 x
      rw [hu0, nsmul_zero] at hn
      have habs : |x| = 0 := le_antisymm hn (abs_nonneg x)
      exact le_antisymm ((le_abs_self x).trans habs.le)
        (neg_nonpos.mp ((neg_le_abs x).trans habs.le))
    rw [hall0 g, hall0 h]
    exact Or.inl le_rfl

/-- Upgrade `ChangGroup A` to a `LinearOrder` for any continuous chain `A`, sharing the exact
`Lattice` operations of `instLatticeChangGroup A`. -/
@[instance_reducible]
noncomputable def changGroupLinearOrder {A : Type*} [ContinuousAlgebra A]
    (hchain : IsContinuousChain A) : LinearOrder (ChangGroup A) :=
  @Lattice.toLinearOrder (ChangGroup A) (instLatticeChangGroup A)
    (Classical.decEq _) (Classical.decRel _) (Classical.decRel _)
    ⟨changGroup_le_total_of_isContinuousChain hchain⟩

end ChangGroup

end Papers.arxiv_2501_13114
