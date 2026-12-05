module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "The Reidemeister
   spectrum of ZM-groups", arXiv:2511.09982, https://arxiv.org/abs/2511.09982, DOI:
   https://doi.org/10.1017/S0004972725100798. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09982.ZMGroup

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Endomorphisms and Automorphisms of ZM-Groups

This module formalizes the description of endomorphisms and automorphisms of $\mathrm{ZM}(m, n, r)$
from Section 2 of `arXiv:2511.09982` (dated November 13, 2025; DOI `10.1017/S0004972725100798`),
correcting the omitted bijectivity condition $(y, n) = 1$ in the automorphism characterization and
order formula.

## Main declarations

* `zmEndHom`: the endomorphism $f_{(x_1, x_2, y)} : \mathrm{ZM}(m, n, r) \to^* \mathrm{ZM}(m, n, r)$
  mapping $b^u a^v \mapsto b^{y u} a^{x_1 v + x_2 [u]_r}$ for any $y \equiv 1 \pmod{o_m(r)}$.
* `zmEndHom_zmElem`: evaluation of `zmEndHom` on normal-form elements $b^u a^v$.
* `zmEndHom_bijective_iff`: `zmEndHom` is bijective (an automorphism) if and only if
  `m.Coprime x₁ ∧ n.Coprime y`.
* `ZMAutParam`, `zmAutOfParam`, `zmAutEquiv`: bijection between valid triples $(x_1, x_2, y)$
  ($0 \le x_1, x_2 < m$, $(x_1, m) = 1$, $0 \le y < n$, $(y, n) = 1$, $y \equiv 1 \pmod{o_m(r)}$)
  and `MulAut (ZMGroup m n r hn hpow)`.
* `natCard_mulAut_zmGroup`: the exact automorphism count
  $|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) \frac{\varphi(n)}{\varphi(o_m(r))}$, together
  with `natCard_mulAut_zmGroup_of_orderOf_eq` recovering $m \varphi(m) \frac{n}{d}$ when $d = n$.

## Source correspondence

* `paper.tex` (`arXiv:2511.09982`, Section 2):
  * Lines 132–145 (Theorem 2.1 and notation $f_{(x_1, x_2, y)}$): `zmEndHom`,
    `zmEndHom_zmElem`, `zmEndHom_bijective_iff`, `ZMAutParam`, `zmAutEquiv`,
    `natCard_mulAut_zmGroup`.

## Formalization Notes

* **Theorem 2.1 (`paper.tex:132-143`)**: The paper states that $b^u a^v \mapsto b^{y u} a^{x_1 v +
  x_2 [u]_r}$ is an automorphism whenever $0 \le x_1, x_2 < m$, $(x_1, m) = 1$, $0 \le y < n$, and
  $y \equiv 1 \pmod d$, and deduces $|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) n / d$.
  Bijectivity additionally requires $(y, n) = 1$, so the true order is
  $m \varphi(m) \varphi(n) / \varphi(d)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_09982

/-! ### 1. Endomorphisms `f_{(x₁, x₂, y)}` of `ZM(m, n, r)` -/

section Endomorphisms

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- The endomorphism $f_{(x_1, x_2, y)} : \mathrm{ZM}(m, n, r) \to^* \mathrm{ZM}(m, n, r)$ sending
$a \mapsto a^{x_1}$ and $b \mapsto b^y a^{x_2}$ whenever $y \equiv 1 \pmod{o_m(r)}$. -/
def zmEndHom (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (x₁ x₂ y : ℕ)
    (hy : y ≡ 1 [MOD orderOf (r : ZMod m)]) :
    ZMGroup m n r hn hpow →* ZMGroup m n r hn hpow :=
  zmGroupLiftHom hm
    (x := (zmA m n r hn hpow) ^ x₁)
    (y := (zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂)
    (by rw [← pow_mul, mul_comm, pow_mul, zmA_pow_m, one_pow])
    (by
      have : NeZero n := ⟨hn.ne'⟩
      have : NeZero m := ⟨hm.ne'⟩
      rw [← zmElem_natCast, zmElem_pow_of_modEq_one hy (x₂ : ZMod m) n,
        rBracket_n_zmod hn hr1 hpow, mul_zero, mul_comm y n]
      have hzn : ((n * y : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [hzn, zmElem_zero_zero])
    (by
      have : NeZero n := ⟨hn.ne'⟩
      have : NeZero m := ⟨hm.ne'⟩
      have hconjA : ((zmB m n r hn hpow) ^ y)⁻¹ * (zmA m n r hn hpow) ^ x₁ *
          (zmB m n r hn hpow) ^ y = (zmA m n r hn hpow) ^ (r * x₁) := by
        rw [zmA_pow, conj_zmB_inv_pow_inl, zmod_r_pow_eq_of_modEq_one hn hpow hy,
          ← Nat.cast_mul, ← zmA_pow]
      have hrhs : ((zmA m n r hn hpow) ^ x₁) ^ r = (zmA m n r hn hpow) ^ (r * x₁) := by
        rw [← pow_mul, mul_comm x₁ r]
      rw [hrhs]
      calc
        ((zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂)⁻¹ *
            (zmA m n r hn hpow) ^ x₁ *
            ((zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂) =
            ((zmA m n r hn hpow) ^ x₂)⁻¹ *
              (((zmB m n r hn hpow) ^ y)⁻¹ * (zmA m n r hn hpow) ^ x₁ *
                (zmB m n r hn hpow) ^ y) *
              (zmA m n r hn hpow) ^ x₂ := by
          rw [mul_inv_rev]
          group
        _ = ((zmA m n r hn hpow) ^ x₂)⁻¹ *
              ((zmA m n r hn hpow) ^ (r * x₁) * (zmA m n r hn hpow) ^ x₂) := by
          rw [hconjA, mul_assoc]
        _ = ((zmA m n r hn hpow) ^ x₂)⁻¹ *
              ((zmA m n r hn hpow) ^ x₂ * (zmA m n r hn hpow) ^ (r * x₁)) := by
          rw [← pow_add, add_comm, pow_add]
        _ = (zmA m n r hn hpow) ^ (r * x₁) := by
          group)

/-- `zmEndHom` maps `zmA` to `zmA ^ x₁`. -/
@[simp]
theorem zmEndHom_zmA (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (x₁ x₂ y : ℕ)
    (hy : y ≡ 1 [MOD orderOf (r : ZMod m)]) :
    zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy (zmA m n r hn hpow) =
      (zmA m n r hn hpow) ^ x₁ :=
  zmGroupLiftHom_zmA hm _ _ _

/-- `zmEndHom` maps `zmB` to `zmB ^ y * zmA ^ x₂`. -/
@[simp]
theorem zmEndHom_zmB (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (x₁ x₂ y : ℕ)
    (hy : y ≡ 1 [MOD orderOf (r : ZMod m)]) :
    zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy (zmB m n r hn hpow) =
      (zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂ :=
  zmGroupLiftHom_zmB hm _ _ _

/-- Normal-form action of `zmEndHom`:
`f_{(x₁, x₂, y)}(b^u a^v) = b^(y * u) a^(x₁ * v + x₂ * [u]_r)` for all `u, v : ℕ`. -/
theorem zmEndHom_zmElem (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (x₁ x₂ y : ℕ)
    (hy : y ≡ 1 [MOD orderOf (r : ZMod m)]) (u v : ℕ) :
    zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy
        (zmElem m n r hn hpow (u : ZMod n) (v : ZMod m)) =
      zmElem m n r hn hpow ((y * u : ℕ) : ZMod n)
        ((x₁ : ZMod m) * (v : ZMod m) + (x₂ : ZMod m) * (rBracket r u : ZMod m)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  rw [zmElem_natCast, map_mul, map_pow, map_pow, zmEndHom_zmB, zmEndHom_zmA,
    ← zmElem_natCast, zmElem_pow_of_modEq_one hy (x₂ : ZMod m) u, ← pow_mul]
  have ha : (zmA m n r hn hpow) ^ (x₁ * v) =
      zmElem m n r hn hpow ((0 : ℕ) : ZMod n) ((x₁ : ZMod m) * (v : ZMod m)) := by
    rw [zmElem_def, Nat.cast_zero, ofAdd_zero, map_one, one_mul, zmA_pow, Nat.cast_mul]
  rw [ha, zmElem_mul_nat, add_zero, pow_zero, one_mul, add_comm]

/-- `zmEndHom` is bijective if and only if `(x₁, m) = 1` and `(y, n) = 1`. -/
theorem zmEndHom_bijective_iff (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (x₁ x₂ y : ℕ)
    (hy : y ≡ 1 [MOD orderOf (r : ZMod m)]) :
    Function.Bijective (zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy) ↔
      m.Coprime x₁ ∧ n.Coprime y := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hfin : Finite (ZMGroup m n r hn hpow) :=
    Finite.of_equiv (ZMod n × ZMod m) (zmElemEquiv m n r hn hpow)
  constructor
  · intro hbij
    refine ⟨?_, ?_⟩
    · have hu_x1 : IsUnit (x₁ : ZMod m) := by
        have hcomm : (commutator (ZMGroup m n r hn hpow)).map
            (zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy) =
            commutator (ZMGroup m n r hn hpow) := by
          change (⁅⊤, ⊤⁆ : Subgroup (ZMGroup m n r hn hpow)).map _ = ⁅⊤, ⊤⁆
          rw [Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr hbij.2]
        have hmem : zmA m n r hn hpow ∈
            (commutator (ZMGroup m n r hn hpow)).map
              (zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy) := by
          rw [hcomm, commutator_zmGroup hr1]
          exact Subgroup.mem_zpowers _
        rcases hmem with ⟨g, hgcomm, hfg⟩
        change g ∈ commutator (ZMGroup m n r hn hpow) at hgcomm
        rw [commutator_zmGroup hr1, Subgroup.mem_zpowers_iff] at hgcomm
        rcases hgcomm with ⟨k, rfl⟩
        let v : ZMod m := (k : ZMod m)
        have hgk : (zmA m n r hn hpow) ^ k =
            zmElem m n r hn hpow ((0 : ℕ) : ZMod n) (v.val : ZMod m) := by
          simp [zmA_zpow, zmElem_def, v]
        rw [hgk, zmEndHom_zmElem] at hfg
        have hA : zmA m n r hn hpow = zmElem m n r hn hpow ((0 : ℕ) : ZMod n) 1 := by
          simp [zmElem_zero_one]
        rw [hA, zmElem_eq_iff] at hfg
        have h1 : (x₁ : ZMod m) * (v.val : ZMod m) = 1 := by
          simpa using hfg.2
        exact isUnit_iff_exists.mpr ⟨(v.val : ZMod m), h1, by rw [mul_comm]; exact h1⟩
      exact ((ZMod.isUnit_iff_coprime x₁ m).mp hu_x1).symm
    · have hu_y : IsUnit (y : ZMod n) := by
        obtain ⟨g, hg⟩ := hbij.2 (zmB m n r hn hpow)
        obtain ⟨⟨u, v⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective g
        rw [zmElemEquiv_apply] at hg
        have hg' : zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy
            (zmElem m n r hn hpow (u.val : ZMod n) (v.val : ZMod m)) = zmB m n r hn hpow := by
          rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [zmEndHom_zmElem] at hg'
        have hB : zmB m n r hn hpow = zmElem m n r hn hpow ((1 : ℕ) : ZMod n) 0 := by
          simp [zmElem_one_zero]
        rw [hB, zmElem_eq_iff] at hg'
        have h1 : (y : ZMod n) * (u.val : ZMod n) = 1 := by
          simpa using hg'.1
        exact isUnit_iff_exists.mpr ⟨(u.val : ZMod n), h1, by rw [mul_comm]; exact h1⟩
      exact ((ZMod.isUnit_iff_coprime y n).mp hu_y).symm
  · rintro ⟨hx₁, hy_cop⟩
    rw [Finite.injective_iff_bijective.symm]
    intro g₁ g₂ hfg
    obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective g₁
    obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective g₂
    rw [zmElemEquiv_apply, zmElemEquiv_apply] at hfg
    have hfg' : zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy
        (zmElem m n r hn hpow (u₁.val : ZMod n) (v₁.val : ZMod m)) =
      zmEndHom (hn := hn) (hpow := hpow) hm hr1 x₁ x₂ y hy
        (zmElem m n r hn hpow (u₂.val : ZMod n) (v₂.val : ZMod m)) := by
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    rw [zmEndHom_zmElem, zmEndHom_zmElem, zmElem_eq_iff] at hfg'
    have huy : (y : ZMod n) * (u₁.val : ZMod n) = (y : ZMod n) * (u₂.val : ZMod n) := by
      simpa using hfg'.1
    have huy_unit : IsUnit (y : ZMod n) := (ZMod.isUnit_iff_coprime y n).mpr hy_cop.symm
    have hu_eq : u₁ = u₂ := by
      have hval : (u₁.val : ZMod n) = (u₂.val : ZMod n) := huy_unit.mul_left_cancel huy
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hval
    subst hu_eq
    have hvx : (x₁ : ZMod m) * (v₁.val : ZMod m) = (x₁ : ZMod m) * (v₂.val : ZMod m) :=
      add_right_cancel hfg'.2
    have hvx_unit : IsUnit (x₁ : ZMod m) := (ZMod.isUnit_iff_coprime x₁ m).mpr hx₁.symm
    have hv_eq : v₁ = v₂ := by
      have hval : (v₁.val : ZMod m) = (v₂.val : ZMod m) := hvx_unit.mul_left_cancel hvx
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hval
    subst hv_eq
    rfl

end Endomorphisms

/-! ### 2. Parameter Space and Classification of `MulAut (ZM(m, n, r))` -/

/-- Valid parameter triples `(x₁, x₂, y)` indexing automorphisms of `ZM(m, n, r)`:
`0 ≤ x₁, x₂ < m`, `(x₁, m) = 1`, `0 ≤ y < n`, `(y, n) = 1`, and `y ≡ 1 [MOD o_m(r)]`. -/
@[ext]
structure ZMAutParam (m n r : ℕ) : Type where
  /-- Exponent of $a$ in the image of $a$. -/
  x₁ : ℕ
  /-- Exponent of $a$ in the image of $b$. -/
  x₂ : ℕ
  /-- Exponent of $b$ in the image of $b$. -/
  y : ℕ
  /-- Bound $0 \le x_1 < m$. -/
  x₁_lt : x₁ < m
  /-- Coprimality $(m, x_1) = 1$. -/
  x₁_coprime : m.Coprime x₁
  /-- Bound $0 \le x_2 < m$. -/
  x₂_lt : x₂ < m
  /-- Bound $0 \le y < n$. -/
  y_lt : y < n
  /-- Coprimality $(n, y) = 1$. -/
  y_coprime : n.Coprime y
  /-- Congruence $y \equiv 1 \pmod{o_m(r)}$. -/
  y_modEq : y ≡ 1 [MOD orderOf (r : ZMod m)]

section Automorphisms

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- The automorphism of `ZMGroup m n r hn hpow` associated to a valid parameter triple. -/
noncomputable def zmAutOfParam (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (p : ZMAutParam m n r) :
    MulAut (ZMGroup m n r hn hpow) :=
  MulEquiv.ofBijective
    (zmEndHom (hn := hn) (hpow := hpow) hm hr1 p.x₁ p.x₂ p.y p.y_modEq)
    ((zmEndHom_bijective_iff hm hr1 p.x₁ p.x₂ p.y p.y_modEq).mpr ⟨p.x₁_coprime, p.y_coprime⟩)

/-- Coercion of `zmAutOfParam` to a monoid endomorphism equals `zmEndHom`. -/
theorem zmAutOfParam_toMonoidHom (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (p : ZMAutParam m n r) :
    (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom =
      zmEndHom (hn := hn) (hpow := hpow) hm hr1 p.x₁ p.x₂ p.y p.y_modEq := by
  rfl

/-- Bijection between valid parameter triples `(x₁, x₂, y)` and `MulAut (ZM(m, n, r))`. -/
noncomputable def zmAutEquiv (hm : 0 < m) (hr1 : m.Coprime (r - 1)) :
    ZMAutParam m n r ≃ MulAut (ZMGroup m n r hn hpow) := by
  refine Equiv.ofBijective (zmAutOfParam hm hr1) ⟨?_, ?_⟩
  · intro p q hpq
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hA : (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p) (zmA m n r hn hpow) =
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 q) (zmA m n r hn hpow) :=
      congrArg (· (zmA m n r hn hpow)) hpq
    have hB : (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p) (zmB m n r hn hpow) =
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 q) (zmB m n r hn hpow) :=
      congrArg (· (zmB m n r hn hpow)) hpq
    change zmEndHom hm hr1 p.x₁ p.x₂ p.y p.y_modEq (zmA m n r hn hpow) =
      zmEndHom hm hr1 q.x₁ q.x₂ q.y q.y_modEq (zmA m n r hn hpow) at hA
    change zmEndHom hm hr1 p.x₁ p.x₂ p.y p.y_modEq (zmB m n r hn hpow) =
      zmEndHom hm hr1 q.x₁ q.x₂ q.y q.y_modEq (zmB m n r hn hpow) at hB
    rw [zmEndHom_zmA, zmEndHom_zmA] at hA
    rw [zmEndHom_zmB, zmEndHom_zmB, ← zmElem_natCast, ← zmElem_natCast, zmElem_eq_iff] at hB
    have hx1 : p.x₁ = q.x₁ := by
      have h1 : (zmA m n r hn hpow) ^ p.x₁ = (zmA m n r hn hpow) ^ q.x₁ := hA
      rw [pow_eq_pow_iff_modEq, orderOf_zmA] at h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt p.x₁_lt, Nat.mod_eq_of_lt q.x₁_lt] at h1
    have hx2 : p.x₂ = q.x₂ := by
      have h2 := hB.2
      rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt p.x₂_lt, Nat.mod_eq_of_lt q.x₂_lt] at h2
    have hy : p.y = q.y := by
      have h1 := hB.1
      rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt p.y_lt, Nat.mod_eq_of_lt q.y_lt] at h1
    exact ZMAutParam.ext hx1 hx2 hy
  · intro φ
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hcomm : (commutator (ZMGroup m n r hn hpow)).map φ.toMonoidHom =
        commutator (ZMGroup m n r hn hpow) := by
      change (⁅⊤, ⊤⁆ : Subgroup (ZMGroup m n r hn hpow)).map _ = ⁅⊤, ⊤⁆
      rw [Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr φ.surjective]
    have hA_mem : φ (zmA m n r hn hpow) ∈ Subgroup.zpowers (zmA m n r hn hpow) := by
      rw [← commutator_zmGroup hr1, ← hcomm]
      refine ⟨zmA m n r hn hpow, ?_, rfl⟩
      change zmA m n r hn hpow ∈ commutator (ZMGroup m n r hn hpow)
      rw [commutator_zmGroup hr1]
      exact Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hA_mem
    let v₁ : ZMod m := (k : ZMod m)
    let x₁ : ℕ := v₁.val
    have hx1_lt : x₁ < m := ZMod.val_lt v₁
    have hφA : φ (zmA m n r hn hpow) = (zmA m n r hn hpow) ^ x₁ := by
      rw [← hk, zmA_zpow]
      change SemidirectProduct.inl (Multiplicative.ofAdd v₁) = _
      rw [← ZMod.natCast_zmod_val v₁, zmA_pow]
    obtain ⟨⟨u, v₂⟩, hφB_eq⟩ := (zmElemEquiv m n r hn hpow).surjective (φ (zmB m n r hn hpow))
    rw [zmElemEquiv_apply] at hφB_eq
    let y : ℕ := u.val
    let x₂ : ℕ := v₂.val
    have hy_lt : y < n := ZMod.val_lt u
    have hx2_lt : x₂ < m := ZMod.val_lt v₂
    have hφB : φ (zmB m n r hn hpow) = (zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂ := by
      have h1 : φ (zmB m n r hn hpow) = zmElem m n r hn hpow (y : ZMod n) (x₂ : ZMod m) := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hφB_eq.symm
      rw [h1, zmElem_natCast]
    have hconj_rel : φ ((zmB m n r hn hpow)⁻¹ * zmA m n r hn hpow * zmB m n r hn hpow) =
        φ ((zmA m n r hn hpow) ^ r) :=
      congrArg φ zmB_inv_mul_zmA_mul_zmB
    rw [map_mul, map_mul, map_inv, map_pow, hφA, hφB] at hconj_rel
    have hconj_lhs : ((zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂)⁻¹ *
        (zmA m n r hn hpow) ^ x₁ * ((zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂) =
        (zmA m n r hn hpow) ^ (r ^ y * x₁) := by
      have hconjA : ((zmB m n r hn hpow) ^ y)⁻¹ * (zmA m n r hn hpow) ^ x₁ *
          (zmB m n r hn hpow) ^ y = (zmA m n r hn hpow) ^ (r ^ y * x₁) := by
        rw [zmA_pow, conj_zmB_inv_pow_inl, zmA_pow]
        push_cast
        rfl
      calc
        ((zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂)⁻¹ *
            (zmA m n r hn hpow) ^ x₁ *
            ((zmB m n r hn hpow) ^ y * (zmA m n r hn hpow) ^ x₂) =
            ((zmA m n r hn hpow) ^ x₂)⁻¹ *
              (((zmB m n r hn hpow) ^ y)⁻¹ * (zmA m n r hn hpow) ^ x₁ *
                (zmB m n r hn hpow) ^ y) *
              (zmA m n r hn hpow) ^ x₂ := by
          rw [mul_inv_rev]
          group
        _ = ((zmA m n r hn hpow) ^ x₂)⁻¹ *
              ((zmA m n r hn hpow) ^ (r ^ y * x₁) * (zmA m n r hn hpow) ^ x₂) := by
          rw [hconjA, mul_assoc]
        _ = ((zmA m n r hn hpow) ^ x₂)⁻¹ *
              ((zmA m n r hn hpow) ^ x₂ * (zmA m n r hn hpow) ^ (r ^ y * x₁)) := by
          rw [← pow_add, add_comm, pow_add]
        _ = (zmA m n r hn hpow) ^ (r ^ y * x₁) := by
          group
    rw [hconj_lhs, ← pow_mul] at hconj_rel
    have hmod_rx1 : r ^ y * x₁ ≡ x₁ * r [MOD m] := by
      rwa [pow_eq_pow_iff_modEq, orderOf_zmA] at hconj_rel
    have hx1_cop : m.Coprime x₁ := by
      have hmem1 : zmA m n r hn hpow ∈
          (commutator (ZMGroup m n r hn hpow)).map φ.toMonoidHom := by
        rw [hcomm, commutator_zmGroup hr1]
        exact Subgroup.mem_zpowers _
      rcases hmem1 with ⟨w, hw, hw_eq⟩
      change w ∈ commutator (ZMGroup m n r hn hpow) at hw
      rw [commutator_zmGroup hr1, Subgroup.mem_zpowers_iff] at hw
      rcases hw with ⟨l, rfl⟩
      let v : ZMod m := (l : ZMod m)
      have hwl : (zmA m n r hn hpow) ^ l = (zmA m n r hn hpow) ^ v.val := by
        rw [zmA_zpow, zmA_pow]
        simp [v]
      have hval_eq : φ ((zmA m n r hn hpow) ^ v.val) = zmA m n r hn hpow := by
        rw [← hwl]
        exact hw_eq
      rw [map_pow, hφA, ← pow_mul] at hval_eq
      have hm1 : (zmA m n r hn hpow) ^ (x₁ * v.val) = (zmA m n r hn hpow) ^ 1 := by
        simpa using hval_eq
      rw [pow_eq_pow_iff_modEq, orderOf_zmA] at hm1
      have h1 : (x₁ : ZMod m) * (v.val : ZMod m) = 1 := by
        simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm1
      exact ((ZMod.isUnit_iff_coprime x₁ m).mp
        (isUnit_iff_exists.mpr ⟨_, h1, by rw [mul_comm]; exact h1⟩)).symm
    have hy_mod : y ≡ 1 [MOD orderOf (r : ZMod m)] := by
      have hmul_zmod : (r : ZMod m) ^ y * (x₁ : ZMod m) = (r : ZMod m) * (x₁ : ZMod m) := by
        have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_rx1
        push_cast at h'
        rw [h', mul_comm]
      have hx1_unit : IsUnit (x₁ : ZMod m) := (ZMod.isUnit_iff_coprime x₁ m).mpr hx1_cop.symm
      have hry_eq : (r : ZMod m) ^ y = (r : ZMod m) := hx1_unit.mul_right_cancel hmul_zmod
      have hunit_pow : (rUnit m n r hn hpow) ^ y = (rUnit m n r hn hpow) ^ 1 := by
        ext
        simpa [Units.val_pow_eq_pow_val, coe_rUnit] using hry_eq
      rw [pow_eq_pow_iff_modEq, orderOf_rUnit_eq] at hunit_pow
      exact hunit_pow
    have hy_cop : n.Coprime y := by
      obtain ⟨w, hw⟩ := φ.surjective (zmB m n r hn hpow)
      obtain ⟨⟨α, β⟩, rfl⟩ := (zmElemEquiv m n r hn hpow).surjective w
      rw [zmElemEquiv_apply] at hw
      have hw_nat : φ (zmElem m n r hn hpow (α.val : ZMod n) (β.val : ZMod m)) =
          zmB m n r hn hpow := by
        rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [zmElem_natCast, map_mul, map_pow, map_pow, hφB, hφA, ← zmElem_natCast,
        zmElem_pow_of_modEq_one hy_mod (x₂ : ZMod m) α.val, ← pow_mul] at hw_nat
      have ha : (zmA m n r hn hpow) ^ (x₁ * β.val) =
          zmElem m n r hn hpow ((0 : ℕ) : ZMod n) ((x₁ : ZMod m) * (β.val : ZMod m)) := by
        rw [zmElem_def, Nat.cast_zero, ofAdd_zero, map_one, one_mul, zmA_pow, Nat.cast_mul]
      rw [ha, zmElem_mul_nat] at hw_nat
      have hB : zmB m n r hn hpow = zmElem m n r hn hpow ((1 : ℕ) : ZMod n) 0 := by
        simp [zmElem_one_zero]
      rw [hB, zmElem_eq_iff] at hw_nat
      have h1 : (y : ZMod n) * (α.val : ZMod n) = 1 := by
        simpa using hw_nat.1
      exact ((ZMod.isUnit_iff_coprime y n).mp
        (isUnit_iff_exists.mpr ⟨_, h1, by rw [mul_comm]; exact h1⟩)).symm
    let p : ZMAutParam m n r :=
      { x₁ := x₁, x₂ := x₂, y := y, x₁_lt := hx1_lt, x₁_coprime := hx1_cop,
        x₂_lt := hx2_lt, y_lt := hy_lt, y_coprime := hy_cop, y_modEq := hy_mod }
    refine ⟨p, ?_⟩
    apply MulEquiv.toMonoidHom_injective
    apply zmGroup_hom_ext
    · change zmEndHom hm hr1 p.x₁ p.x₂ p.y p.y_modEq (zmA m n r hn hpow) = φ (zmA m n r hn hpow)
      rw [zmEndHom_zmA, hφA]
    · change zmEndHom hm hr1 p.x₁ p.x₂ p.y p.y_modEq (zmB m n r hn hpow) = φ (zmB m n r hn hpow)
      rw [zmEndHom_zmB, hφB]

/-- Evaluation of `zmAutEquiv`. -/
@[simp]
theorem zmAutEquiv_apply (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (p : ZMAutParam m n r) :
    zmAutEquiv (hn := hn) (hpow := hpow) hm hr1 p = zmAutOfParam hm hr1 p := by
  rfl

/-! ### 3. Exact Order of `Aut(ZM(m, n, r))` -/

private def coprimeLtEquivUnits (k : ℕ) [NeZero k] :
    {x : ℕ // x < k ∧ k.Coprime x} ≃ (ZMod k)ˣ where
  toFun x := ZMod.unitOfCoprime x.1 x.2.2.symm
  invFun u := ⟨u.1.val, ZMod.val_lt u.1, (ZMod.val_coe_unit_coprime u).symm⟩
  left_inv x := by
    ext
    simp [ZMod.unitOfCoprime, Nat.mod_eq_of_lt x.2.1]
  right_inv u := by
    ext
    simp [ZMod.unitOfCoprime]

private def yParamEquivUnitsKer (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    {y : ℕ // y < n ∧ n.Coprime y ∧ y ≡ 1 [MOD orderOf (r : ZMod m)]} ≃
      (ZMod.unitsMap (orderOf_r_dvd_n hn hpow)).ker where
  toFun y := by
    have : NeZero n := ⟨hn.ne'⟩
    refine ⟨ZMod.unitOfCoprime y.1 y.2.2.1.symm, ?_⟩
    have hd_pos : 0 < orderOf (r : ZMod m) := orderOf_r_pos hn hpow
    have : NeZero (orderOf (r : ZMod m)) := ⟨hd_pos.ne'⟩
    ext
    simp only [ZMod.unitsMap_val, Units.val_one, ZMod.unitOfCoprime,
      ZMod.cast_natCast (orderOf_r_dvd_n hn hpow)]
    simpa using (ZMod.natCast_eq_natCast_iff y.1 1 (orderOf (r : ZMod m))).mpr y.2.2.2
  invFun u := by
    have : NeZero n := ⟨hn.ne'⟩
    refine ⟨u.1.1.val, ZMod.val_lt u.1.1, (ZMod.val_coe_unit_coprime u.1).symm, ?_⟩
    have hd_pos : 0 < orderOf (r : ZMod m) := orderOf_r_pos hn hpow
    have : NeZero (orderOf (r : ZMod m)) := ⟨hd_pos.ne'⟩
    have hker := u.2
    rw [MonoidHom.mem_ker] at hker
    have hval : ((ZMod.unitsMap (orderOf_r_dvd_n hn hpow) u.1 : (ZMod (orderOf (r : ZMod m)))ˣ) :
        ZMod (orderOf (r : ZMod m))) = 1 := by
      rw [hker, Units.val_one]
    rw [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val u.1.1,
      ZMod.cast_natCast (orderOf_r_dvd_n hn hpow)] at hval
    exact (ZMod.natCast_eq_natCast_iff u.1.1.val 1 (orderOf (r : ZMod m))).mp (by simpa using hval)
  left_inv y := by
    have : NeZero n := ⟨hn.ne'⟩
    ext
    simp [ZMod.unitOfCoprime, Nat.mod_eq_of_lt y.2.1]
  right_inv u := by
    have : NeZero n := ⟨hn.ne'⟩
    ext
    simp [ZMod.unitOfCoprime]

private def ltEquivFin (k : ℕ) : {x : ℕ // x < k} ≃ Fin k where
  toFun x := ⟨x.1, x.2⟩
  invFun i := ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def zmAutParamEquivProd (m n r : ℕ) :
    ZMAutParam m n r ≃
      {x₁ : ℕ // x₁ < m ∧ m.Coprime x₁} × {x₂ : ℕ // x₂ < m} ×
        {y : ℕ // y < n ∧ n.Coprime y ∧ y ≡ 1 [MOD orderOf (r : ZMod m)]} where
  toFun p :=
    (⟨p.x₁, p.x₁_lt, p.x₁_coprime⟩, ⟨p.x₂, p.x₂_lt⟩,
      ⟨p.y, p.y_lt, p.y_coprime, p.y_modEq⟩)
  invFun q :=
    { x₁ := q.1.1, x₂ := q.2.1.1, y := q.2.2.1,
      x₁_lt := q.1.2.1, x₁_coprime := q.1.2.2,
      x₂_lt := q.2.1.2, y_lt := q.2.2.2.1,
      y_coprime := q.2.2.2.2.1, y_modEq := q.2.2.2.2.2 }
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨y, hy⟩⟩
    rfl

/-- Exact order formula for the automorphism group of $\mathrm{ZM}(m, n, r)$:
$|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) \frac{\varphi(n)}{\varphi(o_m(r))}$. -/
theorem natCard_mulAut_zmGroup (hm : 0 < m) (hr1 : m.Coprime (r - 1)) :
    Nat.card (MulAut (ZMGroup m n r hn hpow)) =
      m * Nat.totient m * (Nat.totient n / Nat.totient (orderOf (r : ZMod m))) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hd_pos : 0 < orderOf (r : ZMod m) := orderOf_r_pos hn hpow
  have : NeZero (orderOf (r : ZMod m)) := ⟨hd_pos.ne'⟩
  rw [Nat.card_congr (zmAutEquiv hm hr1).symm, Nat.card_congr (zmAutParamEquivProd m n r),
    Nat.card_prod, Nat.card_prod]
  have hcard1 : Nat.card {x₁ : ℕ // x₁ < m ∧ m.Coprime x₁} = Nat.totient m := by
    rw [Nat.card_congr (coprimeLtEquivUnits m), Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  have hcard2 : Nat.card {x₂ : ℕ // x₂ < m} = m := by
    rw [Nat.card_congr (ltEquivFin m), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard3 :
      Nat.card {y : ℕ // y < n ∧ n.Coprime y ∧ y ≡ 1 [MOD orderOf (r : ZMod m)]} =
        Nat.totient n / Nat.totient (orderOf (r : ZMod m)) := by
    rw [Nat.card_congr (yParamEquivUnitsKer hn hpow)]
    let f := ZMod.unitsMap (orderOf_r_dvd_n hn hpow)
    have hsurj : Function.Surjective f := ZMod.unitsMap_surjective (orderOf_r_dvd_n hn hpow)
    have hq : Nat.card ((ZMod n)ˣ ⧸ f.ker) = Nat.totient (orderOf (r : ZMod m)) := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have hmul : Nat.card f.ker * Nat.totient (orderOf (r : ZMod m)) = Nat.totient n := by
      have hidx := Subgroup.card_mul_index f.ker
      rw [Subgroup.index_eq_card, hq] at hidx
      simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hidx
    have htot_pos : 0 < Nat.totient (orderOf (r : ZMod m)) := Nat.totient_pos.mpr hd_pos
    rw [← hmul, Nat.mul_div_cancel _ htot_pos]
  rw [hcard1, hcard2, hcard3]
  ring

/-- When $o_m(r) = n$ (for instance when $n$ is prime and $m > 1$), the exact order formula
coincides with $m \varphi(m) \frac{n}{d} = m \varphi(m)$. -/
theorem natCard_mulAut_zmGroup_of_orderOf_eq (hm : 0 < m) (hr1 : m.Coprime (r - 1))
    (hd : orderOf (r : ZMod m) = n) :
    Nat.card (MulAut (ZMGroup m n r hn hpow)) =
      m * Nat.totient m * (n / orderOf (r : ZMod m)) := by
  rw [natCard_mulAut_zmGroup hm hr1, hd, Nat.div_self (Nat.totient_pos.mpr hn),
    Nat.div_self hn]

end Automorphisms

end Papers.arxiv_2511_09982
