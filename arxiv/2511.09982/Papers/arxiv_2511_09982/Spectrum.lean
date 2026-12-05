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

public import PaperLib.GroupTheory.Reidemeister.Spectrum
public import Papers.arxiv_2511_09982.Automorphisms

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Reidemeister Numbers and Reidemeister Spectrum of ZM-Groups

This module formalizes the proof of Theorem 1.1 from Section 2 of `arXiv:2511.09982`
(dated November 13, 2025; DOI `10.1017/S0004972725100798`), including the fixed-point
characterization under twisted conjugation, the linear and exponential congruence counts, and the
exact Reidemeister spectrum formula for $\mathrm{ZM}(m, n, r)$.

## Main declarations

* `zmModulus`: the reduced modulus $k(u, v) = \frac{(m, [u]_r)}{(m, [u]_r, v)}$.
* `zmAutReidemeisterNat`, `zmAutReidemeisterRat`: the exact Reidemeister number of
  $f_{(x_1, x_2, y)}$ in `ℕ` and in `ℚ`, incorporating the reachability indicator
  $\exists \alpha_0, k(u, v) \mid r^{\alpha_0} - x_1$.
* `reidemeisterNumber_zmAutOfParam`, `reidemeisterNumber_zmAutOfParam_rat`: exact formulas for
  $R(f_{(x_1, x_2, y)})$.
* `reidemeisterSpectrum_zmGroup`: complete characterization of
  $\mathrm{Spec}_R(\mathrm{ZM}(m, n, r))$ as $(x_1, y)$ ranges over valid automorphism parameters.
* `reidemeisterNumber_zmAutOfParam_of_pow_modEq`,
  `reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient`: sufficient conditions (such as
  $r^{\alpha_0} \equiv x_1 \pmod m$ or $o_m(r) = \varphi(m)$) under which the reachability
  indicator holds identically and the $x_1$-dependence drops out (while retaining the coprimality
  condition $(y, n) = 1$ in the spectrum index set).

## Source correspondence

* `paper.tex` (`arXiv:2511.09982`, Sections 1–2):
  * Lines 80–85 (Theorem 1.1) and lines 149–186 (Proof of Theorem 1.1):
    `zmModulus`, `reidemeisterNumber_zmAutOfParam`, `reidemeisterNumber_zmAutOfParam_rat`,
    `reidemeisterSpectrum_zmGroup`, `reidemeisterNumber_zmAutOfParam_of_pow_modEq`,
    `reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient`.

## Formalization Notes

* **Proof of Theorem 1.1 (`paper.tex:170-175`) and Theorem 1.1 (`paper.tex:80-85`)**:
  The congruence $k(u, v) \mid r^\alpha - x_1$ has $n / o_{k(u, v)}(r)$ solutions $\alpha \in
  \{0, \dots, n-1\}$ if and only if $(x_1 \bmod k(u, v)) \in \langle r \bmod k(u, v) \rangle$,
  and $0$ solutions otherwise. In addition, the index set in `paper.tex:83` inherits the omitted
  coprimality condition $(y, n) = 1$ from Theorem 2.1 (`paper.tex:138`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_09982

/-! ### 1. Reduced Modulus `k(u, v)` and Formula Definitions -/

/-- The reduced modulus $k(u, v) = \frac{(m, [u]_r)}{(m, [u]_r, v)}$. -/
def zmModulus (m r u v : ℕ) : ℕ :=
  m.gcd (rBracket r u) / (m.gcd (rBracket r u)).gcd v

/-- Unfolding equation for `zmModulus`. -/
theorem zmModulus_def (m r u v : ℕ) :
    zmModulus m r u v = m.gcd (rBracket r u) / (m.gcd (rBracket r u)).gcd v := by
  rfl

/-- `zmModulus m r u v` divides `m.gcd (rBracket r u)`. -/
theorem zmModulus_dvd_gcd (m r u v : ℕ) : zmModulus m r u v ∣ m.gcd (rBracket r u) :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- `zmModulus m r u v` divides `m`. -/
theorem zmModulus_dvd_m (m r u v : ℕ) : zmModulus m r u v ∣ m :=
  dvd_trans (zmModulus_dvd_gcd m r u v) (Nat.gcd_dvd_left m _)

/-- `0 < zmModulus m r u v` whenever `0 < m`. -/
theorem zmModulus_pos {m : ℕ} (hm : 0 < m) (r u v : ℕ) : 0 < zmModulus m r u v :=
  Nat.pos_of_dvd_of_pos (zmModulus_dvd_m m r u v) hm

/-- Natural-number Burnside formula for the Reidemeister number of $f_{(x_1, x_2, y)}$:
$$R(f_{(x_1, x_2, y)}) = \frac{1}{m n} \sum_{v=0}^{m-1}
  \sum_{\substack{0 \le u < n \\ \frac{n}{(n, y-1)} \mid u}}
  \mathbf{1}_{\exists \alpha_0, k(u,v) \mid r^{\alpha_0} - x_1}
  (m, [u]_r) \frac{n}{o_{k(u,v)}(r)}.$$ -/
noncomputable def zmAutReidemeisterNat (m n r x₁ y : ℕ) : ℕ :=
  (∑ v ∈ Finset.range m,
    ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (y - 1)) ∣ u),
      by
        classical
        exact if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ)) then
          m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))
        else 0) / (m * n)

/-- Unfolding equation for `zmAutReidemeisterNat`. -/
theorem zmAutReidemeisterNat_def (m n r x₁ y : ℕ) :
    zmAutReidemeisterNat m n r x₁ y =
      (∑ v ∈ Finset.range m,
        ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (y - 1)) ∣ u),
          by
            classical
            exact if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ)) then
              m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))
            else 0) / (m * n) := by
  rfl

/-- Rational-form Reidemeister number of $f_{(x_1, x_2, y)}$:
$$R(f_{(x_1, x_2, y)}) = \frac{1}{m} \sum_{v=0}^{m-1}
  \sum_{\substack{0 \le u < n \\ \frac{n}{(n, y-1)} \mid u}}
  \mathbf{1}_{\exists \alpha_0, k(u,v) \mid r^{\alpha_0} - x_1}
  \frac{(m, [u]_r)}{o_{k(u,v)}(r)}.$$ -/
noncomputable def zmAutReidemeisterRat (m n r x₁ y : ℕ) : ℚ :=
  (1 / (m : ℚ)) *
    ∑ v ∈ Finset.range m,
      ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (y - 1)) ∣ u),
        by
          classical
          exact if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ)) then
            (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
          else 0

/-- Unfolding equation for `zmAutReidemeisterRat`. -/
theorem zmAutReidemeisterRat_def (m n r x₁ y : ℕ) :
    zmAutReidemeisterRat m n r x₁ y =
      (1 / (m : ℚ)) *
        ∑ v ∈ Finset.range m,
          ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (y - 1)) ∣ u),
            by
              classical
              exact if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ)) then
                (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
              else 0 := by
  rfl

/-! ### 2. Private Congruence Counting Helpers -/

private lemma zmod_mul_eq_self_iff_dvd {n y u : ℕ} (hn : 0 < n) (hy : n.Coprime y) :
    (y : ZMod n) * (u : ZMod n) = (u : ZMod n) ↔ (n / n.gcd (y - 1)) ∣ u := by
  have : NeZero n := ⟨hn.ne'⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · have hn1 : n = 1 := by simpa using hy
    subst hn1
    simp [Subsingleton.elim _ (0 : ZMod 1)]
  · have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hy0
    have hzmod : (y : ZMod n) * (u : ZMod n) = (u : ZMod n) ↔
        (((y - 1) * u : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hy1, Nat.cast_one, sub_mul, one_mul, sub_eq_zero]
    rw [hzmod, ZMod.natCast_eq_zero_iff]
    set g := n.gcd (y - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n (y - 1)
    obtain ⟨y', hy'⟩ := Nat.gcd_dvd_right n (y - 1)
    have hcop : n'.Coprime y' := by
      have h := Nat.coprime_div_gcd_div_gcd hg_pos
      rw [Nat.div_eq_of_eq_mul_right hg_pos hn', Nat.div_eq_of_eq_mul_right hg_pos hy'] at h
      exact h
    have hdiv_eq : n / g = n' := Nat.div_eq_of_eq_mul_right hg_pos hn'
    rw [hdiv_eq]
    have h1 : n ∣ (y - 1) * u ↔ n' * g ∣ (y' * u) * g := by
      have hlhs : n = n' * g := hn'.trans (mul_comm _ _)
      have hrhs : (y - 1) * u = (y' * u) * g := by
        calc
          (y - 1) * u = (g * y') * u := by rw [hy']
          _ = (y' * u) * g := by ring
      rw [← hlhs, ← hrhs]
    rw [h1, Nat.mul_dvd_mul_iff_right hg_pos]
    exact hcop.dvd_mul_left

private def zmodMulLeftHom (m : ℕ) (c : ZMod m) : ZMod m →+ ZMod m where
  toFun β := c * β
  map_zero' := mul_zero c
  map_add' x y := mul_add c x y

private lemma natCard_zmodMulLeftHom_ker {m : ℕ} (hm : 0 < m) (c : ZMod m) :
    Nat.card (zmodMulLeftHom m c).ker = m.gcd c.val := by
  have : NeZero m := ⟨hm.ne'⟩
  have hrange : (zmodMulLeftHom m c).range = AddSubgroup.zmultiples c := by
    ext x
    simp only [AddMonoidHom.mem_range, zmodMulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨β, rfl⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective β
      exact ⟨z, by simp [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z : ZMod m), by simp [zsmul_eq_mul, mul_comm]⟩
  have hcard_range : Nat.card (zmodMulLeftHom m c).range = m / m.gcd c.val := by
    rw [hrange, Nat.card_zmultiples, ← ZMod.addOrderOf_coe c.val hm.ne', ZMod.natCast_zmod_val]
  have hq : Nat.card (ZMod m ⧸ (zmodMulLeftHom m c).ker) = m / m.gcd c.val := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (zmodMulLeftHom m c)).toEquiv,
      hcard_range]
  have hmul : Nat.card (zmodMulLeftHom m c).ker * (m / m.gcd c.val) = m := by
    have hidx := AddSubgroup.card_mul_index (zmodMulLeftHom m c).ker
    rw [AddSubgroup.index_eq_card, hq] at hidx
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hidx
  have hdiv_pos : 0 < m / m.gcd c.val :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hm)
  have hm_eq : m = m.gcd c.val * (m / m.gcd c.val) :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left m c.val)).symm.trans (mul_comm _ _)
  exact (Nat.mul_left_inj hdiv_pos.ne').mp (hmul.trans hm_eq)

private lemma mem_zmodMulLeftHom_range_iff {m : ℕ} (hm : 0 < m) (c t : ZMod m) :
    t ∈ (zmodMulLeftHom m c).range ↔ m.gcd c.val ∣ t.val := by
  have : NeZero m := ⟨hm.ne'⟩
  constructor
  · rintro ⟨β, hβ⟩
    change c * β = t at hβ
    subst hβ
    have hmod : (c * β).val ≡ c.val * β.val [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hd1 : m.gcd c.val ∣ m := Nat.gcd_dvd_left _ _
    have hd2 : m.gcd c.val ∣ c.val * β.val := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    refine (Nat.dvd_iff_mod_eq_zero).mpr ?_
    rw [Nat.ModEq] at hmod
    have h1 : (c * β).val % m.gcd c.val = (c.val * β.val) % m.gcd c.val := by
      calc
        (c * β).val % m.gcd c.val = ((c * β).val % m) % m.gcd c.val :=
          (Nat.mod_mod_of_dvd _ hd1).symm
        _ = ((c.val * β.val) % m) % m.gcd c.val := by rw [hmod]
        _ = (c.val * β.val) % m.gcd c.val := Nat.mod_mod_of_dvd _ hd1
    rw [h1, Nat.dvd_iff_mod_eq_zero.mp hd2]
  · rintro ⟨q, hq⟩
    have hbez : (m.gcd c.val : ℤ) = (m : ℤ) * Nat.gcdA m c.val + (c.val : ℤ) * Nat.gcdB m c.val :=
      Nat.gcd_eq_gcd_ab m c.val
    have hg_zmod : ((m.gcd c.val : ℕ) : ZMod m) = c * (Nat.gcdB m c.val : ZMod m) := by
      have hcast := congrArg (fun z : ℤ ↦ (z : ZMod m)) hbez
      simpa [ZMod.natCast_self, ZMod.natCast_zmod_val] using hcast
    refine ⟨(Nat.gcdB m c.val : ZMod m) * (q : ZMod m), ?_⟩
    change c * ((Nat.gcdB m c.val : ZMod m) * (q : ZMod m)) = t
    rw [← mul_assoc, ← hg_zmod, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

private lemma card_beta_solutions {m n r x₁ x₂ u v α : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr1 : m.Coprime (r - 1)) (hpow : r ^ n ≡ 1 [MOD m]) :
    Nat.card {β : ZMod m //
      ((r : ZMod m) ^ α - (x₁ : ZMod m)) * (v : ZMod m) -
        β * ((r : ZMod m) ^ u - 1) - (x₂ : ZMod m) * (rBracket r u : ZMod m) = 0} =
      if (m.gcd (rBracket r u) : ℤ) ∣ (((r : ℤ) ^ α - (x₁ : ℤ)) * (v : ℤ)) then
        m.gcd (rBracket r u)
      else 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let c : ZMod m := (r : ZMod m) ^ u - 1
  let rhs : ZMod m :=
    ((r : ZMod m) ^ α - (x₁ : ZMod m)) * (v : ZMod m) - (x₂ : ZMod m) * (rBracket r u : ZMod m)
  have heq_sub : {β : ZMod m //
      ((r : ZMod m) ^ α - (x₁ : ZMod m)) * (v : ZMod m) -
        β * ((r : ZMod m) ^ u - 1) - (x₂ : ZMod m) * (rBracket r u : ZMod m) = 0} ≃
      {β : ZMod m // c * β = rhs} :=
    Equiv.subtypeEquivRight fun β ↦ by
      dsimp only [c, rhs]
      constructor <;> intro h <;> linear_combination -h
  rw [Nat.card_congr heq_sub]
  have hc_sub : (m : ℤ) ∣ (c.val : ℤ) - ((r : ℤ) ^ u - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [c]
  have hgcd_c : m.gcd c.val = m.gcd (rBracket r u) := by
    rw [← int_gcd_pow_sub_one_eq_nat_gcd_rBracket hn hr1 hpow u, ← Int.gcd_natCast_natCast]
    apply Nat.dvd_antisymm
    · refine Int.dvd_gcd (Int.gcd_dvd_left _ _) ?_
      exact (Int.dvd_iff_dvd_of_dvd_sub (dvd_trans (Int.gcd_dvd_left _ _) hc_sub)).mp
        (Int.gcd_dvd_right _ _)
    · refine Int.dvd_gcd (Int.gcd_dvd_left _ _) ?_
      exact (Int.dvd_iff_dvd_of_dvd_sub (dvd_trans (Int.gcd_dvd_left _ _) hc_sub)).mpr
        (Int.gcd_dvd_right _ _)
  have hmem_iff : rhs ∈ (zmodMulLeftHom m c).range ↔
      (m.gcd (rBracket r u) : ℤ) ∣ (((r : ℤ) ^ α - (x₁ : ℤ)) * (v : ℤ)) := by
    rw [mem_zmodMulLeftHom_range_iff hm, hgcd_c]
    have hrhs_sub : (m : ℤ) ∣
        (rhs.val : ℤ) - (((r : ℤ) ^ α - (x₁ : ℤ)) * (v : ℤ) - (x₂ : ℤ) * (rBracket r u : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [rhs]
    have hg_m : (m.gcd (rBracket r u) : ℤ) ∣ (m : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg_br : (m.gcd (rBracket r u) : ℤ) ∣ (x₂ : ℤ) * (rBracket r u : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) _
    rw [← Int.ofNat_dvd, Int.dvd_iff_dvd_of_dvd_sub (dvd_trans hg_m hrhs_sub)]
    exact ⟨fun h ↦ by simpa using dvd_add h hg_br, fun h ↦ dvd_sub h hg_br⟩
  split_ifs with hdiv
  · obtain ⟨β₀, hβ₀⟩ := hmem_iff.mpr hdiv
    change c * β₀ = rhs at hβ₀
    have hshift : {β : ZMod m // c * β = rhs} ≃ (zmodMulLeftHom m c).ker :=
      { toFun := fun β ↦ ⟨β.1 - β₀, by
          change c * (β.1 - β₀) = 0
          rw [mul_sub, β.2, hβ₀, sub_self]⟩
        invFun := fun k ↦ ⟨k.1 + β₀, by
          have hk : c * k.1 = 0 := k.2
          rw [mul_add, hk, zero_add, hβ₀]⟩
        left_inv := fun β ↦ Subtype.ext (sub_add_cancel _ _)
        right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right _ _) }
    rw [Nat.card_congr hshift, natCard_zmodMulLeftHom_ker hm, hgcd_c]
  · have hemp : IsEmpty {β : ZMod m // c * β = rhs} :=
      ⟨fun β ↦ hdiv (hmem_iff.mp ⟨β.1, β.2⟩)⟩
    exact Nat.card_of_isEmpty

private lemma dvd_mul_gcd_iff_zmModulus {m r u v α x₁ : ℕ} (hm : 0 < m) :
    (m.gcd (rBracket r u) : ℤ) ∣ (((r : ℤ) ^ α - (x₁ : ℤ)) * (v : ℤ)) ↔
      (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α - (x₁ : ℤ)) := by
  set g := m.gcd (rBracket r u)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  set d₀ := g.gcd v
  have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left _ hg_pos
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left g v
  obtain ⟨v', hv'⟩ := Nat.gcd_dvd_right g v
  have hk_eq : zmModulus m r u v = k := Nat.div_eq_of_eq_mul_right hd₀_pos hk
  have hcop_nat : k.Coprime v' := by
    have h := Nat.coprime_div_gcd_div_gcd hd₀_pos
    rw [Nat.div_eq_of_eq_mul_right hd₀_pos hk, Nat.div_eq_of_eq_mul_right hd₀_pos hv'] at h
    exact h
  have hcop_int : IsCoprime (k : ℤ) (v' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
  rw [hk_eq]
  have h1 : (g : ℤ) ∣ (((r : ℤ) ^ α - (x₁ : ℤ)) * (v : ℤ)) ↔
      (k : ℤ) * (d₀ : ℤ) ∣ (((r : ℤ) ^ α - (x₁ : ℤ)) * (v' : ℤ)) * (d₀ : ℤ) := by
    have hlhs : (g : ℤ) = (k : ℤ) * (d₀ : ℤ) := by
      exact_mod_cast hk.trans (mul_comm _ _)
    have hrhs : (((r : ℤ) ^ α - (x₁ : ℤ)) * (v : ℤ)) =
        (((r : ℤ) ^ α - (x₁ : ℤ)) * (v' : ℤ)) * (d₀ : ℤ) := by
      have hv_z : (v : ℤ) = (d₀ : ℤ) * (v' : ℤ) := by exact_mod_cast hv'
      rw [hv_z]
      ring
    rw [← hlhs, ← hrhs]
  rw [h1, mul_dvd_mul_iff_right (Nat.cast_ne_zero.mpr hd₀_pos.ne')]
  exact ⟨fun h ↦ hcop_int.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h _⟩

private lemma card_alpha_solutions {m n r u v x₁ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hpow : r ^ n ≡ 1 [MOD m]) :
    Nat.card {α : ZMod n // (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α.val - (x₁ : ℤ))} =
      by
        classical
        exact if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ)) then
          n / orderOf (r : ZMod (zmModulus m r u v))
        else 0 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  set k := zmModulus m r u v
  have hk_pos : 0 < k := zmModulus_pos hm r u v
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hpow_k : r ^ n ≡ 1 [MOD k] := hpow.of_dvd (zmModulus_dvd_m m r u v)
  let u_r : (ZMod k)ˣ := rUnit k n r hn hpow_k
  let powHom : Multiplicative (ZMod n) →* (ZMod k)ˣ :=
    { toFun := fun a ↦ u_r ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ZMod.val_add, ← pow_add]
        have hdiv : u_r ^ (n * (((Multiplicative.toAdd a).val +
            (Multiplicative.toAdd b).val) / n)) = 1 := by
          rw [pow_mul, rUnit_pow, one_pow]
        calc
          u_r ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % n) =
              u_r ^ (n * (((Multiplicative.toAdd a).val +
                (Multiplicative.toAdd b).val) / n)) *
              u_r ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % n) := by
            rw [hdiv, one_mul]
          _ = u_r ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) := by
            rw [← pow_add, Nat.div_add_mod] }
  have hdvd_iff_eq : ∀ α : ℕ,
      (k : ℤ) ∣ ((r : ℤ) ^ α - (x₁ : ℤ)) ↔ (r : ZMod k) ^ α = (x₁ : ZMod k) := by
    intro α
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  by_cases hex : ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ))
  · dsimp only [k] at *
    simp only [hex, ↓reduceIte]
    obtain ⟨α₀, hα₀⟩ := hex
    change (k : ℤ) ∣ ((r : ℤ) ^ α₀ - (x₁ : ℤ)) at hα₀
    have hα₀_eq : (r : ZMod k) ^ α₀ = (x₁ : ZMod k) := (hdvd_iff_eq α₀).mp hα₀
    have hrange : powHom.range = Subgroup.zpowers u_r := by
      ext w
      simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨((Multiplicative.toAdd a).val : ℤ), by
          change u_r ^ ((Multiplicative.toAdd a).val : ℤ) = u_r ^ (Multiplicative.toAdd a).val
          exact zpow_natCast _ _⟩
      · rintro ⟨z, rfl⟩
        have hord_pos : 0 < orderOf u_r := by
          rw [orderOf_rUnit_eq]
          exact orderOf_r_pos hn hpow_k
        have : NeZero (orderOf u_r) := ⟨hord_pos.ne'⟩
        let β : ZMod (orderOf u_r) := (z : ZMod (orderOf u_r))
        have hz_eq : u_r ^ z = u_r ^ β.val := by
          rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, ← ZMod.intCast_eq_intCast_iff,
            Int.cast_natCast, ZMod.natCast_zmod_val]
        let α : ZMod n := (β.val : ZMod n)
        have hα_mod : u_r ^ α.val = u_r ^ β.val := by
          rw [ZMod.val_natCast, pow_eq_pow_iff_modEq]
          exact (Nat.mod_modEq β.val n).of_dvd (by
            rw [orderOf_rUnit_eq]
            exact orderOf_r_dvd_n hn hpow_k)
        exact ⟨Multiplicative.ofAdd α, by simp [powHom, hz_eq, hα_mod]⟩
    have hcard_range : Nat.card powHom.range = orderOf (r : ZMod k) := by
      rw [hrange, Nat.card_zpowers, orderOf_rUnit_eq]
    have hq : Nat.card (Multiplicative (ZMod n) ⧸ powHom.ker) = orderOf (r : ZMod k) := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange powHom).toEquiv, hcard_range]
    have hmul : Nat.card powHom.ker * orderOf (r : ZMod k) = n := by
      have hidx := Subgroup.card_mul_index powHom.ker
      rw [Subgroup.index_eq_card, hq] at hidx
      simpa [Nat.card_eq_fintype_card, ZMod.card] using hidx
    have hcard_ker : Nat.card powHom.ker = n / orderOf (r : ZMod k) :=
      (Nat.div_eq_of_eq_mul_left (orderOf_r_pos hn hpow_k) hmul.symm).symm
    let a₀ : Multiplicative (ZMod n) := Multiplicative.ofAdd (α₀ : ZMod n)
    have ha₀_val : powHom a₀ = u_r ^ α₀ := by
      simp only [powHom, a₀, toAdd_ofAdd, ZMod.val_natCast, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [pow_eq_pow_iff_modEq, orderOf_rUnit_eq]
      exact (Nat.mod_modEq α₀ n).of_dvd (orderOf_r_dvd_n hn hpow_k)
    have hbij : {α : ZMod n // (k : ℤ) ∣ ((r : ℤ) ^ α.val - (x₁ : ℤ))} ≃ powHom.ker :=
      { toFun := fun α ↦ ⟨Multiplicative.ofAdd α.1 * a₀⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, ha₀_val]
          apply mul_inv_eq_one.mpr
          ext
          simp only [powHom, toAdd_ofAdd, MonoidHom.coe_mk, OneHom.coe_mk,
            Units.val_pow_eq_pow_val, coe_rUnit, u_r]
          rw [(hdvd_iff_eq α.1.val).mp α.2, hα₀_eq]⟩
        invFun := fun g ↦ ⟨Multiplicative.toAdd (g.1 * a₀), by
          have hg := g.2
          rw [MonoidHom.mem_ker] at hg
          have hpow_g : powHom (g.1 * a₀) = u_r ^ α₀ := by
            rw [map_mul, hg, one_mul, ha₀_val]
          have hval := congrArg (fun w : (ZMod k)ˣ ↦ (w : ZMod k)) hpow_g
          simp only [powHom, MonoidHom.coe_mk, OneHom.coe_mk,
            Units.val_pow_eq_pow_val, coe_rUnit, u_r] at hval
          rw [hdvd_iff_eq, hval, hα₀_eq]⟩
        left_inv := fun α ↦ Subtype.ext (by simp)
        right_inv := fun g ↦ Subtype.ext (by simp) }
    rw [Nat.card_congr hbij, hcard_ker]
  · dsimp only [k] at *
    simp only [hex, ↓reduceIte]
    have hemp : IsEmpty {α : ZMod n // (k : ℤ) ∣ ((r : ℤ) ^ α.val - (x₁ : ℤ))} :=
      ⟨fun α ↦ hex ⟨α.1.val, α.2⟩⟩
    exact Nat.card_of_isEmpty

private lemma sum_zmod_eq_sum_range (k : ℕ) [NeZero k] (f : ZMod k → ℕ) :
    ∑ x : ZMod k, f x = ∑ i ∈ Finset.range k, f (i : ZMod k) := by
  have h1 : ∑ i : Fin k, f (i.1 : ZMod k) = ∑ x : ZMod k, f x :=
    Fintype.sum_equiv (ZMod.finEquiv k).toEquiv (fun i : Fin k ↦ f (i.1 : ZMod k)) f
      (fun i ↦ by
        congr 1
        cases k with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ n => exact @ZMod.natCast_zmod_val (n + 1) _ i)
  rw [← h1]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ f (i : ZMod k)) k

private lemma burnside_sum_zmAutOfParam {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}
    (hm : 0 < m) (hr1 : m.Coprime (r - 1)) (p : ZMAutParam m n r) :
    Nat.card (MonoidHom.TwistedConjClasses
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom) * (m * n) =
      ∑ v ∈ Finset.range m,
        ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
          by
            classical
            exact if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
              m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))
            else 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (ZMGroup m n r hn hpow) :=
    Finite.of_equiv (ZMod n × ZMod m) (zmElemEquiv m n r hn hpow)
  have : Fintype (ZMGroup m n r hn hpow) := Fintype.ofFinite _
  have hburn := MonoidHom.natCard_twistedConjClasses_mul_card_conj
    (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom
  rw [natCard_zmGroup] at hburn
  rw [hburn]
  have hsum_g : ∑ g : ZMGroup m n r hn hpow,
      Nat.card {x : ZMGroup m n r hn hpow //
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom g = x⁻¹ * g * x} =
      ∑ v ∈ Finset.range m, ∑ u ∈ Finset.range n,
        Nat.card {q : ZMod n × ZMod m //
          (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom
              (zmElem m n r hn hpow (u : ZMod n) (v : ZMod m)) =
            (zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m))⁻¹ *
              zmElem m n r hn hpow (u : ZMod n) (v : ZMod m) *
              zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m)} := by
    rw [Fintype.sum_equiv (zmElemEquiv m n r hn hpow).symm _
      (fun pair : ZMod n × ZMod m ↦ Nat.card {x : ZMGroup m n r hn hpow //
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom
            (zmElemEquiv m n r hn hpow pair) =
          x⁻¹ * zmElemEquiv m n r hn hpow pair * x})
      (fun g ↦ by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_comm, sum_zmod_eq_sum_range]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sum_zmod_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ Nat.card_congr ?_
    refine Equiv.subtypeEquiv (zmElemEquiv m n r hn hpow).symm fun x ↦ ?_
    have hx : zmElemEquiv m n r hn hpow ((zmElemEquiv m n r hn hpow).symm x) = x :=
      (zmElemEquiv m n r hn hpow).apply_symm_apply x
    rw [← Prod.mk.eta (p := (zmElemEquiv m n r hn hpow).symm x), zmElemEquiv_apply] at hx
    rw [zmElemEquiv_apply]
    simp only [ZMod.natCast_zmod_val, hx]
  rw [hsum_g]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcond_eq : ∀ q : ZMod n × ZMod m,
      ((zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom
          (zmElem m n r hn hpow (u : ZMod n) (v : ZMod m)) =
        (zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m))⁻¹ *
          zmElem m n r hn hpow (u : ZMod n) (v : ZMod m) *
          zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m)) ↔
      (n / n.gcd (p.y - 1)) ∣ u ∧
        ((r : ZMod m) ^ q.1.val - (p.x₁ : ZMod m)) * (v : ZMod m) -
          q.2 * ((r : ZMod m) ^ u - 1) -
          (p.x₂ : ZMod m) * (rBracket r u : ZMod m) = 0 := by
    intro ⟨α, β⟩
    rw [zmAutOfParam_toMonoidHom, zmEndHom_zmElem, zmElem_conj, zmElem_eq_iff,
      Nat.cast_mul, zmod_mul_eq_self_iff_dvd hn p.y_coprime]
    refine and_congr_right fun _ ↦ ?_
    dsimp only
    rw [ZMod.natCast_zmod_val]
    constructor <;> intro h <;> linear_combination -h
  by_cases hu : (n / n.gcd (p.y - 1)) ∣ u
  · simp only [hu, ↓reduceIte]
    have hfib : {q : ZMod n × ZMod m //
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom
            (zmElem m n r hn hpow (u : ZMod n) (v : ZMod m)) =
          (zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m))⁻¹ *
            zmElem m n r hn hpow (u : ZMod n) (v : ZMod m) *
            zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m)} ≃
        Σ α : ZMod n, {β : ZMod m //
          ((r : ZMod m) ^ α.val - (p.x₁ : ZMod m)) * (v : ZMod m) -
            β * ((r : ZMod m) ^ u - 1) - (p.x₂ : ZMod m) * (rBracket r u : ZMod m) = 0} :=
      { toFun := fun q ↦ ⟨q.1.1, q.1.2, ((hcond_eq q.1).mp q.2).2⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1), (hcond_eq (s.1, s.2.1)).mpr ⟨hu, s.2.2⟩⟩
        left_inv := fun q ↦ by ext <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨α, β, hβ⟩; rfl }
    rw [Nat.card_congr hfib, Nat.card_sigma]
    simp_rw [card_beta_solutions hm hn hr1 hpow, dvd_mul_gcd_iff_zmModulus hm]
    have hsum_ite_eq :
        (∑ α : ZMod n, if (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α.val - (p.x₁ : ℤ)) then
          m.gcd (rBracket r u) else 0) =
        Nat.card {α : ZMod n // (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α.val - (p.x₁ : ℤ))} *
          m.gcd (rBracket r u) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, smul_eq_mul]
    rw [hsum_ite_eq, card_alpha_solutions hm hn hpow]
    by_cases hex : ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ))
    · simp only [hex, ↓reduceIte]
      ring
    · simp only [hex, ↓reduceIte, zero_mul]
  · simp only [hu, ↓reduceIte]
    have hemp : IsEmpty {q : ZMod n × ZMod m //
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom
            (zmElem m n r hn hpow (u : ZMod n) (v : ZMod m)) =
          (zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m))⁻¹ *
            zmElem m n r hn hpow (u : ZMod n) (v : ZMod m) *
            zmElem m n r hn hpow (q.1.val : ZMod n) (q.2.val : ZMod m)} :=
      ⟨fun q ↦ hu ((hcond_eq q.1).mp q.2).1⟩
    exact Nat.card_of_isEmpty

/-! ### 3. Main Theorem: Reidemeister Number and Spectrum of `ZM(m, n, r)` -/

section MainTheorem

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- Exact Reidemeister number of any automorphism `zmAutOfParam hm hr1 p` of $\mathrm{ZM}(m, n, r)$,
incorporating the reachability condition on $x_1 \bmod k(u, v)$. -/
theorem reidemeisterNumber_zmAutOfParam (hm : 0 < m) (hr1 : m.Coprime (r - 1))
    (p : ZMAutParam m n r) :
    MonoidHom.reidemeisterNumber
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom =
      (zmAutReidemeisterNat m n r p.x₁ p.y : ℕ∞) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (ZMGroup m n r hn hpow) :=
    Finite.of_equiv (ZMod n × ZMod m) (zmElemEquiv m n r hn hpow)
  rw [MonoidHom.reidemeisterNumber_eq_natCard, zmAutReidemeisterNat,
    ← burnside_sum_zmAutOfParam hm hr1 p, Nat.mul_div_cancel _ (Nat.mul_pos hm hn)]

/-- Rational-form Reidemeister number of `zmAutOfParam hm hr1 p`:
$R(f_{(x_1, x_2, y)}) = \frac{1}{m} \sum_{v=0}^{m-1} \sum_{u} \mathbf{1}_{\dots}
\frac{(m, [u]_r)}{o_{k(u, v)}(r)}$. -/
theorem reidemeisterNumber_zmAutOfParam_rat (hm : 0 < m) (hr1 : m.Coprime (r - 1))
    (p : ZMAutParam m n r) :
    ((MonoidHom.reidemeisterNumber
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom).toNat : ℚ) =
      zmAutReidemeisterRat m n r p.x₁ p.y := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : Finite (ZMGroup m n r hn hpow) :=
    Finite.of_equiv (ZMod n × ZMod m) (zmElemEquiv m n r hn hpow)
  rw [MonoidHom.reidemeisterNumber_eq_natCard, ENat.toNat_natCast, zmAutReidemeisterRat]
  have hburn_rat :
      (Nat.card (MonoidHom.TwistedConjClasses
          (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom) : ℚ) *
        ((m : ℚ) * (n : ℚ)) =
      ∑ v ∈ Finset.range m,
        ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
          if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
            (m.gcd (rBracket r u) : ℚ) *
              ((n : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ))
          else 0 := by
    have hnat := burnside_sum_zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p
    have hcast :
        ((Nat.card (MonoidHom.TwistedConjClasses
            (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom) * (m * n) : ℕ) : ℚ) =
        ((∑ v ∈ Finset.range m,
          ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
            if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
              m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))
            else 0 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [hcast]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hex
    · have hord := orderOf_r_dvd_of_dvd hm hn hpow (zmModulus_dvd_m m r u v)
      rw [Nat.cast_div hord.2.1 (Nat.cast_ne_zero.mpr hord.1.ne')]
    · rfl
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_factor :
      ∑ v ∈ Finset.range m,
        ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
          (if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
            (m.gcd (rBracket r u) : ℚ) *
              ((n : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ))
          else 0) =
      (n : ℚ) *
        ∑ v ∈ Finset.range m,
          ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
            if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
              (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
            else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  rw [hsum_factor] at hburn_rat
  calc
    (Nat.card (MonoidHom.TwistedConjClasses
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom) : ℚ) =
        ((Nat.card (MonoidHom.TwistedConjClasses
          (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom) : ℚ) *
          ((m : ℚ) * (n : ℚ))) / ((m : ℚ) * (n : ℚ)) :=
      (mul_div_cancel_right₀ _ (mul_ne_zero hm0 hn0)).symm
    _ = ((n : ℚ) *
          ∑ v ∈ Finset.range m,
            ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
              if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
                (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
              else 0) / ((m : ℚ) * (n : ℚ)) := by
      rw [hburn_rat]
    _ = (1 / (m : ℚ)) *
          ∑ v ∈ Finset.range m,
            ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
              if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
                (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
              else 0 := by
      have hmul_div :
          ((n : ℚ) *
            ∑ v ∈ Finset.range m,
              ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
                if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
                  (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
                else 0) / ((m : ℚ) * (n : ℚ)) =
          (∑ v ∈ Finset.range m,
              ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
                if ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) then
                  (m.gcd (rBracket r u) : ℚ) / (orderOf (r : ZMod (zmModulus m r u v)) : ℚ)
                else 0) / (m : ℚ) := by
        rw [mul_comm (m : ℚ) (n : ℚ), mul_div_mul_left _ _ hn0]
      rw [hmul_div, one_div, div_eq_inv_mul]

/-- The Reidemeister spectrum of $\mathrm{ZM}(m, n, r)$ is the set of
`zmAutReidemeisterNat m n r p.x₁ p.y` as `p` ranges over valid automorphism parameters. -/
theorem reidemeisterSpectrum_zmGroup (hm : 0 < m) (hr1 : m.Coprime (r - 1)) :
    Group.reidemeisterSpectrum (ZMGroup m n r hn hpow) =
      {k : ℕ∞ | ∃ p : ZMAutParam m n r, k = (zmAutReidemeisterNat m n r p.x₁ p.y : ℕ∞)} := by
  ext k
  simp only [Group.mem_reidemeisterSpectrum_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨p, hp⟩ := (zmAutEquiv (hn := hn) (hpow := hpow) hm hr1).surjective φ
    rw [zmAutEquiv_apply] at hp
    subst hp
    exact ⟨p, reidemeisterNumber_zmAutOfParam hm hr1 p⟩
  · rintro ⟨p, rfl⟩
    exact ⟨zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p,
      reidemeisterNumber_zmAutOfParam hm hr1 p⟩

/-- When $x_1 \equiv r^{\alpha_0} \pmod m$ for some $\alpha_0$ (in particular when $x_1 = 1$), the
reachability indicator holds for every divisor $k(u, v) \mid m$, so the unamended formula
applies to $f_{(x_1, x_2, y)}$. -/
theorem reidemeisterNumber_zmAutOfParam_of_pow_modEq (hm : 0 < m) (hr1 : m.Coprime (r - 1))
    (p : ZMAutParam m n r) (hreach : ∃ α₀ : ℕ, r ^ α₀ ≡ p.x₁ [MOD m]) :
    MonoidHom.reidemeisterNumber
        (zmAutOfParam (hn := hn) (hpow := hpow) hm hr1 p).toMonoidHom =
      (((∑ v ∈ Finset.range m,
          ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (p.y - 1)) ∣ u),
            m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))) /
          (m * n) : ℕ) : ℕ∞) := by
  rw [reidemeisterNumber_zmAutOfParam hm hr1 p, zmAutReidemeisterNat]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hex : ∃ α₀ : ℕ, (zmModulus m r u v : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) := by
    obtain ⟨α₀, hα₀⟩ := hreach
    refine ⟨α₀, ?_⟩
    have hk_m : (zmModulus m r u v : ℤ) ∣ (m : ℤ) :=
      Int.ofNat_dvd.mpr (zmModulus_dvd_m m r u v)
    have hm_dvd : (m : ℤ) ∣ ((r : ℤ) ^ α₀ - (p.x₁ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff (r ^ α₀) p.x₁ m).mpr hα₀
    exact dvd_trans hk_m hm_dvd
  simp [hex]

/-- When $o_m(r) = \varphi(m)$, the cyclic subgroup generated by $r \bmod m$ is all of
$(\mathbb{Z}/m\mathbb{Z})^\times$, so every unit $x_1$ is a power of $r$ modulo $m$; the
reachability indicator and $x_1$-dependence drop out, yielding the unamended summand indexed over
$0 \le y < n$ satisfying $(y, n) = 1$ and $y \equiv 1 \pmod{o_m(r)}$. -/
theorem reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient (hm : 0 < m)
    (hr1 : m.Coprime (r - 1)) (htot : orderOf (r : ZMod m) = Nat.totient m) :
    Group.reidemeisterSpectrum (ZMGroup m n r hn hpow) =
      {k : ℕ∞ | ∃ y : ℕ, y < n ∧ n.Coprime y ∧ y ≡ 1 [MOD orderOf (r : ZMod m)] ∧
        k = (((∑ v ∈ Finset.range m,
            ∑ u ∈ (Finset.range n).filter (fun u ↦ (n / n.gcd (y - 1)) ∣ u),
              m.gcd (rBracket r u) * (n / orderOf (r : ZMod (zmModulus m r u v)))) /
            (m * n) : ℕ) : ℕ∞)} := by
  have : NeZero m := ⟨hm.ne'⟩
  have hreach_all : ∀ x₁ : ℕ, m.Coprime x₁ → ∃ α₀ : ℕ, r ^ α₀ ≡ x₁ [MOD m] := by
    intro x₁ hx₁
    let u₁ : (ZMod m)ˣ := ZMod.unitOfCoprime x₁ hx₁.symm
    have htop : Subgroup.zpowers (rUnit m n r hn hpow) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, orderOf_rUnit_eq, htot, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient]
    have hmem : u₁ ∈ Subgroup.zpowers (rUnit m n r hn hpow) := by
      rw [htop]
      exact Subgroup.mem_top u₁
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hord_pos : 0 < orderOf (rUnit m n r hn hpow) := by
      rw [orderOf_rUnit_eq]
      exact orderOf_r_pos hn hpow
    have : NeZero (orderOf (rUnit m n r hn hpow)) := ⟨hord_pos.ne'⟩
    obtain ⟨β, hβ⟩ := ZMod.natCast_zmod_surjective (z : ZMod (orderOf (rUnit m n r hn hpow)))
    refine ⟨β, ?_⟩
    have hz_eq : (rUnit m n r hn hpow) ^ z = (rUnit m n r hn hpow) ^ β := by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq]
      exact (ZMod.intCast_eq_intCast_iff z (β : ℤ) (orderOf (rUnit m n r hn hpow))).mp
        (by simpa using hβ.symm)
    rw [hz_eq] at hz
    have hval := congrArg (fun w : (ZMod m)ˣ ↦ (w : ZMod m)) hz
    simp only [Units.val_pow_eq_pow_val, coe_rUnit, ZMod.unitOfCoprime, u₁] at hval
    exact (ZMod.natCast_eq_natCast_iff (r ^ β) x₁ m).mp (by simpa using hval)
  ext k
  rw [reidemeisterSpectrum_zmGroup hm hr1]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.y, p.y_lt, p.y_coprime, p.y_modEq, ?_⟩
    have h1 := reidemeisterNumber_zmAutOfParam_of_pow_modEq (hn := hn) (hpow := hpow)
      hm hr1 p (hreach_all p.x₁ p.x₁_coprime)
    rw [reidemeisterNumber_zmAutOfParam hm hr1 p] at h1
    exact h1
  · rintro ⟨y, hy_lt, hy_cop, hy_mod, rfl⟩
    let p : ZMAutParam m n r :=
      { x₁ := 1 % m, x₂ := 0, y := y,
        x₁_lt := Nat.mod_lt 1 hm,
        x₁_coprime := by
          rcases eq_or_ne m 1 with rfl | hm1
          · exact Nat.coprime_one_left _
          · rw [Nat.mod_eq_of_lt (by omega)]
            exact Nat.coprime_one_right _,
        x₂_lt := hm, y_lt := hy_lt, y_coprime := hy_cop, y_modEq := hy_mod }
    refine ⟨p, ?_⟩
    have h1 := reidemeisterNumber_zmAutOfParam_of_pow_modEq (hn := hn) (hpow := hpow)
      hm hr1 p ⟨0, by dsimp [p]; simp [Nat.ModEq]⟩
    rw [reidemeisterNumber_zmAutOfParam hm hr1 p] at h1
    exact h1.symm

end MainTheorem

end Papers.arxiv_2511_09982
