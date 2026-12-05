module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.Fintype

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Auxiliary Number Theory Lemmas

This module formalises the elementary and analytic number theory estimates of Section 2 of
Chapman and Mudgal (`arXiv:2509.20259`):

1. **Coprime residue classes modulo divisors** (Lemma 2.1): counting integers $1 \le v < u$ with
   $\gcd(v, u) = 1$ and $v \equiv r \pmod{q}$ via `ZMod.unitsMap`.
2. **Linear congruences over units** (Lemma 2.2): bounding $\varphi(u) / \varphi(u / k) \le k$ and
   the number of units $t \in (\mathbb{Z}/y\mathbb{Z})^\times$ with $t m \equiv z \pmod{y}$ by
   $\gcd(y, m)$.
3. **Average order of greatest common divisors** (Lemma 2.3): bounding
   $\sum_{1 \le y \le M} \gcd(y, m) \le d(m) M \ll_\varepsilon M m^\varepsilon$.
4. **Coprime integers in intervals** (Lemma 2.4): Möbius-inversion estimates for coprime integers
   in $[Y, Y + X)$ and $[-B, B]$ in terms of $\tau'(q) = \sum_{d \mid q} |\mu(d)|$.
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Lemma 2.1: Coprime Residue Classes Modulo Divisors -/

private lemma card_fiber_unitsMap {u q : ℕ} [NeZero u] [NeZero q] (hdvd : q ∣ u)
    (y : (ZMod q)ˣ) :
    ((Finset.univ : Finset (ZMod u)ˣ).filter (fun x ↦ ZMod.unitsMap hdvd x = y)).card =
      u.totient / q.totient := by
  let f : (ZMod u)ˣ →* (ZMod q)ˣ := ZMod.unitsMap hdvd
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective hdvd
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hfiber_ker :
      ((Finset.univ : Finset (ZMod u)ˣ).filter (fun x ↦ f x = y)).card =
        ((Finset.univ : Finset (ZMod u)ˣ).filter (fun x ↦ x ∈ f.ker)).card := by
    refine Finset.card_bij (fun x _ ↦ x * x₀⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker] at hx ⊢
      rw [map_mul, map_inv, hx, hx₀, mul_inv_cancel]
    · intro a _ b _ hab; exact mul_right_cancel hab
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker] at hz ⊢
      exact ⟨z * x₀, by rw [map_mul, hz, one_mul, hx₀], by simp⟩
  have hker_card :
      ((Finset.univ : Finset (ZMod u)ˣ).filter (fun x ↦ x ∈ f.ker)).card = Fintype.card f.ker := by
    rw [← Fintype.card_subtype]
  have hlagrange : Fintype.card f.ker * f.ker.index = Fintype.card (ZMod u)ˣ := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_mul_index f.ker
  have hindex : f.ker.index = Fintype.card (ZMod q)ˣ := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  rw [hfiber_ker, hker_card]
  rw [hindex, ZMod.card_units_eq_totient u, ZMod.card_units_eq_totient q] at hlagrange
  rw [← hlagrange, Nat.mul_div_cancel _ (Nat.totient_pos.mpr (NeZero.pos q))]

/-- Lemma 2.1 (range form): for `1 ≤ q ≤ u` with `q ∣ u` and `r.Coprime q`, the number of
`v ∈ Finset.range u` with `v.Coprime u` and `v ≡ r [MOD q]` equals `u.totient / q.totient`. -/
theorem sum_coprime_range_modEq_eq_totient_div {u q r : ℕ} (hq : 1 ≤ q) (hqu : q ≤ u)
    (hdvd : q ∣ u) (hcop : r.Coprime q) :
    ((Finset.range u).filter (fun v ↦ v.Coprime u ∧ v ≡ r [MOD q])).card =
      u.totient / q.totient := by
  have : NeZero u := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  rw [← card_fiber_unitsMap hdvd (ZMod.unitOfCoprime r hcop)]
  refine Finset.card_bij (fun v hv ↦ ZMod.unitOfCoprime v (Finset.mem_filter.mp hv).2.1) ?_ ?_ ?_
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.unitsMap_unitOfCoprime hdvd hv'.1]
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ZMod.natCast_eq_natCast_iff]; exact hv'.2)
  · intro v₁ hv₁ v₂ hv₂ h
    have hv₁_lt : v₁ < u := Finset.mem_range.mp (Finset.mem_filter.mp hv₁).1
    have hv₂_lt : v₂ < u := Finset.mem_range.mp (Finset.mem_filter.mp hv₂).1
    have hval := congrArg (fun x : (ZMod u)ˣ ↦ (x : ZMod u).val) h
    simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast] at hval
    rwa [Nat.mod_eq_of_lt hv₁_lt, Nat.mod_eq_of_lt hv₂_lt] at hval
  · intro x hx
    refine ⟨(x : ZMod u).val, ?_, ZMod.unitsEquivCoprime.symm_apply_apply x⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
      ZMod.val_coe_unit_coprime x, ?_⟩
    have hval := congrArg (fun y : (ZMod q)ˣ ↦ (y : ZMod q)) (Finset.mem_filter.mp hx).2
    rwa [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime,
      ZMod.natCast_eq_natCast_iff] at hval

/-- Lemma 2.1 (real-cast range form): for `1 ≤ q ≤ u` with `q ∣ u` and `r.Coprime q`, the
real-cast count of `v ∈ Finset.range u` with `v.Coprime u` and `v ≡ r [MOD q]` equals
`(u.totient : ℝ) / (q.totient : ℝ)`. -/
theorem cast_sum_coprime_range_modEq_eq_totient_div {u q r : ℕ} (hq : 1 ≤ q) (hqu : q ≤ u)
    (hdvd : q ∣ u) (hcop : r.Coprime q) :
    (((Finset.range u).filter (fun v ↦ v.Coprime u ∧ v ≡ r [MOD q])).card : ℝ) =
      (u.totient : ℝ) / (q.totient : ℝ) := by
  rw [sum_coprime_range_modEq_eq_totient_div hq hqu hdvd hcop]
  exact Nat.cast_div (Nat.totient_dvd_of_dvd hdvd)
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')

/-- Lemma 2.1 (`Ico 1 u` form): for `2 ≤ u`, `1 ≤ q`, `q ∣ u`, and `r.Coprime q`, the number of
`v ∈ Finset.Ico 1 u` with `v.Coprime u` and `v ≡ r [MOD q]` equals `u.totient / q.totient`. -/
theorem sum_coprime_Ico_modEq_eq_totient_div {u q r : ℕ} (hu : 2 ≤ u) (hq : 1 ≤ q)
    (hdvd : q ∣ u) (hcop : r.Coprime q) :
    ((Finset.Ico 1 u).filter (fun v ↦ v.Coprime u ∧ v ≡ r [MOD q])).card =
      u.totient / q.totient := by
  rw [← sum_coprime_range_modEq_eq_totient_div hq (Nat.le_of_dvd (by omega) hdvd) hdvd hcop]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hvu⟩, hv⟩ ↦ ⟨hvu, hv⟩, fun ⟨hvu, hcop_u, hmod⟩ ↦ ?_⟩
  have hv0 : v ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hcop_u; omega
  exact ⟨⟨by omega, hvu⟩, hcop_u, hmod⟩

/-- Lemma 2.1 (real-cast form): for `2 ≤ u`, `1 ≤ q`, `q ∣ u`, and `r.Coprime q`, the real-cast
count of `v ∈ Finset.Ico 1 u` with `v.Coprime u` and `v ≡ r [MOD q]` equals
`(u.totient : ℝ) / (q.totient : ℝ)`. -/
theorem cast_sum_coprime_Ico_modEq_eq_totient_div {u q r : ℕ} (hu : 2 ≤ u) (hq : 1 ≤ q)
    (hdvd : q ∣ u) (hcop : r.Coprime q) :
    (((Finset.Ico 1 u).filter (fun v ↦ v.Coprime u ∧ v ≡ r [MOD q])).card : ℝ) =
      (u.totient : ℝ) / (q.totient : ℝ) := by
  rw [sum_coprime_Ico_modEq_eq_totient_div hu hq hdvd hcop]
  exact Nat.cast_div (Nat.totient_dvd_of_dvd hdvd)
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')

/-- Boundary-case witness for Lemma 2.1 (`Paper_1.tex`, lines 279--282): at `u = q = r = 1`, the
strict summation range `1 ≤ v < 1` is empty (count `0`) whereas `φ(1) / φ(1) = 1`. -/
theorem sum_coprime_Ico_modEq_one_ne :
    (((Finset.Ico 1 1).filter (fun v ↦ v.Coprime 1 ∧ v ≡ 1 [MOD 1])).card : ℝ) ≠
      ((1 : ℕ).totient : ℝ) / ((1 : ℕ).totient : ℝ) := by
  simp

/-- Disproof of the literal `1 ≤ q ≤ u` strict-index form `1 ≤ v < u` of Lemma 2.1
(`Paper_1.tex`, lines 279--282), witnessed by `u = q = r = 1`. The group-homomorphism proof on
`(ZMod u)ˣ` holds for all `1 ≤ q ≤ u` (`sum_coprime_range_modEq_eq_totient_div`), while the
`1 ≤ v < u` form holds under the sharp condition `2 ≤ u`
(`sum_coprime_Ico_modEq_eq_totient_div`). -/
theorem not_forall_sum_coprime_Ico_modEq_eq_totient_div :
    ¬ ∀ u q r : ℕ, 1 ≤ q → q ≤ u → 1 ≤ r → q ∣ u → r.Coprime q →
      (((Finset.Ico 1 u).filter (fun v ↦ v.Coprime u ∧ v ≡ r [MOD q])).card : ℝ) =
        (u.totient : ℝ) / (q.totient : ℝ) := by
  intro h
  exact sum_coprime_Ico_modEq_one_ne (h 1 1 1 le_rfl le_rfl le_rfl dvd_rfl (by simp))

/-! ### Lemma 2.2: Linear Congruences Over Units -/

/-- Upper bound `φ(a * b) ≤ a * φ(b)` on Euler's totient function. -/
theorem totient_mul_le_mul_totient (a b : ℕ) : (a * b).totient ≤ a * b.totient := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  rw [Nat.totient_eq_card_coprime (a * b), Nat.totient_eq_card_coprime b]
  have hsub : (Finset.range (a * b)).filter (fun x ↦ (a * b).Coprime x) ⊆
      (Finset.range a ×ˢ (Finset.range b).filter (fun r ↦ b.Coprime r)).image
        (fun p ↦ b * p.1 + p.2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx ⊢
    have hbx : (x % b).Coprime b := by
      have h1 : b.gcd x = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp hx.2.symm.coprime_mul_left_right.symm
      rwa [Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one] at h1
    refine ⟨(x / b, x % b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by linarith [mul_comm a b])), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt x hb_pos), hbx.symm⟩⟩, Nat.div_add_mod x b⟩
  calc ((Finset.range (a * b)).filter (fun x ↦ (a * b).Coprime x)).card
      ≤ ((Finset.range a ×ˢ (Finset.range b).filter (fun r ↦ b.Coprime r)).image
          (fun p ↦ b * p.1 + p.2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range a ×ˢ (Finset.range b).filter (fun r ↦ b.Coprime r)).card :=
        Finset.card_image_le
    _ = a * ((Finset.range b).filter (fun r ↦ b.Coprime r)).card := by simp

/-- Totient ratio bound `φ(u) / φ(u / k) ≤ k` for `k ∣ u` and `1 ≤ u`. -/
theorem totient_div_totient_div_gcd_le {u k : ℕ} (hk : k ∣ u) (hu : 1 ≤ u) :
    (u.totient : ℝ) / ((u / k).totient : ℝ) ≤ (k : ℝ) := by
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
  have huk_pos : 0 < u / k := Nat.div_pos (Nat.le_of_dvd (by omega) hk) hk_pos
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr huk_pos))]
  have hnat : u.totient ≤ k * (u / k).totient := by
    calc u.totient = (k * (u / k)).totient := by rw [Nat.mul_div_cancel' hk]
      _ ≤ k * (u / k).totient := totient_mul_le_mul_totient k (u / k)
  exact_mod_cast hnat

/-- Lemma 2.2 (integer congruence form): for positive integers `m, y` and `z : ℤ`, the number of
units `t ∈ (ZMod y)ˣ` satisfying `t.val.val * m ≡ z [ZMOD y]` is at most `y.gcd m`. -/
theorem card_units_mul_modEq_le_gcd {m y : ℕ} [NeZero y] (hm : 1 ≤ m) (z : ℤ) :
    ((Finset.univ : Finset (ZMod y)ˣ).filter
      (fun t ↦ ((t.val.val * m : ℕ) : ℤ) ≡ z [ZMOD (y : ℤ)])).card ≤ y.gcd m := by
  have hy : 1 ≤ y := NeZero.one_le
  set S := (Finset.univ : Finset (ZMod y)ˣ).filter
    (fun t ↦ ((t.val.val * m : ℕ) : ℤ) ≡ z [ZMOD (y : ℤ)])
  rcases S.eq_empty_or_nonempty with hemp | ⟨t₀, ht₀⟩
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  set g := y.gcd m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right y (by omega)
  have hgy : g ∣ y := Nat.gcd_dvd_left y m
  have hgm : g ∣ m := Nat.gcd_dvd_right y m
  set y' := y / g
  set m' := m / g
  have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd (by omega) hgy) hg_pos
  have hy'dvd : y' ∣ y := Nat.div_dvd_of_dvd hgy
  have hm'cop : m'.Coprime y' := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have : NeZero y' := ⟨by omega⟩
  have hgz : (g : ℤ) ∣ z := by
    have hdvd_y : (y : ℤ) ∣ ((t₀.val.val * m : ℕ) : ℤ) - z :=
      Int.modEq_iff_dvd.mp (Finset.mem_filter.mp ht₀).2.symm
    have hdvd_lhs : (g : ℤ) ∣ ((t₀.val.val * m : ℕ) : ℤ) := by
      push_cast; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hgm) _
    have hsub_dvd := dvd_sub hdvd_lhs (dvd_trans (Int.ofNat_dvd.mpr hgy) hdvd_y)
    rwa [sub_sub_self] at hsub_dvd
  obtain ⟨z', rfl⟩ := hgz
  have hreduce : ∀ t : (ZMod y)ˣ,
      ((t.val.val * m : ℕ) : ℤ) ≡ (g : ℤ) * z' [ZMOD (y : ℤ)] →
        (t.val.val : ℤ) * (m' : ℤ) ≡ z' [ZMOD (y' : ℤ)] := by
    intro t hmod
    have h1 : (y : ℤ) ∣ (g : ℤ) * z' - ((t.val.val * m : ℕ) : ℤ) := Int.modEq_iff_dvd.mp hmod
    have hy_eq : (y : ℤ) = (g : ℤ) * (y' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hgy).symm
    have hm_eq : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hgm).symm
    rw [hy_eq] at h1
    have h2 : (g : ℤ) * z' - ((t.val.val * m : ℕ) : ℤ) =
        -((g : ℤ) * ((t.val.val : ℤ) * (m' : ℤ) - z')) := by push_cast; rw [hm_eq]; ring
    rw [h2, dvd_neg] at h1
    have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    exact (Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left hg_ne).mp h1)).symm
  have hmap_eq : ∀ t ∈ S, ZMod.unitsMap hy'dvd t = ZMod.unitsMap hy'dvd t₀ := by
    intro t ht
    have h1 : (((t.val.val : ℤ) * (m' : ℤ) : ℤ) : ZMod y') = (z' : ZMod y') :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hreduce t (Finset.mem_filter.mp ht).2)
    have h2 : (((t₀.val.val : ℤ) * (m' : ℤ) : ℤ) : ZMod y') = (z' : ZMod y') :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hreduce t₀ (Finset.mem_filter.mp ht₀).2)
    push_cast at h1 h2
    refine mul_right_cancel (b := ZMod.unitOfCoprime m' hm'cop) (Units.ext ?_)
    rw [Units.val_mul, Units.val_mul, ZMod.unitsMap_val, ZMod.unitsMap_val,
      ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime, h1, h2]
  have hsub : S ⊆ (Finset.univ : Finset (ZMod y)ˣ).filter
      (fun t ↦ ZMod.unitsMap hy'dvd t = ZMod.unitsMap hy'dvd t₀) :=
    fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmap_eq t ht⟩
  calc S.card
      ≤ ((Finset.univ : Finset (ZMod y)ˣ).filter
          (fun t ↦ ZMod.unitsMap hy'dvd t = ZMod.unitsMap hy'dvd t₀)).card :=
        Finset.card_le_card hsub
    _ = y.totient / y'.totient := card_fiber_unitsMap hy'dvd _
    _ ≤ (g * y'.totient) / y'.totient := Nat.div_le_div_right
        (by calc y.totient = (g * y').totient := by rw [Nat.mul_div_cancel' hgy]
          _ ≤ g * y'.totient := totient_mul_le_mul_totient g y')
    _ = g := Nat.mul_div_cancel _ (Nat.totient_pos.mpr hy'_pos)

/-- Lemma 2.2 (natural-number congruence form): for positive integers `m, y, z`, the number of
units `t ∈ (ZMod y)ˣ` satisfying `t.val.val * m ≡ z [MOD y]` is at most `y.gcd m`. -/
theorem card_units_mul_modEq_nat_le_gcd {m y z : ℕ} [NeZero y] (hm : 1 ≤ m) (hz : 1 ≤ z) :
    ((Finset.univ : Finset (ZMod y)ˣ).filter (fun t ↦ t.val.val * m ≡ z [MOD y])).card ≤
      y.gcd m := by
  have hz_eq : z = (z - 1) + 1 := (Nat.sub_add_cancel hz).symm
  have h := card_units_mul_modEq_le_gcd hm (y := y) (((z - 1 : ℕ) + 1 : ℕ) : ℤ)
  convert h using 2; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hz_eq]
  exact Int.natCast_modEq_iff.symm

/-- Lemma 2.2 (`ZMod` equality form): for positive integers `m, y, z`, the number of units
`t ∈ (ZMod y)ˣ` satisfying `(t : ZMod y) * (m : ZMod y) = (z : ZMod y)` is at most `y.gcd m`. -/
theorem card_units_mul_eq_zmod_le_gcd {m y z : ℕ} [NeZero y] (hm : 1 ≤ m) (hz : 1 ≤ z) :
    ((Finset.univ : Finset (ZMod y)ˣ).filter
      (fun t : (ZMod y)ˣ ↦ (t : ZMod y) * (m : ZMod y) = (z : ZMod y))).card ≤ y.gcd m := by
  convert card_units_mul_modEq_nat_le_gcd hm (y := y) hz using 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val t.val, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]

/-- Lemma 2.2 (`Nat.card` integer-congruence form without typeclass `NeZero`): for positive
integers `m, y` and `z : ℤ`, `Nat.card {t : (ZMod y)ˣ // (t.val.val * m : ℤ) ≡ z [ZMOD y]} ≤
y.gcd m`. -/
theorem natCard_units_mul_modEq_le_gcd {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) (z : ℤ) :
    Nat.card {t : (ZMod y)ˣ // ((t.val.val * m : ℕ) : ℤ) ≡ z [ZMOD (y : ℤ)]} ≤ y.gcd m := by
  have : NeZero y := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_units_mul_modEq_le_gcd hm z

/-- Lemma 2.2 (`Nat.card` `ZMod` equality form without typeclass `NeZero`): for positive integers
`m, y, z`, `Nat.card {t : (ZMod y)ˣ // (t : ZMod y) * (m : ZMod y) = (z : ZMod y)} ≤ y.gcd m`.
-/
theorem natCard_units_mul_eq_zmod_le_gcd {m y z : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Nat.card {t : (ZMod y)ˣ // (t : ZMod y) * (m : ZMod y) = (z : ZMod y)} ≤ y.gcd m := by
  have : NeZero y := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_units_mul_eq_zmod_le_gcd hm hz

/-! ### Lemma 2.3: Average Order of Greatest Common Divisors -/

/-- Divisor-sum upper bound `∑_{1 ≤ y ≤ M} gcd(y, m) ≤ d(m) * M` for `m ≥ 1` and `M ≥ 1`. -/
theorem sum_Icc_gcd_le_card_divisors_mul {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : 1 ≤ M) :
    ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, (y.gcd m : ℝ) ≤ (m.divisors.card : ℝ) * M := by
  have hm0 : m ≠ 0 := by omega
  have hpoint : ∀ y ∈ Finset.Icc 1 ⌊M⌋₊,
      y.gcd m ≤ ∑ k ∈ m.divisors, if k ∣ y then k else 0 := by
    intro y _
    have hmem : y.gcd m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right y m, hm0⟩
    have hite : y.gcd m = (if y.gcd m ∣ y then y.gcd m else 0) :=
      (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.gcd_dvd_left y m) h).symm
    rw [hite]
    exact Finset.single_le_sum (f := fun k ↦ if k ∣ y then k else 0)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hnat_sum : ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, y.gcd m ≤
      ∑ k ∈ m.divisors, k * ((Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y)).card := by
    calc ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, y.gcd m
        ≤ ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, ∑ k ∈ m.divisors, if k ∣ y then k else 0 :=
          Finset.sum_le_sum hpoint
      _ = ∑ k ∈ m.divisors, ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, if k ∣ y then k else 0 := Finset.sum_comm
      _ = ∑ k ∈ m.divisors, k * ((Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y)).card := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcast_sum : ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, (y.gcd m : ℝ) ≤
      ∑ k ∈ m.divisors, (k : ℝ) * (((Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y)).card : ℝ) := by
    exact_mod_cast hnat_sum
  refine hcast_sum.trans ?_
  calc ∑ k ∈ m.divisors, (k : ℝ) * (((Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y)).card : ℝ)
      ≤ ∑ _k ∈ m.divisors, M := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
        have hsub : (Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y) ⊆
            (Finset.Icc 1 (⌊M⌋₊ / k)).image (fun j ↦ k * j) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hy ⊢
          obtain ⟨⟨hy1, hyM⟩, j, rfl⟩ := hy
          refine ⟨j, ⟨?_, (Nat.le_div_iff_mul_le hk_pos).mpr (by simpa [mul_comm] using hyM)⟩, rfl⟩
          by_contra hj0; have hj_eq : j = 0 := by omega
          subst hj_eq; simp at hy1
        have hcard_le : ((Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y)).card ≤ ⌊M⌋₊ / k :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hmul_le : (k : ℝ) * (((Finset.Icc 1 ⌊M⌋₊).filter (fun y ↦ k ∣ y)).card : ℝ) ≤
            (⌊M⌋₊ : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left k hcard_le).trans (Nat.mul_div_le ⌊M⌋₊ k)
        exact hmul_le.trans (Nat.floor_le (by linarith))
    _ = (m.divisors.card : ℝ) * M := by simp

/-- Lemma 2.3: for every `ε > 0`, there exists `C > 0` such that
`∑_{1 ≤ y ≤ M} gcd(y, m) ≤ C * M * m ^ ε` for all `m ≥ 1` and `M ≥ 1`. -/
theorem exists_sum_Icc_gcd_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ M : ℝ, 1 ≤ M →
      ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, (y.gcd m : ℝ) ≤ C * M * (m : ℝ) ^ ε := by
  obtain ⟨C, hC, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨C, hC, fun m hm M hM ↦ ?_⟩
  calc ∑ y ∈ Finset.Icc 1 ⌊M⌋₊, (y.gcd m : ℝ)
      ≤ (m.divisors.card : ℝ) * M := sum_Icc_gcd_le_card_divisors_mul hm hM
    _ ≤ (C * (m : ℝ) ^ ε) * M := mul_le_mul_of_nonneg_right (hdiv m) (by linarith)
    _ = C * M * (m : ℝ) ^ ε := by ring

/-! ### Lemma 2.4: Coprime Integers in Intervals -/

/-- The number `τ'(q) = ∑_{d ∣ q} |μ(d)|` of squarefree divisors of `q`. -/
def squarefreeDivisorCount (q : ℕ) : ℕ :=
  ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d).natAbs

/-- Definitional unfolding of `squarefreeDivisorCount`. -/
lemma squarefreeDivisorCount_def (q : ℕ) :
    squarefreeDivisorCount q = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d).natAbs :=
  rfl

/-- The squarefree divisor count `τ'(q)` is at most the total divisor count `d(q)`. -/
lemma squarefreeDivisorCount_le_card_divisors (q : ℕ) :
    squarefreeDivisorCount q ≤ q.divisors.card := by
  rw [squarefreeDivisorCount_def]
  calc ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d).natAbs
      ≤ ∑ _d ∈ q.divisors, 1 := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have h : |ArithmeticFunction.moebius d| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
    _ = q.divisors.card := by simp

/-- Real-cast representation `τ'(q) = ∑_{d ∣ q} |μ(d)|` of the squarefree divisor count. -/
lemma squarefreeDivisorCount_eq_sum_abs_moebius (q : ℕ) :
    (squarefreeDivisorCount q : ℝ) = ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| := by
  rw [squarefreeDivisorCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- The squarefree divisor count `τ'(q)` equals the number of squarefree divisors of `q`. -/
lemma squarefreeDivisorCount_eq_card_filter_squarefree (q : ℕ) :
    squarefreeDivisorCount q = (q.divisors.filter Squarefree).card := by
  rw [squarefreeDivisorCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hd, Int.natAbs_pow, Int.natAbs_neg,
      Int.natAbs_one, one_pow]
  · have hzero : ArithmeticFunction.moebius d = 0 :=
      not_not.mp ((not_congr ArithmeticFunction.moebius_ne_zero_iff_squarefree).mpr hd)
    rw [hzero, Int.natAbs_zero]

private lemma cast_totient_div_eq_sum_moebius {q : ℕ} (hq : 1 ≤ q) :
    (q.totient : ℝ) / (q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (q.totient : ℤ) =
      ∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2 : ℤ) :=
    Nat.cast_totient_eq_sum_moebius q
  have h2 : (q.totient : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) := by
    have hr : (q.totient : ℝ) =
        ∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) := by
      exact_mod_cast h1
    rw [hr]
    exact Nat.sum_divisorsAntidiagonal
      (fun d k ↦ (ArithmeticFunction.moebius d : ℝ) * (k : ℝ))
  rw [h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd_ne]
  field_simp [hq_ne, hd_ne]

private lemma abs_card_dvd_Ico_sub_le {d : ℕ} (hd : 1 ≤ d) (Y : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    |(((Finset.Ico Y (Y + ⌈X⌉)).filter (fun n : ℤ ↦ (d : ℤ) ∣ n)).card : ℝ) -
      X / (d : ℝ)| ≤ 2 := by
  set L : ℤ := ⌈X⌉
  have hL_ge : (1 : ℤ) ≤ L := Int.one_le_ceil_iff.mpr (by linarith)
  have hX_le_L : X ≤ (L : ℝ) := Int.le_ceil X
  have hL_lt_X1 : (L : ℝ) < X + 1 := Int.ceil_lt_add_one X
  have hd_pos_Z : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hd_pos_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set a₀ : ℤ := (Y + (d : ℤ) - 1) / (d : ℤ)
  set b₀ : ℤ := (Y + L - 1) / (d : ℤ)
  have ha₀_le : a₀ ≤ b₀ + 1 := by
    have hdiv := Int.ediv_le_ediv hd_pos_Z (by linarith : Y + (d : ℤ) - 1 ≤ (Y + L - 1) + (d : ℤ))
    rwa [Int.add_ediv_of_dvd_right (dvd_refl (d : ℤ)), Int.ediv_self hd_pos_Z.ne'] at hdiv
  have hbij : ((Finset.Ico Y (Y + L)).filter (fun n : ℤ ↦ (d : ℤ) ∣ n)).card =
      (Finset.Icc a₀ b₀).card := by
    refine Finset.card_bij (fun n _ ↦ n / (d : ℤ)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hYn, hnYL⟩, k, rfl⟩
      rw [Int.mul_ediv_cancel_left k hd_pos_Z.ne', Finset.mem_Icc]
      exact ⟨(Int.ediv_le_iff_le_mul hd_pos_Z).mpr (by linarith),
        (Int.le_ediv_iff_mul_le hd_pos_Z).mpr (by linarith)⟩
    · intro n₁ hn₁ n₂ hn₂ h
      obtain ⟨k₁, rfl⟩ := (Finset.mem_filter.mp hn₁).2
      obtain ⟨k₂, rfl⟩ := (Finset.mem_filter.mp hn₂).2
      rw [Int.mul_ediv_cancel_left k₁ hd_pos_Z.ne', Int.mul_ediv_cancel_left k₂ hd_pos_Z.ne'] at h
      rw [h]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨(d : ℤ) * k, ?_, Int.mul_ediv_cancel_left k hd_pos_Z.ne'⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have h1 := (Int.ediv_le_iff_le_mul hd_pos_Z).mp hk.1
      have h2 := (Int.le_ediv_iff_mul_le hd_pos_Z).mp hk.2
      rw [mul_comm] at h1 h2
      exact ⟨⟨by linarith, by linarith⟩, dvd_mul_right (d : ℤ) k⟩
  have hcard_R : (((Finset.Ico Y (Y + L)).filter (fun n : ℤ ↦ (d : ℤ) ∣ n)).card : ℝ) =
      (b₀ : ℝ) + 1 - (a₀ : ℝ) := by
    have h1 : ((b₀ + 1 - a₀).toNat : ℤ) = b₀ + 1 - a₀ := Int.toNat_of_nonneg (by omega)
    have h2 : (((b₀ + 1 - a₀).toNat : ℤ) : ℝ) = ((b₀ + 1 - a₀ : ℤ) : ℝ) :=
      congrArg (Int.cast : ℤ → ℝ) h1
    rw [hbij, Int.card_Icc, ← Int.cast_natCast]
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_one] using h2
  have ha₀_lo : Y + (d : ℤ) - 1 - (d : ℤ) < (d : ℤ) * a₀ := by
    have hmod := Int.emod_lt_of_pos (Y + (d : ℤ) - 1) hd_pos_Z
    linarith [Int.mul_ediv_add_emod (Y + (d : ℤ) - 1) (d : ℤ)]
  have ha₀_hi : (d : ℤ) * a₀ ≤ Y + (d : ℤ) - 1 := Int.mul_ediv_self_le hd_pos_Z.ne'
  have hb₀_lo : Y + L - 1 - (d : ℤ) < (d : ℤ) * b₀ := by
    have hmod := Int.emod_lt_of_pos (Y + L - 1) hd_pos_Z
    linarith [Int.mul_ediv_add_emod (Y + L - 1) (d : ℤ)]
  have hb₀_hi : (d : ℤ) * b₀ ≤ Y + L - 1 := Int.mul_ediv_self_le hd_pos_Z.ne'
  have hdiff_lo_R : (L : ℝ) - (d : ℝ) < ((b₀ : ℝ) + 1 - (a₀ : ℝ)) * (d : ℝ) := by
    have hR : (L : ℝ) - (d : ℝ) < (d : ℝ) * (b₀ : ℝ) - (d : ℝ) * (a₀ : ℝ) + (d : ℝ) := by
      exact_mod_cast (by linarith : L - (d : ℤ) < (d : ℤ) * b₀ - (d : ℤ) * a₀ + (d : ℤ))
    linarith [show ((b₀ : ℝ) + 1 - (a₀ : ℝ)) * (d : ℝ) =
      (d : ℝ) * (b₀ : ℝ) - (d : ℝ) * (a₀ : ℝ) + (d : ℝ) by ring]
  have hdiff_hi_R : ((b₀ : ℝ) + 1 - (a₀ : ℝ)) * (d : ℝ) < (L : ℝ) + (d : ℝ) := by
    have hR : (d : ℝ) * (b₀ : ℝ) - (d : ℝ) * (a₀ : ℝ) + (d : ℝ) < (L : ℝ) + (d : ℝ) := by
      exact_mod_cast (by linarith : (d : ℤ) * b₀ - (d : ℤ) * a₀ + (d : ℤ) < L + (d : ℤ))
    linarith [show ((b₀ : ℝ) + 1 - (a₀ : ℝ)) * (d : ℝ) =
      (d : ℝ) * (b₀ : ℝ) - (d : ℝ) * (a₀ : ℝ) + (d : ℝ) by ring]
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [hcard_R, abs_le]
  constructor
  · have h1 : (X - 2 * (d : ℝ)) / (d : ℝ) ≤ (b₀ : ℝ) + 1 - (a₀ : ℝ) := by
      rw [div_le_iff₀ hd_pos_R]; linarith
    have hdiv_sub : (X - 2 * (d : ℝ)) / (d : ℝ) = X / (d : ℝ) - 2 := by field_simp [hd_pos_R.ne']
    linarith
  · have h2 : (b₀ : ℝ) + 1 - (a₀ : ℝ) ≤ (X + 2 * (d : ℝ)) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos_R]; linarith
    have hdiv_add : (X + 2 * (d : ℝ)) / (d : ℝ) = X / (d : ℝ) + 2 := by field_simp [hd_pos_R.ne']
    linarith

/-- Lemma 2.4 (interval `[Y, Y + X)` form): for `q ≥ 1`, `Y : ℤ`, and `X ≥ 1`, the number of
integers `n ∈ [Y, Y + ⌈X⌉)` with `n.natAbs.Coprime q` approximates `(φ(q)/q) * X` within
`2 * τ'(q)`. -/
theorem abs_sum_coprime_Ico_sub_le {q : ℕ} (hq : 1 ≤ q) (Y : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    |((Finset.Ico Y (Y + ⌈X⌉)).filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card -
      ((q.totient : ℝ) / (q : ℝ)) * X| ≤ 2 * (squarefreeDivisorCount q : ℝ) := by
  set I := Finset.Ico Y (Y + ⌈X⌉)
  have hq0 : q ≠ 0 := by omega
  have hmob_ind : ∀ n : ℤ,
      (if n.natAbs.Coprime q then (1 : ℝ) else 0) =
        ∑ d ∈ q.divisors, if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro n
    set g := n.natAbs.gcd q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs (by omega)
    have hmz : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℤ)) = if g = 1 then 1 else 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f g)
        ArithmeticFunction.moebius_mul_coe_zeta
      rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    have hmzR :
        (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ)) = if g = 1 then 1 else 0 := by
      simpa using congrArg (Int.cast : ℤ → ℝ) hmz
    have hdiv_eq : g.divisors = q.divisors.filter (fun d : ℕ ↦ (d : ℤ) ∣ n) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter]; rw [Int.ofNat_dvd_left]
      exact ⟨fun ⟨hdg, _⟩ ↦ ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right _ _), hq0⟩,
        dvd_trans hdg (Nat.gcd_dvd_left _ _)⟩,
        fun ⟨⟨hdq, _⟩, hdn⟩ ↦ ⟨Nat.dvd_gcd hdn hdq, hg_pos.ne'⟩⟩
    have hcop_iff : (if n.natAbs.Coprime q then (1 : ℝ) else 0) = if g = 1 then 1 else 0 := by
      simp [g, Nat.coprime_iff_gcd_eq_one]
    rw [hcop_iff, ← hmzR, hdiv_eq, Finset.sum_filter]
  have hcard_mob :
      ((I.filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (((I.filter (fun n : ℤ ↦ (d : ℤ) ∣ n)).card : ℝ)) := by
    calc ((I.filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ)
        = ∑ n ∈ I, if n.natAbs.Coprime q then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ n ∈ I, ∑ d ∈ q.divisors,
            if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 :=
          Finset.sum_congr rfl fun n _ ↦ hmob_ind n
      _ = ∑ d ∈ q.divisors, ∑ n ∈ I,
            if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
            (((I.filter (fun n : ℤ ↦ (d : ℤ) ∣ n)).card : ℝ)) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_mob : ((q.totient : ℝ) / (q : ℝ)) * X =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ)) := by
    rw [cast_totient_div_eq_sum_moebius hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hcard_mob, hmain_mob, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ q.divisors,
          |(ArithmeticFunction.moebius d : ℝ) *
            (((I.filter (fun n : ℤ ↦ (d : ℤ) ∣ n)).card : ℝ)) -
            (ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ))|
      ≤ ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d).natAbs : ℝ) * 2 := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [← mul_sub, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact mul_le_mul_of_nonneg_left
          (abs_card_dvd_Ico_sub_le (Nat.pos_of_mem_divisors hd) Y hX) (Nat.cast_nonneg _)
    _ = 2 * (squarefreeDivisorCount q : ℝ) := by
        rw [squarefreeDivisorCount_def, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ mul_comm _ _

/-- Lemma 2.4 (symmetric interval `[-B, B]` form): for `q ≥ 1` and `B : ℕ`, the number of integers
`n ∈ [-B, B]` with `n.natAbs.Coprime q` approximates `(φ(q)/q) * (2 B)` within `3 * τ'(q)`. -/
theorem abs_card_coprime_Icc_symm_sub_le {q : ℕ} (hq : 1 ≤ q) (B : ℕ) :
    |((Finset.Icc (-B : ℤ) B).filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card -
      ((q.totient : ℝ) / (q : ℝ)) * (2 * (B : ℝ))| ≤ 3 * (squarefreeDivisorCount q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have htau_ge : (1 : ℝ) ≤ (squarefreeDivisorCount q : ℝ) := by
    have h1 : 1 ≤ squarefreeDivisorCount q := by
      rw [squarefreeDivisorCount_def]
      calc 1 = (ArithmeticFunction.moebius 1).natAbs := by simp
        _ ≤ ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d).natAbs :=
            Finset.single_le_sum (f := fun d ↦ (ArithmeticFunction.moebius d).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Nat.one_mem_divisors.mpr hq0)
    exact_mod_cast h1
  rcases eq_or_ne B 0 with rfl | hB0
  · simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, mul_zero, sub_zero]
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Finset.filter_singleton, Nat.coprime_one_right_eq_true,
        ite_true, Finset.card_singleton, Nat.cast_one, abs_one]
      linarith
    · have hnot : ¬ (0 : ℤ).natAbs.Coprime q := by simp [hq1]
      simp only [Finset.filter_singleton, hnot, ite_false, Finset.card_empty, Nat.cast_zero,
        abs_zero]
      linarith
  · have hX : (1 : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * B)
    have hceil : ⌈(2 * (B : ℝ))⌉ = 2 * (B : ℤ) := by
      have heq : 2 * (B : ℝ) = ((2 * (B : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [heq, Int.ceil_intCast]
    have hset : Finset.Icc (-B : ℤ) B =
        insert (B : ℤ) (Finset.Ico (-B : ℤ) ((-B : ℤ) + ⌈(2 * (B : ℝ))⌉)) := by
      rw [hceil]; ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnotmem : (B : ℤ) ∉ Finset.Ico (-B : ℤ) ((-B : ℤ) + ⌈(2 * (B : ℝ))⌉) := by
      rw [hceil]; simp only [Finset.mem_Ico]; omega
    have hcard_diff :
        |(((Finset.Icc (-B : ℤ) B).filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ) -
          (((Finset.Ico (-B : ℤ) ((-B : ℤ) + ⌈(2 * (B : ℝ))⌉)).filter
            (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ)| ≤ 1 := by
      rw [hset]
      by_cases hBcop : (B : ℤ).natAbs.Coprime q
      · rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hBcop h),
          Finset.card_insert_of_notMem]
        · push_cast; norm_num
        · intro hm; exact hnotmem (Finset.mem_filter.mp hm).1
      · rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hBcop)]; norm_num
    have hico := abs_sum_coprime_Ico_sub_le hq (-B : ℤ) hX
    calc |(((Finset.Icc (-B : ℤ) B).filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ) -
            ((q.totient : ℝ) / (q : ℝ)) * (2 * (B : ℝ))|
        ≤ |(((Finset.Icc (-B : ℤ) B).filter (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ) -
              (((Finset.Ico (-B : ℤ) ((-B : ℤ) + ⌈(2 * (B : ℝ))⌉)).filter
                (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ)| +
            |(((Finset.Ico (-B : ℤ) ((-B : ℤ) + ⌈(2 * (B : ℝ))⌉)).filter
                (fun n : ℤ ↦ n.natAbs.Coprime q)).card : ℝ) -
              ((q.totient : ℝ) / (q : ℝ)) * (2 * (B : ℝ))| := abs_sub_le _ _ _
      _ ≤ 1 + 2 * (squarefreeDivisorCount q : ℝ) := add_le_add hcard_diff hico
      _ ≤ 3 * (squarefreeDivisorCount q : ℝ) := by linarith

end Papers.arxiv_2509_20259
