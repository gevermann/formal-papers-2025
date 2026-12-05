module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_16890.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Modular Rational Approximation and Primitive Lattice Quotients

This module formalizes the first part of Section 3 of Dhanda, Haynes, and Prasala
(`arXiv:2509.16890`), establishing modular rational approximation modulo `p` or `p^2` via
Dirichlet's pigeonhole principle (Lemma 3) and analyzing the fiber structure of the modular
quotient map `T(a, q) = a q^{-1} (mod n)` on the primitive lattice box `Ω`.

## Main declarations

* `exists_coprime_zmod_mul_inv_eq`: Lemma 3, modular rational
  representation with `|a| ≤ √n` and `0 < q < √n` for `n = p` or `n = p^2`.
* `primeThresholdOmega`, `primeThresholdOmega_def`, `mem_primeThresholdOmega`: primitive lattice
  region `Ω = {(a, q) ∈ ℤ^2 : |a| ≤ √n, 0 < q < √n, gcd(a, q) = 1}`.
* `primeThresholdMap`, `primeThresholdMap_def`, `primeThresholdMap_apply`: modular quotient map
  `T(a, q) = a q^{-1} (mod n)`.
* `surjOn_primeThresholdMap`, `primeThresholdMap_eq_iff_of_ne`,
  `card_fiber_primeThresholdMap_mem_pair`, `card_primeThresholdOmega_sub_detPairs`: surjectivity,
  `±n` collision criterion, fiber cardinality `{1, 2}`, and `n = |Ω| - #detPairs`.

## Source correspondence

* `DetsV1.5.tex`:
  * `\label{lem.p-adic1}` (lines 207–219): `exists_coprime_zmod_mul_inv_eq`.
  * Set `Ω`, map `T`, collision characterization, and `n = |Ω| - #detPairs` (lines 221–228):
    `primeThresholdOmega`, `primeThresholdMap`, `surjOn_primeThresholdMap`,
    `primeThresholdMap_eq_iff_of_ne`, `card_fiber_primeThresholdMap_mem_pair`,
    `card_primeThresholdOmega_sub_detPairs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

open Matrix
/-! ### Lemma 3: Modular Rational Approximation via Dirichlet Pigeonhole -/

section ModularApproximation

private lemma two_le_of_prime_or_sq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2) :
    2 ≤ n := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hn with hn_eq | hn_eq
  · rw [hn_eq]; exact hp2
  · rw [hn_eq]; nlinarith

private lemma sqrt_le_prime_of_prime_or_sq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2) :
    Real.sqrt (n : ℝ) ≤ (p : ℝ) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rw [← Real.sqrt_sq hp0]
  refine Real.sqrt_le_sqrt ?_
  rcases hn with hn_eq | hn_eq
  · rw [hn_eq]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    nlinarith
  · rw [hn_eq]
    push_cast
    rfl

private lemma natAbs_cast_real (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp [abs_of_nonneg]
  · simp [abs_of_nonneg]

private lemma isUnit_intCast_zmod {n : ℕ} {q : ℤ} (hcop : Nat.Coprime q.natAbs n) :
    IsUnit (q : ZMod n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · simpa using (ZMod.isUnit_iff_coprime m n).mpr (by simpa using hcop)
  · simpa using ((ZMod.isUnit_iff_coprime m n).mpr (by simpa using hcop)).neg

private lemma card_pigeonholeBox_ge_succ {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2) :
    n + 1 ≤
      ((Finset.Icc 0 ⌊Real.sqrt (n : ℝ)⌋₊) ×ˢ (Finset.Icc 0 (⌈Real.sqrt (n : ℝ)⌉₊ - 1))).card := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  have hceil_pos : 1 ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.sub_zero, Nat.sub_zero,
    Nat.sub_add_cancel hceil_pos]
  rcases hn with hn_eq | hn_eq
  · rw [hn_eq]
    set s : ℕ := ⌊Real.sqrt (p : ℝ)⌋₊
    have hs_sq_le : s ^ 2 ≤ p := by
      have hs_real : (s : ℝ) ≤ Real.sqrt (p : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hsq : ((s ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) := by
        push_cast; nlinarith [Real.sq_sqrt (Nat.cast_nonneg p)]
      exact_mod_cast hsq
    have hs_sq_lt : s ^ 2 < p :=
      lt_of_le_of_ne hs_sq_le fun heq ↦ hp.not_isSquare ⟨s, by linarith [sq s]⟩
    have hceil_eq : ⌈Real.sqrt (p : ℝ)⌉₊ = s + 1 := by
      apply le_antisymm (Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le))
      by_contra hlt
      have hbad : Real.sqrt (p : ℝ) ≤ (s : ℝ) := Nat.ceil_le.mp (by omega)
      have hnat : p ≤ s ^ 2 := by
        have hsq : (p : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by
          push_cast; nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]
        exact_mod_cast hsq
      omega
    have hp_lt_succ_sq : p < (s + 1) ^ 2 := by
      have hlt : Real.sqrt (p : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsq : (p : ℝ) < (((s + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]
      exact_mod_cast hsq
    rw [hceil_eq]; nlinarith
  · rw [hn_eq]
    have hsqrt_eq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
    rw [hsqrt_eq, Nat.floor_natCast, Nat.ceil_natCast]
    have hp2 : 2 ≤ p := hp.two_le; nlinarith

/-- **Lemma 3**: for a prime `p`, `n ∈ {p, p^2}`, and every integer `c`
(in particular for `0 ≤ c < n`), there exist integers `a` and `q` satisfying `|a| ≤ √n`,
`0 < q < √n`, `Nat.Coprime q.natAbs n`, and `a * q⁻¹ = c` in `ZMod n`. -/
theorem exists_coprime_zmod_mul_inv_eq {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    (c : ℤ) :
    ∃ a q : ℤ,
      |(a : ℝ)| ≤ Real.sqrt (n : ℝ) ∧
      0 < q ∧
      (q : ℝ) < Real.sqrt (n : ℝ) ∧
      Nat.Coprime q.natAbs n ∧
      (a : ZMod n) * (q : ZMod n)⁻¹ = (c : ZMod n) := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < n))
  have hceil_pos : 1 ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  let box : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 ⌊Real.sqrt (n : ℝ)⌋₊) ×ˢ (Finset.Icc 0 (⌈Real.sqrt (n : ℝ)⌉₊ - 1))
  let f : ℕ × ℕ → ZMod n := fun x ↦ ((x.1 : ℤ) - (x.2 : ℤ) * c : ZMod n)
  have hcard_lt : (Finset.univ : Finset (ZMod n)).card < box.card := by
    rw [Finset.card_univ, ZMod.card]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (card_pigeonholeBox_ge_succ hp hn)
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun _ _ ↦ Finset.mem_univ _)
  have hbox_mem : ∀ {x : ℕ × ℕ}, x ∈ box →
      (x.1 : ℝ) ≤ Real.sqrt (n : ℝ) ∧ (x.2 : ℝ) < Real.sqrt (n : ℝ) := by
    intro x hx
    rcases Finset.mem_product.mp hx with ⟨hb, hr⟩
    rw [Finset.mem_Icc] at hb hr
    refine ⟨(Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hb.2, ?_⟩
    by_contra hge; push Not at hge
    have hceil_le : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ x.2 := Nat.ceil_le.mpr hge
    omega
  obtain ⟨hx₁_1, hx₁_2⟩ := hbox_mem hx₁
  obtain ⟨hx₂_1, hx₂_2⟩ := hbox_mem hx₂
  let a₀ : ℤ := (x₁.1 : ℤ) - (x₂.1 : ℤ)
  let q₀ : ℤ := (x₁.2 : ℤ) - (x₂.2 : ℤ)
  have ha₀_abs : |(a₀ : ℝ)| ≤ Real.sqrt (n : ℝ) := by
    dsimp [a₀]; push_cast; rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) x₁.1, Nat.cast_nonneg (α := ℝ) x₂.1]
  have hq₀_abs : |(q₀ : ℝ)| < Real.sqrt (n : ℝ) := by
    dsimp [q₀]; push_cast; rw [abs_lt]
    refine ⟨?_, ?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) x₁.2, Nat.cast_nonneg (α := ℝ) x₂.2]
  have hcongr₀ : (a₀ : ZMod n) = (q₀ : ZMod n) * (c : ZMod n) := by
    have hsub : f x₁ - f x₂ = 0 := sub_eq_zero.mpr hfeq
    simp only [f, a₀, q₀, Int.cast_sub, Int.cast_natCast] at hsub ⊢
    linear_combination hsub
  have hq₀_ne : q₀ ≠ 0 := by
    intro hq0
    have hq_eq : x₁.2 = x₂.2 := by dsimp [q₀] at hq0; omega
    have ha_zmod : (a₀ : ZMod n) = 0 := by rw [hcongr₀, hq0]; simp
    have hdvd : (n : ℤ) ∣ a₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd a₀ n).mp ha_zmod
    have ha_lt_n : |(a₀ : ℝ)| < (n : ℝ) := by
      have hsqrt_lt : Real.sqrt (n : ℝ) < (n : ℝ) := by
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
      exact ha₀_abs.trans_lt hsqrt_lt
    have ha₀_zero : a₀ = 0 := by
      rcases hdvd with ⟨k, hk⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hk
      · exfalso
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [hk, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hn_pos_real] at ha_lt_n
        nlinarith
    have ha_eq : x₁.1 = x₂.1 := by dsimp [a₀] at ha₀_zero; omega
    exact hne (Prod.ext ha_eq hq_eq)
  let a : ℤ := if 0 ≤ q₀ then a₀ else -a₀
  let q : ℤ := if 0 ≤ q₀ then q₀ else -q₀
  have hq_pos : 0 < q := by dsimp [q]; split_ifs <;> omega
  have ha_abs : |(a : ℝ)| ≤ Real.sqrt (n : ℝ) := by
    dsimp [a]; split_ifs
    · exact ha₀_abs
    · simpa using ha₀_abs
  have hq_lt : (q : ℝ) < Real.sqrt (n : ℝ) := by
    have hq_eq_abs : (q : ℝ) = |(q₀ : ℝ)| := by
      dsimp [q]; split_ifs with hq
      · exact (abs_of_nonneg (by exact_mod_cast hq)).symm
      · push_cast; exact (abs_of_neg (by exact_mod_cast (not_le.mp hq))).symm
    rw [hq_eq_abs]; exact hq₀_abs
  have hcop : Nat.Coprime q.natAbs n := by
    have hq_lt_p : q.natAbs < p := by
      have hreal : ((q.natAbs : ℕ) : ℝ) < (p : ℝ) := by
        rw [natAbs_cast_real q, abs_of_pos (by exact_mod_cast hq_pos)]
        exact hq_lt.trans_le (sqrt_le_prime_of_prime_or_sq hp hn)
      exact_mod_cast hreal
    have hcop_p : Nat.Coprime q.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hq_pos.ne') hq_lt_p)).symm
    rcases hn with hn_eq | hn_eq
    · subst hn_eq; exact hcop_p
    · subst hn_eq; exact hcop_p.pow_right 2
  have hcongr : (a : ZMod n) = (q : ZMod n) * (c : ZMod n) := by
    dsimp [a, q]; split_ifs
    · exact hcongr₀
    · push_cast; rw [hcongr₀]; ring
  have hmul_inv : (a : ZMod n) * (q : ZMod n)⁻¹ = (c : ZMod n) := by
    rw [hcongr, mul_assoc, mul_comm (c : ZMod n), ← mul_assoc,
      ZMod.mul_inv_of_unit _ (isUnit_intCast_zmod hcop), one_mul]
  exact ⟨a, q, ha_abs, hq_pos, hq_lt, hcop, hmul_inv⟩

end ModularApproximation

/-! ### Primitive Lattice Region `Ω`, Modular Quotient `T`, and Fiber Cardinality -/

section OmegaAndQuotient

/-- The primitive lattice region
`Ω = {(a, q) ∈ ℤ × ℤ : |a| ≤ √n ∧ 0 < q ∧ q < √n ∧ Int.gcd a q = 1}`. -/
noncomputable def primeThresholdOmega (n : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := ⌊Real.sqrt (n : ℝ)⌋₊
  let Q : ℤ := (⌈Real.sqrt (n : ℝ)⌉₊ : ℤ) - 1
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc 1 Q)).filter fun x ↦
    (x.2 : ℝ) < Real.sqrt (n : ℝ) ∧ Int.gcd x.1 x.2 = 1

/-- Definitional expansion of `primeThresholdOmega`. -/
theorem primeThresholdOmega_def (n : ℕ) :
    primeThresholdOmega n =
      let B : ℤ := ⌊Real.sqrt (n : ℝ)⌋₊
      let Q : ℤ := (⌈Real.sqrt (n : ℝ)⌉₊ : ℤ) - 1
      ((Finset.Icc (-B) B) ×ˢ (Finset.Icc 1 Q)).filter fun x ↦
        (x.2 : ℝ) < Real.sqrt (n : ℝ) ∧ Int.gcd x.1 x.2 = 1 :=
  rfl

@[simp, grind =]
theorem mem_primeThresholdOmega {n : ℕ} {x : ℤ × ℤ} :
    x ∈ primeThresholdOmega n ↔
      |(x.1 : ℝ)| ≤ Real.sqrt (n : ℝ) ∧ 0 < x.2 ∧ (x.2 : ℝ) < Real.sqrt (n : ℝ) ∧
        Int.gcd x.1 x.2 = 1 := by
  rcases x with ⟨a, q⟩
  rw [primeThresholdOmega_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha_lo, ha_hi⟩, ⟨hq_lo, _⟩⟩, hq_lt, hgcd⟩
    have ha_abs : |(a : ℝ)| ≤ Real.sqrt (n : ℝ) := by
      have ha_nat : a.natAbs ≤ ⌊Real.sqrt (n : ℝ)⌋₊ := by omega
      rw [← natAbs_cast_real a]
      exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp ha_nat
    exact ⟨ha_abs, by omega, hq_lt, hgcd⟩
  · rintro ⟨ha_abs, hq_pos, hq_lt, hgcd⟩
    have ha_nat : a.natAbs ≤ ⌊Real.sqrt (n : ℝ)⌋₊ := by
      refine (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr ?_
      rwa [natAbs_cast_real a]
    have hq_le : q ≤ (⌈Real.sqrt (n : ℝ)⌉₊ : ℤ) - 1 := by
      by_contra hgt
      have hle : (⌈Real.sqrt (n : ℝ)⌉₊ : ℤ) ≤ q := by omega
      lift q to ℕ using hq_pos.le with qn
      have hq_ceil : ⌈Real.sqrt (n : ℝ)⌉₊ ≤ qn := by exact_mod_cast hle
      have hbad : Real.sqrt (n : ℝ) ≤ (qn : ℝ) := Nat.ceil_le.mp hq_ceil
      have hq_lt' : (qn : ℝ) < Real.sqrt (n : ℝ) := by exact_mod_cast hq_lt
      linarith
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hq_le⟩⟩, hq_lt, hgcd⟩

/-- The modular quotient map `T(a, q) = a * q⁻¹` in `ZMod n`. -/
noncomputable def primeThresholdMap (n : ℕ) (x : ℤ × ℤ) : ZMod n :=
  (x.1 : ZMod n) * (x.2 : ZMod n)⁻¹

/-- Definitional expansion of `primeThresholdMap`. -/
theorem primeThresholdMap_def (n : ℕ) (x : ℤ × ℤ) :
    primeThresholdMap n x = (x.1 : ZMod n) * (x.2 : ZMod n)⁻¹ :=
  rfl

@[simp, grind =]
theorem primeThresholdMap_apply (n : ℕ) (x : ℤ × ℤ) :
    primeThresholdMap n x = (x.1 : ZMod n) * (x.2 : ZMod n)⁻¹ :=
  rfl

private lemma isUnit_snd_zmod_of_mem_omega {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    {x : ℤ × ℤ} (hx : x ∈ primeThresholdOmega n) :
    IsUnit (x.2 : ZMod n) := by
  rw [mem_primeThresholdOmega] at hx
  have hq_lt_p : x.2.natAbs < p := by
    have hreal : ((x.2.natAbs : ℕ) : ℝ) < (p : ℝ) := by
      rw [natAbs_cast_real x.2, abs_of_pos (by exact_mod_cast hx.2.1)]
      exact hx.2.2.1.trans_le (sqrt_le_prime_of_prime_or_sq hp hn)
    exact_mod_cast hreal
  have hq_nat_pos : 0 < x.2.natAbs := Int.natAbs_pos.mpr hx.2.1.ne'
  have hcop_p : Nat.Coprime x.2.natAbs p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq_nat_pos hq_lt_p)).symm
  have hcop : Nat.Coprime x.2.natAbs n := by
    rcases hn with hn_eq | hn_eq
    · rw [hn_eq]; exact hcop_p
    · rw [hn_eq]; exact hcop_p.pow_right 2
  exact isUnit_intCast_zmod hcop

/-- For `p` prime and `n ∈ {p, p^2}`, `primeThresholdMap n` maps `primeThresholdOmega n`
surjectively onto `ZMod n`. -/
theorem surjOn_primeThresholdMap {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2) :
    Set.SurjOn (primeThresholdMap n) (primeThresholdOmega n) Set.univ := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  intro y _
  let c : ℤ := (y.val : ℤ)
  obtain ⟨a, q, ha, hq_pos, hq_lt, hcop, hmul⟩ :=
    exists_coprime_zmod_mul_inv_eq hp hn c
  let g : ℕ := Int.gcd a q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (Int.natAbs_pos.mpr hq_pos.ne')
  have hg_pos_r : (0 : ℝ) < ((g : ℤ) : ℝ) := by exact_mod_cast hg_pos
  have hg_ge_one : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  let a' : ℤ := a / (g : ℤ)
  let q' : ℤ := q / (g : ℤ)
  have ha_eq : (g : ℤ) * a' = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a q)
  have hq_eq : (g : ℤ) * q' = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right a q)
  have hq'_pos : 0 < q' :=
    (mul_pos_iff_of_pos_left (by omega : (0 : ℤ) < (g : ℤ))).mp (by linarith)
  have ha'_abs : |(a' : ℝ)| ≤ Real.sqrt (n : ℝ) := by
    have hmul_abs : (g : ℝ) * |(a' : ℝ)| = |(a : ℝ)| := by
      have hcast : ((g : ℤ) * a' : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq
      rw [← hcast, abs_mul, abs_of_pos hg_pos_r]
      norm_cast
    nlinarith [abs_nonneg (a' : ℝ)]
  have hq'_lt : (q' : ℝ) < Real.sqrt (n : ℝ) := by
    have hmul_q : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
    have hq'_pos_r : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_pos
    nlinarith
  have hgcd' : Int.gcd a' q' = 1 := by
    simpa [g, a', q'] using Int.gcd_div_gcd_div_gcd hg_pos
  have hmem : (a', q') ∈ primeThresholdOmega n :=
    mem_primeThresholdOmega.mpr ⟨ha'_abs, hq'_pos, hq'_lt, hgcd'⟩
  have hu_q' : IsUnit (q' : ZMod n) := isUnit_snd_zmod_of_mem_omega hp hn hmem
  have hu_q : IsUnit (q : ZMod n) := isUnit_intCast_zmod hcop
  have hmap_eq : primeThresholdMap n (a', q') = y := by
    rw [primeThresholdMap_apply]
    have hq_cast : (q : ZMod n) = (g : ZMod n) * (q' : ZMod n) := by
      rw [← hq_eq]; push_cast; rfl
    have ha_cast : (a : ZMod n) = (g : ZMod n) * (a' : ZMod n) := by
      rw [← ha_eq]; push_cast; rfl
    have hstep : ((a' : ZMod n) * (q' : ZMod n)⁻¹) * (q : ZMod n) =
        ((a : ZMod n) * (q : ZMod n)⁻¹) * (q : ZMod n) := by
      trans (a : ZMod n) * 1
      · calc ((a' : ZMod n) * (q' : ZMod n)⁻¹) * (q : ZMod n)
            = (a' : ZMod n) * (g : ZMod n) * ((q' : ZMod n)⁻¹ * (q' : ZMod n)) := by
                rw [hq_cast]; ring
          _ = (a : ZMod n) * 1 := by
                rw [mul_comm (q' : ZMod n)⁻¹, ZMod.mul_inv_of_unit _ hu_q', ha_cast]; ring
      · rw [mul_assoc (a : ZMod n), mul_comm (q : ZMod n)⁻¹, ZMod.mul_inv_of_unit _ hu_q]
    rw [hu_q.mul_right_cancel hstep, hmul]
    simp [c]
  exact ⟨(a', q'), Finset.mem_coe.mpr hmem, hmap_eq⟩

/-- Distinct points `(a, q)` and `(b, r)` in `primeThresholdOmega n` have the same image under
`primeThresholdMap n` if and only if `a * r - b * q = n` or `a * r - b * q = -n`. -/
theorem primeThresholdMap_eq_iff_of_ne {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    {x y : ℤ × ℤ} (hx : x ∈ primeThresholdOmega n) (hy : y ∈ primeThresholdOmega n)
    (hxy : x ≠ y) :
    primeThresholdMap n x = primeThresholdMap n y ↔
      x.1 * y.2 - y.1 * x.2 = (n : ℤ) ∨ x.1 * y.2 - y.1 * x.2 = -(n : ℤ) := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  have hux : IsUnit (x.2 : ZMod n) := isUnit_snd_zmod_of_mem_omega hp hn hx
  have huy : IsUnit (y.2 : ZMod n) := isUnit_snd_zmod_of_mem_omega hp hn hy
  rw [mem_primeThresholdOmega] at hx hy
  constructor
  · intro hmap
    rw [primeThresholdMap_apply, primeThresholdMap_apply] at hmap
    have hcross : (x.1 : ZMod n) * (y.2 : ZMod n) = (y.1 : ZMod n) * (x.2 : ZMod n) := by
      calc (x.1 : ZMod n) * (y.2 : ZMod n)
          = ((x.1 : ZMod n) * (x.2 : ZMod n)⁻¹) * (x.2 : ZMod n) * (y.2 : ZMod n) := by
              rw [mul_assoc (x.1 : ZMod n), mul_comm (x.2 : ZMod n)⁻¹,
                ZMod.mul_inv_of_unit _ hux, mul_one]
        _ = ((y.1 : ZMod n) * (y.2 : ZMod n)⁻¹) * (x.2 : ZMod n) * (y.2 : ZMod n) := by
              rw [hmap]
        _ = (y.1 : ZMod n) * ((y.2 : ZMod n)⁻¹ * (y.2 : ZMod n)) * (x.2 : ZMod n) := by ring
        _ = (y.1 : ZMod n) * (x.2 : ZMod n) := by
              rw [mul_comm (y.2 : ZMod n)⁻¹, ZMod.mul_inv_of_unit _ huy, mul_one]
    have hdvd : (n : ℤ) ∣ x.1 * y.2 - y.1 * x.2 := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ?_
      push_cast
      exact sub_eq_zero.mpr hcross
    have hlt_two_n : |((x.1 * y.2 - y.1 * x.2 : ℤ) : ℝ)| < 2 * (n : ℝ) := by
      push_cast
      have hterm1 : |(x.1 : ℝ)| * |(y.2 : ℝ)| < (n : ℝ) := by
        rw [abs_of_pos (by exact_mod_cast hy.2.1 : (0 : ℝ) < (y.2 : ℝ))]
        rcases eq_or_ne x.1 0 with hx0 | hx0
        · simp [hx0, Nat.cast_pos.mpr hn_pos]
        · have hx1_pos : (0 : ℝ) < |(x.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
          calc |(x.1 : ℝ)| * (y.2 : ℝ) < |(x.1 : ℝ)| * Real.sqrt (n : ℝ) :=
                mul_lt_mul_of_pos_left hy.2.2.1 hx1_pos
            _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_right hx.1 (Real.sqrt_nonneg _)
            _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hterm2 : |(y.1 : ℝ)| * |(x.2 : ℝ)| ≤ (n : ℝ) := by
        rw [abs_of_pos (by exact_mod_cast hx.2.1 : (0 : ℝ) < (x.2 : ℝ))]
        calc |(y.1 : ℝ)| * (x.2 : ℝ) ≤ Real.sqrt (n : ℝ) * (x.2 : ℝ) :=
              mul_le_mul_of_nonneg_right hy.1 (by exact_mod_cast hx.2.1.le)
          _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_left hx.2.2.1.le (Real.sqrt_nonneg _)
          _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      linarith [abs_sub ((x.1 : ℝ) * (y.2 : ℝ)) ((y.1 : ℝ) * (x.2 : ℝ)),
        abs_mul (x.1 : ℝ) (y.2 : ℝ), abs_mul (y.1 : ℝ) (x.2 : ℝ)]
    rcases hdvd with ⟨k, hk⟩
    have hk_bound : |k| < 2 := by
      have hk_real : |(k : ℝ)| < 2 := by
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        rw [hk, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hn_pos_r] at hlt_two_n
        nlinarith
      exact_mod_cast hk_real
    have hk_ne_zero : k ≠ 0 := by
      intro hk0
      have hdet0 : x.1 * y.2 = y.1 * x.2 := by linear_combination hk + (n : ℤ) * hk0
      have hx_cop : IsCoprime x.2 x.1 :=
        Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm x.1 x.2 ▸ hx.2.2.2)
      have hy_cop : IsCoprime y.2 y.1 :=
        Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_comm y.1 y.2 ▸ hy.2.2.2)
      have hq_eq : x.2 = y.2 := Int.dvd_antisymm hx.2.1.le hy.2.1.le
        (hx_cop.dvd_of_dvd_mul_left ⟨y.1, by linarith⟩)
        (hy_cop.dvd_of_dvd_mul_left ⟨x.1, by linarith⟩)
      have ha_eq : x.1 = y.1 := by
        have hmul : (x.1 - y.1) * x.2 = 0 := by
          rw [hq_eq] at hdet0 ⊢; linear_combination hdet0
        rcases mul_eq_zero.mp hmul with hsub | hq0
        · linarith
        · omega
      exact hxy (Prod.ext ha_eq hq_eq)
    rw [abs_lt] at hk_bound
    rcases (by omega : k = 1 ∨ k = -1) with rfl | rfl
    · left; linarith
    · right; linarith
  · intro hdet
    have hcross : (x.1 : ZMod n) * (y.2 : ZMod n) = (y.1 : ZMod n) * (x.2 : ZMod n) := by
      rcases hdet with hpos | hneg
      · have hcast : ((x.1 * y.2 - y.1 * x.2 : ℤ) : ZMod n) = ((n : ℤ) : ZMod n) :=
          congrArg Int.cast hpos
        push_cast at hcast; rw [ZMod.natCast_self] at hcast; exact sub_eq_zero.mp hcast
      · have hcast : ((x.1 * y.2 - y.1 * x.2 : ℤ) : ZMod n) = ((-(n : ℤ) : ℤ) : ZMod n) :=
          congrArg Int.cast hneg
        push_cast at hcast; rw [ZMod.natCast_self, neg_zero] at hcast; exact sub_eq_zero.mp hcast
    rw [primeThresholdMap_apply, primeThresholdMap_apply]
    calc (x.1 : ZMod n) * (x.2 : ZMod n)⁻¹
        = ((x.1 : ZMod n) * (y.2 : ZMod n)) * ((x.2 : ZMod n)⁻¹ * (y.2 : ZMod n)⁻¹) := by
            rw [mul_comm (x.2 : ZMod n)⁻¹, ← mul_assoc, mul_assoc (x.1 : ZMod n),
              ZMod.mul_inv_of_unit _ huy, mul_one]
      _ = ((y.1 : ZMod n) * (x.2 : ZMod n)) * ((x.2 : ZMod n)⁻¹ * (y.2 : ZMod n)⁻¹) := by
            rw [hcross]
      _ = (y.1 : ZMod n) * ((x.2 : ZMod n) * (x.2 : ZMod n)⁻¹) * (y.2 : ZMod n)⁻¹ := by ring
      _ = (y.1 : ZMod n) * (y.2 : ZMod n)⁻¹ := by rw [ZMod.mul_inv_of_unit _ hux, mul_one]

private lemma not_det_eq_n_of_add_lt_sqrt {n : ℕ} {x y : ℤ × ℤ}
    (hx : x ∈ primeThresholdOmega n) (hy : y ∈ primeThresholdOmega n)
    (hsum : (x.2 : ℝ) + (y.2 : ℝ) < Real.sqrt (n : ℝ)) :
    |x.1 * y.2 - y.1 * x.2| ≠ (n : ℤ) := by
  rw [mem_primeThresholdOmega] at hx hy
  intro heq
  have hreal : |((x.1 * y.2 - y.1 * x.2 : ℤ) : ℝ)| = (n : ℝ) := by exact_mod_cast heq
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
    have hx2_pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hx.2.1
    linarith [hx.2.2.1]
  have hlt : |((x.1 * y.2 - y.1 * x.2 : ℤ) : ℝ)| < (n : ℝ) := by
    push_cast
    calc |(x.1 : ℝ) * (y.2 : ℝ) - (y.1 : ℝ) * (x.2 : ℝ)|
        ≤ |(x.1 : ℝ) * (y.2 : ℝ)| + |(y.1 : ℝ) * (x.2 : ℝ)| := abs_sub _ _
      _ = |(x.1 : ℝ)| * (y.2 : ℝ) + |(y.1 : ℝ)| * (x.2 : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hy.2.1 : (0 : ℝ) < (y.2 : ℝ)),
              abs_of_pos (by exact_mod_cast hx.2.1 : (0 : ℝ) < (x.2 : ℝ))]
      _ ≤ Real.sqrt (n : ℝ) * (y.2 : ℝ) + Real.sqrt (n : ℝ) * (x.2 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hx.1 (by exact_mod_cast hy.2.1.le))
              (mul_le_mul_of_nonneg_right hy.1 (by exact_mod_cast hx.2.1.le))
      _ = Real.sqrt (n : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ)) := by ring
      _ < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_left hsum hsqrt_pos
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  linarith

private lemma no_three_distinct_in_fiber {p n : ℕ} (hp : p.Prime) (hn : n = p ∨ n = p ^ 2)
    {x y z : ℤ × ℤ} (hx : x ∈ primeThresholdOmega n) (hy : y ∈ primeThresholdOmega n)
    (hz : z ∈ primeThresholdOmega n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmxy : primeThresholdMap n x = primeThresholdMap n y)
    (hmxz : primeThresholdMap n x = primeThresholdMap n z) : False := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have h1 := (primeThresholdMap_eq_iff_of_ne hp hn hx hy hxy).mp hmxy
  have h2 := (primeThresholdMap_eq_iff_of_ne hp hn hx hz hxz).mp hmxz
  have h3 := (primeThresholdMap_eq_iff_of_ne hp hn hy hz hyz).mp (hmxy.symm.trans hmxz)
  obtain ⟨_, hx_pos, hx_lt, _⟩ := mem_primeThresholdOmega.mp hx
  obtain ⟨_, hy_pos, hy_lt, _⟩ := mem_primeThresholdOmega.mp hy
  obtain ⟨_, hz_pos, hz_lt, _⟩ := mem_primeThresholdOmega.mp hz
  have hex : ∀ {u v : ℤ × ℤ},
      u.1 * v.2 - v.1 * u.2 = (n : ℤ) ∨ u.1 * v.2 - v.1 * u.2 = -(n : ℤ) →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ u.1 * v.2 - v.1 * u.2 = s * (n : ℤ) := by
    rintro u v (hp' | hn')
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨s₁, hs₁, heq₁⟩ := hex h1
  obtain ⟨s₂, hs₂, heq₂⟩ := hex h2
  obtain ⟨s₃, hs₃, heq₃⟩ := hex h3
  have hplucker :
      (x.1 * y.2 - y.1 * x.2) * z.2 - (x.1 * z.2 - z.1 * x.2) * y.2 +
        (y.1 * z.2 - z.1 * y.2) * x.2 = 0 := by ring
  rw [heq₁, heq₂, heq₃] at hplucker
  have hlin : (n : ℤ) * (s₁ * z.2 - s₂ * y.2 + s₃ * x.2) = 0 := by linarith
  have hsum0 : s₁ * z.2 - s₂ * y.2 + s₃ * x.2 = 0 := by
    rcases mul_eq_zero.mp hlin with hn0 | h0
    · omega
    · exact h0
  have hcontra : ∀ {u v w : ℤ × ℤ} {su : ℤ},
      u ∈ primeThresholdOmega n → v ∈ primeThresholdOmega n →
      (w.2 : ℝ) < Real.sqrt (n : ℝ) →
      u.1 * v.2 - v.1 * u.2 = su * (n : ℤ) → (su = 1 ∨ su = -1) →
      u.2 + v.2 = w.2 → False := by
    intro u v w su hu hv hw_lt heq hsu hsum
    have hlt : (u.2 : ℝ) + (v.2 : ℝ) < Real.sqrt (n : ℝ) := by
      have hcast : (u.2 : ℝ) + (v.2 : ℝ) = (w.2 : ℝ) := by exact_mod_cast hsum
      linarith
    refine not_det_eq_n_of_add_lt_sqrt hu hv hlt ?_
    rw [heq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (n : ℤ))]
    rcases hsu with rfl | rfl <;> simp
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
    ring_nf at hsum0
  · exact hcontra hx hz hy_lt heq₂ (Or.inl rfl) (by omega)
  · exact hcontra hx hy hz_lt heq₁ (Or.inl rfl) (by omega)
  · omega
  · exact hcontra hy hz hx_lt heq₃ (Or.inr rfl) (by omega)
  · exact hcontra hy hz hx_lt heq₃ (Or.inl rfl) (by omega)
  · omega
  · exact hcontra hx hy hz_lt heq₁ (Or.inr rfl) (by omega)
  · exact hcontra hx hz hy_lt heq₂ (Or.inr rfl) (by omega)

/-- Every fiber of `primeThresholdMap n` over `ZMod n` has cardinality `1` or `2`. -/
theorem card_fiber_primeThresholdMap_mem_pair {p n : ℕ} (hp : p.Prime)
    (hn : n = p ∨ n = p ^ 2) (c : ZMod n) :
    ((primeThresholdOmega n).filter fun x ↦ primeThresholdMap n x = c).card ∈ ({1, 2} : Set ℕ) := by
  let fib := (primeThresholdOmega n).filter fun x ↦ primeThresholdMap n x = c
  have hnonempty : fib.Nonempty := by
    obtain ⟨x, hx, hmap⟩ := surjOn_primeThresholdMap hp hn (Set.mem_univ c)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, hmap⟩⟩
  have hle_two : fib.card ≤ 2 := by
    by_contra hgt
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < fib.card)
    have hcard_erase1 : 2 ≤ (fib.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy_er⟩ := Finset.card_pos.mp (by omega : 0 < (fib.erase x).card)
    have hcard_erase2 : 1 ≤ ((fib.erase x).erase y).card := by
      rw [Finset.card_erase_of_mem hy_er]; omega
    obtain ⟨z, hz_er2⟩ := Finset.card_pos.mp hcard_erase2
    have hz_er1 : z ∈ fib.erase x := Finset.mem_of_mem_erase hz_er2
    rcases Finset.mem_filter.mp hx with ⟨hxO, hmx⟩
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hy_er) with ⟨hyO, hmy⟩
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hz_er1) with ⟨hzO, hmz⟩
    exact no_three_distinct_in_fiber hp hn hxO hyO hzO
      (Finset.ne_of_mem_erase hy_er).symm (Finset.ne_of_mem_erase hz_er1).symm
      (Finset.ne_of_mem_erase hz_er2).symm (hmx.trans hmy.symm) (hmx.trans hmz.symm)
  have hge1 : 1 ≤ fib.card := Finset.card_pos.mpr hnonempty
  dsimp only [fib] at hge1 hle_two
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Cardinality identity `n = |Ω| - #{((a, q), (b, r)) ∈ Ω × Ω : a * r - b * q = n}`. -/
theorem card_primeThresholdOmega_sub_detPairs {p n : ℕ} (hp : p.Prime)
    (hn : n = p ∨ n = p ^ 2) :
    (n : ℤ) =
      (primeThresholdOmega n).card -
        ((primeThresholdOmega n ×ˢ primeThresholdOmega n).filter fun q ↦
          q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card := by
  have hn2 : 2 ≤ n := two_le_of_prime_or_sq hp hn
  have hn_pos : 0 < n := by omega
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  let Ω := primeThresholdOmega n
  let T := primeThresholdMap n
  let detPairs :=
    (Ω ×ˢ Ω).filter fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)
  have hω_part : Ω.card = ∑ c : ZMod n, (Ω.filter fun x ↦ T x = c).card := by
    simpa [Ω, T] using Finset.card_eq_sum_card_fiberwise (f := T) (s := Ω) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  have hdet_part :
      detPairs.card =
        ∑ c : ZMod n,
          (((Ω.filter fun x ↦ T x = c) ×ˢ (Ω.filter fun x ↦ T x = c)).filter fun q ↦
            q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card := by
    have hfib_eq :
        detPairs.card = ∑ c : ZMod n, (detPairs.filter fun q ↦ T q.1 = c).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ T q.1)
        (s := detPairs) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    ext q
    simp only [detPairs, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hq1, hq2⟩, hdet⟩, hTc⟩
      have hne : q.1 ≠ q.2 := by intro heq; rw [heq] at hdet; ring_nf at hdet; omega
      have hT_eq : T q.1 = T q.2 :=
        (primeThresholdMap_eq_iff_of_ne hp hn hq1 hq2 hne).mpr (Or.inl (by linarith))
      exact ⟨⟨⟨hq1, hTc⟩, ⟨hq2, hT_eq.symm.trans hTc⟩⟩, hdet⟩
    · rintro ⟨⟨⟨hq1, hTc⟩, ⟨hq2, _⟩⟩, hdet⟩
      exact ⟨⟨⟨hq1, hq2⟩, hdet⟩, hTc⟩
  have hpointwise :
      ∀ c : ZMod n,
        (Ω.filter fun x ↦ T x = c).card =
          1 +
            (((Ω.filter fun x ↦ T x = c) ×ˢ (Ω.filter fun x ↦ T x = c)).filter fun q ↦
              q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card := by
    intro c
    set fib := Ω.filter fun x ↦ T x = c
    have hmem := card_fiber_primeThresholdMap_mem_pair hp hn c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · obtain ⟨x, hfib_eq⟩ := Finset.card_eq_one.mp h1
      change fib = {x} at hfib_eq
      have hempty :
          ((fib ×ˢ fib).filter fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)) = ∅ := by
        ext q
        simp only [hfib_eq, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hq1, hq2⟩ hdet
        rw [hq1, hq2] at hdet; ring_nf at hdet; omega
      rw [h1, hempty, Finset.card_empty]
    · obtain ⟨x, y, hxy, hfib_eq⟩ := Finset.card_eq_two.mp h2
      change fib = {x, y} at hfib_eq
      rcases Finset.mem_filter.mp (by simp [hfib_eq] : x ∈ fib) with ⟨hxO, hTx⟩
      rcases Finset.mem_filter.mp (by simp [hfib_eq] : y ∈ fib) with ⟨hyO, hTy⟩
      have hdet_cases := (primeThresholdMap_eq_iff_of_ne hp hn hxO hyO hxy).mp (hTx.trans hTy.symm)
      have hcard_one :
          ((fib ×ˢ fib).filter fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card = 1 := by
        have hpair : ∀ u v : ℤ × ℤ, fib = {u, v} → u.1 * v.2 - u.2 * v.1 = (n : ℤ) →
            ((fib ×ˢ fib).filter fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = (n : ℤ)).card = 1 := by
          intro u v huv huv_det
          refine Finset.card_eq_one.mpr ⟨(u, v), ?_⟩
          ext q
          simp only [huv, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, hdet⟩
            rcases hq1 with hq1 | hq1 <;> rcases hq2 with hq2 | hq2
            · rw [hq1, hq2] at hdet; ring_nf at hdet; omega
            · exact Prod.ext hq1 hq2
            · rw [hq1, hq2] at hdet; linarith
            · rw [hq1, hq2] at hdet; ring_nf at hdet; omega
          · rintro rfl; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, huv_det⟩
        rcases hdet_cases with hpos | hneg
        · exact hpair x y hfib_eq (by linarith)
        · exact hpair y x (by rw [hfib_eq, Finset.pair_comm]) (by linarith)
      rw [h2, hcard_one]
  have hsum_eq : Ω.card = n + detPairs.card := by
    rw [hω_part, hdet_part, Finset.sum_congr rfl fun c _ ↦ hpointwise c, Finset.sum_add_distrib]
    simp [ZMod.card]
  have hcast : (Ω.card : ℤ) = (n : ℤ) + (detPairs.card : ℤ) := by exact_mod_cast hsum_eq
  linarith

end OmegaAndQuotient

end Papers.arxiv_2509_16890
