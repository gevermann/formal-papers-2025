module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19991.Defs

import PaperLib.NumberTheory.QSeries.Lebesgue
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2505_19991.EtaLevel10
import Papers.arxiv_2505_19991.ModTwoPowers

/-!
# Applications of Theorem 1 via Euler's Pentagonal Number Theorem

Formalization of Section 7.1 (`Corollary 9`--`Corollary 12`) of Tewodros Amdeberhan and
Mircea Merca, *From crank to congruences* (`arXiv:2505.19991v1`), proved in Lean with standard
Lean axioms:

1. **Corollary 9 (a)--(c)**: exact modulo-$2$ characterizations for
   $\sum_{k \in \mathbb{Z}} C(5n + 4 - 5\omega_k)$ (`cor1_a`) and
   $\sum_{k \in \mathbb{Z}} C(5n + 4 - 25\omega_k)$ (`cor1_b`, `cor1_c`).
2. **Corollary 10 (a)--(e)**: vanishing congruences modulo $2$ and $25$ (`cor2_a`, `cor2_b`,
   `cor2_c`, `cor2_c_mod25`, `cor2_d`, `cor2_d_mod25`, `cor2_e`, `cor2_e_mod25`).
3. **Corollary 11 (a)--(d) and repair**: exact modulo-$2$ characterizations for weighted sums of
   $a(n)$ (`cor3_a`, `cor3_c`, `cor3_d`), with disproof (`cor3_b_literal_false`) and sharp
   repair (`cor3_b_repaired`) for `Corollary 11 (b)`.
4. **Corollary 12 (a)--(d) and repairs**: modulo-$2$, modulo-$3$, and modulo-$6$ vanishing of
   alternating sums of $a(n)$ (`cor4_a`, `cor4_a_int`), with disproofs of the sign-omitted print
   statements (`cor4_b_literal_false`, `cor4_c_literal_false`, `cor4_d_literal_false`) and
   repaired signed statements (`cor4_b_repaired`, `cor4_c_repaired`, `cor4_d_repaired`).

## Main declarations

* `Papers.arxiv_2505_19991.cor1_a`, `cor1_b`, `cor1_c`.
* `Papers.arxiv_2505_19991.cor2_a`, `cor2_b`, `cor2_c`, `cor2_c_mod25`, `cor2_d`,
  `cor2_d_mod25`, `cor2_e`, `cor2_e_mod25`.
* `Papers.arxiv_2505_19991.cor3_a`, `cor3_b_literal_false`, `cor3_b_repaired`, `cor3_c`, `cor3_d`.
* `Papers.arxiv_2505_19991.cor4_a`, `cor4_a_int`, `cor4_b_literal_false`, `cor4_b_repaired`,
  `cor4_c_literal_false`, `cor4_c_repaired`, `cor4_d_literal_false`, `cor4_d_repaired`.

## Source correspondence

* `main.tex` (`arXiv:2505.19991v1`), Section 7.1 (lines 628--763):
  `Corollary 9` (`\label{Cor1}`, lines 639--645), `Corollary 10` (`\label{Cor2}`,
  lines 649--657), `Corollary 11` (`\label{Cor3}`, lines 686--693), and `Corollary 12`
  (`\label{Cor4}`, lines 698--705).

## Formalization notes

* `Corollary 11 (b)` (`main.tex` line 689): disproved (`cor3_b_literal_false`) and repaired to
  $\equiv 1 \pmod 2 \iff 2n + 1 \in \{\Delta_j\}$ (`cor3_b_repaired`).
* `Corollary 12 (b)--(d)` (`main.tex` lines 701--703): disproved without alternating signs
  (`cor4_b_literal_false`, `cor4_c_literal_false`, `cor4_d_literal_false`) and repaired with
  $(-1)^k$ (`cor4_b_repaired`, `cor4_c_repaired`, `cor4_d_repaired`).
-/

public section

namespace Papers.arxiv_2505_19991

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Part 0: Private Algebraic & Coefficient Bridges -/

private noncomputable def crank5Div5Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((crankParityDiff (5 * n + 4) / 5 : ℤ) : R)

private lemma coeff_crank5Div5Series (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (crank5Div5Series R) = ((crankParityDiff (5 * n + 4) / 5 : ℤ) : R) :=
  PowerSeries.coeff_mk n _

private lemma map_crank5Div5Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (crank5Div5Series R) = crank5Div5Series S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_crank5Div5Series, coeff_crank5Div5Series, map_intCast]

private lemma dissect_five_four_crankParitySeries_int :
    PowerSeries.dissect 5 4 (crankParitySeries ℤ) *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 4 =
      5 * (PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2) := by
  have hcore := dissect_five_four_crank_core ℤ
  have hcrank := congrArg (PowerSeries.dissect 5 4) (crankParitySeries_eq ℤ)
  have h2X : PowerSeries.dissect 5 4 (2 * (PowerSeries.X : ℤ⟦X⟧)) = 0 := by
    ext m; rw [PowerSeries.coeff_dissect, map_zero,
      show (2 * (PowerSeries.X : ℤ⟦X⟧)) = PowerSeries.C (2 : ℤ) * PowerSeries.X by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero]
  rw [PowerSeries.dissect_add, h2X, zero_add, qPochInf_def] at hcrank
  rwa [← hcrank] at hcore

private lemma five_dvd_crankParityDiff_five_mul_add_four (n : ℕ) :
    (5 : ℤ) ∣ crankParityDiff (5 * n + 4) := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod 5)))
    dissect_five_four_crankParitySeries_int
  have h5z : (5 : (ZMod 5)⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 5)), show (5 : ZMod 5) = 0 from rfl, map_zero]
  rw [map_mul, map_pow, ← PowerSeries.dissect_map, map_crankParitySeries,
    PowerSeries.map_expand, PowerSeries.map_pentagonalSeries, map_mul, map_ofNat, h5z,
    zero_mul] at hmap
  have hu := (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (m := 2) (by decide)).pow 4
  have hc0 := congrArg (PowerSeries.coeff n) (hu.mul_left_eq_zero.mp hmap)
  rw [PowerSeries.coeff_dissect, coeff_crankParitySeries, map_zero] at hc0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (crankParityDiff (5 * n + 4)) 5).mp hc0

private lemma five_mul_crank5Div5Series_int :
    (5 : ℤ⟦X⟧) * crank5Div5Series ℤ = PowerSeries.dissect 5 4 (crankParitySeries ℤ) := by
  ext n; rw [show (5 : ℤ⟦X⟧) = PowerSeries.C (5 : ℤ) by simp, PowerSeries.coeff_C_mul,
    coeff_crank5Div5Series, PowerSeries.coeff_dissect, coeff_crankParitySeries]
  exact Int.mul_ediv_cancel' (five_dvd_crankParityDiff_five_mul_add_four n)

private lemma crank5Div5Series_mul_expand_two_pow_four (R : Type*) [CommRing R] :
    crank5Div5Series R * PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries R) ^ 4 =
      PowerSeries.pentagonalSeries R ^ 2 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries R) ^ 2 := by
  have hz : crank5Div5Series ℤ *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 4 =
      PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries ℤ) ^ 2 := by
    have hcore := dissect_five_four_crankParitySeries_int
    rw [← five_mul_crank5Div5Series_int, mul_assoc] at hcore
    ext n; have hn := congrArg (PowerSeries.coeff n) hcore
    rw [show (5 : ℤ⟦X⟧) = PowerSeries.C (5 : ℤ) by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul] at hn
    exact mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) hn
  simpa only [map_mul, map_pow, map_crank5Div5Series, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries] using congrArg (PowerSeries.map (Int.castRingHom R)) hz

private lemma nat_lt_pentagonal {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) : n < pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk; nlinarith
  · rw [abs_of_neg h0] at hk; nlinarith

private lemma coeff_mul_expand_pentagonalSeries {R : Type*} [CommRing R]
    {c : ℕ} (hc : c ≠ 0) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.expand c hc (PowerSeries.pentagonalSeries R)) =
      ∑ᶠ k : ℤ, ((k.negOnePow : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - (c : ℤ) * omegaInt k) := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  have hsum : HasSum (fun k : ℤ ↦ ((k.negOnePow : ℤ) : R) •
      (PowerSeries.X : R⟦X⟧) ^ (c * pentagonal k))
      (PowerSeries.expand c hc (PowerSeries.pentagonalSeries R)) :=
    (PowerSeries.hasSum_expand
      (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R) c hc).congr_fun fun k ↦ by
        simp [Algebra.smul_def, PowerSeries.algebraMap_eq, PowerSeries.expand_X, ← pow_mul]
  rw [← hsum.tsum_eq]
  have hB : ∀ k : ℤ, (n : ℤ) < |k| → n < c * pentagonal k := fun k hk ↦ by
    have hlt := nat_lt_pentagonal hk; have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc; nlinarith
  simpa only [Nat.cast_mul, omegaInt_eq_natCast_pentagonal] using
    PowerSeries.coeff_mul_tsum_int f hsum.summable (B := n) hB

private lemma finsum_mul_sub_omegaInt_eq_sum_Icc {R : Type*} [NonUnitalNonAssocSemiring R]
    (w f : ℤ → R) (hf : ∀ z < 0, f z = 0) {c : ℕ} (hc : c ≠ 0) (m : ℕ) :
    (∑ᶠ k : ℤ, w k * f ((m : ℤ) - (c : ℤ) * omegaInt k)) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), w k * f ((m : ℤ) - (c : ℤ) * omegaInt k) := by
  refine Int.finsum_eq_sum_Icc_symm fun k hk ↦ ?_
  have hlt := nat_lt_pentagonal hk; have hc1 : 1 ≤ (c : ℤ) := by omega
  rw [hf _ (by rw [omegaInt_eq_natCast_pentagonal]; nlinarith), mul_zero]

private lemma coeff_expand_pentagonal_sum_Icc {R : Type*} [CommRing R]
    {c : ℕ} (hc : c ≠ 0) (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.expand c hc (PowerSeries.pentagonalSeries R)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((k.negOnePow : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - (c : ℤ) * omegaInt k) := by
  rw [coeff_mul_expand_pentagonalSeries hc f n]
  exact finsum_mul_sub_omegaInt_eq_sum_Icc _ _ (fun _ hz ↦ Int.extendZero_of_neg _ hz) hc n

private lemma five_mul_extendZero_crank5Div5 (m : ℤ) :
    5 * Int.extendZero (fun j ↦ PowerSeries.coeff j (crank5Div5Series ℤ)) m =
      crankDiff (5 * m + 4) := by
  by_cases hm : 0 ≤ m
  · rw [Int.extendZero_of_nonneg _ hm, coeff_crank5Div5Series, Int.cast_id,
      crankDiff_of_nonneg (by omega), show (5 * m + 4).toNat = 5 * m.toNat + 4 by omega,
      Int.mul_ediv_cancel' (five_dvd_crankParityDiff_five_mul_add_four _)]
  · rw [Int.extendZero_of_neg _ (not_le.mp hm), mul_zero, crankDiff_of_neg (by omega)]

private lemma crankDiff_finsum_eq_five_mul_coeff {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
        crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * omegaInt k)) =
      5 * PowerSeries.coeff n
        (crank5Div5Series ℤ * PowerSeries.expand c hc (PowerSeries.pentagonalSeries ℤ)) := by
  simp_rw [show ∀ k : ℤ, 5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * omegaInt k =
    5 * ((n : ℤ) - (c : ℤ) * omegaInt k) + 4 from fun _ ↦ by ring]
  rw [finsum_mul_sub_omegaInt_eq_sum_Icc (fun k ↦ (k.negOnePow : ℤ))
      (fun z ↦ crankDiff (5 * z + 4)) (fun _ hz ↦ crankDiff_of_neg (by omega)) hc n,
    coeff_expand_pentagonal_sum_Icc hc (crank5Div5Series ℤ) n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_id, mul_left_comm,
    five_mul_extendZero_crank5Div5]

private lemma negOnePow_cast_zmod_two (k : ℤ) : ((k.negOnePow : ℤ) : ZMod 2) = 1 := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even _ hk]; rfl
  · rw [Int.negOnePow_odd _ hk]; decide

private lemma crankDiff_finsum_zmod_two {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    ((∑ᶠ k : ℤ, crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * omegaInt k) : ℤ) : ZMod 2) =
      PowerSeries.coeff n (crank5Div5Series (ZMod 2) *
        PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 2))) := by
  simp_rw [show ∀ k : ℤ, 5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * omegaInt k =
    5 * ((n : ℤ) - (c : ℤ) * omegaInt k) + 4 from fun _ ↦ by ring]
  have h1 : (∑ᶠ k : ℤ, crankDiff (5 * ((n : ℤ) - (c : ℤ) * omegaInt k) + 4)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        crankDiff (5 * ((n : ℤ) - (c : ℤ) * omegaInt k) + 4) := by
    simpa only [one_mul] using finsum_mul_sub_omegaInt_eq_sum_Icc (fun _ ↦ 1)
      (fun z ↦ crankDiff (5 * z + 4)) (fun _ hz ↦ crankDiff_of_neg (by omega)) hc n
  rw [h1, Int.cast_sum, coeff_expand_pentagonal_sum_Icc hc (crank5Div5Series (ZMod 2)) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [negOnePow_cast_zmod_two, one_mul]
  have hc5 := congrArg (Int.cast (R := ZMod 2))
    (five_mul_extendZero_crank5Div5 ((n : ℤ) - (c : ℤ) * omegaInt k))
  rw [Int.cast_mul, show ((5 : ℤ) : ZMod 2) = 1 by decide, one_mul] at hc5; rw [← hc5]
  by_cases hm : 0 ≤ (n : ℤ) - (c : ℤ) * omegaInt k
  · rw [Int.extendZero_of_nonneg _ hm, Int.extendZero_of_nonneg _ hm,
      coeff_crank5Div5Series, coeff_crank5Div5Series, Int.cast_id]
  · rw [Int.extendZero_of_neg _ (not_le.mp hm), Int.extendZero_of_neg _ (not_le.mp hm),
      Int.cast_zero]

private lemma crankDiff_signed_finsum_div5_zmod_five {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    ((∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
        crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * omegaInt k)) / 5 : ℤ) ≡
      0 [ZMOD 5] ↔
        PowerSeries.coeff n (crank5Div5Series (ZMod 5) *
          PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 5))) = 0 := by
  rw [crankDiff_finsum_eq_five_mul_coeff hc n, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 5))
        (crank5Div5Series ℤ * PowerSeries.expand c hc (PowerSeries.pentagonalSeries ℤ)) =
      crank5Div5Series (ZMod 5) *
        PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 5)) := by
    rw [map_mul, map_crank5Div5Series, PowerSeries.map_expand, PowerSeries.map_pentagonalSeries]
  rw [← hmap, PowerSeries.coeff_map, Int.coe_castRingHom,
    Int.modEq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

private lemma zmod_two_modEq_one_iff (z : ℤ) : z ≡ 1 [ZMOD 2] ↔ (z : ZMod 2) = 1 := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.intCast_eq_intCast_iff]; rfl

private lemma zmod_two_modEq_zero_iff (z : ℤ) : z ≡ 0 [ZMOD 2] ↔ (z : ZMod 2) = 0 := by
  rw [show (0 : ZMod 2) = ((0 : ℤ) : ZMod 2) by rfl, ZMod.intCast_eq_intCast_iff]; rfl

private lemma zmod_three_modEq_zero_iff (z : ℤ) : z ≡ 0 [ZMOD 3] ↔ (z : ZMod 3) = 0 := by
  rw [show (0 : ZMod 3) = ((0 : ℤ) : ZMod 3) by rfl, ZMod.intCast_eq_intCast_iff]; rfl

private lemma constantCoeff_expand_pentagonalSeries (R : Type*) [CommRing R]
    (k : ℕ) (hk : k ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)) = 1 := by
  rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]

private lemma expand_invOfUnit {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.expand p hp (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.expand p hp f) 1 := by
  have hu : IsUnit (PowerSeries.expand p hp f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_expand, hf]
    exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [← map_mul, PowerSeries.mul_invOfUnit _ 1 hf, map_one,
    PowerSeries.mul_invOfUnit _ 1 (by rw [PowerSeries.constantCoeff_expand, hf]; rfl)]

private lemma dissect_X_pow_mul_expand {R : Type*} [CommRing R] {m r s : ℕ} (hm : m ≠ 0)
    (hr : r < m) (hs : s < m) (g : R⟦X⟧) :
    PowerSeries.dissect m r (PowerSeries.X ^ s * PowerSeries.expand m hm g) =
      if r = s then g else 0 := by
  split_ifs with hrs
  · subst hrs; rw [PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero]
  · ext n; rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · refine PowerSeries.coeff_expand_of_not_dvd m hm g fun ⟨k, hk⟩ ↦ hrs ?_
      have h3 : (m * k + s) % m = s := by
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
      have h4 : (m * n + r) % m = r := by
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      rw [← hk, Nat.sub_add_cancel hle] at h3
      exact h4.symm.trans h3
    · rfl

private lemma coeff_pentagonalSeries_zmod_two_eq_one_iff (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.pentagonalSeries (ZMod 2)) = 1 ↔ m ∈ Set.range omegaNat := by
  rw [range_omegaNat_eq_range_pentagonal]
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, negOnePow_cast_zmod_two]
    exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ hm]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hm⟩

private lemma coeff_jacobiCubeSeries_zmod_two_eq_one_iff (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.jacobiCubeSeries (ZMod 2)) = 1 ↔
      m ∈ Set.range triangularNat := by
  by_cases hm : m ∈ Set.range triangularNat
  · obtain ⟨k, rfl⟩ := hm
    rw [triangularNat_def, PowerSeries.coeff_jacobiCubeSeries_tri,
      show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul,
      show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩
  · rw [PowerSeries.coeff_jacobiCubeSeries_eq_zero _ fun k hk ↦ hm ⟨k, hk⟩]
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hm⟩

private lemma coeff_expand_zmod_two_eq_one_iff {c : ℕ} (hc : c ≠ 0) (G : (ZMod 2)⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.expand c hc G) = 1 ↔
      ∃ r : ℕ, m = c * r ∧ PowerSeries.coeff r G = 1 := by
  by_cases hd : c ∣ m
  · obtain ⟨r, rfl⟩ := hd; rw [PowerSeries.coeff_expand_mul]
    refine ⟨fun h ↦ ⟨r, rfl, h⟩, fun ⟨r', hr', h⟩ ↦ ?_⟩
    obtain rfl := Nat.mul_left_cancel (Nat.pos_of_ne_zero hc) hr'; exact h
  · rw [PowerSeries.coeff_expand_of_not_dvd c hc G hd]
    exact ⟨fun h ↦ absurd h (by decide), fun ⟨r, hr, _⟩ ↦ absurd ⟨r, hr⟩ hd⟩

private lemma expand_two_mul_zmod_two {c : ℕ} (hc : c ≠ 0) :
    PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 2)) ^ 2 =
      PowerSeries.expand (2 * c) (mul_ne_zero (by decide) hc)
        (PowerSeries.pentagonalSeries (ZMod 2)) := by
  have h := (expand_two_zmod_two
    (PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 2)))).symm
  rwa [expand_expand_eq] at h

private lemma eta_identity_level_ten_zmod_two :
    PowerSeries.pentagonalSeries (ZMod 2) *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) =
      PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) ^ 3 +
        PowerSeries.X *
          PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
          PowerSeries.expand 20 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 2)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₅ := PowerSeries.expand 5 (by decide) f₁
  set f₁₀ := PowerSeries.expand 10 (by decide) f₁
  set f₂₀ := PowerSeries.expand 20 (by decide) f₁
  have hη := eta_identity_level_ten (ZMod 2)
  have hf₂ : f₁ ^ 2 = f₂ := (expand_two_zmod_two f₁).symm
  have hf₁₀ : f₅ ^ 2 = f₁₀ := expand_two_mul_zmod_two (by decide)
  have hf₂₀ : f₁₀ ^ 2 = f₂₀ := expand_two_mul_zmod_two (by decide)
  have hsub : ∀ A B : (ZMod 2)⟦X⟧, A - B = A + B := fun A B ↦ by
    ext k; simp only [map_sub, map_add]; exact (by decide : ∀ a b : ZMod 2, a - b = a + b) _ _
  change f₂ ^ 4 * f₅ ^ 2 * f₁₀ - PowerSeries.X * f₁ ^ 2 * f₁₀ ^ 5 = f₁ * f₂ * f₅ ^ 5 at hη
  rw [hsub, hf₁₀, hf₂, show f₁₀ ^ 5 = f₁₀ ^ 2 * f₁₀ * f₁₀ ^ 2 by ring, hf₂₀,
    show f₅ ^ 5 = f₅ * (f₅ ^ 2) ^ 2 by ring, hf₁₀] at hη
  have hu := (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (m := 2) (by decide)).mul
    ((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (m := 10) (by decide)).pow 2)
  refine hu.mul_right_cancel ?_
  calc (f₁ * f₅) * (f₂ * f₁₀ ^ 2) = f₁ * f₂ * (f₅ * f₁₀ ^ 2) := by ring
    _ = f₂ ^ 4 * f₁₀ * f₁₀ + PowerSeries.X * f₂ * (f₂₀ * f₁₀ * f₂₀) := hη.symm
    _ = (f₂ ^ 3 + PowerSeries.X * f₁₀ * f₂₀) * (f₂ * f₁₀ ^ 2) := by rw [← hf₂₀]; ring

private lemma crank5Div5_mul_f5_mul_expand2_f4_zmod_two :
    (crank5Div5Series (ZMod 2) *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 2))) *
        PowerSeries.expand 2 (by decide)
          (PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries (ZMod 2))) =
      PowerSeries.expand 2 (by decide)
        (PowerSeries.pentagonalSeries (ZMod 2) *
          PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
          PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries (ZMod 2))) := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 2)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₄ := PowerSeries.expand 4 (by decide) f₁
  set f₅ := PowerSeries.expand 5 (by decide) f₁
  set f₁₀ := PowerSeries.expand 10 (by decide) f₁
  set f₂₀ := PowerSeries.expand 20 (by decide) f₁
  have h2pow4 : f₂ ^ 4 = PowerSeries.expand 2 (by decide) f₄ := by
    rw [show f₂ ^ 4 = (f₂ ^ 2) ^ 2 by ring, expand_two_mul_zmod_two (by decide),
      expand_two_mul_zmod_two (by decide)]; dsimp only [f₄]; rw [expand_expand_eq]
  have hcrank := congrArg (· * f₅) (crank5Div5Series_mul_expand_two_pow_four (ZMod 2))
  calc (crank5Div5Series (ZMod 2) * f₅) * PowerSeries.expand 2 (by decide) f₄
      = crank5Div5Series (ZMod 2) * f₂ ^ 4 * f₅ := by rw [← h2pow4]; ring
    _ = f₁ ^ 2 * f₅ * f₁₀ ^ 2 * f₅ := hcrank
    _ = f₂ * f₁₀ * f₂₀ := by
        rw [(expand_two_zmod_two f₁).symm, show f₂ * f₅ * f₁₀ ^ 2 * f₅ = f₂ * f₅ ^ 2 * f₁₀ ^ 2
          by ring, expand_two_mul_zmod_two (by decide), expand_two_mul_zmod_two (by decide)]
    _ = PowerSeries.expand 2 (by decide) (f₁ * f₅ * f₁₀) := by
        dsimp only [f₂, f₅, f₁₀, f₂₀]; rw [map_mul, map_mul, expand_expand_eq, expand_expand_eq]

private lemma crank5Div5_mul_f5_dissect_two_zero_zmod_two :
    PowerSeries.dissect 2 0
        (crank5Div5Series (ZMod 2) *
          PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 2))) =
      PowerSeries.expand 4 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2)) +
        PowerSeries.X *
          PowerSeries.expand 4 (by decide)
            (PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
              PowerSeries.invOfUnit (PowerSeries.pentagonalSeries (ZMod 2)) 1) +
        PowerSeries.X ^ 2 *
          PowerSeries.expand 4 (by decide)
            (PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2))) := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 2)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₄ := PowerSeries.expand 4 (by decide) f₁
  set f₅ := PowerSeries.expand 5 (by decide) f₁
  set f₁₀ := PowerSeries.expand 10 (by decide) f₁
  set f₂₀ := PowerSeries.expand 20 (by decide) f₁
  set f₄₀ := PowerSeries.expand 40 (by decide) f₁
  have h2sq : f₂ ^ 2 = f₄ := expand_two_mul_zmod_two (by decide)
  have h10sq : f₁₀ ^ 2 = f₂₀ := expand_two_mul_zmod_two (by decide)
  have h20sq : f₂₀ ^ 2 = f₄₀ := expand_two_mul_zmod_two (by decide)
  have hdis := congrArg (PowerSeries.dissect 2 0) crank5Div5_mul_f5_mul_expand2_f4_zmod_two
  rw [PowerSeries.dissect_mul_expand (by decide) (by decide),
    PowerSeries.dissect_expand_zero] at hdis
  change PowerSeries.dissect 2 0 (crank5Div5Series (ZMod 2) * f₅) * f₄ = f₁ * f₅ * f₁₀ at hdis
  have hf4_cc := constantCoeff_expand_pentagonalSeries (R := ZMod 2) 4 (by decide)
  have hf1_cc := PowerSeries.constantCoeff_pentagonalSeries (ZMod 2)
  have hdis_eq : PowerSeries.dissect 2 0 (crank5Div5Series (ZMod 2) * f₅) =
      f₁ * f₅ * f₁₀ * PowerSeries.invOfUnit f₄ 1 := by
    rw [← hdis, mul_assoc, PowerSeries.mul_invOfUnit _ 1 hf4_cc, mul_one]
  have hf1f5 := eta_identity_level_ten_zmod_two
  have hf2f10 : f₂ * f₁₀ = f₄ ^ 3 + PowerSeries.X ^ 2 * f₂₀ * f₄₀ := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hf1f5
    rw [map_mul, map_add, map_mul, map_mul, map_pow, PowerSeries.expand_X] at h
    dsimp only [f₁, f₂, f₄, f₅, f₁₀, f₂₀, f₄₀] at h ⊢
    rwa [expand_expand_eq, expand_expand_eq, expand_expand_eq, expand_expand_eq] at h
  have hnum : f₁ * f₅ * f₁₀ =
      f₄ * f₄ ^ 3 + PowerSeries.X * f₄₀ + PowerSeries.X ^ 2 * f₄ * (f₂₀ * f₄₀) := by
    calc f₁ * f₅ * f₁₀
        = (f₂ ^ 3 + PowerSeries.X * f₁₀ * f₂₀) * f₁₀ := by rw [hf1f5]
      _ = f₂ ^ 2 * (f₂ * f₁₀) + PowerSeries.X * f₁₀ ^ 2 * f₂₀ := by ring
      _ = f₄ * (f₄ ^ 3 + PowerSeries.X ^ 2 * f₂₀ * f₄₀) + PowerSeries.X * f₂₀ * f₂₀ := by
          rw [h2sq, hf2f10, h10sq]
      _ = f₄ * f₄ ^ 3 + PowerSeries.X * f₄₀ + PowerSeries.X ^ 2 * f₄ * (f₂₀ * f₄₀) := by
          rw [mul_assoc PowerSeries.X f₂₀ f₂₀, ← sq, h20sq]; ring
  rw [hdis_eq, hnum, add_mul, add_mul]
  have ht1 : f₄ * f₄ ^ 3 * PowerSeries.invOfUnit f₄ 1 =
      PowerSeries.expand 4 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2)) := by
    rw [show f₄ * f₄ ^ 3 * PowerSeries.invOfUnit f₄ 1 = f₄ ^ 3 * (f₄ * PowerSeries.invOfUnit f₄ 1)
      by ring, PowerSeries.mul_invOfUnit _ 1 hf4_cc, mul_one, ← map_pow,
      PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  have ht2 : PowerSeries.X * f₄₀ * PowerSeries.invOfUnit f₄ 1 =
      PowerSeries.X * PowerSeries.expand 4 (by decide) (f₁₀ * PowerSeries.invOfUnit f₁ 1) := by
    dsimp only [f₁, f₄, f₁₀, f₄₀]
    rw [mul_assoc, map_mul, expand_expand_eq, expand_invOfUnit (by decide) hf1_cc]
  have ht3 : PowerSeries.X ^ 2 * f₄ * (f₂₀ * f₄₀) * PowerSeries.invOfUnit f₄ 1 =
      PowerSeries.X ^ 2 * PowerSeries.expand 4 (by decide)
        (PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2))) := by
    rw [show PowerSeries.X ^ 2 * f₄ * (f₂₀ * f₄₀) * PowerSeries.invOfUnit f₄ 1 =
        PowerSeries.X ^ 2 * (f₂₀ * f₄₀) * (f₄ * PowerSeries.invOfUnit f₄ 1) by ring,
      PowerSeries.mul_invOfUnit _ 1 hf4_cc, mul_one,
      show f₂₀ * f₄₀ = f₂₀ ^ 3 by rw [← h20sq]; ring,
      ← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
    dsimp only [f₁, f₂₀]; rw [map_pow, map_pow, expand_expand_eq]
  rw [ht1, ht2, ht3]

/-! ### Part 1: Corollary 9 (a)--(c) -/

/-- **Corollary 9 (a)** (`arXiv:2505.19991`, `main.tex` line 641): for even $n \ge 0$,
$\sum_{k \in \mathbb{Z}} C(5n + 4 - 5\omega_k) \equiv 1 \pmod{2} \iff
n \in \{20\omega_j \mid j \ge 0\}$. -/
theorem cor1_a {n : ℕ} (hn : n % 2 = 0) :
    (∑ᶠ k : ℤ, crankDiff (5 * (n : ℤ) + 4 - 5 * omegaInt k)) ≡ 1 [ZMOD 2] ↔
      n ∈ Set.range (fun j : ℕ ↦ 20 * omegaNat j) := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 2)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₅ := PowerSeries.expand 5 (by decide) f₁
  set f₈ := PowerSeries.expand 8 (by decide) f₁
  set f₁₀ := PowerSeries.expand 10 (by decide) f₁
  set f₂₀ := PowerSeries.expand 20 (by decide) f₁
  have h2pow4 : f₂ ^ 4 = f₈ := by
    rw [show f₂ ^ 4 = (f₂ ^ 2) ^ 2 by ring, expand_two_mul_zmod_two (by decide),
      expand_two_mul_zmod_two (by decide)]
  have hcrank := congrArg (· * f₁) (crank5Div5Series_mul_expand_two_pow_four (ZMod 2))
  have hf8_cc := constantCoeff_expand_pentagonalSeries (R := ZMod 2) 8 (by decide)
  have hprod : (crank5Div5Series (ZMod 2) * f₁) * f₈ =
      f₈ * f₂₀ + PowerSeries.X * (f₂ * f₁₀ * f₂₀ ^ 2) := by
    calc (crank5Div5Series (ZMod 2) * f₁) * f₈
        = crank5Div5Series (ZMod 2) * f₂ ^ 4 * f₁ := by rw [h2pow4]; ring
      _ = (f₁ * f₅) * f₁ ^ 2 * f₁₀ ^ 2 := by rw [hcrank]; ring
      _ = (f₂ ^ 3 + PowerSeries.X * f₁₀ * f₂₀) * f₂ * f₂₀ := by
          rw [eta_identity_level_ten_zmod_two, (expand_two_zmod_two f₁).symm,
            expand_two_mul_zmod_two (by decide)]
      _ = f₈ * f₂₀ + PowerSeries.X * (f₂ * f₁₀ * f₂₀ ^ 2) := by rw [← h2pow4]; ring
  have hdis_eq : crank5Div5Series (ZMod 2) * f₁ =
      PowerSeries.expand 2 (by decide) f₁₀ +
        PowerSeries.X * PowerSeries.expand 2 (by decide)
          (f₁ * f₅ * f₁₀ ^ 2 * PowerSeries.invOfUnit (PowerSeries.expand 4 (by decide) f₁) 1) := by
    have hmul := congrArg (· * PowerSeries.invOfUnit f₈ 1) hprod
    rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hf8_cc, mul_one, add_mul,
      mul_right_comm f₈ f₂₀, PowerSeries.mul_invOfUnit _ 1 hf8_cc, one_mul,
      mul_assoc PowerSeries.X] at hmul
    have h4cc := constantCoeff_expand_pentagonalSeries (R := ZMod 2) 4 (by decide)
    have h20 : f₂₀ = PowerSeries.expand 2 (by decide) f₁₀ := by
      dsimp only [f₁₀, f₂₀]; rw [expand_expand_eq]
    have h8e : f₈ = PowerSeries.expand 2 (by decide) (PowerSeries.expand 4 (by decide) f₁) := by
      dsimp only [f₈]; rw [expand_expand_eq]
    have hrem : f₂ * f₁₀ * f₂₀ ^ 2 * PowerSeries.invOfUnit f₈ 1 = PowerSeries.expand 2 (by decide)
        (f₁ * f₅ * f₁₀ ^ 2 * PowerSeries.invOfUnit (PowerSeries.expand 4 (by decide) f₁) 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, expand_invOfUnit (by decide) h4cc,
        ← h8e, ← h20]; dsimp only [f₁, f₂, f₅, f₁₀]; rw [expand_expand_eq]
    rw [hmul, hrem, h20]
  simp_rw [show ∀ k : ℤ, 5 * (n : ℤ) + 4 - 5 * omegaInt k =
    5 * (n : ℤ) + 4 - (5 * ((1 : ℕ) : ℤ)) * omegaInt k from fun _ ↦ by ring]
  rw [zmod_two_modEq_one_iff, crankDiff_finsum_zmod_two (c := 1) (by decide) n,
    PowerSeries.expand_one, AlgHom.id_apply]
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [show 2 * m = 2 * m + 0 by omega, ← PowerSeries.coeff_dissect 2 0 m,
    PowerSeries.dissect_two_zero_of_eq hdis_eq, coeff_expand_zmod_two_eq_one_iff (by decide) f₁]
  refine ⟨fun ⟨r, hr, hr1⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (coeff_pentagonalSeries_zmod_two_eq_one_iff r).mp hr1
    exact ⟨j, by dsimp; omega⟩
  · dsimp only at hj
    exact ⟨omegaNat j, by omega, (coeff_pentagonalSeries_zmod_two_eq_one_iff _).mpr ⟨j, rfl⟩⟩

private lemma dissect_four_crank5Div5_mul_f5_zmod_two {r : ℕ} (hr : r < 4) :
    PowerSeries.dissect 4 r (PowerSeries.dissect 2 0
        (crank5Div5Series (ZMod 2) *
          PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)))) =
      (if r = 0 then PowerSeries.jacobiCubeSeries (ZMod 2) else 0) +
      (if r = 1 then PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) *
        PowerSeries.invOfUnit (PowerSeries.pentagonalSeries (ZMod 2)) 1 else 0) +
      (if r = 2 then PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2))
        else 0) := by
  rw [crank5Div5_mul_f5_dissect_two_zero_zmod_two, PowerSeries.dissect_add,
    PowerSeries.dissect_add, dissect_X_pow_mul_expand (by decide) hr (by decide),
    ← pow_one (PowerSeries.X : (ZMod 2)⟦X⟧),
    dissect_X_pow_mul_expand (by decide) hr (by decide)]
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · rw [PowerSeries.dissect_expand_zero]; simp
  · rw [PowerSeries.dissect_expand_of_pos_of_lt (by decide) hpos hr]; simp [hpos.ne']

/-- **Corollary 9 (b)** (`arXiv:2505.19991`, `main.tex` line 642): for $n \equiv 0 \pmod{8}$,
$\sum_{k \in \mathbb{Z}} C(5n + 4 - 25\omega_k) \equiv 1 \pmod{2} \iff
n \in \{8\Delta_j \mid j \ge 0\}$. -/
theorem cor1_b {n : ℕ} (hn : n % 8 = 0) :
    (∑ᶠ k : ℤ, crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)) ≡ 1 [ZMOD 2] ↔
      n ∈ Set.range (fun j : ℕ ↦ 8 * triangularNat j) := by
  rw [zmod_two_modEq_one_iff, show (25 : ℤ) = (5 * ((5 : ℕ) : ℤ)) by norm_num,
    crankDiff_finsum_zmod_two (c := 5) (by decide) n]
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [show 8 * m = 2 * (4 * m + 0) + 0 by omega, ← PowerSeries.coeff_dissect 2 0 (4 * m + 0),
    ← PowerSeries.coeff_dissect 4 0 m, dissect_four_crank5Div5_mul_f5_zmod_two (by decide)]
  simp only [↓reduceIte, Nat.reduceEqDiff, add_zero]
  rw [coeff_jacobiCubeSeries_zmod_two_eq_one_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by dsimp; omega⟩, fun ⟨j, hj⟩ ↦ ⟨j, by dsimp at hj; omega⟩⟩

/-- **Corollary 9 (c)** (`arXiv:2505.19991`, `main.tex` line 643): for $n \equiv 4 \pmod{8}$,
$\sum_{k \in \mathbb{Z}} C(5n + 4 - 25\omega_k) \equiv 1 \pmod{2} \iff
n \in \{40\Delta_j + 4 \mid j \ge 0\}$. -/
theorem cor1_c {n : ℕ} (hn : n % 8 = 4) :
    (∑ᶠ k : ℤ, crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)) ≡ 1 [ZMOD 2] ↔
      n ∈ Set.range (fun j : ℕ ↦ 40 * triangularNat j + 4) := by
  rw [zmod_two_modEq_one_iff, show (25 : ℤ) = (5 * ((5 : ℕ) : ℤ)) by norm_num,
    crankDiff_finsum_zmod_two (c := 5) (by decide) n,
    show n = 2 * (4 * (n / 8) + 2) + 0 by omega,
    ← PowerSeries.coeff_dissect 2 0 (4 * (n / 8) + 2), ← PowerSeries.coeff_dissect 4 2 (n / 8),
    dissect_four_crank5Div5_mul_f5_zmod_two (by decide)]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, zero_add]
  rw [coeff_expand_zmod_two_eq_one_iff (by decide)]
  refine ⟨fun ⟨r, hr, hr1⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (coeff_jacobiCubeSeries_zmod_two_eq_one_iff r).mp hr1
    exact ⟨j, by dsimp; omega⟩
  · dsimp only at hj
    exact ⟨triangularNat j, by omega, (coeff_jacobiCubeSeries_zmod_two_eq_one_iff _).mpr ⟨j, rfl⟩⟩

/-! ### Part 2: Corollary 10 (a)--(e) -/

/-- **Corollary 10 (a)** (`arXiv:2505.19991`, `main.tex` line 651): for odd $n \ge 0$,
$\sum_{k \in \mathbb{Z}} C(5n + 4 - 25\omega_k) \equiv 0 \pmod{2}$. -/
theorem cor2_a {n : ℕ} (hn : n % 2 = 1) :
    (∑ᶠ k : ℤ, crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)) ≡ 0 [ZMOD 2] := by
  have hdis := congrArg (PowerSeries.dissect 2 1) crank5Div5_mul_f5_mul_expand2_f4_zmod_two
  rw [PowerSeries.dissect_mul_expand (by decide) (by decide),
    PowerSeries.dissect_expand_of_pos_of_lt (by decide) (by decide) (by decide)] at hdis
  have hdis0 :=
    (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (by decide)).mul_left_eq_zero.mp hdis
  rw [zmod_two_modEq_zero_iff, show (25 : ℤ) = (5 * ((5 : ℕ) : ℤ)) by norm_num,
    crankDiff_finsum_zmod_two (c := 5) (by decide) n,
    show n = 2 * (n / 2) + 1 by omega, ← PowerSeries.coeff_dissect 2 1 (n / 2), hdis0, map_zero]

/-- **Corollary 10 (b)** (`arXiv:2505.19991`, `main.tex` line 652): for $n \equiv 6 \pmod{8}$,
$\sum_{k \in \mathbb{Z}} C(5n + 4 - 25\omega_k) \equiv 0 \pmod{2}$. -/
theorem cor2_b {n : ℕ} (hn : n % 8 = 6) :
    (∑ᶠ k : ℤ, crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)) ≡ 0 [ZMOD 2] := by
  rw [zmod_two_modEq_zero_iff, show (25 : ℤ) = (5 * ((5 : ℕ) : ℤ)) by norm_num,
    crankDiff_finsum_zmod_two (c := 5) (by decide) n, show n = 2 * (4 * (n / 8) + 3) + 0 by omega,
    ← PowerSeries.coeff_dissect 2 0 (4 * (n / 8) + 3), ← PowerSeries.coeff_dissect 4 3 (n / 8),
    dissect_four_crank5Div5_mul_f5_zmod_two (by decide)]
  simp

private lemma dissect_two_zero_X_mul_eq {R : Type*} [CommRing R] (F : R⟦X⟧) :
    PowerSeries.dissect 2 0 (PowerSeries.X * F) = PowerSeries.X * PowerSeries.dissect 2 1 F := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_dissect]
  | succ m =>
    rw [PowerSeries.coeff_dissect, add_zero, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_dissect]

private lemma dissect_two_one_X_mul_eq {R : Type*} [CommRing R] (F : R⟦X⟧) :
    PowerSeries.dissect 2 1 (PowerSeries.X * F) = PowerSeries.dissect 2 0 F := by
  simpa only [pow_one] using PowerSeries.dissect_X_pow_mul (R := R) 2 1 F

private lemma dissect_eight_five_eq {R : Type*} [CommRing R] (F : R⟦X⟧) :
    PowerSeries.dissect 8 5 F =
      PowerSeries.dissect 2 1 (PowerSeries.dissect 2 0 (PowerSeries.dissect 2 1 F)) := by
  ext n; simp only [PowerSeries.coeff_dissect]; exact congrArg (PowerSeries.coeff · F) (by omega)

private lemma two_dissect_sq {R : Type*} [CommRing R] (g h : R⟦X⟧) :
    (PowerSeries.expand 2 (by decide) g + PowerSeries.X * PowerSeries.expand 2 (by decide) h) ^ 2 =
      PowerSeries.expand 2 (by decide) (g ^ 2 + PowerSeries.X * h ^ 2) +
        PowerSeries.X * PowerSeries.expand 2 (by decide) (2 * g * h) := by
  simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]; ring

private lemma zmod5_alg_C_and_CD {f₁ f₂ f₄ C D A₄ B₄ : (ZMod 5)⟦X⟧}
    (hu1 : IsUnit f₁) (hu2 : IsUnit f₂) (hu4 : IsUnit f₄)
    (hD : D * f₂ ^ 2 = f₁ ^ 2 * f₄ ^ 4) (hA4 : A₄ * (f₁ ^ 14 * f₄ ^ 4) = f₂ ^ 14)
    (hB4 : B₄ * f₁ ^ 10 = 4 * f₂ ^ 2 * f₄ ^ 4) (hCB_DA : C * B₄ + D * A₄ = 0) :
    C * f₁ ^ 2 * f₄ ^ 4 = f₂ ^ 10 ∧ C * D = f₂ ^ 8 := by
  have h4eq : (4 : (ZMod 5)⟦X⟧) = -1 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 5)) 4, show (4 : ZMod 5) = -1 by decide,
      map_neg, map_one]
  have h0 : (-C * f₁ ^ 2 * f₄ ^ 4 + f₂ ^ 10) * (f₁ ^ 2 * (f₂ ^ 4 * f₄ ^ 4)) = 0 := by
    calc (-C * f₁ ^ 2 * f₄ ^ 4 + f₂ ^ 10) * (f₁ ^ 2 * (f₂ ^ 4 * f₄ ^ 4))
        = C * (4 * f₂ ^ 2 * f₄ ^ 4) * f₁ ^ 4 * f₂ ^ 2 * f₄ ^ 4 +
            (f₁ ^ 2 * f₄ ^ 4) * f₂ ^ 14 := by rw [h4eq]; ring
      _ = (C * B₄ + D * A₄) * (f₁ ^ 14 * f₂ ^ 2 * f₄ ^ 4) := by rw [← hB4, ← hD, ← hA4]; ring
      _ = 0 := by rw [hCB_DA, zero_mul]
  have hsub := ((hu1.pow 2).mul ((hu2.pow 4).mul (hu4.pow 4))).mul_left_eq_zero.mp h0
  have hC : C * f₁ ^ 2 * f₄ ^ 4 = f₂ ^ 10 := by linear_combination -hsub
  refine ⟨hC, ((hu1.pow 2).mul ((hu2.pow 2).mul (hu4.pow 4))).mul_right_cancel ?_⟩
  calc C * D * (f₁ ^ 2 * (f₂ ^ 2 * f₄ ^ 4))
      = (C * f₁ ^ 2 * f₄ ^ 4) * (D * f₂ ^ 2) := by ring
    _ = f₂ ^ 8 * (f₁ ^ 2 * (f₂ ^ 2 * f₄ ^ 4)) := by rw [hC, hD]; ring

private lemma dissect_eight_five_f1_pow12_f2_pow6_zmod5 :
    PowerSeries.dissect 8 5
        (PowerSeries.pentagonalSeries (ZMod 5) ^ 12 *
          PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries (ZMod 5)) ^ 6) =
      0 := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 5)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₄ := PowerSeries.expand 4 (by decide) f₁
  set f₈ := PowerSeries.expand 8 (by decide) f₁
  have hu1 : IsUnit f₁ := PowerSeries.isUnit_pentagonalSeries (ZMod 5)
  have hu2 : IsUnit f₂ := PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (by decide)
  have hu4 : IsUnit f₄ := PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (by decide)
  have hu8 : IsUnit f₈ := PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (by decide)
  have h5 : (5 : (ZMod 5)⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 5)) 5, show (5 : ZMod 5) = 0 from rfl, map_zero]
  have h4 : (4 : (ZMod 5)⟦X⟧) = -1 := by linear_combination h5
  set A₂ := PowerSeries.dissect 2 0 (f₁ ^ 2)
  set B₂ := PowerSeries.dissect 2 1 (f₁ ^ 2)
  have hf1sq : f₁ ^ 2 = PowerSeries.expand 2 (by decide) A₂ +
      PowerSeries.X * PowerSeries.expand 2 (by decide) B₂ :=
    PowerSeries.eq_expand_two_dissect_add (f₁ ^ 2)
  set C := A₂ ^ 2 + PowerSeries.X * B₂ ^ 2
  set D := 2 * A₂ * B₂
  have hf1_4 : f₁ ^ 4 = PowerSeries.expand 2 (by decide) C +
      PowerSeries.X * PowerSeries.expand 2 (by decide) D := by
    rw [show f₁ ^ 4 = (f₁ ^ 2) ^ 2 by ring, hf1sq, two_dissect_sq]
  have hA2 : A₂ * f₂ ^ 2 * f₈ ^ 2 = f₁ * f₄ ^ 5 := by
    dsimp only [A₂]; rw [PowerSeries.dissect_two_zero_pentagonalSeries_sq]
    calc f₁ * f₄ ^ 5 * Ring.inverse (f₂ ^ 2 * f₈ ^ 2) * f₂ ^ 2 * f₈ ^ 2
        = f₁ * f₄ ^ 5 * ((f₂ ^ 2 * f₈ ^ 2) * Ring.inverse (f₂ ^ 2 * f₈ ^ 2)) := by ring
      _ = f₁ * f₄ ^ 5 := by rw [Ring.mul_inverse_cancel _ ((hu2.pow 2).mul (hu8.pow 2)), mul_one]
  have hB2 : B₂ * f₄ = -(2 • (f₁ * f₈ ^ 2)) := by
    dsimp only [B₂]; rw [PowerSeries.dissect_two_one_pentagonalSeries_sq]
    rw [neg_mul, smul_mul_assoc, mul_assoc, mul_comm (Ring.inverse f₄),
      Ring.mul_inverse_cancel _ hu4, mul_one]
  have hD : D * f₂ ^ 2 = f₁ ^ 2 * f₄ ^ 4 := by
    refine ((hu8.pow 2).mul hu4).mul_right_cancel ?_
    calc D * f₂ ^ 2 * (f₈ ^ 2 * f₄)
        = 2 * (A₂ * f₂ ^ 2 * f₈ ^ 2) * (B₂ * f₄) := by dsimp only [D]; ring
      _ = -(4 : (ZMod 5)⟦X⟧) * f₁ ^ 2 * f₄ ^ 5 * f₈ ^ 2 := by
          rw [hA2, hB2]; simp only [nsmul_eq_mul]; ring
      _ = (f₁ ^ 2 * f₄ ^ 4) * (f₈ ^ 2 * f₄) := by rw [h4]; ring
  set A₄ := PowerSeries.dissect 2 0 (Ring.inverse (f₁ ^ 4))
  set B₄ := PowerSeries.dissect 2 1 (Ring.inverse (f₁ ^ 4))
  have hinv_eq : Ring.inverse (f₁ ^ 4) = PowerSeries.expand 2 (by decide) A₄ +
      PowerSeries.X * PowerSeries.expand 2 (by decide) B₄ :=
    PowerSeries.eq_expand_two_dissect_add (Ring.inverse (f₁ ^ 4))
  have hA4 : A₄ * (f₁ ^ 14 * f₄ ^ 4) = f₂ ^ 14 := by
    dsimp only [A₄]; rw [PowerSeries.dissect_two_zero_inv_pentagonalSeries_pow_four, mul_assoc,
      Ring.inverse_mul_cancel _ ((hu1.pow 14).mul (hu4.pow 4)), mul_one]
  have hB4 : B₄ * f₁ ^ 10 = 4 * f₂ ^ 2 * f₄ ^ 4 := by
    dsimp only [B₄]; rw [PowerSeries.dissect_two_one_inv_pentagonalSeries_pow_four,
      smul_mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (hu1.pow 10), mul_one, nsmul_eq_mul]
    ring
  have hCB_DA : C * B₄ + D * A₄ = 0 := by
    have hmul := congrArg₂ (· * ·) hf1_4 hinv_eq
    rw [Ring.mul_inverse_cancel _ (hu1.pow 4)] at hmul
    have h1 : (1 : (ZMod 5)⟦X⟧) =
        PowerSeries.expand 2 (by decide) (C * A₄ + PowerSeries.X * D * B₄) +
          PowerSeries.X * PowerSeries.expand 2 (by decide) (C * B₄ + D * A₄) := by
      rw [hmul]; simp only [map_add, map_mul, PowerSeries.expand_X]; ring
    exact (PowerSeries.dissect_two_one_of_eq h1).symm.trans
      (PowerSeries.dissect_one_of_pos 2 one_pos)
  obtain ⟨hC, hCD⟩ := zmod5_alg_C_and_CD hu1 hu2 hu4 hD hA4 hB4 hCB_DA
  have hdis12 : PowerSeries.dissect 2 1 (f₁ ^ 12) = 3 * C ^ 2 * D + PowerSeries.X * D ^ 3 := by
    refine PowerSeries.dissect_two_one_of_eq (g := C ^ 3 + 3 * PowerSeries.X * C * D ^ 2) ?_
    rw [show f₁ ^ 12 = (f₁ ^ 4) ^ 3 by ring, hf1_4]
    simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]; ring
  have hstep1 : PowerSeries.dissect 2 1 (f₁ ^ 12 * f₂ ^ 6) * (f₂ ^ 6 * f₄ ^ 4) =
      3 * f₁ ^ 4 * f₂ ^ 24 + PowerSeries.X * f₁ ^ 12 * f₄ ^ 16 := by
    have hmul : PowerSeries.dissect 2 1 (f₁ ^ 12 * f₂ ^ 6) =
        f₁ ^ 6 * (3 * C ^ 2 * D + PowerSeries.X * D ^ 3) := by
      rw [show f₂ ^ 6 = PowerSeries.expand 2 (by decide) (f₁ ^ 6) by dsimp only [f₂]; rw [map_pow],
        PowerSeries.dissect_mul_expand (by decide) (by decide), hdis12, mul_comm]
    rw [hmul]
    calc f₁ ^ 6 * (3 * C ^ 2 * D + PowerSeries.X * D ^ 3) * (f₂ ^ 6 * f₄ ^ 4)
        = 3 * f₁ ^ 4 * (C * f₁ ^ 2 * f₄ ^ 4) * (C * D) * f₂ ^ 6 +
            PowerSeries.X * f₁ ^ 6 * (D * f₂ ^ 2) ^ 3 * f₄ ^ 4 := by ring
      _ = 3 * f₁ ^ 4 * f₂ ^ 24 + PowerSeries.X * f₁ ^ 12 * f₄ ^ 16 := by rw [hC, hCD, hD]; ring
  set H := PowerSeries.dissect 2 0 (PowerSeries.dissect 2 1 (f₁ ^ 12 * f₂ ^ 6))
  have hstep2 : H * (f₁ ^ 6 * f₂ ^ 4) =
      3 * f₁ ^ 24 * C + PowerSeries.X * f₂ ^ 16 * (3 * C ^ 2 * D + PowerSeries.X * D ^ 3) := by
    have hdis2 := congrArg (PowerSeries.dissect 2 0) hstep1
    have h24 : f₂ ^ 6 * f₄ ^ 4 = PowerSeries.expand 2 (by decide) (f₁ ^ 6 * f₂ ^ 4) := by
      dsimp only [f₂, f₄]; rw [map_mul, map_pow, map_pow, expand_expand_eq]
    have ht1 : PowerSeries.dissect 2 0 (3 * f₁ ^ 4 * f₂ ^ 24) = 3 * f₁ ^ 24 * C := by
      rw [show (3 : (ZMod 5)⟦X⟧) * f₁ ^ 4 * f₂ ^ 24 = PowerSeries.C (3 : ZMod 5) *
          (f₁ ^ 4 * PowerSeries.expand 2 (by decide) (f₁ ^ 24)) by
            dsimp only [f₂]; rw [← map_ofNat (PowerSeries.C (R := ZMod 5)) 3, map_pow]; ring,
        PowerSeries.dissect_C_mul, PowerSeries.dissect_mul_expand (by decide) (by decide),
        PowerSeries.dissect_two_zero_of_eq hf1_4, map_ofNat (PowerSeries.C (R := ZMod 5)) 3]; ring
    have ht2 : PowerSeries.dissect 2 0 (PowerSeries.X * f₁ ^ 12 * f₄ ^ 16) =
        PowerSeries.X * f₂ ^ 16 * (3 * C ^ 2 * D + PowerSeries.X * D ^ 3) := by
      rw [show PowerSeries.X * f₁ ^ 12 * f₄ ^ 16 = (PowerSeries.X * f₁ ^ 12) *
          PowerSeries.expand 2 (by decide) (f₂ ^ 16) by
            dsimp only [f₂, f₄]; rw [map_pow, expand_expand_eq],
        PowerSeries.dissect_mul_expand (by decide) (by decide), dissect_two_zero_X_mul_eq, hdis12]
      ring
    rwa [h24, PowerSeries.dissect_mul_expand (by decide) (by decide), PowerSeries.dissect_add,
      ht1, ht2] at hdis2
  have hH_eq : H = 3 * f₁ ^ 16 * (f₂ ^ 6 * Ring.inverse (f₄ ^ 4)) +
      3 * PowerSeries.X * Ring.inverse (f₁ ^ 8) * (f₂ ^ 30 * Ring.inverse (f₄ ^ 4)) +
      PowerSeries.X ^ 2 * f₂ ^ 6 * f₄ ^ 12 := by
    refine ((hu1.pow 8).mul ((hu4.pow 4).mul (hu2.pow 4))).mul_right_cancel ?_
    rw [show H * (f₁ ^ 8 * (f₄ ^ 4 * f₂ ^ 4)) = H * (f₁ ^ 6 * f₂ ^ 4) * (f₁ ^ 2 * f₄ ^ 4) by ring,
      hstep2]
    calc (3 * f₁ ^ 24 * C + PowerSeries.X * f₂ ^ 16 * (3 * C ^ 2 * D + PowerSeries.X * D ^ 3)) *
          (f₁ ^ 2 * f₄ ^ 4)
        = 3 * f₁ ^ 24 * (C * f₁ ^ 2 * f₄ ^ 4) +
            3 * PowerSeries.X * f₂ ^ 16 * (C * f₁ ^ 2 * f₄ ^ 4) * (C * D) +
            PowerSeries.X ^ 2 * f₁ ^ 2 * f₂ ^ 10 * f₄ ^ 4 * (D * f₂ ^ 2) ^ 3 := by ring
      _ = 3 * f₁ ^ 24 * f₂ ^ 10 * (f₄ ^ 4 * Ring.inverse (f₄ ^ 4)) +
            3 * PowerSeries.X * f₂ ^ 34 * (f₁ ^ 8 * Ring.inverse (f₁ ^ 8)) *
              (f₄ ^ 4 * Ring.inverse (f₄ ^ 4)) +
            PowerSeries.X ^ 2 * f₁ ^ 8 * f₂ ^ 10 * f₄ ^ 16 := by
          rw [hC, hCD, hD, Ring.mul_inverse_cancel _ (hu4.pow 4),
            Ring.mul_inverse_cancel _ (hu1.pow 8)]; ring
      _ = _ := by ring
  have hdis16 : PowerSeries.dissect 2 1 (f₁ ^ 16) =
      4 * f₂ ^ 8 * (C ^ 2 + PowerSeries.X * D ^ 2) := by
    have hf1_16 : f₁ ^ 16 = PowerSeries.expand 2 (by decide)
          (C ^ 4 + 6 * PowerSeries.X * C ^ 2 * D ^ 2 + PowerSeries.X ^ 2 * D ^ 4) +
        PowerSeries.X * PowerSeries.expand 2 (by decide)
          (4 * C * D * (C ^ 2 + PowerSeries.X * D ^ 2)) := by
      rw [show f₁ ^ 16 = (f₁ ^ 4) ^ 4 by ring, hf1_4]
      simp only [map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X]; ring
    rw [PowerSeries.dissect_two_one_of_eq hf1_16, mul_assoc 4, hCD]
  have hdis_inv8 : PowerSeries.dissect 2 1 (PowerSeries.X * Ring.inverse (f₁ ^ 8)) =
      A₄ ^ 2 + PowerSeries.X * B₄ ^ 2 := by
    have hpow : Ring.inverse (f₁ ^ 8) = Ring.inverse (f₁ ^ 4) ^ 2 := by
      refine (hu1.pow 8).mul_left_cancel ?_
      rw [Ring.mul_inverse_cancel _ (hu1.pow 8), show f₁ ^ 8 = (f₁ ^ 4) ^ 2 by ring, ← mul_pow,
        Ring.mul_inverse_cancel _ (hu1.pow 4), one_pow]
    rw [dissect_two_one_X_mul_eq]
    refine PowerSeries.dissect_two_zero_of_eq (h := 2 * A₄ * B₄) ?_
    rw [hpow, hinv_eq, two_dissect_sq]
  have hdisH : PowerSeries.dissect 2 1 H =
      3 * PowerSeries.dissect 2 1 (f₁ ^ 16) * (f₁ ^ 6 * Ring.inverse (f₂ ^ 4)) +
        3 * PowerSeries.dissect 2 1 (PowerSeries.X * Ring.inverse (f₁ ^ 8)) *
          (f₁ ^ 30 * Ring.inverse (f₂ ^ 4)) := by
    have he (k : ℕ) : f₂ ^ k * Ring.inverse (f₄ ^ 4) =
        PowerSeries.expand 2 (by decide) (f₁ ^ k * Ring.inverse (f₂ ^ 4)) := by
      rw [map_mul, map_pow, PowerSeries.expand_ringInverse_of_isUnit (by decide) (hu2.pow 4),
        map_pow]; dsimp only [f₂, f₄]; rw [expand_expand_eq]
    have he3 : PowerSeries.X ^ 2 * f₂ ^ 6 * f₄ ^ 12 =
        PowerSeries.expand 2 (by decide) (PowerSeries.X * f₁ ^ 6 * f₂ ^ 12) := by
      dsimp only [f₂, f₄]
      rw [map_mul, map_mul, map_pow, map_pow, PowerSeries.expand_X, expand_expand_eq]
    rw [hH_eq, PowerSeries.dissect_add, PowerSeries.dissect_add, he3,
      PowerSeries.dissect_expand_of_pos_of_lt (by decide) (by decide) (by decide), add_zero,
      show 3 * f₁ ^ 16 * (f₂ ^ 6 * Ring.inverse (f₄ ^ 4)) = PowerSeries.C (3 : ZMod 5) *
        (f₁ ^ 16 * PowerSeries.expand 2 (by decide) (f₁ ^ 6 * Ring.inverse (f₂ ^ 4))) by
          rw [← he 6, ← map_ofNat (PowerSeries.C (R := ZMod 5)) 3]; ring,
      show 3 * PowerSeries.X * Ring.inverse (f₁ ^ 8) * (f₂ ^ 30 * Ring.inverse (f₄ ^ 4)) =
        PowerSeries.C (3 : ZMod 5) * ((PowerSeries.X * Ring.inverse (f₁ ^ 8)) *
          PowerSeries.expand 2 (by decide) (f₁ ^ 30 * Ring.inverse (f₂ ^ 4))) by
          rw [← he 30, ← map_ofNat (PowerSeries.C (R := ZMod 5)) 3]; ring,
      PowerSeries.dissect_C_mul, PowerSeries.dissect_C_mul,
      PowerSeries.dissect_mul_expand (by decide) (by decide),
      PowerSeries.dissect_mul_expand (by decide) (by decide),
      map_ofNat (PowerSeries.C (R := ZMod 5)) 3]; ring
  rw [dissect_eight_five_eq]; change PowerSeries.dissect 2 1 H = 0
  refine ((hu4.pow 8).mul (hu1.pow 28)).mul_right_cancel ?_
  rw [zero_mul, hdisH, hdis16, hdis_inv8]
  have hi2 := Ring.mul_inverse_cancel _ (hu2.pow 4)
  calc (3 * (4 * f₂ ^ 8 * (C ^ 2 + PowerSeries.X * D ^ 2)) * (f₁ ^ 6 * Ring.inverse (f₂ ^ 4)) +
          3 * (A₄ ^ 2 + PowerSeries.X * B₄ ^ 2) * (f₁ ^ 30 * Ring.inverse (f₂ ^ 4))) *
          (f₄ ^ 8 * f₁ ^ 28)
      = (12 * f₂ ^ 4 * (f₂ ^ 4 * (C * f₁ ^ 2 * f₄ ^ 4) ^ 2 +
            PowerSeries.X * f₁ ^ 4 * (D * f₂ ^ 2) ^ 2 * f₄ ^ 8) +
          3 * ((A₄ * (f₁ ^ 14 * f₄ ^ 4)) ^ 2 +
            PowerSeries.X * f₁ ^ 8 * (B₄ * f₁ ^ 10) ^ 2 * f₄ ^ 8)) *
          (f₁ ^ 30 * Ring.inverse (f₂ ^ 4)) := by ring
    _ = (3 * 5) * f₁ ^ 30 * (f₂ ^ 24 + PowerSeries.X * f₁ ^ 8 * f₄ ^ 16) *
          (f₂ ^ 4 * Ring.inverse (f₂ ^ 4)) := by rw [hC, hD, hA4, hB4, h4]; ring
    _ = 0 := by rw [hi2, h5]; ring

private lemma dvd_and_div5_mod_five_to_mod25 {S : ℤ}
    (hdvd : (5 : ℤ) ∣ S) (h5 : S / 5 ≡ 0 [ZMOD 5]) : S ≡ 0 [ZMOD 25] := by
  rw [Int.modEq_zero_iff_dvd] at h5 ⊢; obtain ⟨k, hk⟩ := h5; refine ⟨k, ?_⟩
  have hmul := Int.mul_ediv_cancel' hdvd; rw [hk] at hmul; linarith

/-- **Corollary 10 (c)** (`arXiv:2505.19991`, `main.tex` line 653): for $n \equiv 5 \pmod{8}$,
$5 \mid \sum_{k \in \mathbb{Z}} (-1)^k C(5n + 4 - 25\omega_k)$ and the quotient is congruent to $0$
modulo $5$. -/
theorem cor2_c {n : ℕ} (hn : n % 8 = 5) :
    let S := ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  dsimp only; rw [show (25 : ℤ) = 5 * ((5 : ℕ) : ℤ) by norm_num]
  refine ⟨⟨_, crankDiff_finsum_eq_five_mul_coeff (c := 5) (by decide) n⟩, ?_⟩
  rw [crankDiff_signed_finsum_div5_zmod_five (c := 5) (by decide) n]
  set f₁ := PowerSeries.pentagonalSeries (ZMod 5)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₅ := PowerSeries.expand 5 (by decide) f₁
  set f₁₀ := PowerSeries.expand 10 (by decide) f₁
  have hf5 : f₅ = f₁ ^ 5 := (PowerSeries.pentagonalSeries_pow_prime_zmod (by decide)).symm
  have hf10 : f₁₀ = f₂ ^ 5 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hf5; rwa [expand_expand_eq, map_pow] at h
  have hcrank := congrArg (· * f₅) (crank5Div5Series_mul_expand_two_pow_four (ZMod 5))
  have hmul : (crank5Div5Series (ZMod 5) * f₅) * f₂ ^ 4 = (f₁ ^ 12 * f₂ ^ 6) * f₂ ^ 4 := by
    calc (crank5Div5Series (ZMod 5) * f₅) * f₂ ^ 4
        = crank5Div5Series (ZMod 5) * f₂ ^ 4 * f₅ := by ring
      _ = f₁ ^ 2 * f₅ ^ 2 * f₁₀ ^ 2 := by rw [hcrank]; ring
      _ = (f₁ ^ 12 * f₂ ^ 6) * f₂ ^ 4 := by rw [hf5, hf10]; ring
  have hser :=
    ((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (by decide)).pow 4).mul_right_cancel hmul
  rw [show n = 8 * (n / 8) + 5 by omega, ← PowerSeries.coeff_dissect 8 5 (n / 8), hser,
    dissect_eight_five_f1_pow12_f2_pow6_zmod5, map_zero]

/-- **Corollary 10 (c) mod-25 form**: for $n \equiv 5 \pmod{8}$,
$\sum_{k \in \mathbb{Z}} (-1)^k C(5n + 4 - 25\omega_k) \equiv 0 \pmod{25}$. -/
theorem cor2_c_mod25 {n : ℕ} (hn : n % 8 = 5) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)) ≡ 0 [ZMOD 25] :=
  dvd_and_div5_mod_five_to_mod25 (cor2_c hn).1 (cor2_c hn).2

private lemma crank5Div5_mul_f10_dissect_five_four_zmod5 :
    PowerSeries.dissect 5 4
        (crank5Div5Series (ZMod 5) *
          PowerSeries.expand 10 (by decide) (PowerSeries.pentagonalSeries (ZMod 5))) =
      PowerSeries.expand 5 (by decide)
        (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries (ZMod 5)) ^ 3 *
          PowerSeries.invOfUnit (PowerSeries.pentagonalSeries (ZMod 5)) 1) := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 5)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₅ := PowerSeries.expand 5 (by decide) f₁
  set f₁₀ := PowerSeries.expand 10 (by decide) f₁
  have hf5 : f₅ = f₁ ^ 5 := (PowerSeries.pentagonalSeries_pow_prime_zmod (by decide)).symm
  have hf10 : f₁₀ = f₂ ^ 5 := by
    have h := congrArg (PowerSeries.expand 2 (by decide)) hf5; rwa [expand_expand_eq, map_pow] at h
  have hcrank := congrArg (· * f₂) (crank5Div5Series_mul_expand_two_pow_four (ZMod 5))
  have hmul : crank5Div5Series (ZMod 5) * f₁₀ =
      (f₁ ^ 2 * f₂) * PowerSeries.expand 5 (by decide) (f₁ * f₂ ^ 2) := by
    calc crank5Div5Series (ZMod 5) * f₁₀
        = crank5Div5Series (ZMod 5) * f₂ ^ 4 * f₂ := by rw [hf10]; ring
      _ = (f₁ ^ 2 * f₂) * (f₅ * f₁₀ ^ 2) := by rw [hcrank]; ring
      _ = (f₁ ^ 2 * f₂) * PowerSeries.expand 5 (by decide) (f₁ * f₂ ^ 2) := by
          dsimp only [f₁, f₂, f₅, f₁₀]; rw [map_mul, map_pow, expand_expand_eq]
  have hdis := congrArg (PowerSeries.dissect 5 4) hmul
  rw [PowerSeries.dissect_mul_expand (by decide) (by decide)] at hdis
  have hu52 := (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (m := 5) (by decide)).pow 2
  have hmul5 : PowerSeries.dissect 5 4 (crank5Div5Series (ZMod 5) * f₁₀) * f₅ = f₁₀ ^ 3 := by
    refine hu52.mul_right_cancel ?_
    calc PowerSeries.dissect 5 4 (crank5Div5Series (ZMod 5) * f₁₀) * f₅ * f₅ ^ 2
        = (PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) * (f₂ ^ 2 * f₅ ^ 2)) * f₁ * f₅ := by
            rw [hdis]; ring
      _ = f₁₀ ^ 3 * (f₁ ^ 5 * f₅) := by rw [dissect_five_four_f1_sq_f2]; ring
      _ = f₁₀ ^ 3 * f₅ ^ 2 := by rw [← hf5]; ring
  have hf5_cc := constantCoeff_expand_pentagonalSeries (R := ZMod 5) 5 (by decide)
  have hf1_cc := PowerSeries.constantCoeff_pentagonalSeries (ZMod 5)
  have hinv := congrArg (· * PowerSeries.invOfUnit f₅ 1) hmul5
  rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hf5_cc, mul_one] at hinv
  dsimp only [f₁, f₂, f₅, f₁₀] at hinv ⊢
  rw [hinv, map_mul, map_pow, expand_invOfUnit (by decide) hf1_cc, expand_expand_eq]

private lemma cor2_de_aux (n r : ℕ) (hn : ¬ 5 ∣ 2 * n + r) :
    let S := ∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
      crankDiff (50 * (n : ℤ) + 25 * (r : ℤ) + 24 - 50 * omegaInt k)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  dsimp only
  simp_rw [show ∀ k : ℤ, 50 * (n : ℤ) + 25 * (r : ℤ) + 24 - 50 * omegaInt k =
    5 * ((10 * n + 5 * r + 4 : ℕ) : ℤ) + 4 - (5 * ((10 : ℕ) : ℤ)) * omegaInt k
    from fun _ ↦ by push_cast; ring]
  refine ⟨⟨_, crankDiff_finsum_eq_five_mul_coeff (c := 10) (by decide) _⟩, ?_⟩
  rw [crankDiff_signed_finsum_div5_zmod_five (c := 10) (by decide) _,
    show 10 * n + 5 * r + 4 = 5 * (2 * n + r) + 4 by omega,
    ← PowerSeries.coeff_dissect 5 4 (2 * n + r), crank5Div5_mul_f10_dissect_five_four_zmod5]
  exact PowerSeries.coeff_expand_of_not_dvd 5 (by decide) _ hn

/-- **Corollary 10 (d)** (`arXiv:2505.19991`, `main.tex` line 654): for $n \not\equiv 0 \pmod{5}$,
$5 \mid \sum_{k \in \mathbb{Z}} (-1)^k C(50n + 24 - 50\omega_k)$ and the quotient is congruent
to $0$ modulo $5$. -/
theorem cor2_d {n : ℕ} (hn : n % 5 ≠ 0) :
    let S := ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (50 * (n : ℤ) + 24 - 50 * omegaInt k)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  simpa only [Nat.cast_zero, mul_zero, add_zero] using cor2_de_aux n 0 fun ⟨q, hq⟩ ↦ hn (by omega)

/-- **Corollary 10 (d) mod-25 form**: for $n \not\equiv 0 \pmod{5}$,
$\sum_{k \in \mathbb{Z}} (-1)^k C(50n + 24 - 50\omega_k) \equiv 0 \pmod{25}$. -/
theorem cor2_d_mod25 {n : ℕ} (hn : n % 5 ≠ 0) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (50 * (n : ℤ) + 24 - 50 * omegaInt k)) ≡
      0 [ZMOD 25] :=
  dvd_and_div5_mod_five_to_mod25 (cor2_d hn).1 (cor2_d hn).2

/-- **Corollary 10 (e)** (`arXiv:2505.19991`, `main.tex` line 655): for $n \not\equiv 2 \pmod{5}$,
$5 \mid \sum_{k \in \mathbb{Z}} (-1)^k C(50n + 49 - 50\omega_k)$ and the quotient is congruent
to $0$ modulo $5$. -/
theorem cor2_e {n : ℕ} (hn : n % 5 ≠ 2) :
    let S := ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (50 * (n : ℤ) + 49 - 50 * omegaInt k)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  simpa only [Nat.cast_one, mul_one, add_assoc, show (25 : ℤ) + 24 = 49 by norm_num] using
    cor2_de_aux n 1 fun ⟨q, hq⟩ ↦ hn (by omega)

/-- **Corollary 10 (e) mod-25 form**: for $n \not\equiv 2 \pmod{5}$,
$\sum_{k \in \mathbb{Z}} (-1)^k C(50n + 49 - 50\omega_k) \equiv 0 \pmod{25}$. -/
theorem cor2_e_mod25 {n : ℕ} (hn : n % 5 ≠ 2) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (50 * (n : ℤ) + 49 - 50 * omegaInt k)) ≡
      0 [ZMOD 25] :=
  dvd_and_div5_mod_five_to_mod25 (cor2_e hn).1 (cor2_e hn).2

/-! ### Part 3: Corollary 11 (a)--(d) and Discrepancy Repair -/

private lemma seqA_signed_finsum_cast_coeff {R : Type*} [CommRing R]
    {c : ℕ} (hc : c ≠ 0) (m : ℕ) :
    ((∑ᶠ k : ℤ, (k.negOnePow : ℤ) * seqA ((m : ℤ) - (c : ℤ) * omegaInt k) : ℤ) : R) =
      PowerSeries.coeff m (seqASeries R *
        PowerSeries.expand c hc (PowerSeries.pentagonalSeries R)) := by
  rw [finsum_mul_sub_omegaInt_eq_sum_Icc (fun k ↦ (k.negOnePow : ℤ)) seqA
      (fun _ hz ↦ seqA_of_neg hz) hc m,
    Int.cast_sum, coeff_expand_pentagonal_sum_Icc hc (seqASeries R) m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Int.cast_mul]; congr 1
  by_cases hm : 0 ≤ (m : ℤ) - (c : ℤ) * omegaInt k
  · rw [Int.extendZero_of_nonneg _ hm, coeff_seqASeries, seqA_of_nonneg hm, Int.cast_natCast]
  · rw [Int.extendZero_of_neg _ (not_le.mp hm), seqA_of_neg (not_le.mp hm), Int.cast_zero]

private lemma seqA_unsigned_finsum_zmod_two {c : ℕ} (hc : c ≠ 0) (m : ℕ) :
    ((∑ᶠ k : ℤ, seqA ((m : ℤ) - (c : ℤ) * omegaInt k) : ℤ) : ZMod 2) =
      PowerSeries.coeff m (seqASeries (ZMod 2) *
        PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 2))) := by
  have h1 : (∑ᶠ k : ℤ, seqA ((m : ℤ) - (c : ℤ) * omegaInt k)) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), seqA ((m : ℤ) - (c : ℤ) * omegaInt k) := by
    simpa only [one_mul] using finsum_mul_sub_omegaInt_eq_sum_Icc (fun _ ↦ (1 : ℤ)) seqA
      (fun _ hz ↦ seqA_of_neg hz) hc m
  have h2 : (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * seqA ((m : ℤ) - (c : ℤ) * omegaInt k)) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (k.negOnePow : ℤ) * seqA ((m : ℤ) - (c : ℤ) * omegaInt k) :=
    finsum_mul_sub_omegaInt_eq_sum_Icc (fun k ↦ (k.negOnePow : ℤ)) seqA
      (fun _ hz ↦ seqA_of_neg hz) hc m
  rw [← seqA_signed_finsum_cast_coeff (R := ZMod 2) hc m, h1, h2, Int.cast_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, negOnePow_cast_zmod_two, one_mul]

/-- **Corollary 11 (a)** (`arXiv:2505.19991`, `main.tex` line 688): for every $n \ge 0$,
$\sum_{k \in \mathbb{Z}} a(2n - \omega_k) \equiv 1 \pmod{2} \iff
n \in \{\omega_j \mid j \ge 0\}$. -/
theorem cor3_a (n : ℕ) :
    (∑ᶠ k : ℤ, seqA (2 * (n : ℤ) - omegaInt k)) ≡ 1 [ZMOD 2] ↔ n ∈ Set.range omegaNat := by
  simp_rw [show ∀ k : ℤ, 2 * (n : ℤ) - omegaInt k =
    ((2 * n : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_two_modEq_one_iff, seqA_unsigned_finsum_zmod_two (c := 1) (by decide) (2 * n),
    PowerSeries.expand_one, AlgHom.id_apply, seqASeries_zmod_two, ← sq, ← expand_two_zmod_two,
    PowerSeries.coeff_expand_mul, coeff_pentagonalSeries_zmod_two_eq_one_iff]

/-- **Corollary 11 (b) repaired** (`arXiv:2505.19991`, `main.tex` line 689): for every $n \ge 0$,
$\sum_{k \in \mathbb{Z}} a(2n + 1 - 2\omega_k) \equiv 1 \pmod{2} \iff
2n + 1 \in \{\Delta_j \mid j \ge 0\}$. -/
theorem cor3_b_repaired (n : ℕ) :
    (∑ᶠ k : ℤ, seqA (2 * (n : ℤ) + 1 - 2 * omegaInt k)) ≡ 1 [ZMOD 2] ↔
      2 * n + 1 ∈ Set.range triangularNat := by
  simp_rw [show ∀ k : ℤ, 2 * (n : ℤ) + 1 - 2 * omegaInt k =
    ((2 * n + 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_two_modEq_one_iff, seqA_unsigned_finsum_zmod_two (c := 2) (by decide) (2 * n + 1),
    seqASeries_zmod_two, expand_two_zmod_two,
    show ∀ f : (ZMod 2)⟦X⟧, f * f ^ 2 = f ^ 3 from fun f ↦ by ring,
    PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries,
    coeff_jacobiCubeSeries_zmod_two_eq_one_iff]

/-- **Corollary 11 (b) literal-statement disproof** (`arXiv:2505.19991`, `main.tex` line 689):
the printed equivalence $\sum_{k \in \mathbb{Z}} a(2n + 1 - 2\omega_k) \equiv 0 \pmod{2} \iff
n \in \{\Delta_j\}$ is false (e.g. at $n = 0$, the sum equals $a(1) = 3 \equiv 1 \pmod 2$ while
$0 = \Delta_0$). -/
theorem cor3_b_literal_false :
    ¬ (∀ n : ℕ, ((∑ᶠ k : ℤ, seqA (2 * (n : ℤ) + 1 - 2 * omegaInt k)) ≡ 0 [ZMOD 2] ↔
      n ∈ Set.range triangularNat)) := by
  intro h
  have h0 := (h 0).mpr ⟨0, rfl⟩
  have h1 : (∑ᶠ k : ℤ, seqA (2 * (0 : ℤ) + 1 - 2 * omegaInt k)) ≡ 1 [ZMOD 2] :=
    (cor3_b_repaired 0).mpr ⟨1, rfl⟩
  have hc : (0 : ℤ) ≡ 1 [ZMOD 2] := h0.symm.trans h1
  revert hc; decide

private lemma seqASeries_mul_f5_zmod_two :
    seqASeries (ZMod 2) *
        PowerSeries.expand 5 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) =
      PowerSeries.expand 2 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2)) +
        PowerSeries.X * PowerSeries.expand 2 (by decide)
          (PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2))) := by
  rw [seqASeries_zmod_two, eta_identity_level_ten_zmod_two]
  set f₁ := PowerSeries.pentagonalSeries (ZMod 2)
  have h1 : PowerSeries.expand 2 (by decide) f₁ ^ 3 =
      PowerSeries.expand 2 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2)) := by
    rw [← map_pow, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
  have h2 : PowerSeries.expand 10 (by decide) f₁ * PowerSeries.expand 20 (by decide) f₁ =
      PowerSeries.expand 2 (by decide)
        (PowerSeries.expand 5 (by decide) (PowerSeries.jacobiCubeSeries (ZMod 2))) := by
    have hsq : PowerSeries.expand 10 (by decide) f₁ ^ 2 = PowerSeries.expand 20 (by decide) f₁ :=
      expand_two_mul_zmod_two (by decide)
    rw [← hsq, show ∀ a : (ZMod 2)⟦X⟧, a * a ^ 2 = a ^ 3 from fun a ↦ by ring, ← map_pow,
      PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries, expand_expand_eq]
  rw [h1, mul_assoc PowerSeries.X, h2]

/-- **Corollary 11 (c)** (`arXiv:2505.19991`, `main.tex` line 690): for every $n \ge 0$,
$\sum_{k \in \mathbb{Z}} a(2n - 5\omega_k) \equiv 1 \pmod{2} \iff
n \in \{\Delta_j \mid j \ge 0\}$. -/
theorem cor3_c (n : ℕ) :
    (∑ᶠ k : ℤ, seqA (2 * (n : ℤ) - 5 * omegaInt k)) ≡ 1 [ZMOD 2] ↔
      n ∈ Set.range triangularNat := by
  simp_rw [show ∀ k : ℤ, 2 * (n : ℤ) - 5 * omegaInt k =
    ((2 * n : ℕ) : ℤ) - ((5 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_two_modEq_one_iff, seqA_unsigned_finsum_zmod_two (c := 5) (by decide) (2 * n),
    show 2 * n = 2 * n + 0 by omega, ← PowerSeries.coeff_dissect 2 0 n,
    PowerSeries.dissect_two_zero_of_eq seqASeries_mul_f5_zmod_two,
    coeff_jacobiCubeSeries_zmod_two_eq_one_iff]

/-- **Corollary 11 (d)** (`arXiv:2505.19991`, `main.tex` line 691): for every $n \ge 0$,
$\sum_{k \in \mathbb{Z}} a(2n + 1 - 5\omega_k) \equiv 1 \pmod{2} \iff
n \in \{5\Delta_j \mid j \ge 0\}$. -/
theorem cor3_d (n : ℕ) :
    (∑ᶠ k : ℤ, seqA (2 * (n : ℤ) + 1 - 5 * omegaInt k)) ≡ 1 [ZMOD 2] ↔
      n ∈ Set.range (fun j : ℕ ↦ 5 * triangularNat j) := by
  simp_rw [show ∀ k : ℤ, 2 * (n : ℤ) + 1 - 5 * omegaInt k =
    ((2 * n + 1 : ℕ) : ℤ) - ((5 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_two_modEq_one_iff, seqA_unsigned_finsum_zmod_two (c := 5) (by decide) (2 * n + 1),
    ← PowerSeries.coeff_dissect 2 1 n,
    PowerSeries.dissect_two_one_of_eq seqASeries_mul_f5_zmod_two,
    coeff_expand_zmod_two_eq_one_iff (by decide)]
  refine ⟨fun ⟨r, hr, hr1⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (coeff_jacobiCubeSeries_zmod_two_eq_one_iff r).mp hr1
    exact ⟨j, hr.symm⟩
  · exact ⟨triangularNat j, hj.symm, (coeff_jacobiCubeSeries_zmod_two_eq_one_iff _).mpr ⟨j, rfl⟩⟩

/-! ### Part 4: Corollary 12 (a)--(d) and Discrepancy Repairs -/

/-- **Corollary 12 (a), bilateral $\mathbb{Z}$-sum form** (`arXiv:2505.19991`, `main.tex`
lines 700, 717): for every $n \ge 0$,
$\sum_{k \in \mathbb{Z}} (-1)^k a(2n + 1 - \omega_k) \equiv 0 \pmod{2}$. -/
theorem cor4_a_int (n : ℕ) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * seqA (2 * (n : ℤ) + 1 - omegaInt k)) ≡ 0 [ZMOD 2] := by
  simp_rw [show ∀ k : ℤ, 2 * (n : ℤ) + 1 - omegaInt k =
    ((2 * n + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_two_modEq_zero_iff, seqA_signed_finsum_cast_coeff (c := 1) (by decide) (2 * n + 1),
    PowerSeries.expand_one, AlgHom.id_apply, seqASeries_zmod_two, ← sq, ← expand_two_zmod_two]
  exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)

/-- **Corollary 12 (a)** (`arXiv:2505.19991`, `main.tex` line 700): for every $n \ge 0$,
$\sum_{k \ge 0} (-1)^k a(2n + 1 - \omega_k) \equiv 0 \pmod{2}$. -/
theorem cor4_a (n : ℕ) :
    (∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) * seqA (2 * (n : ℤ) + 1 - (omegaNat k : ℤ))) ≡
      0 [ZMOD 2] := by
  have hlt_nat : ∀ k : ℕ, 4 * n + 4 ≤ k → 2 * n + 1 < omegaNat k := fun k hk ↦ by
    have h2 := two_mul_omegaNat k
    have h1 : 2 * n + 2 ≤ (k + 1) / 2 := by omega
    have h3 : 3 ≤ (3 * k + 2) / 2 := by omega
    nlinarith
  have hcast1 : ((∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) *
      seqA (2 * (n : ℤ) + 1 - (omegaNat k : ℤ)) : ℤ) : ZMod 2) =
      ∑ᶠ k : ℕ, (seqA (2 * (n : ℤ) + 1 - (omegaNat k : ℤ)) : ZMod 2) := by
    rw [Int.finsum_eq_sum_range (B := 4 * n + 4) fun k hk ↦ by
          rw [seqA_of_neg (by have := hlt_nat k hk; omega), mul_zero],
        Int.cast_sum, Int.finsum_eq_sum_range (B := 4 * n + 4) fun k hk ↦ by
          rw [seqA_of_neg (by have := hlt_nat k hk; omega), Int.cast_zero]]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, negOnePow_cast_zmod_two, one_mul]
  have hequiv : (∑ᶠ k : ℕ, (seqA (2 * (n : ℤ) + 1 - (omegaNat k : ℤ)) : ZMod 2)) =
      ∑ᶠ z : ℤ, (seqA (2 * (n : ℤ) + 1 - omegaInt z) : ZMod 2) := by
    simp_rw [fun k : ℕ ↦ show (omegaNat k : ℤ) = omegaInt (omegaNatEquivInt k) by
      rw [omegaNat_eq_pentagonal_equiv, omegaInt_eq_natCast_pentagonal]]
    exact finsum_comp_equiv omegaNatEquivInt
      (f := fun z ↦ (seqA (2 * (n : ℤ) + 1 - omegaInt z) : ZMod 2))
  have hlt_int : ∀ z : ℤ, ((2 * n + 1 : ℕ) : ℤ) < |z| →
      seqA (2 * (n : ℤ) + 1 - omegaInt z) = 0 := fun z hz ↦
    seqA_of_neg (by rw [omegaInt_eq_natCast_pentagonal]; have := nat_lt_pentagonal hz; omega)
  have hcast2 : (∑ᶠ z : ℤ, (seqA (2 * (n : ℤ) + 1 - omegaInt z) : ZMod 2)) =
      ((∑ᶠ z : ℤ, (z.negOnePow : ℤ) * seqA (2 * (n : ℤ) + 1 - omegaInt z) : ℤ) : ZMod 2) := by
    rw [Int.finsum_eq_sum_Icc_symm fun z hz ↦ by rw [hlt_int z hz, Int.cast_zero],
      Int.finsum_eq_sum_Icc_symm fun z hz ↦ by rw [hlt_int z hz, mul_zero], Int.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Int.cast_mul, negOnePow_cast_zmod_two, one_mul]
  rw [zmod_two_modEq_zero_iff, hcast1, hequiv, hcast2]
  exact (zmod_two_modEq_zero_iff _).mp (cor4_a_int n)

private lemma seqASeries_mul_f2_zmod_three :
    seqASeries (ZMod 3) *
        PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries (ZMod 3)) =
      PowerSeries.expand 3 (by decide)
        (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries (ZMod 3)) *
          PowerSeries.invOfUnit (PowerSeries.pentagonalSeries (ZMod 3)) 1) := by
  set f₁ := PowerSeries.pentagonalSeries (ZMod 3)
  set f₂ := PowerSeries.expand 2 (by decide) f₁
  set f₃ := PowerSeries.expand 3 (by decide) f₁
  have hf3 : f₃ = f₁ ^ 3 := (PowerSeries.pentagonalSeries_pow_prime_zmod (by decide)).symm
  have hf3_cc := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 3 (by decide)
  have hf1_cc := PowerSeries.constantCoeff_pentagonalSeries (ZMod 3)
  have hcomm : PowerSeries.expand 2 (by decide) f₃ = PowerSeries.expand 3 (by decide) f₂ := by
    dsimp only [f₂, f₃]; rw [expand_expand_eq, expand_expand_eq]
  have hmul : (seqASeries (ZMod 3) * f₂) * f₃ = PowerSeries.expand 3 (by decide) f₂ := by
    calc (seqASeries (ZMod 3) * f₂) * f₃
        = (seqASeries (ZMod 3) * f₁ ^ 3) * f₂ := by rw [hf3]; ring
      _ = PowerSeries.expand 2 (by decide) f₁ ^ 2 * f₂ := by
          rw [seqASeries_mul_pentagonalSeries_cube (ZMod 3)]
      _ = PowerSeries.expand 2 (by decide) (f₁ ^ 3) := by
          dsimp only [f₂]; rw [← pow_succ, map_pow]
      _ = PowerSeries.expand 3 (by decide) f₂ := by rw [← hf3, hcomm]
  have hinv := congrArg (· * PowerSeries.invOfUnit f₃ 1) hmul
  rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hf3_cc, mul_one] at hinv
  dsimp only [f₁, f₂, f₃] at hinv ⊢
  rw [hinv, map_mul, expand_invOfUnit (by decide) hf1_cc]

/-- **Corollary 12 (b) repaired** (`arXiv:2505.19991`, `main.tex` lines 701, 735): for every
$n \ge 0$, $\sum_{k \in \mathbb{Z}} (-1)^k a(3n + 1 - 2\omega_k) \equiv 0 \pmod{3}$. -/
theorem cor4_b_repaired (n : ℕ) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * seqA (3 * (n : ℤ) + 1 - 2 * omegaInt k)) ≡ 0 [ZMOD 3] := by
  simp_rw [show ∀ k : ℤ, 3 * (n : ℤ) + 1 - 2 * omegaInt k =
    ((3 * n + 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_three_modEq_zero_iff, seqA_signed_finsum_cast_coeff (c := 2) (by decide) (3 * n + 1),
    seqASeries_mul_f2_zmod_three]
  exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)

/-- **Corollary 12 (c) repaired** (`arXiv:2505.19991`, `main.tex` lines 702, 736): for every
$n \ge 0$, $\sum_{k \in \mathbb{Z}} (-1)^k a(3n + 2 - 2\omega_k) \equiv 0 \pmod{6}$. -/
theorem cor4_c_repaired (n : ℕ) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * seqA (3 * (n : ℤ) + 2 - 2 * omegaInt k)) ≡ 0 [ZMOD 6] := by
  simp_rw [show ∀ k : ℤ, 3 * (n : ℤ) + 2 - 2 * omegaInt k =
    ((3 * n + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  have h3 : (∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
      seqA (((3 * n + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * omegaInt k)) ≡ 0 [ZMOD 3] := by
    rw [zmod_three_modEq_zero_iff, seqA_signed_finsum_cast_coeff (c := 2) (by decide) (3 * n + 2),
      seqASeries_mul_f2_zmod_three]
    exact PowerSeries.coeff_expand_of_not_dvd 3 (by decide) _ (by omega)
  have h2 : (∑ᶠ k : ℤ, (k.negOnePow : ℤ) *
      seqA (((3 * n + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * omegaInt k)) ≡ 0 [ZMOD 2] := by
    rw [zmod_two_modEq_zero_iff, seqA_signed_finsum_cast_coeff (c := 2) (by decide) (3 * n + 2),
      seqASeries_zmod_two, expand_two_zmod_two,
      show ∀ f : (ZMod 2)⟦X⟧, f * f ^ 2 = f ^ 3 from fun f ↦ by ring,
      PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]
    refine PowerSeries.coeff_jacobiCubeSeries_eq_zero _ fun k hk ↦ ?_
    have h6 : k * (k + 1) = 6 * n + 4 := by
      have ht := two_mul_triangularNat k; rw [triangularNat_def, hk] at ht; omega
    have hmod := congrArg (· % 3) h6; rw [Nat.mul_mod, Nat.add_mod] at hmod
    set r := k % 3; have hr : r < 3 := Nat.mod_lt k (by decide); interval_cases r <;> omega
  rcases Int.modEq_zero_iff_dvd.mp h2 with ⟨a, ha⟩
  rcases Int.modEq_zero_iff_dvd.mp h3 with ⟨b, hb⟩
  exact Int.modEq_zero_iff_dvd.mpr ⟨a - b, by linarith⟩

/-- **Corollary 12 (d) repaired** (`arXiv:2505.19991`, `main.tex` lines 703, 748): for every
$n \ge 0$, $\sum_{k \in \mathbb{Z}} (-1)^k a(2n + 1 - 3\omega_k) \equiv 0 \pmod{3}$. -/
theorem cor4_d_repaired (n : ℕ) :
    (∑ᶠ k : ℤ, (k.negOnePow : ℤ) * seqA (2 * (n : ℤ) + 1 - 3 * omegaInt k)) ≡ 0 [ZMOD 3] := by
  simp_rw [show ∀ k : ℤ, 2 * (n : ℤ) + 1 - 3 * omegaInt k =
    ((2 * n + 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) * omegaInt k from fun _ ↦ by push_cast; ring]
  rw [zmod_three_modEq_zero_iff, seqA_signed_finsum_cast_coeff (c := 3) (by decide) (2 * n + 1),
    ← PowerSeries.pentagonalSeries_pow_prime_zmod (by decide : Nat.Prime 3),
    seqASeries_mul_pentagonalSeries_cube (ZMod 3), ← map_pow]
  exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

private lemma seqANat_four : seqANat 4 = 32 := by
  rw [seqANat_def, ← Combinatorics.weightedPartitionCompute_eq]; decide

private lemma five_le_omegaInt_of_one_lt_abs {k : ℤ} (hk : 1 < |k|) : 5 ≤ omegaInt k := by
  have h2 := two_mul_omegaInt k
  rcases le_or_gt 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk; nlinarith
  · rw [abs_of_neg h0] at hk; nlinarith

private lemma finsum_seqA_sub_mul_omegaInt_of_le (a b : ℤ) (hb : 1 ≤ b) (hab : a < 5 * b) :
    (∑ᶠ k : ℤ, seqA (a - b * omegaInt k)) = seqA (a - 2 * b) + seqA a + seqA (a - b) := by
  have hsum : (∑ᶠ k : ℤ, seqA (a - b * omegaInt k)) =
      ∑ k ∈ Finset.Icc (-1 : ℤ) 1, seqA (a - b * omegaInt k) :=
    Int.finsum_eq_sum_Icc_symm fun k hk ↦
      seqA_of_neg (by have := five_le_omegaInt_of_one_lt_abs hk; nlinarith)
  have hset : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hsum, hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show omegaInt (-1) = 2 by decide, show omegaInt 0 = 0 by decide,
    show omegaInt 1 = 1 by decide, show a - b * 2 = a - 2 * b by ring,
    show a - b * 0 = a by ring, show a - b * 1 = a - b by ring]
  ring

/-- **Corollary 12 (b) literal-statement disproof** (`arXiv:2505.19991`, `main.tex` line 701):
without $(-1)^k$, $\sum_{k \in \mathbb{Z}} a(3n + 1 - 2\omega_k) \equiv 0 \pmod{3}$ fails at
$n = 1$, where the sum equals $a(0) + a(4) + a(2) = 1 + 32 + 7 = 40 \equiv 1 \pmod 3$. -/
theorem cor4_b_literal_false :
    ¬ (∀ n : ℕ, (∑ᶠ k : ℤ, seqA (3 * (n : ℤ) + 1 - 2 * omegaInt k)) ≡ 0 [ZMOD 3]) := by
  intro h; have h1 := h 1
  rw [Nat.cast_one, finsum_seqA_sub_mul_omegaInt_of_le _ _ (by omega) (by omega)] at h1
  norm_num at h1
  rw [show seqA 4 = 32 by simpa [seqANat_four] using seqA_natCast 4,
    show seqA 2 = 7 by simpa [seqANat_two] using seqA_natCast 2] at h1
  revert h1; decide

/-- **Corollary 12 (c) literal-statement disproof** (`arXiv:2505.19991`, `main.tex` line 702):
without $(-1)^k$, $\sum_{k \in \mathbb{Z}} a(3n + 2 - 2\omega_k) \equiv 0 \pmod{6}$ fails at
$n = 0$, where the sum equals $a(2) + a(0) = 7 + 1 = 8 \equiv 2 \pmod 6$. -/
theorem cor4_c_literal_false :
    ¬ (∀ n : ℕ, (∑ᶠ k : ℤ, seqA (3 * (n : ℤ) + 2 - 2 * omegaInt k)) ≡ 0 [ZMOD 6]) := by
  intro h; have h0 := h 0
  rw [Nat.cast_zero, finsum_seqA_sub_mul_omegaInt_of_le _ _ (by omega) (by omega)] at h0
  norm_num at h0
  rw [show seqA 2 = 7 by simpa [seqANat_two] using seqA_natCast 2] at h0
  revert h0; decide

/-- **Corollary 12 (d) literal-statement disproof** (`arXiv:2505.19991`, `main.tex` line 703):
without $(-1)^k$, $\sum_{k \in \mathbb{Z}} a(2n + 1 - 3\omega_k) \equiv 0 \pmod{3}$ fails at
$n = 1$, where the sum equals $a(3) + a(0) = 16 + 1 = 17 \equiv 2 \pmod 3$. -/
theorem cor4_d_literal_false :
    ¬ (∀ n : ℕ, (∑ᶠ k : ℤ, seqA (2 * (n : ℤ) + 1 - 3 * omegaInt k)) ≡ 0 [ZMOD 3]) := by
  intro h; have h1 := h 1
  rw [Nat.cast_one, finsum_seqA_sub_mul_omegaInt_of_le _ _ (by omega) (by omega)] at h1
  norm_num at h1; rw [seqA_three] at h1; revert h1; decide

end Papers.arxiv_2505_19991
