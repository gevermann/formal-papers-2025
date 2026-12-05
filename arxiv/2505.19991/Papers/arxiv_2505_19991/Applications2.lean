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
import PaperLib.NumberTheory.QSeries.PentagonalDissectionExt
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2505_19991.EtaLevel10
import Papers.arxiv_2505_19991.FineCooper
import Papers.arxiv_2505_19991.ModTwoPowers
import Papers.arxiv_2505_19991.QuintupleDissection

/-!
# Congruence Applications from Jacobi, Gauss, and Ramanujan Theta Series

Formalization of Sections 7.2, 7.3, and 7.4 (`Corollary 13`--`Corollary 18`) of Tewodros
Amdeberhan and Mircea Merca, *From crank to congruences* (`arXiv:2505.19991v1`), proved in Lean
with standard Lean axioms:
* Section 7.2 (`Corollary 13`--`14`): `cor5_a`, `cor5_a_mod25`, `cor5_b`, `cor5_c`, `cor5_d`,
  `cor6_a`--`cor6_d`.
* Section 7.3 (`Corollary 15`--`16`): `sec73_cor1_a`, `sec73_cor1_a_mod25`, `sec73_cor1_b`,
  `sec73_cor1_b_mod25`, `sec73_cor2_a`, `sec73_cor2_b`.
* Section 7.4 (`Corollary 17`--`18`): `sec74_cor1`, `sec74_cor2_a`, `sec74_cor2_a_mod25`,
  `sec74_cor2_b`, `sec74_cor2_b_mod25`, `sec74_cor2_b_six_mod10`.
-/

public section

namespace Papers.arxiv_2505_19991

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Private Bridges and Extraction Infrastructure -/

private noncomputable def crank5Div5Series (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((crankParityDiff (5 * n + 4) / 5 : ℤ) : R)

private lemma coeff_crank5Div5Series (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (crank5Div5Series R) = ((crankParityDiff (5 * n + 4) / 5 : ℤ) : R) := by
  rw [crank5Div5Series, PowerSeries.coeff_mk]

private lemma map_crank5Div5Series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (crank5Div5Series R) = crank5Div5Series S := by
  ext n; rw [PowerSeries.coeff_map, coeff_crank5Div5Series, coeff_crank5Div5Series, map_intCast]

private lemma dissect_five_four_crankParitySeries_int :
    PowerSeries.dissect 5 4 (crankParitySeries ℤ) *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 4 =
      5 * (PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries ℤ) ^ 2) := by
  have h2X : PowerSeries.dissect 5 4 (2 * (PowerSeries.X : ℤ⟦X⟧)) = 0 := by
    ext n; rw [PowerSeries.coeff_dissect, map_zero, ← map_ofNat (PowerSeries.C (R := ℤ)) 2,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; split_ifs <;> [omega; rw [mul_zero]]
  rw [crankParitySeries_eq ℤ, PowerSeries.dissect_add, h2X, zero_add, qPochInf_def]
  exact dissect_five_four_crank_core ℤ

private lemma five_dvd_crankDiff_five_mul_add_four (m : ℤ) :
    (5 : ℤ) ∣ crankDiff (5 * m + 4) := by
  by_cases hm : 0 ≤ m
  · rw [crankDiff_of_nonneg (by omega), show (5 * m + 4).toNat = 5 * m.toNat + 4 by omega]
    set E4 : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 4
    have hcc : PowerSeries.constantCoeff E4 = 1 := by
      dsimp only [E4]; rw [map_pow, PowerSeries.constantCoeff_expand,
        PowerSeries.constantCoeff_pentagonalSeries, one_pow]
    have hmul := congrArg (· * PowerSeries.invOfUnit E4 1) dissect_five_four_crankParitySeries_int
    change _ * E4 * PowerSeries.invOfUnit E4 1 = _ * PowerSeries.invOfUnit E4 1 at hmul
    rw [mul_assoc _ E4 _, PowerSeries.mul_invOfUnit E4 1 hcc, mul_one, mul_assoc (5 : ℤ⟦X⟧)]
      at hmul
    have hn := congrArg (PowerSeries.coeff m.toNat) hmul
    rw [PowerSeries.coeff_dissect, coeff_crankParitySeries,
      ← map_ofNat (PowerSeries.C (R := ℤ)) 5, PowerSeries.coeff_C_mul] at hn
    exact ⟨_, hn⟩
  · rw [crankDiff_of_neg (by omega)]; exact dvd_zero 5

private lemma crank5Div5Series_mul_expand_two_pow_four (R : Type*) [CommRing R] :
    crank5Div5Series R *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 4 =
      PowerSeries.pentagonalSeries R ^ 2 *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries R) ^ 2 := by
  have hz5 : (5 : ℤ⟦X⟧) * crank5Div5Series ℤ = PowerSeries.dissect 5 4 (crankParitySeries ℤ) := by
    ext n; rw [← map_ofNat (PowerSeries.C (R := ℤ)) 5, PowerSeries.coeff_C_mul,
      coeff_crank5Div5Series, PowerSeries.coeff_dissect, coeff_crankParitySeries]
    exact Int.mul_ediv_cancel' (by
      have hd := five_dvd_crankDiff_five_mul_add_four n
      rwa [crankDiff_of_nonneg (by omega), show (5 * (n : ℤ) + 4).toNat = 5 * n + 4 by omega]
        at hd)
  have hZ : crank5Div5Series ℤ *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 4 =
      PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries ℤ) *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries ℤ) ^ 2 := by
    ext n; refine mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) ?_
    have hn := congrArg (PowerSeries.coeff n) dissect_five_four_crankParitySeries_int
    rwa [← hz5, mul_assoc, ← map_ofNat (PowerSeries.C (R := ℤ)) 5, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul] at hn
  simpa only [map_mul, map_pow, map_crank5Div5Series, PowerSeries.map_expand,
    PowerSeries.map_pentagonalSeries] using congrArg (PowerSeries.map (Int.castRingHom R)) hZ

private lemma extendZero_crank5Div5Series (R : Type*) [CommRing R] (m : ℤ) :
    Int.extendZero (fun j ↦ PowerSeries.coeff j (crank5Div5Series R)) m =
      ((crankDiff (5 * m + 4) / 5 : ℤ) : R) := by
  by_cases hm : 0 ≤ m
  · rw [Int.extendZero_of_nonneg _ hm, coeff_crank5Div5Series, crankDiff_of_nonneg (by omega),
      show (5 * m + 4).toNat = 5 * m.toNat + 4 by omega]
  · rw [Int.extendZero_of_neg _ (by omega), crankDiff_of_neg (by omega), Int.zero_ediv,
      Int.cast_zero]

private lemma extendZero_seqASeries (R : Type*) [CommRing R] (m : ℤ) :
    Int.extendZero (fun j ↦ PowerSeries.coeff j (seqASeries R)) m = (seqA m : R) := by
  by_cases hm : 0 ≤ m
  · rw [Int.extendZero_of_nonneg _ hm, coeff_seqASeries, seqA_of_nonneg hm, Int.cast_natCast]
  · rw [Int.extendZero_of_neg _ (by omega), seqA_of_neg (by omega), Int.cast_zero]

private lemma lt_mul_triangularNat {m c k : ℕ} (hc : 0 < c) (hk : m + 1 ≤ k) :
    m < c * triangularNat k := by
  have := two_mul_triangularNat k; exact lt_of_lt_of_le (by nlinarith) (Nat.le_mul_of_pos_left _ hc)

private lemma nat_lt_sq_of_lt_abs {m : ℕ} {k : ℤ} (hk : (m : ℤ) < |k|) : m < k.natAbs ^ 2 := by
  rw [← Int.natCast_natAbs] at hk; nlinarith [show m < k.natAbs by omega]

private lemma nat_lt_pentagonal_of_lt_abs {m : ℕ} {k : ℤ} (hk : (m : ℤ) < |k|) :
    m < pentagonal k := by
  have := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h] at hk; rw [abs_of_neg h] at hk] <;>
    nlinarith

private lemma nat_lt_cooperExp_of_lt_abs {m : ℕ} {k : ℤ} (hk : (m : ℤ) < |k|) :
    m < cooperExp k := by
  suffices (m : ℤ) < cooperExp k by omega
  rw [natCast_cooperExp]
  rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h] at hk; rw [abs_of_neg h] at hk] <;>
    nlinarith

private lemma abs_gt_of_not_mem_Icc {n : ℕ} {k : ℤ} (hk : k ∉ Finset.Icc (-(n : ℤ)) n) :
    (n : ℤ) < |k| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk; exact lt_abs.mpr (by omega)

private lemma coeff_mul_expand_jacobiCube {R : Type*} [CommRing R] (f : R⟦X⟧)
    {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.expand c hc (PowerSeries.pentagonalSeries R ^ 3)) =
      ∑ᶠ k : ℕ, ((-1 : R) ^ k * (2 * k + 1 : R)) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - c * (triangularNat k : ℤ)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hhas : HasSum (fun k : ℕ ↦ ((-1 : R) ^ k * (2 * k + 1 : R)) •
        (PowerSeries.X : R⟦X⟧) ^ (c * (k * (k + 1) / 2)))
      (PowerSeries.expand c hc (PowerSeries.jacobiCubeSeries R)) :=
    (PowerSeries.hasSum_expand (PowerSeries.hasSum_jacobiCubeSeries R) c hc).congr_fun
      fun k ↦ by rw [map_smul, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries R, ← hhas.tsum_eq]
  simpa only [triangularNat_def, Nat.cast_mul] using PowerSeries.coeff_mul_tsum_nat f
    hhas.summable fun k hk ↦ lt_mul_triangularNat (Nat.pos_of_ne_zero hc) hk

private lemma coeff_mul_jacobiCube {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.pentagonalSeries R ^ 3) =
      ∑ᶠ k : ℕ, ((-1 : R) ^ k * (2 * k + 1 : R)) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - (triangularNat k : ℤ)) := by
  simpa only [PowerSeries.expand_one, AlgHom.id_apply, Nat.cast_one, one_mul] using
    coeff_mul_expand_jacobiCube f one_ne_zero n

private lemma coeff_mul_expand_fineSeries {R : Type*} [CommRing R] (f : R⟦X⟧)
    {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.expand c hc (fineSeries R)) =
      ∑ᶠ k : ℤ, ((1 - 6 * k : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - c * (pentagonal k : ℤ)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hhas : HasSum (fun k : ℤ ↦ ((1 - 6 * k : ℤ) : R) •
        (PowerSeries.X : R⟦X⟧) ^ (c * pentagonal k)) (PowerSeries.expand c hc (fineSeries R)) :=
    (PowerSeries.hasSum_expand (hasSum_fineSeries R) c hc).congr_fun fun k ↦ by
      rw [map_zsmul, map_pow, PowerSeries.expand_X, ← pow_mul, zsmul_eq_mul, Algebra.smul_def,
        PowerSeries.algebraMap_eq]
      simp [map_sub, map_one, map_mul, map_ofNat]
  rw [← hhas.tsum_eq]
  simpa only [Nat.cast_mul] using PowerSeries.coeff_mul_tsum_int f hhas.summable fun k hk ↦
    lt_of_lt_of_le (nat_lt_pentagonal_of_lt_abs hk)
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc))

private lemma zmod5_eq_zero_iff_modEq (x : ℤ) : (x : ZMod 5) = 0 ↔ x ≡ 0 [ZMOD 5] := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.modEq_zero_iff_dvd]; norm_cast

private lemma zmod2_eq_zero_iff_modEq (x : ℤ) : (x : ZMod 2) = 0 ↔ x ≡ 0 [ZMOD 2] := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.modEq_zero_iff_dvd]; norm_cast

private lemma zmod5_one_sub_eq (k : ℤ) : ((1 - k : ℤ) : ZMod 5) = ((1 - 6 * k : ℤ) : ZMod 5) := by
  rw [← sub_eq_zero, ← Int.cast_sub, zmod5_eq_zero_iff_modEq, Int.modEq_zero_iff_dvd]
  exact ⟨k, by ring⟩

private lemma finsum_eq_sum_of_zero {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M)
    (hz : ∀ i ∉ s, f i = 0) : (∑ᶠ i : ι, f i) = ∑ i ∈ s, f i :=
  finsum_eq_sum_of_support_subset _ fun i hi ↦
    by_contra fun h ↦ (Function.mem_support.mp hi) (hz i h)

private lemma crank_finsum_factor_cast (R : Type*) [CommRing R] {ι : Type*} (s : Finset ι)
    (w : ι → ℤ) (c n : ℕ) (e : ι → ℕ) (hcut : ∀ i ∉ s, n < c * e i) :
    ∑ᶠ i : ι, w i * crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e i : ℤ)) =
        5 * ∑ᶠ i : ι, w i * (crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e i : ℤ)) / 5) ∧
      ((∑ᶠ i : ι, w i *
          (crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e i : ℤ)) / 5) : ℤ) : R) =
        ∑ᶠ i : ι, (w i : R) * Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series R))
          ((n : ℤ) - (c : ℤ) * (e i : ℤ)) := by
  have hlt : ∀ i ∉ s, (n : ℤ) < (c : ℤ) * (e i : ℤ) := fun i hi ↦ by exact_mod_cast hcut i hi
  have hzC : ∀ i ∉ s, crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e i : ℤ)) = 0 :=
    fun i hi ↦ crankDiff_of_neg (by linarith [hlt i hi])
  have hzE : ∀ i ∉ s, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series R))
      ((n : ℤ) - (c : ℤ) * (e i : ℤ)) = 0 :=
    fun i hi ↦ Int.extendZero_of_neg _ (by linarith [hlt i hi])
  have hid (i : ι) : 5 * ((n : ℤ) - (c : ℤ) * (e i : ℤ)) + 4 =
      5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e i : ℤ) := by ring
  refine ⟨?_, ?_⟩
  · rw [finsum_eq_sum_of_zero s _ fun i hi ↦ by rw [hzC i hi, mul_zero],
      finsum_eq_sum_of_zero s _ fun i hi ↦ by rw [hzC i hi, Int.zero_ediv, mul_zero],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := Int.mul_ediv_cancel'
      (five_dvd_crankDiff_five_mul_add_four ((n : ℤ) - (c : ℤ) * (e i : ℤ)))
    rw [hid] at hd; conv_lhs => rw [← hd]
    ring
  · rw [finsum_eq_sum_of_zero s _ fun i hi ↦ by rw [hzC i hi, Int.zero_ediv, mul_zero],
      finsum_eq_sum_of_zero s _ fun i hi ↦ by rw [hzE i hi, mul_zero], Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Int.cast_mul, extendZero_crank5Div5Series, hid]

private lemma crank_finsum_dvd_mod5 {ι : Type*} (s : Finset ι) (w : ι → ℤ) {c n : ℕ}
    (e : ι → ℕ) (hcut : ∀ i ∉ s, n < c * e i)
    (h0 : (∑ᶠ i : ι, (w i : ZMod 5) * Int.extendZero
      (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
      ((n : ℤ) - (c : ℤ) * (e i : ℤ))) = 0) :
    let S := ∑ᶠ i : ι, w i * crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e i : ℤ))
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  obtain ⟨hfac, hcast⟩ := crank_finsum_factor_cast (ZMod 5) s w c n e hcut
  exact ⟨⟨_, hfac⟩, by
    rw [hfac, Int.mul_ediv_cancel_left _ (by decide), ← zmod5_eq_zero_iff_modEq, hcast]; exact h0⟩

private lemma crank_int_dvd_mod5 {n c : ℕ} {e : ℤ → ℕ}
    (he : ∀ k : ℤ, (n : ℤ) < |k| → n < e k) (w : ℤ → ℤ) (hc : 0 < c)
    (h0 : (∑ᶠ k : ℤ, (w k : ZMod 5) * Int.extendZero
      (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
      ((n : ℤ) - (c : ℤ) * (e k : ℤ))) = 0) :
    let S := ∑ᶠ k : ℤ, w k * crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (e k : ℤ))
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] :=
  crank_finsum_dvd_mod5 (Finset.Icc (-(n : ℤ)) n) w e
    (fun k hk ↦ lt_of_lt_of_le (he k (abs_gt_of_not_mem_Icc hk)) (Nat.le_mul_of_pos_left _ hc)) h0

private lemma crank_nat_const_mod2 {n c : ℕ} (hc : 0 < c)
    (h0 : (∑ᶠ k : ℕ, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 2)))
      ((n : ℤ) - (c : ℤ) * (triangularNat k : ℤ))) = 0) :
    ∑ᶠ k : ℕ, crankDiff (5 * (n : ℤ) + 4 - (5 * (c : ℤ)) * (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  obtain ⟨hfac, hcast⟩ := crank_finsum_factor_cast (ZMod 2) (Finset.range (n + 1)) (fun _ ↦ 1)
    c n triangularNat fun k hk ↦ lt_mul_triangularNat hc (by rw [Finset.mem_range] at hk; omega)
  simp only [one_mul, Int.cast_one] at hfac hcast
  rw [hfac, ← zmod2_eq_zero_iff_modEq, Int.cast_mul, Int.cast_ofNat,
    show (5 : ZMod 2) = 1 from rfl, one_mul, hcast]; exact h0

private lemma zmod_two_intCast_unit_odd (k : ℕ) :
    ((-1 : ZMod 2) ^ k * (2 * (k : ZMod 2) + 1)) = 1 := by
  rw [show (-1 : ZMod 2) = 1 from rfl, one_pow, show (2 : ZMod 2) = 0 from rfl, zero_mul,
    zero_add, one_mul]

private lemma coeff_crank5Div5_expand_jacobiCube_zmod2 {c : ℕ} (hc : c ≠ 0) (n : ℕ) :
    (∑ᶠ k : ℕ, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 2)))
        ((n : ℤ) - c * (triangularNat k : ℤ))) =
      PowerSeries.coeff n (crank5Div5Series (ZMod 2) *
        PowerSeries.expand c hc (PowerSeries.pentagonalSeries (ZMod 2) ^ 3)) := by
  rw [coeff_mul_expand_jacobiCube]
  exact congrArg finsum (funext fun k ↦ by rw [zmod_two_intCast_unit_odd k, one_mul])

private lemma seqA_nat_sum_zmod2 (m c : ℕ) (hc : 0 < c) :
    ((∑ᶠ k : ℕ, seqA ((m : ℤ) - (c : ℤ) * (triangularNat k : ℤ)) : ℤ) : ZMod 2) =
      PowerSeries.coeff m (seqASeries (ZMod 2) *
        PowerSeries.expand c hc.ne' (PowerSeries.pentagonalSeries (ZMod 2) ^ 3)) := by
  rw [coeff_mul_expand_jacobiCube, Int.finsum_eq_sum_range (B := m + 1) fun k hk ↦ by
      have := lt_mul_triangularNat hc hk; rw [seqA_of_neg (by omega)],
    Int.finsum_eq_sum_range (B := m + 1) fun k hk ↦ by
      have := lt_mul_triangularNat hc hk; rw [Int.extendZero_of_neg _ (by omega), mul_zero],
    Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zmod_two_intCast_unit_odd k, one_mul, extendZero_seqASeries]

private lemma zmod5_five_eq_zero : (5 : (ZMod 5)⟦X⟧) = 0 := by
  rw [← map_ofNat (PowerSeries.C (R := ZMod 5)) 5, show (5 : ZMod 5) = 0 from rfl, map_zero]

private lemma coeff_eq_zero_of_dissect_eq_zero {R : Type*} [Semiring R] {f : R⟦X⟧}
    {m r n : ℕ} (hn : n % m = r) (hd : PowerSeries.dissect m r f = 0) :
    PowerSeries.coeff n f = 0 := by
  rw [← Nat.div_add_mod n m, hn, ← PowerSeries.coeff_dissect, hd, map_zero]

private lemma coeff_dissect_five_mul_expand_eq_zero {R : Type*} [CommRing R] {A B : R⟦X⟧}
    {r₁ r₂ n : ℕ} (hr₁ : r₁ < 5) (hr₂ : r₂ < 5) (hn : n % 5 = r₁ ∨ n % 5 = r₂)
    (h1 : PowerSeries.dissect 5 r₁ A = 0) (h2 : PowerSeries.dissect 5 r₂ A = 0) :
    PowerSeries.coeff n (A * PowerSeries.expand 5 (NeZero.ne 5) B) = 0 := by
  rcases hn with h | h
  · exact coeff_eq_zero_of_dissect_eq_zero h (by
      rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) hr₁, h1, zero_mul])
  · exact coeff_eq_zero_of_dissect_eq_zero h (by
      rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) hr₂, h2, zero_mul])

private lemma coeff_odd_eq_zero_of_mul_expand_two_eq {R : Type*} [CommRing R]
    {H E F : R⟦X⟧} (hE : IsUnit E)
    (heq : H * PowerSeries.expand 2 (NeZero.ne 2) E = PowerSeries.expand 2 (NeZero.ne 2) F)
    {n : ℕ} (hn : n % 2 = 1) : PowerSeries.coeff n H = 0 := by
  have hdis : PowerSeries.dissect 2 1 H * E = 0 := by
    rw [← PowerSeries.dissect_mul_expand (NeZero.ne 2) (by decide : 1 < 2), heq]
    ext m; rw [PowerSeries.coeff_dissect, map_zero]
    exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) F (by omega)
  exact coeff_eq_zero_of_dissect_eq_zero hn (hE.mul_right_cancel (by simpa using hdis))

private lemma coeff_odd_crank5Div5_mul_expand_five_zmod2 {G : (ZMod 2)⟦X⟧} (H : (ZMod 2)⟦X⟧)
    {n : ℕ} (hn : n % 2 = 1)
    (hGH : PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries (ZMod 2)) *
        PowerSeries.expand 5 (NeZero.ne 5) G *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries (ZMod 2)) ^ 2 =
      PowerSeries.expand 2 (NeZero.ne 2) H) :
    PowerSeries.coeff n
      (crank5Div5Series (ZMod 2) * PowerSeries.expand 5 (NeZero.ne 5) G) = 0 := by
  set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
  set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
  have heq : (crank5Div5Series (ZMod 2) * PowerSeries.expand 5 (NeZero.ne 5) G) *
        PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 4) =
      PowerSeries.expand 2 (NeZero.ne 2) (f₁ * H) := by
    rw [show (crank5Div5Series (ZMod 2) * PowerSeries.expand 5 (NeZero.ne 5) G) *
          PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 4) =
        (crank5Div5Series (ZMod 2) * f₂ ^ 4) * PowerSeries.expand 5 (NeZero.ne 5) G by
        rw [map_pow]; ring, crank5Div5Series_mul_expand_two_pow_four (ZMod 2),
      PowerSeries.pentagonalSeries_pow_prime_zmod (p := 2) (by decide),
      show f₂ * PowerSeries.expand 5 (NeZero.ne 5) f₁ *
          PowerSeries.expand 10 (NeZero.ne 10) f₁ ^ 2 * PowerSeries.expand 5 (NeZero.ne 5) G =
        f₂ * (PowerSeries.expand 5 (NeZero.ne 5) f₁ * PowerSeries.expand 5 (NeZero.ne 5) G *
          PowerSeries.expand 10 (NeZero.ne 10) f₁ ^ 2) by ring, hGH, map_mul]
  exact coeff_odd_eq_zero_of_mul_expand_two_eq
    ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 4) heq hn

private lemma dissect_five_expand_two_pentagonalSeries {R : Type*} [CommRing R] {r : ℕ}
    (hr : r = 1 ∨ r = 3) :
    PowerSeries.dissect 5 r
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, map_zero]; by_cases hdvd : 2 ∣ 5 * n + r
  · obtain ⟨t, ht⟩ := hdvd; rw [ht, PowerSeries.coeff_expand_mul]; rcases hr with rfl | rfl
    · exact coeff_eq_zero_of_dissect_eq_zero (by omega)
        (PowerSeries.dissect_five_three_pentagonalSeries R)
    · exact coeff_eq_zero_of_dissect_eq_zero (by omega)
        (PowerSeries.dissect_five_four_pentagonalSeries R)
  · exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hdvd

private lemma dissect_five_two_three_rescale_neg_one_ramanujanPhi {R : Type*} [CommRing R]
    {r : ℕ} (hr : r = 2 ∨ r = 3) :
    PowerSeries.dissect 5 r (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, PowerSeries.coeff_rescale, map_zero]
  suffices hnsq : ¬ IsSquare (5 * n + r) by
    rw [PowerSeries.coeff_ramanujanPhi_eq_zero R hnsq, mul_zero]
  rintro ⟨k, hk⟩
  have hmod : (k % 5) ^ 2 % 5 = r := by
    have := congrArg (· % 5) (show k ^ 2 = 5 * n + r by linarith)
    rw [Nat.pow_mod] at this; rcases hr with rfl | rfl <;> omega
  set u := k % 5; have hu : u < 5 := Nat.mod_lt k (by decide)
  interval_cases u <;> rcases hr with rfl | rfl <;> omega

private lemma expand_two_pentagonalSeries_pow_five_zmod_five :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 5)) ^ 5 =
      PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries (ZMod 5)) := by
  have h5 := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
    (PowerSeries.pentagonalSeries_pow_prime_zmod (p := 5) (by decide))
  rwa [map_pow, expand_expand_eq] at h5

private lemma crank5Div5Series_zmod5 :
    crank5Div5Series (ZMod 5) =
      (PowerSeries.pentagonalSeries (ZMod 5) ^ 2 *
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 5))) *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries (ZMod 5) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries (ZMod 5))) := by
  set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
  set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
  set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
  refine (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 10)).mul_right_cancel ?_
  calc crank5Div5Series (ZMod 5) * f₁₀
      = (crank5Div5Series (ZMod 5) * f₂ ^ 4) * f₂ := by
        dsimp only [f₁₀]; rw [← expand_two_pentagonalSeries_pow_five_zmod_five]; ring
    _ = (f₁ ^ 2 * f₂) * PowerSeries.expand 5 (NeZero.ne 5) (f₁ * f₂) * f₁₀ := by
        rw [crank5Div5Series_mul_expand_two_pow_four (ZMod 5), map_mul, expand_expand_eq]; ring

private lemma int_mod25_of_five_dvd {x : ℤ} (h5 : (5 : ℤ) ∣ x) (hq : x / 5 ≡ 0 [ZMOD 5]) :
    x ≡ 0 [ZMOD 25] := by
  rw [Int.modEq_zero_iff_dvd] at hq ⊢; obtain ⟨k, hk⟩ := hq
  have := Int.mul_ediv_cancel' h5; exact ⟨k, by linarith⟩

/-! ### Section 7.2: Jacobi's Identity (Corollaries 13--14) -/

/-- If $n \equiv 1$ or $3 \pmod 5$, then $5 \mid S$ and $S / 5 \equiv 0 \pmod 5$ for
$S = \sum_{k \ge 0} (-1)^k (2k + 1) C(5n + 4 - 5\Delta_k)$. -/
theorem cor5_a {n : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 3) :
    let S := ∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1) *
      crankDiff (5 * (n : ℤ) + 4 - 5 * (triangularNat k : ℤ))
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  have h0 : (∑ᶠ k : ℕ, (((k : ℤ).negOnePow * (2 * (k : ℤ) + 1) : ℤ) : ZMod 5) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
          ((n : ℤ) - (1 : ℕ) * (triangularNat k : ℤ))) = 0 := by
    suffices h : PowerSeries.coeff n
        (crank5Div5Series (ZMod 5) * PowerSeries.pentagonalSeries (ZMod 5) ^ 3) = 0 by
      simpa only [Nat.cast_one, one_mul, Int.coe_negOnePow_natCast, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_ofNat, Int.cast_natCast,
        coeff_mul_jacobiCube] using h
    set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
    set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    have hid : crank5Div5Series (ZMod 5) * f₁ ^ 3 =
        PowerSeries.expand 5 (NeZero.ne 5) (f₁ ^ 2 * f₂) * f₂ := by
      rw [crank5Div5Series_zmod5, map_mul, expand_expand_eq, map_mul, map_pow, expand_expand_eq,
        show (f₁ ^ 2 * f₂) * (f₅ * f₁₀) * f₁ ^ 3 = f₁ ^ 5 * f₅ * f₁₀ * f₂ by ring,
        PowerSeries.pentagonalSeries_pow_prime_zmod (p := 5) (by decide)]; ring
    rw [hid]
    rcases hn with h | h <;> exact coeff_eq_zero_of_dissect_eq_zero h (by
      rw [PowerSeries.dissect_expand_mul (NeZero.ne 5) (by decide),
        dissect_five_expand_two_pentagonalSeries (by simp), mul_zero])
  simpa only [Nat.cast_one, mul_one] using crank_finsum_dvd_mod5 (Finset.range (n + 1))
    (fun k ↦ ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1)) triangularNat
    (fun k hk ↦ lt_mul_triangularNat one_pos (by rw [Finset.mem_range] at hk; omega)) h0

/-- Combined modulo-$25$ form of `cor5_a`:
$\sum_{k \ge 0} (-1)^k (2k + 1) C(5n + 4 - 5\Delta_k) \equiv 0 \pmod{25}$. -/
theorem cor5_a_mod25 {n : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 3) :
    ∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1) *
      crankDiff (5 * (n : ℤ) + 4 - 5 * (triangularNat k : ℤ)) ≡ 0 [ZMOD 25] :=
  int_mod25_of_five_dvd (cor5_a hn).1 (cor5_a hn).2

/-- If $n \equiv 2$ or $3 \pmod 5$, then
$\sum_{k \ge 0} (-1)^k (2k + 1) C(5n + 4 - 10\Delta_k) = 0$. -/
theorem cor5_b {n : ℕ} (hn : n % 5 = 2 ∨ n % 5 = 3) :
    ∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1) *
      crankDiff (5 * (n : ℤ) + 4 - 10 * (triangularNat k : ℤ)) = 0 := by
  obtain ⟨hfac, h0⟩ := crank_finsum_factor_cast ℤ (Finset.range (n + 1))
    (fun k ↦ ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1)) 2 n triangularNat
    fun k hk ↦ lt_mul_triangularNat two_pos (by rw [Finset.mem_range] at hk; omega)
  simp only [Int.cast_id, Nat.cast_ofNat, show (5 * 2 : ℤ) = 10 by norm_num] at hfac h0
  set f₁ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
  set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
  set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
  have hid : crank5Div5Series ℤ * PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 3) =
      PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ) *
        PowerSeries.expand 5 (NeZero.ne 5) (f₁ * f₂ ^ 2) := by
    refine (PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).mul_right_cancel ?_
    rw [show crank5Div5Series ℤ * PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 3) * f₂ =
        crank5Div5Series ℤ * f₂ ^ 4 by rw [map_pow]; change _ * f₂ ^ 3 * f₂ = _; ring,
      crank5Div5Series_mul_expand_two_pow_four ℤ, map_mul, map_pow, expand_expand_eq]
    rw [show PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ) * (f₅ * f₁₀ ^ 2) * f₂ =
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ) * f₂) * (f₅ * f₁₀ ^ 2) by ring,
      PowerSeries.rescale_neg_one_ramanujanPhi_mul]; ring
  have hc : PowerSeries.coeff n (crank5Div5Series ℤ *
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ ^ 3)) = 0 := by
    rw [hid]; exact coeff_dissect_five_mul_expand_eq_zero (by decide) (by decide) hn
      (dissect_five_two_three_rescale_neg_one_ramanujanPhi (Or.inl rfl))
      (dissect_five_two_three_rescale_neg_one_ramanujanPhi (Or.inr rfl))
  rw [hfac, h0, ← mul_zero (5 : ℤ)]; congr 1; rw [coeff_mul_expand_jacobiCube] at hc
  simpa only [Int.coe_negOnePow_natCast, Nat.cast_ofNat] using hc

/-- If $n \not\equiv 0 \pmod 5$, then $\sum_{k \ge 0} C(5n + 4 - 10\Delta_k) \equiv 0 \pmod 2$. -/
theorem cor5_c {n : ℕ} (hn : n % 5 ≠ 0) :
    ∑ᶠ k : ℕ, crankDiff (5 * (n : ℤ) + 4 - 10 * (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  have h0 : (∑ᶠ k : ℕ, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 2)))
        ((n : ℤ) - (2 : ℕ) * (triangularNat k : ℤ))) = 0 := by
    set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
    set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    have hid : crank5Div5Series (ZMod 2) * PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 3) =
        PowerSeries.expand 5 (NeZero.ne 5) (f₁ * f₂ ^ 2) := by
      refine (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)).mul_right_cancel ?_
      rw [show crank5Div5Series (ZMod 2) * PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 3) * f₂ =
          crank5Div5Series (ZMod 2) * f₂ ^ 4 by rw [map_pow]; change _ * f₂ ^ 3 * f₂ = _; ring,
        crank5Div5Series_mul_expand_two_pow_four (ZMod 2),
        PowerSeries.pentagonalSeries_pow_prime_zmod (p := 2) (by decide),
        map_mul, map_pow, expand_expand_eq]; change f₂ * _ * _ = _; ring
    rw [coeff_crank5Div5_expand_jacobiCube_zmod2 (NeZero.ne 2) n, hid]
    exact PowerSeries.coeff_expand_of_not_dvd 5 (NeZero.ne 5) _
      (Nat.dvd_iff_mod_eq_zero.not.mpr hn)
  simpa only [Nat.cast_ofNat, show (5 * 2 : ℤ) = 10 by norm_num] using
    crank_nat_const_mod2 two_pos h0

/-- If $n \equiv 1 \pmod 2$, then $\sum_{k \ge 0} C(5n + 4 - 25\Delta_k) \equiv 0 \pmod 2$. -/
theorem cor5_d {n : ℕ} (hn : n % 2 = 1) :
    ∑ᶠ k : ℕ, crankDiff (5 * (n : ℤ) + 4 - 25 * (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  have h0 : (∑ᶠ k : ℕ, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 2)))
        ((n : ℤ) - (5 : ℕ) * (triangularNat k : ℤ))) = 0 := by
    rw [coeff_crank5Div5_expand_jacobiCube_zmod2 (NeZero.ne 5) n]
    set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    refine coeff_odd_crank5Div5_mul_expand_five_zmod2 (f₁₀ ^ 2) hn ?_
    calc f₅ * PowerSeries.expand 5 (NeZero.ne 5) (f₁ ^ 3) * f₁₀ ^ 2
        = (f₅ ^ 2) ^ 2 * f₁₀ ^ 2 := by rw [map_pow]; ring
      _ = (f₁₀ ^ 2) ^ 2 := by rw [← expand_two_zmod_two f₅, expand_expand_eq]; ring
      _ = PowerSeries.expand 2 (NeZero.ne 2) (f₁₀ ^ 2) := by rw [map_pow, expand_two_zmod_two f₁₀]
  simpa only [Nat.cast_ofNat, show (5 * 5 : ℤ) = 25 by norm_num] using
    crank_nat_const_mod2 (by decide) h0

/-- For every $n \in \mathbb{N}$,
$\sum_{k \ge 0} (-1)^k (2k + 1) a(2n + 1 - \Delta_k) = 0$. -/
theorem cor6_a (n : ℕ) :
    ∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1) *
      seqA (2 * (n : ℤ) + 1 - (triangularNat k : ℤ)) = 0 := by
  rw [show (∑ᶠ k : ℕ, ((k : ℤ).negOnePow : ℤ) * (2 * (k : ℤ) + 1) *
        seqA (2 * (n : ℤ) + 1 - (triangularNat k : ℤ))) =
      PowerSeries.coeff (2 * n + 1) (seqASeries ℤ * PowerSeries.pentagonalSeries ℤ ^ 3) by
    rw [coeff_mul_jacobiCube]; refine congrArg finsum (funext fun k ↦ ?_)
    rw [Int.coe_negOnePow_natCast, extendZero_seqASeries]; push_cast; rfl,
    seqASeries_mul_pentagonalSeries_cube ℤ, ← map_pow]
  exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)

private lemma seqASeries_mul_cube_zmod2 :
    seqASeries (ZMod 2) * PowerSeries.pentagonalSeries (ZMod 2) ^ 3 =
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries (ZMod 2)) := by
  rw [seqASeries_mul_pentagonalSeries_cube (ZMod 2), ← map_pow,
    PowerSeries.pentagonalSeries_pow_prime_zmod (p := 2) (by decide), expand_expand_eq]

/-- Parity characterization of $\sum_{k \ge 0} a(4n - \Delta_k)$: odd iff $n$ is pentagonal. -/
theorem cor6_b (n : ℕ) :
    ∑ᶠ k : ℕ, seqA (4 * (n : ℤ) - (triangularNat k : ℤ)) ≡ 1 [ZMOD 2] ↔ n ∈ Set.range omegaNat := by
  have hmod : (∑ᶠ k : ℕ, seqA (4 * (n : ℤ) - (triangularNat k : ℤ)) ≡ 1 [ZMOD 2]) ↔
      ((∑ᶠ k : ℕ, seqA (4 * (n : ℤ) - (triangularNat k : ℤ)) : ℤ) : ZMod 2) = 1 := by
    rw [← Int.cast_one (R := ZMod 2), ZMod.intCast_eq_intCast_iff]; norm_cast
  have heq := seqA_nat_sum_zmod2 (4 * n) 1 one_pos
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, PowerSeries.expand_one,
    AlgHom.id_apply] at heq
  rw [hmod, heq, seqASeries_mul_cube_zmod2, PowerSeries.coeff_expand_mul,
    range_omegaNat_eq_range_pentagonal]
  constructor
  · intro h1; by_contra hnot
    rw [PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) hnot] at h1; exact zero_ne_one h1
  · rintro ⟨k, rfl⟩; rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]

/-- For every $n \in \mathbb{N}$, $\sum_{k \ge 0} a(4n + 2 - \Delta_k) \equiv 0 \pmod 2$. -/
theorem cor6_c (n : ℕ) :
    ∑ᶠ k : ℕ, seqA (4 * (n : ℤ) + 2 - (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  rw [← zmod2_eq_zero_iff_modEq]; have heq := seqA_nat_sum_zmod2 (4 * n + 2) 1 one_pos
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_mul,
    PowerSeries.expand_one, AlgHom.id_apply] at heq; rw [heq, seqASeries_mul_cube_zmod2]
  exact PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)

private lemma tri_add_four_pentagonal_ne_five_add_two {n k : ℕ} {j : ℤ} (hn : n % 5 ≠ 1) :
    k * (k + 1) / 2 + 4 * pentagonal j ≠ 5 * n + 2 := by
  intro heq
  have hD := two_mul_triangularNat k; rw [triangularNat_def] at hD
  have hW := two_mul_natCast_pentagonal j; set x : ℤ := 2 * (k : ℤ) + 1; set y : ℤ := 6 * j - 1
  have hxy : 3 * x ^ 2 + 4 * y ^ 2 = 120 * (n : ℤ) + 55 := by
    have hsum : ((k * (k + 1) / 2 : ℕ) : ℤ) + 4 * (pentagonal j : ℤ) = 5 * (n : ℤ) + 2 := by
      exact_mod_cast heq
    have hD' : 2 * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast hD
    dsimp only [x, y]; nlinarith
  have hz : ∀ a b : ZMod 5, 3 * a ^ 2 + 4 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have h5 := hz (x : ZMod 5) (y : ZMod 5) (by
    rw [← Int.cast_ofNat 3, ← Int.cast_ofNat 4, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul,
      ← Int.cast_mul, ← Int.cast_add, hxy, zmod5_eq_zero_iff_modEq, Int.modEq_zero_iff_dvd]
    exact ⟨24 * (n : ℤ) + 11, by ring⟩)
  simp only [zmod5_eq_zero_iff_modEq, Int.modEq_zero_iff_dvd] at h5
  obtain ⟨a, ha⟩ := h5.1; obtain ⟨b, hb⟩ := h5.2; have h25 : (25 : ℤ) ∣ 120 * (n : ℤ) + 55 := by
    rw [← hxy, ha, hb]; exact ⟨3 * a ^ 2 + 4 * b ^ 2, by ring⟩
  exact hn (by omega)

/-- If $n \not\equiv 1 \pmod 5$, then
$\sum_{k \ge 0} a(5n + 2 - 2\Delta_k) \equiv 0 \pmod 2$. -/
theorem cor6_d {n : ℕ} (hn : n % 5 ≠ 1) :
    ∑ᶠ k : ℕ, seqA (5 * (n : ℤ) + 2 - 2 * (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  rw [← zmod2_eq_zero_iff_modEq]; have heq := seqA_nat_sum_zmod2 (5 * n + 2) 2 two_pos
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at heq
  set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
  have hid : seqASeries (ZMod 2) * PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 3) =
      PowerSeries.jacobiCubeSeries (ZMod 2) * PowerSeries.expand 4 (NeZero.ne 4) f₁ := by
    rw [seqASeries_zmod_two, expand_two_zmod_two (f₁ ^ 3),
      ← PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries (ZMod 2),
      ← expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) f₁, expand_two_zmod_two,
      expand_two_zmod_two]; ring
  rw [heq, hid, PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; by_contra hne
  have hp1 := left_ne_zero_of_mul hne; have hp2 := right_ne_zero_of_mul hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k * (k + 1) / 2 = p.1 := by
    by_contra hnone; push Not at hnone
    exact hp1 (PowerSeries.coeff_jacobiCubeSeries_eq_zero (ZMod 2) hnone)
  obtain ⟨m, hm⟩ : 4 ∣ p.2 := by
    by_contra hnd; exact hp2 (PowerSeries.coeff_expand_of_not_dvd 4 (NeZero.ne 4) f₁ hnd)
  have hm_coeff : PowerSeries.coeff m f₁ ≠ 0 := by rwa [hm, PowerSeries.coeff_expand_mul] at hp2
  obtain ⟨j, hj⟩ : m ∈ Set.range pentagonal := by
    by_contra hnot; exact hm_coeff (PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) hnot)
  exact tri_add_four_pentagonal_ne_five_add_two hn (by rw [hk, hj, ← hm]; exact hp)

/-! ### Section 7.3: Gauss Theta Series (Corollaries 15--16) -/

/-- If $n \equiv 4 \pmod 5$, then $5 \mid S$ and $S / 5 \equiv 0 \pmod 5$ for
$S = \sum_{k \in \mathbb{Z}} (-1)^k C(5n + 4 - 5k^2)$. -/
theorem sec73_cor1_a {n : ℕ} (hn : n % 5 = 4) :
    let S := ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (5 * (n : ℤ) + 4 - 5 * k ^ 2)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  have h0 : (∑ᶠ k : ℤ, ((k.negOnePow : ℤ) : ZMod 5) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
          ((n : ℤ) - (1 : ℕ) * (k.natAbs ^ 2 : ℤ))) = 0 := by
    suffices h : PowerSeries.coeff n (crank5Div5Series (ZMod 5) *
        PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5))) = 0 by
      simpa only [Nat.cast_one, one_mul, Int.natAbs_sq, Units.smul_def, zsmul_eq_mul,
        PowerSeries.coeff_mul_rescale_neg_one_ramanujanPhi] using h
    set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
    set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    have hid : crank5Div5Series (ZMod 5) *
          PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5)) =
        PowerSeries.invOfUnit f₁ 1 * PowerSeries.expand 5 (NeZero.ne 5) (f₁ ^ 2 * f₂) := by
      refine (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 2)).mul_right_cancel ?_
      have hi := PowerSeries.mul_invOfUnit f₁ 1
        (PowerSeries.constantCoeff_pentagonalSeries (ZMod 5))
      rw [crank5Div5Series_zmod5, map_mul, expand_expand_eq, map_mul, map_pow, expand_expand_eq,
        show (f₁ ^ 2 * f₂) * (f₅ * f₁₀) *
            PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5)) * f₂ =
          f₁ ^ 2 * (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5)) * f₂) *
            (f₅ * f₁₀) * f₂ by ring,
        PowerSeries.rescale_neg_one_ramanujanPhi_mul, show f₁ ^ 2 * f₁ ^ 2 * (f₅ * f₁₀) * f₂ =
          PowerSeries.invOfUnit f₁ 1 * f₁ ^ 5 * (f₅ * f₁₀) * f₂ by
          rw [show f₁ ^ 2 * f₁ ^ 2 = f₁ ^ 4 * 1 by ring, ← hi]; ring,
        PowerSeries.pentagonalSeries_pow_prime_zmod (p := 5) (by decide)]; ring
    have hdis_inv : PowerSeries.dissect 5 4 (PowerSeries.invOfUnit f₁ 1) = 0 := by
      have h := dissect_five_four_partition (ZMod 5); rw [zmod5_five_eq_zero, zero_mul] at h
      exact ((PowerSeries.isUnit_pentagonalSeries (ZMod 5)).pow 6).mul_right_cancel
        (by simpa using h)
    rw [hid]; exact coeff_eq_zero_of_dissect_eq_zero hn (by
      rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide), hdis_inv, zero_mul])
  simpa only [Nat.cast_pow, Int.natAbs_sq, Nat.cast_one, mul_one, one_mul] using
    crank_int_dvd_mod5 (fun _ hk ↦ nat_lt_sq_of_lt_abs hk) (fun k ↦ (k.negOnePow : ℤ)) one_pos h0

/-- Combined modulo-$25$ form of `sec73_cor1_a`:
$\sum_{k \in \mathbb{Z}} (-1)^k C(5n + 4 - 5k^2) \equiv 0 \pmod{25}$. -/
theorem sec73_cor1_a_mod25 {n : ℕ} (hn : n % 5 = 4) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (5 * (n : ℤ) + 4 - 5 * k ^ 2) ≡ 0 [ZMOD 25] :=
  int_mod25_of_five_dvd (sec73_cor1_a hn).1 (sec73_cor1_a hn).2

private lemma dissect_five_four_f1_cube_mul_rescale_zmod5 :
    PowerSeries.dissect 5 4 (PowerSeries.pentagonalSeries (ZMod 5) ^ 3 *
        PowerSeries.rescale (-1) (PowerSeries.pentagonalSeries (ZMod 5))) = 0 := by
  set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
  set A₀ := PowerSeries.expand 5 (NeZero.ne 5) f₁ ^ 3 *
    (Ring.inverse (PowerSeries.rogersRamanujan (ZMod 5)) ^ 3 -
      3 * PowerSeries.X * PowerSeries.rogersRamanujan (ZMod 5) ^ 2)
  set A₁ := PowerSeries.expand 5 (NeZero.ne 5) f₁ ^ 3 *
    (-3 * Ring.inverse (PowerSeries.rogersRamanujan (ZMod 5)) ^ 2 -
      PowerSeries.X * PowerSeries.rogersRamanujan (ZMod 5) ^ 3)
  have hcube : f₁ ^ 3 = PowerSeries.expand 5 (NeZero.ne 5) A₀ +
      PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) A₁ := by
    have hc := pentagonalSeries_cube_quintisection (ZMod 5)
    rw [zmod5_five_eq_zero, zero_mul, add_zero] at hc; dsimp only [A₀, A₁]
    simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat, PowerSeries.expand_X,
      expand_expand_eq]; rw [hc]; ring
  ext m; rw [PowerSeries.coeff_dissect, map_zero, hcube, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨p1, p2⟩ hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; by_contra hne
  have hp1_mod : p1 % 5 = 0 ∨ p1 % 5 = 1 := by
    by_contra hnot; apply left_ne_zero_of_mul hne
    rw [map_add, PowerSeries.coeff_expand_of_not_dvd 5 (NeZero.ne 5) A₀ (by omega), zero_add]
    rcases p1 with _ | t
    · exact absurd (Or.inl rfl) hnot
    · rw [PowerSeries.coeff_succ_X_mul]
      exact PowerSeries.coeff_expand_of_not_dvd 5 (NeZero.ne 5) A₁ (by omega)
  have hp2 := right_ne_zero_of_mul hne; rw [PowerSeries.coeff_rescale] at hp2
  rcases (show p2 % 5 = 3 ∨ p2 % 5 = 4 by omega) with h3 | h4 <;> apply hp2
  · rw [coeff_eq_zero_of_dissect_eq_zero h3
        (PowerSeries.dissect_five_three_pentagonalSeries (ZMod 5)), mul_zero]
  · rw [coeff_eq_zero_of_dissect_eq_zero h4
        (PowerSeries.dissect_five_four_pentagonalSeries (ZMod 5)), mul_zero]

/-- If $n \equiv 4 \pmod 5$, then $5 \mid S$ and $S / 5 \equiv 0 \pmod 5$ for
$S = \sum_{k \in \mathbb{Z}} (-1)^k C(5n + 4 - 10k^2)$. -/
theorem sec73_cor1_b {n : ℕ} (hn : n % 5 = 4) :
    let S := ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (5 * (n : ℤ) + 4 - 10 * k ^ 2)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  have h0 : (∑ᶠ k : ℤ, ((k.negOnePow : ℤ) : ZMod 5) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
          ((n : ℤ) - (2 : ℕ) * (k.natAbs ^ 2 : ℤ))) = 0 := by
    suffices h : PowerSeries.coeff n (crank5Div5Series (ZMod 5) * PowerSeries.expand 2
        (NeZero.ne 2) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5)))) = 0 by
      simpa only [Nat.cast_ofNat, Int.natAbs_sq, Units.smul_def, zsmul_eq_mul,
        PowerSeries.coeff_mul_expand_two_rescale_neg_one_ramanujanPhi] using h
    set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
    set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    set f₄ := PowerSeries.expand 4 (NeZero.ne 4) f₁
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    have hid : crank5Div5Series (ZMod 5) * PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5))) =
        (f₁ ^ 3 * PowerSeries.rescale (-1) f₁) * PowerSeries.expand 5 (NeZero.ne 5) (f₁ * f₂) := by
      refine (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 4)).mul_right_cancel ?_
      have hexp2 : PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5))) * f₄ = f₂ ^ 2 := by
        simpa only [map_mul, map_pow, expand_expand_eq] using congrArg
          (PowerSeries.expand 2 (NeZero.ne 2))
          (PowerSeries.rescale_neg_one_ramanujanPhi_mul (R := ZMod 5))
      rw [crank5Div5Series_zmod5, map_mul, expand_expand_eq,
        show (f₁ ^ 2 * f₂) * (f₅ * f₁₀) * PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5))) * f₄ =
          (f₁ ^ 2 * f₂) * (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5))) * f₄) *
            (f₅ * f₁₀) by ring, hexp2, show f₁ ^ 2 * f₂ * f₂ ^ 2 = f₁ ^ 2 * f₂ ^ 3 by ring,
        ← PowerSeries.rescale_neg_one_pentagonalSeries_mul]; ring
    rw [hid]; exact coeff_eq_zero_of_dissect_eq_zero hn (by
      rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide),
        dissect_five_four_f1_cube_mul_rescale_zmod5, zero_mul])
  simpa only [Nat.cast_pow, Int.natAbs_sq, Nat.cast_ofNat, show (5 * 2 : ℤ) = 10 by norm_num] using
    crank_int_dvd_mod5 (fun _ hk ↦ nat_lt_sq_of_lt_abs hk) (fun k ↦ (k.negOnePow : ℤ)) two_pos h0

/-- Combined modulo-$25$ form of `sec73_cor1_b`:
$\sum_{k \in \mathbb{Z}} (-1)^k C(5n + 4 - 10k^2) \equiv 0 \pmod{25}$. -/
theorem sec73_cor1_b_mod25 {n : ℕ} (hn : n % 5 = 4) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * crankDiff (5 * (n : ℤ) + 4 - 10 * k ^ 2) ≡ 0 [ZMOD 25] :=
  int_mod25_of_five_dvd (sec73_cor1_b hn).1 (sec73_cor1_b hn).2

/-- If $n \equiv 6$ or $8 \pmod{10}$, then
$\sum_{k \ge 0} C(5n + 4 - 5\Delta_k) \equiv 0 \pmod 2$. -/
theorem sec73_cor2_a {n : ℕ} (hn : n % 10 = 6 ∨ n % 10 = 8) :
    ∑ᶠ k : ℕ, crankDiff (5 * (n : ℤ) + 4 - 5 * (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  have h0 : (∑ᶠ k : ℕ, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 2)))
        ((n : ℤ) - (1 : ℕ) * (triangularNat k : ℤ))) = 0 := by
    suffices h : PowerSeries.coeff n
        (crank5Div5Series (ZMod 2) * PowerSeries.ramanujanPsi (ZMod 2)) = 0 by
      simpa only [Nat.cast_one, one_mul, triangularNat_def,
        PowerSeries.coeff_mul_ramanujanPsi] using h
    set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
    set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    set f₄ := PowerSeries.expand 4 (NeZero.ne 4) f₁
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    have hf1_2 : f₁ ^ 2 = f₂ := PowerSeries.pentagonalSeries_pow_prime_zmod (p := 2) (by decide)
    have hf2_2 : f₂ ^ 2 = f₄ := by rw [← expand_two_zmod_two f₂, expand_expand_eq]
    have hf5_2 : f₅ ^ 2 = f₁₀ := by rw [← expand_two_zmod_two f₅, expand_expand_eq]
    have heta : f₁ * f₅ = f₂ ^ 3 + PowerSeries.X * f₁₀ ^ 3 := by
      have h10 := eta_identity_level_ten (ZMod 2)
      change f₂ ^ 4 * f₅ ^ 2 * f₁₀ - PowerSeries.X * f₁ ^ 2 * f₁₀ ^ 5 = f₁ * f₂ * f₅ ^ 5 at h10
      have hneg : ∀ x : (ZMod 2)⟦X⟧, -x = x := fun x ↦ by
        ext k; rw [map_neg]; exact (by decide : ∀ y : ZMod 2, -y = y) _
      rw [sub_eq_add_neg, hneg, hf1_2, hf5_2, show f₅ ^ 5 = (f₅ ^ 2) ^ 2 * f₅ by ring, hf5_2] at h10
      refine ((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)).mul
        ((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 10)).pow
          2)).mul_left_cancel ?_
      rw [show (f₂ * f₁₀ ^ 2) * (f₁ * f₅) = f₁ * f₂ * (f₁₀ ^ 2 * f₅) by ring, ← h10]; ring
    have hmul4 : (crank5Div5Series (ZMod 2) * PowerSeries.ramanujanPsi (ZMod 2)) * f₄ =
        (f₂ ^ 3 + PowerSeries.X * f₁₀ ^ 3) * f₁₀ ^ 2 := by
      refine ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).mul
        (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 4))).mul_left_cancel ?_
      rw [show (f₁ * f₄) * ((crank5Div5Series (ZMod 2) * PowerSeries.ramanujanPsi (ZMod 2)) * f₄)
          = (crank5Div5Series (ZMod 2) * f₂ ^ 4) * (f₁ * PowerSeries.ramanujanPsi (ZMod 2)) by
          rw [← hf2_2]; ring, crank5Div5Series_mul_expand_two_pow_four (ZMod 2),
        PowerSeries.pentagonalSeries_mul_ramanujanPsi, hf2_2,
        show f₁ ^ 2 * f₅ * f₁₀ ^ 2 * f₄ = f₁ * (f₁ * f₅) * f₁₀ ^ 2 * f₄ by ring, heta]; ring
    have hdis2 : PowerSeries.dissect 2 0
        (crank5Div5Series (ZMod 2) * PowerSeries.ramanujanPsi (ZMod 2)) = f₁ * f₁₀ := by
      refine (PowerSeries.isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)).mul_right_cancel ?_
      have h20 := congrArg (PowerSeries.dissect 2 0) hmul4
      have hX0 : PowerSeries.dissect 2 0
          (PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (f₅ ^ 5)) = 0 := by
        ext k; rw [PowerSeries.coeff_dissect, add_zero, map_zero]
        rcases k with _ | t
        · rw [mul_zero, PowerSeries.coeff_zero_X_mul]
        · rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul]
          exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)
      rw [show f₄ = PowerSeries.expand 2 (NeZero.ne 2) f₂ from
          (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) f₁).symm,
        PowerSeries.dissect_mul_expand (NeZero.ne 2) (by decide), add_mul, PowerSeries.dissect_add,
        show f₂ ^ 3 * f₁₀ ^ 2 = PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 3 * f₅ ^ 2) by
          rw [map_mul, map_pow, map_pow, expand_expand_eq], PowerSeries.dissect_expand_zero,
        show PowerSeries.X * f₁₀ ^ 3 * f₁₀ ^ 2 =
            PowerSeries.X * PowerSeries.expand 2 (NeZero.ne 2) (f₅ ^ 5) by
          rw [map_pow, expand_expand_eq]; change _ = PowerSeries.X * f₁₀ ^ 5; ring,
        hX0, add_zero] at h20
      rw [h20, hf5_2, show f₁ ^ 3 * f₁₀ = (f₁ * f₁₀) * f₁ ^ 2 by ring, hf1_2]
    rw [← Nat.div_add_mod n 2, show n % 2 = 0 by omega, ← PowerSeries.coeff_dissect, hdis2,
      show f₁₀ = PowerSeries.expand 5 (NeZero.ne 5) f₂ from
        (expand_expand_eq (NeZero.ne 5) (NeZero.ne 2) f₁).symm]
    exact coeff_dissect_five_mul_expand_eq_zero (by decide) (by decide) (by omega)
      (PowerSeries.dissect_five_three_pentagonalSeries (ZMod 2))
      (PowerSeries.dissect_five_four_pentagonalSeries (ZMod 2))
  simpa only [Nat.cast_one, mul_one, one_mul] using crank_nat_const_mod2 one_pos h0

/-- If $n \equiv 1 \pmod 2$, then
$\sum_{k \ge 0} C(5n + 4 - 25\Delta_k) \equiv 0 \pmod 2$. -/
theorem sec73_cor2_b {n : ℕ} (hn : n % 2 = 1) :
    ∑ᶠ k : ℕ, crankDiff (5 * (n : ℤ) + 4 - 25 * (triangularNat k : ℤ)) ≡ 0 [ZMOD 2] := by
  have h0 : (∑ᶠ k : ℕ, Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 2)))
        ((n : ℤ) - (5 : ℕ) * (triangularNat k : ℤ))) = 0 := by
    let : TopologicalSpace (ZMod 2) := ⊥; have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    have hhas : HasSum (fun k : ℕ ↦ (1 : ZMod 2) •
          (PowerSeries.X : (ZMod 2)⟦X⟧) ^ (5 * (k * (k + 1) / 2)))
        (PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi (ZMod 2))) :=
      (PowerSeries.hasSum_expand (PowerSeries.hasSum_ramanujanPsi (R := ZMod 2)) 5
        (NeZero.ne 5)).congr_fun fun k ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul, one_smul]
    suffices h : PowerSeries.coeff n (crank5Div5Series (ZMod 2) *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi (ZMod 2))) = 0 by
      rw [← hhas.tsum_eq] at h
      simpa only [one_mul, triangularNat_def, Nat.cast_mul] using
        (PowerSeries.coeff_mul_tsum_nat (crank5Div5Series (ZMod 2)) hhas.summable
          fun k hk ↦ lt_mul_triangularNat (by decide) hk).symm.trans h
    set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    refine coeff_odd_crank5Div5_mul_expand_five_zmod2 (f₅ ^ 4) hn ?_
    calc f₅ * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.ramanujanPsi (ZMod 2)) * f₁₀ ^ 2
        = PowerSeries.expand 5 (NeZero.ne 5) (f₁ * PowerSeries.ramanujanPsi (ZMod 2)) *
            f₁₀ ^ 2 := by rw [map_mul]
      _ = f₁₀ ^ 4 := by
          rw [PowerSeries.pentagonalSeries_mul_ramanujanPsi, map_pow, expand_expand_eq]; ring
      _ = PowerSeries.expand 2 (NeZero.ne 2) (f₅ ^ 4) := by rw [map_pow, expand_expand_eq]
  simpa only [Nat.cast_ofNat, show (5 * 5 : ℤ) = 25 by norm_num] using
    crank_nat_const_mod2 (by decide) h0

/-! ### Section 7.4: Ramanujan Theta Functions (Corollaries 17--18) -/

/-- If $n \equiv 1$ or $3 \pmod 5$, then
$\sum_{k \in \mathbb{Z}} (-1)^k (3k + 1) C(5n + 4 - 5k(3k + 2)) = 0$. -/
theorem sec74_cor1 {n : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 3) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (3 * k + 1) *
      crankDiff (5 * (n : ℤ) + 4 - 5 * k * (3 * k + 2)) = 0 := by
  obtain ⟨hfac, h0⟩ := crank_finsum_factor_cast ℤ (Finset.Icc (-(n : ℤ)) n)
    (fun k ↦ (k.negOnePow : ℤ) * (3 * k + 1)) 1 n cooperExp fun k hk ↦ by
      simpa only [one_mul] using nat_lt_cooperExp_of_lt_abs (abs_gt_of_not_mem_Icc hk)
  have h5k (k : ℤ) : 5 * (3 * k ^ 2 + 2 * k) = 5 * k * (3 * k + 2) := by ring
  simp only [natCast_cooperExp, Nat.cast_one, mul_one, Int.cast_id, h5k] at hfac h0
  set f₁ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
  set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
  set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
  have hid : crank5Div5Series ℤ * cooperSeries ℤ =
      (f₂ * f₁₀) * PowerSeries.expand 5 (NeZero.ne 5) (f₁ * f₂) := by
    refine (((PowerSeries.isUnit_pentagonalSeries ℤ).pow 2).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 4)).mul_right_cancel ?_
    rw [show crank5Div5Series ℤ * cooperSeries ℤ * (f₁ ^ 2 * f₂ ^ 4) =
        (crank5Div5Series ℤ * f₂ ^ 4) * (f₁ ^ 2 * cooperSeries ℤ) by ring,
      crank5Div5Series_mul_expand_two_pow_four ℤ,
      ← expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries ℤ, map_mul, expand_expand_eq]
    change _ = (f₂ * f₁₀) * (f₅ * f₁₀) * _; ring
  have hc : PowerSeries.coeff n (crank5Div5Series ℤ * cooperSeries ℤ) = 0 := by
    rw [hid, coeff_dissect_five_mul_expand_eq_zero (by decide) (by decide) hn
      (dissect_five_one_three_f2_f10 ℤ).1 (dissect_five_one_three_f2_f10 ℤ).2]
  rw [hfac, h0, ← mul_zero (5 : ℤ)]; congr 1; rw [coeff_mul_cooperSeries] at hc
  simpa only [Int.cast_id, natCast_cooperExp, h5k, one_mul, show ∀ k : ℤ,
    5 * ((n : ℤ) - (3 * k ^ 2 + 2 * k)) + 4 = 5 * (n : ℤ) + 4 - 5 * k * (3 * k + 2) by
    intro k; ring] using hc

/-- If $n \equiv 2$ or $3 \pmod 5$, then $5 \mid S$ and $S / 5 \equiv 0 \pmod 5$ for
$S = \sum_{k \in \mathbb{Z}} (1 - k) C(5n + 4 - 5\omega_k)$. -/
theorem sec74_cor2_a {n : ℕ} (hn : n % 5 = 2 ∨ n % 5 = 3) :
    let S := ∑ᶠ k : ℤ, (1 - k) * crankDiff (5 * (n : ℤ) + 4 - 5 * omegaInt k)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  have h0 : (∑ᶠ k : ℤ, ((1 - k : ℤ) : ZMod 5) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
          ((n : ℤ) - (1 : ℕ) * (pentagonal k : ℤ))) = 0 := by
    suffices h : PowerSeries.coeff n (crank5Div5Series (ZMod 5) * fineSeries (ZMod 5)) = 0 by
      rw [coeff_mul_fineSeries] at h
      simpa only [Nat.cast_one, one_mul, ← zmod5_one_sub_eq] using h
    set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
    set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    have hid : crank5Div5Series (ZMod 5) * fineSeries (ZMod 5) =
        PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi (ZMod 5)) *
          PowerSeries.expand 5 (NeZero.ne 5) (f₁ ^ 2 * f₂) := by
      refine ((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 2)).pow
        2).mul_right_cancel ?_
      rw [crank5Div5Series_zmod5, map_mul, expand_expand_eq, map_mul, map_pow, expand_expand_eq]
      rw [show (f₁ ^ 2 * f₂) * (f₅ * f₁₀) * fineSeries (ZMod 5) * f₂ ^ 2 =
          f₁ ^ 2 * f₂ * (f₅ * f₁₀) * (f₂ ^ 2 * fineSeries (ZMod 5)) by ring,
        ← pentagonalSeries_pow_five_eq_mul_fineSeries (ZMod 5),
        PowerSeries.pentagonalSeries_pow_prime_zmod (p := 5) (by decide),
        ← PowerSeries.rescale_neg_one_ramanujanPhi_mul]; ring
    rw [hid]; exact coeff_dissect_five_mul_expand_eq_zero (by decide) (by decide) hn
      (dissect_five_two_three_rescale_neg_one_ramanujanPhi (Or.inl rfl))
      (dissect_five_two_three_rescale_neg_one_ramanujanPhi (Or.inr rfl))
  simpa only [Nat.cast_one, mul_one, one_mul, ← omegaInt_eq_natCast_pentagonal] using
    crank_int_dvd_mod5 (fun _ hk ↦ nat_lt_pentagonal_of_lt_abs hk) (fun k ↦ 1 - k) one_pos h0

/-- Combined modulo-$25$ form of `sec74_cor2_a`:
$\sum_{k \in \mathbb{Z}} (1 - k) C(5n + 4 - 5\omega_k) \equiv 0 \pmod{25}$. -/
theorem sec74_cor2_a_mod25 {n : ℕ} (hn : n % 5 = 2 ∨ n % 5 = 3) :
    ∑ᶠ k : ℤ, (1 - k) * crankDiff (5 * (n : ℤ) + 4 - 5 * omegaInt k) ≡ 0 [ZMOD 25] :=
  int_mod25_of_five_dvd (sec74_cor2_a hn).1 (sec74_cor2_a hn).2

private lemma finsum_fine_crank5Div5 (R : Type*) [CommRing R] (n : ℕ) :
    (∑ᶠ k : ℤ, ((1 - 6 * k : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series R))
          ((n : ℤ) - 5 * omegaInt k)) =
      PowerSeries.coeff n
        (crank5Div5Series R * PowerSeries.expand 5 (NeZero.ne 5) (fineSeries R)) := by
  rw [coeff_mul_expand_fineSeries]; simp only [Nat.cast_ofNat, omegaInt_eq_natCast_pentagonal]

private lemma coeff_crank5Div5_mul_expand_five_fineSeries_zmod5 {n : ℕ} (hn : n % 10 = 9) :
    PowerSeries.coeff n
        (crank5Div5Series (ZMod 5) * PowerSeries.expand 5 (NeZero.ne 5) (fineSeries (ZMod 5))) =
      0 := by
  set f₁ : (ZMod 5)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 5)
  set f₂ := PowerSeries.expand 2 (NeZero.ne 2) f₁
  set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
  set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
  have hdis5 : PowerSeries.dissect 5 4
      (crank5Div5Series (ZMod 5) * PowerSeries.expand 5 (NeZero.ne 5) (fineSeries (ZMod 5))) =
      PowerSeries.expand 2 (NeZero.ne 2) (f₁ ^ 12) := by
    rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide), crank5Div5Series_zmod5,
      PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide)]
    refine (((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 2)).pow 3).mul
      ((PowerSeries.isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 5)).pow
        2)).mul_right_cancel ?_
    have hL : PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) * (f₁ * f₂) * fineSeries (ZMod 5) *
        (f₂ ^ 3 * f₅ ^ 2) = (f₁ ^ 5) ^ 2 * f₁₀ ^ 3 := by
      rw [show PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) * (f₁ * f₂) * fineSeries (ZMod 5) *
            (f₂ ^ 3 * f₅ ^ 2) =
          (PowerSeries.dissect 5 4 (f₁ ^ 2 * f₂) * (f₂ ^ 2 * f₅ ^ 2)) * f₁ *
            (f₂ ^ 2 * fineSeries (ZMod 5)) by ring,
        dissect_five_four_f1_sq_f2 (ZMod 5),
        ← pentagonalSeries_pow_five_eq_mul_fineSeries (ZMod 5)]; ring
    rw [hL, PowerSeries.pentagonalSeries_pow_prime_zmod (p := 5) (by decide)]
    dsimp only [f₁₀]; rw [← expand_two_pentagonalSeries_pow_five_zmod_five, map_pow]; ring
  rw [← Nat.div_add_mod n 5, show n % 5 = 4 by omega, ← PowerSeries.coeff_dissect, hdis5]
  exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)

/-- If $n \equiv 9 \pmod{10}$, then $5 \mid S$ and $S / 5 \equiv 0 \pmod 5$ for
$S = \sum_{k \in \mathbb{Z}} (1 - k) C(5n + 4 - 25\omega_k)$. -/
theorem sec74_cor2_b {n : ℕ} (hn : n % 10 = 9) :
    let S := ∑ᶠ k : ℤ, (1 - k) * crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)
    (5 : ℤ) ∣ S ∧ S / 5 ≡ 0 [ZMOD 5] := by
  have h0 : (∑ᶠ k : ℤ, ((1 - k : ℤ) : ZMod 5) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m (crank5Div5Series (ZMod 5)))
          ((n : ℤ) - (5 : ℕ) * (pentagonal k : ℤ))) = 0 := by
    have h := coeff_crank5Div5_mul_expand_five_fineSeries_zmod5 hn
    rw [← finsum_fine_crank5Div5 (ZMod 5) n] at h
    simpa only [omegaInt_eq_natCast_pentagonal, Nat.cast_ofNat, ← zmod5_one_sub_eq] using h
  simpa only [Nat.cast_ofNat, show (5 * 5 : ℤ) = 25 by norm_num,
    ← omegaInt_eq_natCast_pentagonal] using
    crank_int_dvd_mod5 (fun _ hk ↦ nat_lt_pentagonal_of_lt_abs hk) (fun k ↦ 1 - k) (by decide) h0

/-- Combined modulo-$25$ form of `sec74_cor2_b`:
$\sum_{k \in \mathbb{Z}} (1 - k) C(5n + 4 - 25\omega_k) \equiv 0 \pmod{25}$. -/
theorem sec74_cor2_b_mod25 {n : ℕ} (hn : n % 10 = 9) :
    ∑ᶠ k : ℤ, (1 - k) * crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k) ≡ 0 [ZMOD 25] :=
  int_mod25_of_five_dvd (sec74_cor2_b hn).1 (sec74_cor2_b hn).2

/-- Companion modulo-$10$ congruence for the Fine-weighted sum: if $n \equiv 9 \pmod{10}$, then
$5 \mid S'$ and $S' / 5 \equiv 0 \pmod{10}$ for
$S' = \sum_{k \in \mathbb{Z}} (1 - 6k) C(5n + 4 - 25\omega_k)$. -/
theorem sec74_cor2_b_six_mod10 {n : ℕ} (hn : n % 10 = 9) :
    let S' := ∑ᶠ k : ℤ, (1 - 6 * k) * crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k)
    (5 : ℤ) ∣ S' ∧ S' / 5 ≡ 0 [ZMOD 10] := by
  intro S'
  have hcut : ∀ k ∉ Finset.Icc (-(n : ℤ)) n, n < 5 * pentagonal k := fun k hk ↦
    lt_of_lt_of_le (nat_lt_pentagonal_of_lt_abs (abs_gt_of_not_mem_Icc hk))
      (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨hfac, hcast5⟩ := crank_finsum_factor_cast (ZMod 5) (Finset.Icc (-(n : ℤ)) n)
    (fun k ↦ 1 - 6 * k) 5 n pentagonal hcut
  have hcast2 := (crank_finsum_factor_cast (ZMod 2) (Finset.Icc (-(n : ℤ)) n)
    (fun k ↦ 1 - 6 * k) 5 n pentagonal hcut).2
  simp only [Nat.cast_ofNat, show (5 * 5 : ℤ) = 25 by norm_num,
    ← omegaInt_eq_natCast_pentagonal] at hfac hcast5 hcast2
  set S5 := ∑ᶠ k : ℤ, (1 - 6 * k) * (crankDiff (5 * (n : ℤ) + 4 - 25 * omegaInt k) / 5)
  refine ⟨⟨S5, hfac⟩, ?_⟩
  rw [show S' / 5 = S5 by dsimp only [S']; rw [hfac, Int.mul_ediv_cancel_left _ (by decide)]]
  have hmod5 : (S5 : ZMod 5) = 0 := by
    rw [hcast5, finsum_fine_crank5Div5]; exact coeff_crank5Div5_mul_expand_five_fineSeries_zmod5 hn
  have hmod2 : (S5 : ZMod 2) = 0 := by
    rw [hcast2, finsum_fine_crank5Div5]
    set f₁ : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
    set f₅ := PowerSeries.expand 5 (NeZero.ne 5) f₁
    set f₁₀ := PowerSeries.expand 10 (NeZero.ne 10) f₁
    have hfine2 : fineSeries (ZMod 2) = f₁ := by
      refine ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 4).mul_left_cancel ?_
      rw [show f₁ ^ 4 * fineSeries (ZMod 2) = (f₁ ^ 2) ^ 2 * fineSeries (ZMod 2) by ring,
        PowerSeries.pentagonalSeries_pow_prime_zmod (p := 2) (by decide),
        ← pentagonalSeries_pow_five_eq_mul_fineSeries (ZMod 2)]; ring
    refine coeff_odd_crank5Div5_mul_expand_five_zmod2 (f₅ * f₁₀) (by omega) ?_
    rw [hfine2, show f₅ * PowerSeries.expand 5 (NeZero.ne 5) f₁ * f₁₀ ^ 2 =
        f₅ ^ 2 * f₁₀ ^ 2 by change f₅ * f₅ * f₁₀ ^ 2 = _; ring,
      ← expand_two_zmod_two f₅, expand_expand_eq, map_mul, expand_expand_eq,
      expand_two_zmod_two f₁₀]
  rw [zmod5_eq_zero_iff_modEq, Int.modEq_zero_iff_dvd] at hmod5
  rw [zmod2_eq_zero_iff_modEq, Int.modEq_zero_iff_dvd] at hmod2
  obtain ⟨u, hu⟩ := hmod2; obtain ⟨v, hv⟩ := hmod5; rw [Int.modEq_zero_iff_dvd]
  exact ⟨u - 2 * v, by linarith⟩

end Papers.arxiv_2505_19991
