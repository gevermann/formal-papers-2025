module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coprime Rational Neighborhoods and Dyadic Totient Bounds

One-dimensional coprime rational ball unions `coprimeUnion1D`, overlap measure bounds across
distinct denominators, and dyadic-block Euler totient lower bounds used in
`Papers.arxiv_2502_09807.SimultaneousKhintchine`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2502_09807

section SimultaneousKhintchine

/-- Union of open intervals `(k / q - ρ, k / q + ρ)` over `1 ≤ k ≤ q - 1` coprime to `q`. -/
noncomputable def coprimeUnion1D (q : ℕ) (ρ : ℝ) : Set ℝ :=
  ⋃ (k : ℤ) (_ : 1 ≤ k ∧ k ≤ (q : ℤ) - 1 ∧ IsCoprime k (q : ℤ)),
    Metric.ball ((k : ℝ) / (q : ℝ)) ρ

/-- Definitional unfolding of `Papers.arxiv_2502_09807.coprimeUnion1D`. -/
theorem coprimeUnion1D_def (q : ℕ) (ρ : ℝ) :
    coprimeUnion1D q ρ =
      ⋃ (k : ℤ) (_ : 1 ≤ k ∧ k ≤ (q : ℤ) - 1 ∧ IsCoprime k (q : ℤ)),
        Metric.ball ((k : ℝ) / (q : ℝ)) ρ := rfl

/-- Membership characterization for `Papers.arxiv_2502_09807.coprimeUnion1D`. -/
theorem mem_coprimeUnion1D_iff {q : ℕ} {ρ x : ℝ} :
    x ∈ coprimeUnion1D q ρ ↔
      ∃ k : ℤ, (1 ≤ k ∧ k ≤ (q : ℤ) - 1 ∧ IsCoprime k (q : ℤ)) ∧
        |x - (k : ℝ) / (q : ℝ)| < ρ := by
  simp only [coprimeUnion1D, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop]

theorem measurableSet_coprimeUnion1D (q : ℕ) (ρ : ℝ) :
    MeasurableSet (coprimeUnion1D q ρ) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet

theorem coprimeUnion1D_subset_Ioo {q : ℕ} (hq : 3 ≤ q) {ρ : ℝ}
    (hρ : ρ < 1 / (2 * (q : ℝ))) :
    coprimeUnion1D q ρ ⊆ Set.Ioo 0 1 := by
  intro x hx
  simp only [coprimeUnion1D, mem_iUnion, Metric.mem_ball, Real.dist_eq, exists_prop] at hx
  obtain ⟨k, ⟨hk1, hkq, _⟩, hdist⟩ := hx
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hk_lo : 1 / (q : ℝ) ≤ (k : ℝ) / (q : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk1) hqR.le
  have hk_hi : (k : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hqR.ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkq) hqR.le
  have hhalf : 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) = 1 / (q : ℝ) := by ring
  have hx_abs := abs_lt.mp hdist
  exact ⟨by linarith, by linarith⟩

theorem volumeReal_coprimeUnion1D {q : ℕ} (hq : 3 ≤ q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1 / (2 * (q : ℝ))) :
    volume.real (coprimeUnion1D q ρ) = (Nat.totient q : ℝ) * (2 * ρ) := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  let S : Finset ℤ := (Finset.Icc (1 : ℤ) ((q : ℤ) - 1)).filter (fun k ↦ IsCoprime k (q : ℤ))
  have heq_biUnion : coprimeUnion1D q ρ = ⋃ k ∈ S, Metric.ball ((k : ℝ) / (q : ℝ)) ρ := by
    ext x
    simp only [coprimeUnion1D, S, mem_iUnion, Finset.mem_filter, Finset.mem_Icc, exists_prop,
      and_assoc]
  have hhalf : 2 * (1 / (2 * (q : ℝ))) = 1 / (q : ℝ) := by ring
  have hdisj : (S : Set ℤ).PairwiseDisjoint (fun k : ℤ ↦ Metric.ball ((k : ℝ) / (q : ℝ)) ρ) := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
    have hdiff : |(k₁ : ℝ) / (q : ℝ) - (k₂ : ℝ) / (q : ℝ)| < 2 * ρ := by
      have h1 := abs_lt.mp hx₁; have h2 := abs_lt.mp hx₂
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hge : 1 / (q : ℝ) ≤ |(k₁ : ℝ) / (q : ℝ) - (k₂ : ℝ) / (q : ℝ)| := by
      rw [← sub_div, abs_div, abs_of_pos hqR]
      exact div_le_div_of_nonneg_right hge1 hqR.le
    linarith
  have hfin : ∀ k ∈ S, volume (Metric.ball ((k : ℝ) / (q : ℝ)) ρ) ≠ ⊤ := fun _ _ ↦ by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  rw [heq_biUnion, measureReal_def,
    measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet),
    ENNReal.toReal_sum hfin]
  have hball : ∀ k : ℤ, (volume (Metric.ball ((k : ℝ) / (q : ℝ)) ρ)).toReal = 2 * ρ := fun _ ↦ by
    rw [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hball, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_eq : S.card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun k _ ↦ k.toNat) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun a ha ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [← Nat.isCoprime_iff_coprime, hcast]
      exact hk.2.symm
    · simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
    · simp only [Finset.mem_filter, Finset.mem_range] at ha
      have ha_pos : 1 ≤ a := by
        rcases eq_or_ne a 0 with rfl | ha0
        · rw [Nat.coprime_zero_right] at ha; omega
        · omega
      refine ⟨(a : ℤ), ?_, Int.toNat_natCast a⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, (Nat.isCoprime_iff_coprime.mpr ha.2).symm⟩
  exact_mod_cast hcard_eq

private lemma card_coprime_pairs_lt_bound {q q' : ℕ} (hq : 3 ≤ q) (hqq' : q < q')
    {B : ℝ} (hB : 0 < B) :
    ((((Finset.Icc (1 : ℤ) ((q : ℤ) - 1)).filter (fun k ↦ IsCoprime k (q : ℤ)) ×ˢ
        (Finset.Icc (1 : ℤ) ((q' : ℤ) - 1)).filter (fun k' ↦ IsCoprime k' (q' : ℤ))).filter
        (fun x : ℤ × ℤ ↦ |((x.1 : ℝ) / (q : ℝ) - (x.2 : ℝ) / (q' : ℝ))| < B)).card : ℝ) ≤
      2 * (q : ℝ) * (q' : ℝ) * B := by
  classical
  let d : ℕ := Nat.gcd q q'
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q' (by omega)
  let a : ℕ := q / d
  let a' : ℕ := q' / d
  have hda : d * a = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q q')
  have hda' : d * a' = q' := Nat.mul_div_cancel' (Nat.gcd_dvd_right q q')
  have ha_pos : 0 < a := Nat.div_pos (Nat.gcd_le_left q' (by omega)) hd_pos
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.gcd_le_right q (by omega)) hd_pos
  have ha_cop : Nat.Coprime a a' := Nat.coprime_div_gcd_div_gcd hd_pos
  have ha_copZ : IsCoprime (a : ℤ) (a' : ℤ) := Nat.isCoprime_iff_coprime.mpr ha_cop
  let S := ((Finset.Icc (1 : ℤ) ((q : ℤ) - 1)).filter (fun k ↦ IsCoprime k (q : ℤ)) ×ˢ
      (Finset.Icc (1 : ℤ) ((q' : ℤ) - 1)).filter (fun k' ↦ IsCoprime k' (q' : ℤ))).filter
      (fun x : ℤ × ℤ ↦ |((x.1 : ℝ) / (q : ℝ) - (x.2 : ℝ) / (q' : ℝ))| < B)
  let R : ℝ := (a : ℝ) * (q' : ℝ) * B
  have hR_pos : 0 < R := by
    dsimp [R]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr ha_pos) (Nat.cast_pos.mpr (by omega))) hB
  let M : ℕ := ⌊R⌋₊
  let Target : Finset (ℕ × ℕ) := Finset.range (2 * M) ×ˢ Finset.range d
  let mOf : ℤ × ℤ → ℤ := fun x ↦ x.1 * (a' : ℤ) - x.2 * (a : ℤ)
  let codeOf : ℤ → ℕ := fun m ↦ if 0 < m then 2 * m.toNat - 2 else 2 * (-m).toNat - 1
  let f : ℤ × ℤ → ℕ × ℕ := fun x ↦ (codeOf (mOf x), (x.1 - 1).toNat / a)
  have hm_ne_zero : ∀ x ∈ S, mOf x ≠ 0 := by
    intro x hx hzero
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have heq : x.1 * (a' : ℤ) = x.2 * (a : ℤ) := sub_eq_zero.mp hzero
    have hdvd_a : (a : ℤ) ∣ x.1 :=
      ha_copZ.dvd_of_dvd_mul_right ⟨x.2, mul_comm (a : ℤ) x.2 ▸ heq⟩
    have hdvd_a' : (a' : ℤ) ∣ x.2 :=
      ha_copZ.symm.dvd_of_dvd_mul_right ⟨x.1, mul_comm (a' : ℤ) x.1 ▸ heq.symm⟩
    have hq_eq : (q : ℤ) = (d : ℤ) * (a : ℤ) := by exact_mod_cast hda.symm
    have hq'_eq : (q' : ℤ) = (d : ℤ) * (a' : ℤ) := by exact_mod_cast hda'.symm
    have hcop_xa : IsCoprime x.1 (a : ℤ) :=
      (hq_eq ▸ hx.1.1.2).of_mul_right_right
    have hcop_xa' : IsCoprime x.2 (a' : ℤ) :=
      (hq'_eq ▸ hx.1.2.2).of_mul_right_right
    have ha_unit : IsUnit (a : ℤ) :=
      isUnit_of_dvd_one (hcop_xa.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hdvd_a 1))
    have ha'_unit : IsUnit (a' : ℤ) :=
      isUnit_of_dvd_one (hcop_xa'.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hdvd_a' 1))
    have ha1 : a = 1 := by
      rcases Int.isUnit_iff.mp ha_unit with h1 | hm1 <;> omega
    have ha'1 : a' = 1 := by
      rcases Int.isUnit_iff.mp ha'_unit with h1 | hm1 <;> omega
    have hq_d : q = d := by rw [← hda, ha1, mul_one]
    have hq'_d : q' = d := by rw [← hda', ha'1, mul_one]
    omega
  have hm_abs_lt : ∀ x ∈ S, |(mOf x : ℝ)| < R := by
    intro x hx
    have hlt := (Finset.mem_filter.mp hx).2
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hq'R : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr (by omega)
    have haR : (0 : ℝ) < (a : ℝ) := by positivity
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    have hq_eq : (q : ℝ) = (d : ℝ) * (a : ℝ) := by exact_mod_cast hda.symm
    have hq'_eq : (q' : ℝ) = (d : ℝ) * (a' : ℝ) := by exact_mod_cast hda'.symm
    have hident : (mOf x : ℝ) =
        (a : ℝ) * (q' : ℝ) * ((x.1 : ℝ) / (q : ℝ) - (x.2 : ℝ) / (q' : ℝ)) := by
      dsimp [mOf]; rw [hq_eq, hq'_eq]; push_cast
      field_simp [hdR.ne', haR.ne', (show (a' : ℝ) ≠ 0 by positivity)]
    rw [hident, abs_mul, abs_of_pos (mul_pos haR hq'R)]
    exact mul_lt_mul_of_pos_left hlt (mul_pos haR hq'R)
  have hmaps : ∀ x ∈ S, f x ∈ Target := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hne := hm_ne_zero x hx
      have habs := hm_abs_lt x hx
      dsimp [f, codeOf]
      split_ifs with hpos
      · have h1 : 1 ≤ (mOf x).toNat := by omega
        have hlt_R : ((mOf x).toNat : ℝ) < R := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          rw [abs_of_pos (Int.cast_pos.mpr hpos)] at habs
          exact habs
        have hle_M : (mOf x).toNat ≤ M := (Nat.le_floor_iff hR_pos.le).mpr hlt_R.le
        omega
      · have h1 : 1 ≤ (-mOf x).toNat := by omega
        have hlt_R : ((-mOf x).toNat : ℝ) < R := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
          rw [abs_of_neg (Int.cast_lt_zero.mpr (by omega))] at habs
          exact habs
        have hle_M : (-mOf x).toNat ≤ M := (Nat.le_floor_iff hR_pos.le).mpr hlt_R.le
        omega
    · have hxS := hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxS
      have hlt_da : (x.1 - 1).toNat < d * a := by omega
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hinj : Set.InjOn f (S : Set (ℤ × ℤ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hm_eq : mOf x₁ = mOf x₂ := by
      have hc := (Prod.mk.inj heq).1
      dsimp [codeOf] at hc
      have hne₁ := hm_ne_zero x₁ hx₁
      have hne₂ := hm_ne_zero x₂ hx₂
      generalize hm₁ : mOf x₁ = m₁, hm₂ : mOf x₂ = m₂ at hc hne₁ hne₂
      split_ifs at hc with h1 h2 h2 <;> omega
    have hrel : (x₁.1 - x₂.1) * (a' : ℤ) = (x₁.2 - x₂.2) * (a : ℤ) := by
      dsimp [mOf] at hm_eq; linarith
    have hdvd : (a : ℤ) ∣ (x₁.1 - x₂.1) :=
      ha_copZ.dvd_of_dvd_mul_right ⟨x₁.2 - x₂.2, by linarith⟩
    rcases hdvd with ⟨t, ht⟩
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx₁ hx₂
    have ha_posZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
    have hcast1 : ((x₁.1 - 1).toNat : ℤ) = x₁.1 - 1 := Int.toNat_of_nonneg (by omega)
    have hcast2 : ((x₂.1 - 1).toNat : ℤ) = x₂.1 - 1 := Int.toNat_of_nonneg (by omega)
    have hdiv_eq : (x₁.1 - 1).toNat / a = (x₂.1 - 1).toNat / a := (Prod.mk.inj heq).2
    have hmod_eq : (x₁.1 - 1).toNat % a = (x₂.1 - 1).toNat % a := by
      have h1 : ((x₁.1 - 1).toNat : ℤ) = ((x₂.1 - 1).toNat : ℤ) + (a : ℤ) * t := by omega
      have h2 : (((x₁.1 - 1).toNat : ℤ) % (a : ℤ)) = (((x₂.1 - 1).toNat : ℤ) % (a : ℤ)) := by
        rw [h1, Int.add_mul_emod_self_left]
      exact_mod_cast h2
    have hk1_nat : (x₁.1 - 1).toNat = (x₂.1 - 1).toNat := by
      rw [← Nat.div_add_mod ((x₁.1 - 1).toNat) a, ← Nat.div_add_mod ((x₂.1 - 1).toNat) a,
        hdiv_eq, hmod_eq]
    have hk1 : x₁.1 = x₂.1 := by omega
    have hk2 : x₁.2 = x₂.2 := by
      rw [hk1, sub_self, zero_mul] at hrel
      exact sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_right (by omega : (a : ℤ) ≠ 0))
    exact Prod.ext hk1 hk2
  have hcard_le : S.card ≤ Target.card := Finset.card_le_card_of_injOn f hmaps hinj
  have htarget_card : Target.card = 2 * M * d := by simp [Target]
  have hM_le : (M : ℝ) ≤ R := Nat.floor_le hR_pos.le
  calc (S.card : ℝ) ≤ (Target.card : ℝ) := by exact_mod_cast hcard_le
    _ = 2 * (M : ℝ) * (d : ℝ) := by exact_mod_cast htarget_card
    _ ≤ 2 * R * (d : ℝ) := by gcongr
    _ = 2 * ((d : ℝ) * (a : ℝ)) * (q' : ℝ) * B := by dsimp [R]; ring
    _ = 2 * (q : ℝ) * (q' : ℝ) * B := by
        have hdaR : (d : ℝ) * (a : ℝ) = (q : ℝ) := by exact_mod_cast hda
        rw [hdaR]

theorem volumeReal_coprimeUnion1D_inter_le {q q' : ℕ} (hq : 3 ≤ q) (hqq' : q < q')
    {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ'0 : 0 < ρ') (hρ'_le : ρ' ≤ ρ) :
    volume.real (coprimeUnion1D q ρ ∩ coprimeUnion1D q' ρ') ≤
      8 * ((q : ℝ) * ρ) * ((q' : ℝ) * ρ') := by
  classical
  let Sq := (Finset.Icc (1 : ℤ) ((q : ℤ) - 1)).filter (fun k ↦ IsCoprime k (q : ℤ))
  let Sq' := (Finset.Icc (1 : ℤ) ((q' : ℤ) - 1)).filter (fun k' ↦ IsCoprime k' (q' : ℤ))
  let P := (Sq ×ˢ Sq').filter
    (fun x : ℤ × ℤ ↦ |((x.1 : ℝ) / (q : ℝ) - (x.2 : ℝ) / (q' : ℝ))| < ρ + ρ')
  have hinter : coprimeUnion1D q ρ ∩ coprimeUnion1D q' ρ' ⊆
      ⋃ x ∈ P, (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩ Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ') := by
    intro t ht
    simp only [coprimeUnion1D, mem_inter_iff, mem_iUnion, Metric.mem_ball, Real.dist_eq,
      exists_prop] at ht
    obtain ⟨⟨k, ⟨hk1, hkq, hck⟩, hdk⟩, ⟨k', ⟨hk'1, hk'q, hck'⟩, hdk'⟩⟩ := ht
    refine mem_iUnion₂.mpr ⟨(k, k'), ?_, ?_⟩
    · simp only [P, Sq, Sq', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hk1, hkq⟩, hck⟩, ⟨⟨hk'1, hk'q⟩, hck'⟩⟩, ?_⟩
      have h1 := abs_lt.mp hdk; have h2 := abs_lt.mp hdk'
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · exact ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hdk),
        Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hdk')⟩
  have hfin_each : ∀ x ∈ P,
      volume (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩ Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ') ≠ ⊤ :=
    fun x _ ↦ ne_top_of_le_ne_top (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_left)
  have hfin_tot : volume (⋃ x ∈ P,
      (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩ Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ')) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hfin_each) (measure_biUnion_finset_le P _)
  have hvol_each : ∀ x ∈ P,
      (volume (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩
        Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ')).toReal ≤ 2 * ρ' := fun x _ ↦ by
    calc (volume (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩
          Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ')).toReal
        ≤ (volume (Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ')).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
            (measure_mono inter_subset_right)
      _ = 2 * ρ' := by
          rw [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  have hcard_P := card_coprime_pairs_lt_bound hq hqq' (by positivity : 0 < ρ + ρ')
  rw [measureReal_def]
  calc (volume (coprimeUnion1D q ρ ∩ coprimeUnion1D q' ρ')).toReal
      ≤ (volume (⋃ x ∈ P,
          (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩ Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ'))).toReal :=
        ENNReal.toReal_mono hfin_tot (measure_mono hinter)
    _ ≤ (∑ x ∈ P, volume
          (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩ Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ')).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_each) (measure_biUnion_finset_le P _)
    _ = ∑ x ∈ P, (volume
          (Metric.ball ((x.1 : ℝ) / (q : ℝ)) ρ ∩ Metric.ball ((x.2 : ℝ) / (q' : ℝ)) ρ')).toReal :=
        ENNReal.toReal_sum hfin_each
    _ ≤ ∑ _x ∈ P, (2 * ρ') := Finset.sum_le_sum hvol_each
    _ = (P.card : ℝ) * (2 * ρ') := by simp
    _ ≤ (2 * (q : ℝ) * (q' : ℝ) * (ρ + ρ')) * (2 * ρ') :=
        mul_le_mul_of_nonneg_right hcard_P (by positivity)
    _ ≤ (2 * (q : ℝ) * (q' : ℝ) * (2 * ρ)) * (2 * ρ') := by gcongr; linarith
    _ = 8 * ((q : ℝ) * ρ) * ((q' : ℝ) * ρ') := by ring

theorem dyadic_totient_sum_ge :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ m ≥ M₀,
      (1 / 2 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 ≤
        ∑ q ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (Nat.totient q : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := Nat.exists_abs_totientPartialSum_sub_le
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hlt := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hc_pi : (3 : ℝ) / 10 < 3 / Real.pi ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (sq_pos_of_pos Real.pi_pos) hpi2
  let c₀ : ℝ := 3 * (3 / Real.pi ^ 2) - 3 / 10
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hlog_div : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
    have hg : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (f := fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ k)
        (h := fun k : ℕ ↦ (2 : ℝ) / (k : ℝ))
        (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        (fun k ↦ by positivity) (fun k ↦ ?_)
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hkR : (0 : ℝ) < (k : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hkR]
        have hnat : k ^ 2 ≤ 2 * 2 ^ k := by
          induction k with
          | zero => simp
          | succ n ih =>
            rcases lt_or_ge n 4 with hn4 | hn4
            · interval_cases n <;> norm_num
            · have h2n : 2 * n + 1 ≤ n ^ 2 := by nlinarith
              have hih : n ^ 2 ≤ 2 * 2 ^ n := ih (by omega) (by positivity)
              calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
                _ ≤ 2 * 2 ^ n + 2 * 2 ^ n := by linarith
                _ = 2 * 2 ^ (n + 1) := by rw [pow_succ']; ring
        have hpow : (k : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast hnat
        linarith
    have hshift : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) Filter.atTop (𝓝 0) :=
      hg.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ ↦ 2 * (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1))) Filter.atTop
        (𝓝 0) := by
      simpa using hshift.const_mul 2
    refine h2.congr fun m ↦ ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
    field_simp
  let thresh : ℝ := 1 / (64 * C * Real.log 2 + 1)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hlog_div.eventually (gt_mem_nhds
    (show (0 : ℝ) < thresh by dsimp [thresh]; positivity)))
  refine ⟨max 3 M₁, le_max_left _ _, fun m hm ↦ ?_⟩
  have hm3 : 3 ≤ m := (le_max_left 3 M₁).trans hm
  have hm1 : M₁ ≤ m := (le_max_right 3 M₁).trans hm
  let A : ℕ := 2 ^ m - 1
  let B : ℕ := 2 ^ (m + 1) - 1
  have h2m_ge8 : 8 ≤ 2 ^ m := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
  have hA2 : 2 ≤ A := by omega
  have hB2 : 2 ≤ B := by omega
  have hsum_eq : ∑ q ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (Nat.totient q : ℝ) =
      (Nat.totientPartialSum B : ℝ) - (Nat.totientPartialSum A : ℝ) := by
    have hsplit : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
      Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hq1 hq2; omega
    have htot := congrArg (fun s : Finset ℕ ↦ ∑ q ∈ s, (Nat.totient q : ℝ)) hsplit
    rw [Finset.sum_union hdisj] at htot
    simp only [Nat.totientPartialSum_def, Nat.cast_sum] at htot ⊢
    linarith
  have hbdA := abs_le.mp (hbound A hA2)
  have hbdB := abs_le.mp (hbound B hB2)
  have hAR : (A : ℝ) = ((2 ^ m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ m), Nat.cast_one]
  have hBR : (B : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (m + 1)), Nat.cast_one, pow_succ']; push_cast; ring
  have h2mR : (8 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2m_ge8
  have hquad : 3 * (3 / Real.pi ^ 2) * ((2 ^ m : ℕ) : ℝ) ^ 2 - (3 / 10) * ((2 ^ m : ℕ) : ℝ) ^ 2 ≤
      3 / Real.pi ^ 2 * (B : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (A : ℝ) ^ 2 := by
    have hdiff_sq : (2 * ((2 ^ m : ℕ) : ℝ) - 1) ^ 2 - (((2 ^ m : ℕ) : ℝ) - 1) ^ 2 =
        3 * ((2 ^ m : ℕ) : ℝ) ^ 2 - 2 * ((2 ^ m : ℕ) : ℝ) := by ring
    have hlin_le : 2 * (3 / Real.pi ^ 2) * ((2 ^ m : ℕ) : ℝ) ≤ (3 / 10) *
        ((2 ^ m : ℕ) : ℝ) ^ 2 := by
      have hpi_ge2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hpi2_gt3 : (3 : ℝ) < Real.pi ^ 2 := by nlinarith
      have h3pi_lt : 3 / Real.pi ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos Real.pi_pos)]; linarith
      nlinarith
    calc 3 * (3 / Real.pi ^ 2) * ((2 ^ m : ℕ) : ℝ) ^ 2 - (3 / 10) * ((2 ^ m : ℕ) : ℝ) ^ 2
        ≤ 3 * (3 / Real.pi ^ 2) * ((2 ^ m : ℕ) : ℝ) ^ 2 - 2 * (3 / Real.pi ^ 2) *
            ((2 ^ m : ℕ) : ℝ) := by
          linarith
      _ = 3 / Real.pi ^ 2 * ((2 * ((2 ^ m : ℕ) : ℝ) - 1) ^ 2 - (((2 ^ m : ℕ) : ℝ) - 1) ^ 2) := by
          rw [hdiff_sq]; ring
      _ = 3 / Real.pi ^ 2 * (B : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (A : ℝ) ^ 2 := by rw [hAR, hBR]; ring
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hlogB : Real.log (B : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      rw [hBR, Nat.cast_pow, Nat.cast_ofNat, pow_succ']; linarith
    exact (Real.log_le_log (by rw [hBR]; linarith) hB_le).trans_eq (Real.log_pow 2 (m + 1))
  have hlogA : Real.log (A : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      rw [hAR, Nat.cast_pow, Nat.cast_ofNat, pow_succ']; linarith
    exact (Real.log_le_log (by rw [hAR]; linarith) hA_le).trans_eq (Real.log_pow 2 (m + 1))
  have herr_sum : C * (B : ℝ) * Real.log (B : ℝ) + C * (A : ℝ) * Real.log (A : ℝ) ≤
      (1 / 16 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hBA_le : (B : ℝ) + (A : ℝ) ≤ 4 * ((2 ^ m : ℕ) : ℝ) := by rw [hAR, hBR]; linarith
    have hm_lt := hM₁ m hm1
    have hmul_lt : ((m + 1 : ℕ) : ℝ) * (4 * C * Real.log 2) ≤ (1 / 16 : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
      have h1 : ((m + 1 : ℕ) : ℝ) < thresh * ((2 ^ m : ℕ) : ℝ) :=
        (div_lt_iff₀ (by positivity)).mp hm_lt
      have h2 : thresh * (4 * C * Real.log 2) ≤ 1 / 16 := by
        dsimp [thresh]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc ((m + 1 : ℕ) : ℝ) * (4 * C * Real.log 2)
          ≤ (thresh * ((2 ^ m : ℕ) : ℝ)) * (4 * C * Real.log 2) :=
            mul_le_mul_of_nonneg_right h1.le (by positivity)
        _ = (thresh * (4 * C * Real.log 2)) * ((2 ^ m : ℕ) : ℝ) := by ring
        _ ≤ (1 / 16 : ℝ) * ((2 ^ m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    calc C * (B : ℝ) * Real.log (B : ℝ) + C * (A : ℝ) * Real.log (A : ℝ)
        ≤ C * (B : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.log 2) +
            C * (A : ℝ) * (((m + 1 : ℕ) : ℝ) * Real.log 2) := by
          gcongr
      _ = ((B : ℝ) + (A : ℝ)) * (((m + 1 : ℕ) : ℝ) * (C * Real.log 2)) := by ring
      _ ≤ (4 * ((2 ^ m : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) * (C * Real.log 2)) :=
          mul_le_mul_of_nonneg_right hBA_le (by positivity)
      _ = (((m + 1 : ℕ) : ℝ) * (4 * C * Real.log 2)) * ((2 ^ m : ℕ) : ℝ) := by ring
      _ ≤ ((1 / 16 : ℝ) * ((2 ^ m : ℕ) : ℝ)) * ((2 ^ m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmul_lt (by positivity)
      _ = (1 / 16 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 := by ring
  have hc₀_ge : (9 / 16 : ℝ) ≤ c₀ := by
    dsimp [c₀]; linarith
  have hc₀_mul : (9 / 16 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 ≤ c₀ * ((2 ^ m : ℕ) : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hc₀_ge (sq_nonneg _)
  have hquad' : c₀ * ((2 ^ m : ℕ) : ℝ) ^ 2 ≤
      3 / Real.pi ^ 2 * (B : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (A : ℝ) ^ 2 := by
    calc c₀ * ((2 ^ m : ℕ) : ℝ) ^ 2
        = 3 * (3 / Real.pi ^ 2) * ((2 ^ m : ℕ) : ℝ) ^ 2 - (3 / 10) * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
          dsimp [c₀]; ring
      _ ≤ 3 / Real.pi ^ 2 * (B : ℝ) ^ 2 - 3 / Real.pi ^ 2 * (A : ℝ) ^ 2 := hquad
  rw [hsum_eq]
  linarith [hbdA.2, hbdB.1]

end SimultaneousKhintchine

end Papers.arxiv_2502_09807
