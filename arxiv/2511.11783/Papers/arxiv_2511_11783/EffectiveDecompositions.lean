module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa Cortadellas Benitez, Carlos
   D'Andrea, Ana Belen de Felipe, Joel Hurtado Moreno, M. Eulalia Montoro, "On the effective
   Pourchet's Theorem", arXiv:2511.11783, https://arxiv.org/abs/2511.11783. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11783.AlgorithmsAndCounterexamples
public import Papers.arxiv_2511_11783.HankelDiscriminant
public import Papers.arxiv_2511_11783.PadicPolynomials
public import Papers.arxiv_2511_11783.PourchetCriterion

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Effective Sum-of-Five-Squares Decompositions via Newton Polygons and Hensel's Lemma

This module formalizes the effective sum-of-five-squares decomposition theorems and shifted
counterexample corollary from Sections 1 and 3 (`\label{2}`) of *On the effective Pourchet's
Theorem* (`arXiv:2511.11783`), proved under standard Lean axioms:

1. **Newton-Polygon Decomposition for Constant Terms $2^{2a}(4k+3)$ (`Theorem \ref{nos}`,
   `theorem_nos`)**: if $f \in \mathbb{Z}[x]$ has even degree $d$, satisfies $f(t) > 0$ for all
   $t \in \mathbb{R}$, and $f(0) = 2^{2a}(4k+3)$ with $a, k \in \mathbb{N}$, then there exist
   $N, \ell \in \mathbb{N}$ with $N$ odd such that
   $f(x) - \left(\frac{1}{2^\ell} x^{d/2} + \frac{2^a}{N}\right)^2 \in \Sigma_4(\mathbb{Q}[x])$.
2. **Application to the Shifted Family $N^2 f_{k,N}(x - 1)$ (line 266,
   `theorem_nos_cor_shifted`, `fknPoly_mem_sumSqBounded_five`)**: for $k, N \in \mathbb{N}$ with
   $N$ odd and $N > 64$, $N^2 f_{k,N}(x - 1)$ has constant term $7$ and satisfies
   `Theorem \ref{nos}`, hence both $N^2 f_{k,N}(x - 1)$ and $f_{k,N}(x)$ belong to
   $\Sigma_5(\mathbb{Q}[x])$.
3. **Hensel Decomposition for Degree $4k$ (`Theorem \ref{gr4}`, `theorem_gr4`)**: if
   $f \in \mathbb{Z}[x]$ is square-free of degree $d = 4k$ and $f(t) > 0$ for all
   $t \in \mathbb{R}$, then $f(x) - \frac{1}{2^{2\ell}}(x^2 + x + 1)^{2k} \in
   \Sigma_4(\mathbb{Q}[x])$ for all sufficiently large $\ell \in \mathbb{N}$.

## Source correspondence

- `Theorem \ref{nos}`: `theorem_nos`.
- Line 266 corollary: `theorem_nos_cor_shifted`, `fknPoly_mem_sumSqBounded_five`.
- `Theorem \ref{gr4}`: `theorem_gr4`.
-/

@[expose] public section

namespace Papers.arxiv_2511_11783

open IsDiscreteValuationRing Polynomial

/-! ### Shared $2$-adic, Real Perturbation, and Hensel Helpers -/

section Helpers

private lemma irreducible_two_padicInt : Irreducible (2 : ℤ_[2]) := by
  refine ⟨PadicInt.not_isUnit_two, fun a b hab ↦ ?_⟩
  have h2_ne : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  have ha0 : a ≠ 0 := fun ha ↦ h2_ne (by rw [hab, ha, zero_mul])
  have hb0 : b ≠ 0 := fun hb ↦ h2_ne (by rw [hab, hb, mul_zero])
  have hp_val : PadicInt.valuation (2 : ℤ_[2]) = 1 := PadicInt.valuation_p
  have hval := congrArg PadicInt.valuation hab
  rw [PadicInt.valuation_mul ha0 hb0, hp_val] at hval
  have hunit_of_val0 : ∀ x : ℤ_[2], x ≠ 0 → x.valuation = 0 → IsUnit x := by
    intro x hx0 hxv
    by_contra hnu
    have h1 := PadicInt.one_le_valuation_of_dvd hx0 (PadicInt.not_isUnit_iff_dvd.mp hnu)
    omega
  rcases (by omega : a.valuation = 0 ∨ b.valuation = 0) with ha | hb
  · exact Or.inl (hunit_of_val0 a ha0 ha)
  · exact Or.inr (hunit_of_val0 b hb0 hb)

private lemma realAddVal_two_zpow_mul_unit (m : ℤ) (u : ℤ_[2]ˣ) :
    realAddVal ℤ_[2] ℚ_[2] ((2 : ℚ_[2]) ^ m * (u : ℚ_[2])) = ((m : ℝ) : WithTop ℝ) := by
  have h2_eq : (2 : ℚ_[2]) = algebraMap ℤ_[2] ℚ_[2] (2 : ℤ_[2]) := rfl
  have hu_eq : (u : ℚ_[2]) = algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2]) := rfl
  rw [(realAddVal ℤ_[2] ℚ_[2]).map_mul, h2_eq,
    realAddVal_uniformizer_zpow irreducible_two_padicInt m, hu_eq,
    isUnit_iff_realAddVal_algebraMap_eq_zero.mp u.isUnit, add_zero]

private lemma realAddVal_intCast_nonneg (z : ℤ) :
    (0 : WithTop ℝ) ≤ realAddVal ℤ_[2] ℚ_[2] (z : ℚ_[2]) :=
  (exists_algebraMap_eq_iff_nonneg_realAddVal (O := ℤ_[2])).mp ⟨(z : ℤ_[2]), rfl⟩

/-- For `1 ≤ k` and `c : ℤ_[2]`, the element `2 ^ k * c - 1` is a unit in `ℤ_[2]`. -/
lemma padicInt_two_pow_sub_one_isUnit {k : ℕ} (hk : 1 ≤ k) (c : ℤ_[2]) :
    IsUnit ((2 : ℤ_[2]) ^ k * c - 1) := by
  have hdvd : (2 : ℤ_[2]) ∣ -((2 : ℤ_[2]) ^ k * c) :=
    dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) c)
  have hu := PadicInt.isUnit_one_add_of_dvd hdvd
  have heq : (2 : ℤ_[2]) ^ k * c - 1 = -(1 + -((2 : ℤ_[2]) ^ k * c)) := by ring
  rw [heq]; exact hu.neg

/-- Over `ZMod 2`, negating a polynomial leaves it unchanged: `-P = P`. -/
lemma neg_zmod_two_poly_eq_self (P : (ZMod 2)[X]) : -P = P := by
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  calc -P = (-1 : ZMod 2) • P := (neg_one_smul _ _).symm
    _ = (1 : ZMod 2) • P := by rw [hneg1]
    _ = P := one_smul _ _

private lemma even_natDegree_dvd_of_irreducible {K : Type*} [Field K] {f q : K[X]}
    (hf : Irreducible f) (heven : Even f.natDegree) (hq : Irreducible q) (hqf : q ∣ f) :
    Even q.natDegree := by
  obtain ⟨u, hu⟩ := (hq.associated_of_dvd hf hqf).symm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hdeg : q.natDegree = f.natDegree := by rw [← hu, ← hcu, natDegree_mul_C hc.ne_zero]
  rwa [hdeg]

/-- If a monic `H : ℤ_[2][X]` equals `C c * G` over `ℚ_[2]` and every monic factor of `H` that
is irreducible over `ℚ_[2]` has even degree, then every irreducible factor `q` of `G` over
`ℚ_[2]` has even degree. -/
lemma even_natDegree_of_monic_lift_dvd {H : ℤ_[2][X]} (hH : H.Monic)
    {G : ℚ[X]} {c : ℚ_[2]}
    (hmap : H.map (algebraMap ℤ_[2] ℚ_[2]) = C c * G.map (algebraMap ℚ ℚ_[2]))
    (heven_int : ∀ p₀ : ℤ_[2][X], p₀.Monic →
      Irreducible (p₀.map (algebraMap ℤ_[2] ℚ_[2])) → p₀ ∣ H → Even p₀.natDegree)
    {q : ℚ_[2][X]} (hq_irr : Irreducible q) (hq_dvd : q ∣ G.map (algebraMap ℚ ℚ_[2])) :
    Even q.natDegree := by
  let q_m : ℚ_[2][X] := C q.leadingCoeff⁻¹ * q
  have hq_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_irr.ne_zero
  have hq_m_monic : q_m.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hq_lc]
  have hq_m_irr : Irreducible q_m :=
    (Associated.irreducible_iff ⟨(isUnit_C.mpr (inv_ne_zero hq_lc).isUnit).unit, by
      dsimp only [q_m]; rw [IsUnit.unit_spec, mul_comm]⟩).mp hq_irr
  have hqm_dvd_H : q_m ∣ H.map (algebraMap ℤ_[2] ℚ_[2]) := by
    rw [hmap]
    exact dvd_mul_of_dvd_right (dvd_trans ⟨C q.leadingCoeff, by
      dsimp only [q_m]
      rw [mul_comm (C q.leadingCoeff⁻¹) q, mul_assoc, ← map_mul, inv_mul_cancel₀ hq_lc,
        map_one, mul_one]⟩ hq_dvd) _
  obtain ⟨r, hr⟩ := hqm_dvd_H
  have hr_monic : r.Monic :=
    hq_m_monic.of_mul_monic_left (hr ▸ hH.map (algebraMap ℤ_[2] ℚ_[2]))
  obtain ⟨p₀, r₀, hp₀_mon, _, hp₀_map, hr₀_map⟩ :=
    monic_factors_mem_padicInt 2 hH hq_m_monic hr_monic hr
  have hp₀_dvd : p₀ ∣ H := by
    refine ⟨r₀, ?_⟩
    apply Polynomial.map_injective (algebraMap ℤ_[2] ℚ_[2])
      (IsFractionRing.injective ℤ_[2] ℚ_[2])
    rw [Polynomial.map_mul, hp₀_map, hr₀_map, hr]
  have hp₀_even := heven_int p₀ hp₀_mon (hp₀_map ▸ hq_m_irr) hp₀_dvd
  have hdeg_eq : p₀.natDegree = q.natDegree := by
    have h1 : p₀.natDegree = q_m.natDegree := by
      rw [← hp₀_map, natDegree_map_eq_of_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])]
    rw [h1, natDegree_C_mul (inv_ne_zero hq_lc)]
  rwa [← hdeg_eq]

private lemma exists_pos_perturbation_even_deg {P : ℝ[X]} (hd : 0 < P.natDegree)
    (heven : Even P.natDegree) (hpos : ∀ t : ℝ, 0 < P.eval t) :
    ∃ η : ℝ, 0 < η ∧ ∀ α β γ : ℝ, |α| ≤ η → |β| ≤ η → |γ| ≤ η →
      ∀ t : ℝ, 0 < P.eval t - (α * t ^ P.natDegree + β * t ^ (P.natDegree / 2) + γ) := by
  let d := P.natDegree
  let m := d / 2
  have hd_even : d = 2 * m := by obtain ⟨r, hr⟩ := heven; dsimp only [d, m]; omega
  let c : ℝ := P.coeff d
  have hc_ne : c ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  let S : ℝ := ∑ i ∈ Finset.range d, |P.coeff i|
  let R : ℝ := max 1 (2 * S / |c| + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have htail_bd : ∀ t : ℝ, R ≤ |t| → |P.eval t - c * t ^ d| ≤ (|c| / 2) * |t| ^ d := by
    intro t ht
    have ht1 : 1 ≤ |t| := hR1.trans ht
    have heval : P.eval t - c * t ^ d = ∑ i ∈ Finset.range d, P.coeff i * t ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ]; dsimp only [c, d]; ring
    rw [heval]
    have hsum_le : |∑ i ∈ Finset.range d, P.coeff i * t ^ i| ≤ S * |t| ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, P.coeff i * t ^ i|
          ≤ ∑ i ∈ Finset.range d, |P.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * |t| ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_lt : i < d := Finset.mem_range.mp hi
            rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by omega)) (abs_nonneg _)
        _ = S * |t| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hS_le : S ≤ (|c| / 2) * |t| := by
      have h2S : 2 * S / |c| ≤ |t| := by
        linarith [(le_max_right (1 : ℝ) (2 * S / |c| + 1)).trans ht]
      have h2S'' : 2 * S ≤ |t| * |c| := (div_le_iff₀ (abs_pos.mpr hc_ne)).mp h2S
      linarith
    have htd : |t| ^ d = |t| * |t| ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    calc |∑ i ∈ Finset.range d, P.coeff i * t ^ i|
        ≤ S * |t| ^ (d - 1) := hsum_le
      _ ≤ ((|c| / 2) * |t|) * |t| ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hS_le (pow_nonneg (abs_nonneg t) _)
      _ = (|c| / 2) * |t| ^ d := by rw [htd]; ring
  have hpow_d_eq (t : ℝ) : |t| ^ d = t ^ d := by rw [hd_even, pow_mul, pow_mul, sq_abs]
  have hc_pos : 0 < c := by
    have hR_bd := htail_bd R (by rw [abs_of_pos hR_pos])
    rw [abs_of_pos hR_pos] at hR_bd
    have hsub := (abs_le.mp hR_bd).2
    have hPR := hpos R
    have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
    by_contra hle; push Not at hle; rw [abs_of_nonpos hle] at hsub; nlinarith
  have hlarge : ∀ t : ℝ, R ≤ |t| → (c / 2) * t ^ d ≤ P.eval t := by
    intro t ht; have hbd := htail_bd t ht; rw [hpow_d_eq t, abs_of_pos hc_pos] at hbd
    linarith [(abs_le.mp hbd).1]
  have hIcc_ne : (Set.Icc (-R) R).Nonempty := ⟨0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨t₀, _, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne P.continuous.continuousOn
  let μ : ℝ := P.eval t₀
  have hμ_pos : 0 < μ := hpos t₀
  have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
  let η : ℝ := min (c / 8) (μ / (4 * R ^ d))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hμ_pos (by positivity))
  refine ⟨η, hη_pos, fun α β γ hα hβ hγ t ↦ ?_⟩
  rcases le_total R |t| with hR | hR
  · have ht1 : 1 ≤ |t| := hR1.trans hR
    have htm_le : |t ^ m| ≤ t ^ d := by
      rw [abs_pow, ← hpow_d_eq t, hd_even]; exact pow_le_pow_right₀ ht1 (by omega)
    have htd_pos : 0 < t ^ P.natDegree := by
      change 0 < t ^ d; rw [← hpow_d_eq t]; exact lt_of_lt_of_le zero_lt_one (one_le_pow₀ ht1)
    have htd_nonneg : 0 ≤ t ^ d := htd_pos.le
    have hα' : |α| ≤ c / 8 := hα.trans (min_le_left _ _)
    have hβ' : |β| ≤ c / 8 := hβ.trans (min_le_left _ _)
    have hγ' : |γ| ≤ c / 8 := hγ.trans (min_le_left _ _)
    have hpert : α * t ^ P.natDegree + β * t ^ (P.natDegree / 2) + γ ≤
        (3 * c / 8) * t ^ P.natDegree := by
      change α * t ^ d + β * t ^ m + γ ≤ (3 * c / 8) * t ^ d
      have habs_tri : |α * t ^ d + β * t ^ m + γ| ≤ |α| * |t ^ d| + |β| * |t ^ m| + |γ| := by
        rw [← abs_mul, ← abs_mul]
        linarith [abs_add_le (α * t ^ d + β * t ^ m) γ, abs_add_le (α * t ^ d) (β * t ^ m)]
      have ht1_le_td : (1 : ℝ) ≤ t ^ d := by rw [← hpow_d_eq t]; exact one_le_pow₀ ht1
      calc α * t ^ d + β * t ^ m + γ
          ≤ |α * t ^ d + β * t ^ m + γ| := le_abs_self _
        _ ≤ |α| * |t ^ d| + |β| * |t ^ m| + |γ| := habs_tri
        _ = |α| * t ^ d + |β| * |t ^ m| + |γ| := by rw [abs_pow, hpow_d_eq t]
        _ ≤ (c / 8) * t ^ d + (c / 8) * t ^ d + (c / 8) * 1 := by
            nlinarith [abs_nonneg β, abs_nonneg (t ^ m),
              mul_le_mul_of_nonneg_right hα' htd_nonneg,
              mul_le_mul_of_nonneg_right hβ' (abs_nonneg (t ^ m))]
        _ ≤ (c / 8) * t ^ d + (c / 8) * t ^ d + (c / 8) * t ^ d := by
            nlinarith [show 0 < c / 8 by linarith]
        _ = (3 * c / 8) * t ^ d := by ring
    have hPt : (c / 2) * t ^ P.natDegree ≤ P.eval t := hlarge t hR
    have h38 : (3 * c / 8) * t ^ P.natDegree < (c / 2) * t ^ P.natDegree :=
      mul_lt_mul_of_pos_right (by linarith) htd_pos
    linarith
  · have hPt : μ ≤ P.eval t := ht₀_min (Set.mem_Icc.mpr (abs_le.mp hR))
    have htd_le : |t ^ d| ≤ R ^ d := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) hR d
    have htm_le : |t ^ m| ≤ R ^ d := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg t) hR m).trans (pow_le_pow_right₀ hR1 (by omega))
    have h1_le : (1 : ℝ) ≤ R ^ d := one_le_pow₀ hR1
    have hα' : |α| ≤ μ / (4 * R ^ d) := hα.trans (min_le_right _ _)
    have hβ' : |β| ≤ μ / (4 * R ^ d) := hβ.trans (min_le_right _ _)
    have hγ' : |γ| ≤ μ / (4 * R ^ d) := hγ.trans (min_le_right _ _)
    have hpos_q : 0 < μ / (4 * R ^ d) := div_pos hμ_pos (by positivity)
    have hpert : α * t ^ P.natDegree + β * t ^ (P.natDegree / 2) + γ ≤ (3 / 4) * μ := by
      change α * t ^ d + β * t ^ m + γ ≤ (3 / 4) * μ
      have habs_tri : |α * t ^ d + β * t ^ m + γ| ≤ |α| * |t ^ d| + |β| * |t ^ m| + |γ| := by
        rw [← abs_mul, ← abs_mul]
        linarith [abs_add_le (α * t ^ d + β * t ^ m) γ, abs_add_le (α * t ^ d) (β * t ^ m)]
      calc α * t ^ d + β * t ^ m + γ
          ≤ |α * t ^ d + β * t ^ m + γ| := le_abs_self _
        _ ≤ |α| * |t ^ d| + |β| * |t ^ m| + |γ| := habs_tri
        _ ≤ (μ / (4 * R ^ d)) * R ^ d + (μ / (4 * R ^ d)) * R ^ d + (μ / (4 * R ^ d)) * 1 := by
            nlinarith [abs_nonneg (t ^ d), abs_nonneg (t ^ m)]
        _ ≤ (μ / (4 * R ^ d)) * R ^ d + (μ / (4 * R ^ d)) * R ^ d + (μ / (4 * R ^ d)) * R ^ d := by
            nlinarith
        _ = (3 / 4) * μ := by field_simp [hRd_pos.ne']; ring
    linarith

private lemma sumSqBounded_comp {R : Type*} [CommRing R] (n : ℕ) {f : R[X]}
    (hf : f ∈ Ring.sumSqBounded R[X] n) (p : R[X]) :
    f.comp p ∈ Ring.sumSqBounded R[X] n := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨fun i ↦ (g i).comp p, ?_⟩
  simp [Polynomial.sum_comp, Polynomial.pow_comp]

end Helpers

/-! ### 1. Newton-Polygon Decomposition (`Theorem \ref{nos}`) and Shifted Corollary -/

section TheoremNos

/-- **Theorem `\ref{nos}`**: if $f \in \mathbb{Z}[x]$ has even degree $d$, satisfies $f(t) > 0$
for all $t \in \mathbb{R}$, and $f(0) = 2^{2a}(4k+3)$ with $a, k \in \mathbb{N}$, then there exist
$N, \ell \in \mathbb{N}$ with $N$ odd such that
$f(x) - \left(\frac{1}{2^\ell} x^{d/2} + \frac{2^a}{N}\right)^2$ is a sum of four squares in
$\mathbb{Q}[x]$. -/
theorem theorem_nos {f : ℤ[X]} (heven : Even f.natDegree)
    (hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℤ ℝ)).eval t)
    {a k : ℕ} (hc0 : f.coeff 0 = (2 : ℤ) ^ (2 * a) * (4 * k + 3)) :
    ∃ N l : ℕ, Odd N ∧
      f.map (algebraMap ℤ ℚ) -
          (C (1 / (2 : ℚ) ^ l) * X ^ (f.natDegree / 2) + C ((2 : ℚ) ^ a / (N : ℚ))) ^ 2 ∈
        Ring.sumSqBounded ℚ[X] 4 := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd0 | hd_pos
  · refine ⟨1, 1, odd_one, ?_⟩
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hdeg_div : f.natDegree / 2 = 0 := by omega
    rw [hdeg_div]
    have hsub : f.map (algebraMap ℤ ℚ) -
        (C (1 / (2 : ℚ) ^ 1) * X ^ 0 + C ((2 : ℚ) ^ a / ((1 : ℕ) : ℚ))) ^ 2 =
        C (((2 : ℚ) ^ (2 * a) * (4 * (k : ℚ) + 3)) - (1 / 2 + (2 : ℚ) ^ a) ^ 2) := by
      have hfQ : f.map (algebraMap ℤ ℚ) = C ((2 : ℚ) ^ (2 * a) * (4 * (k : ℚ) + 3)) := by
        rw [hfC, Polynomial.map_C, eq_intCast, hc0]; push_cast; rfl
      rw [hfQ, pow_zero, mul_one, pow_one, Nat.cast_one, div_one,
        ← map_add, ← map_pow, ← map_sub]
    rw [hsub]
    refine poly_rat_nonneg_const_mem_sumSqBounded_four ?_
    have h2a_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2a_sq : ((2 : ℚ) ^ a) ^ 2 = (2 : ℚ) ^ (2 * a) := by rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg ((2 : ℚ) ^ a)]
  · have hdeg_R_eq : (f.map (algebraMap ℤ ℝ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ) f
    obtain ⟨η, hη_pos, hpert⟩ := exists_pos_perturbation_even_deg
      (hdeg_R_eq ▸ hd_pos) (hdeg_R_eq ▸ heven) hpos
    let d := f.natDegree
    let m := d / 2
    have hd_eq : d = 2 * m := by obtain ⟨r, hr⟩ := heven; dsimp only [d, m]; omega
    have hm_pos : 0 < m := by omega
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 : ℝ) ^ (2 * a) / η)
    let N := 2 * N₀ + 1
    have hN_odd : Odd N := ⟨N₀, rfl⟩
    have hN_pos : 0 < N := by omega
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_bd : (2 : ℝ) ^ (2 * a) / (N : ℝ) ^ 2 ≤ η := by
      have hN_gt : (2 : ℝ) ^ (2 * a) / η < (N : ℝ) := by
        have hlt : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N₀ < N)
        linarith
      have hmul_gt : (2 : ℝ) ^ (2 * a) < η * (N : ℝ) := by
        have := (div_lt_iff₀ hη_pos).mp hN_gt; linarith
      have h1 : (2 : ℝ) ^ (2 * a) / (N : ℝ) ≤ η := (div_le_iff₀ (by positivity)).mpr hmul_gt.le
      calc (2 : ℝ) ^ (2 * a) / (N : ℝ) ^ 2
          ≤ (2 : ℝ) ^ (2 * a) / (N : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        _ ≤ η := h1
    let B : ℝ := max 1 ((2 : ℝ) ^ (a + 1) / η)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt B
    let M := M₀ + a + 2
    let l := M * d - a
    have hMa : a + 2 ≤ M := by dsimp only [M]; omega
    have hl_add : l + a = M * d := by
      dsimp only [l]
      exact Nat.sub_add_cancel (by
        have : (a + 2) * 1 ≤ M * d := Nat.mul_le_mul hMa hd_pos
        omega)
    have hMd : M ≤ l + a := by
      have : M * 1 ≤ M * d := Nat.mul_le_mul_left M hd_pos
      omega
    have hl_ge : a + 2 ≤ l := by
      have : 2 * M ≤ M * d := by nlinarith
      omega
    have h2l_gt : B < (2 : ℝ) ^ l := by
      have hM₀_lt_nat : M₀ < 2 ^ l :=
        lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
      have hM₀_lt : (M₀ : ℝ) < (2 : ℝ) ^ l := by exact_mod_cast hM₀_lt_nat
      exact lt_of_le_of_lt hM₀.le hM₀_lt
    have hl_bd1 : (1 : ℝ) / (2 : ℝ) ^ (2 * l) ≤ η := by
      have h2a1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a + 1) := one_le_pow₀ (by norm_num)
      have hB2 : (1 : ℝ) / η ≤ B :=
        (div_le_div_of_nonneg_right h2a1 hη_pos.le).trans (le_max_right _ _)
      have h2 : (1 : ℝ) / η < (2 : ℝ) ^ (2 * l) :=
        lt_of_le_of_lt hB2 (lt_of_lt_of_le h2l_gt (pow_le_pow_right₀ (by norm_num) (by omega)))
      have hmul2 : (1 : ℝ) < η * (2 : ℝ) ^ (2 * l) := by
        have := (div_lt_iff₀ hη_pos).mp h2; linarith
      exact (div_le_iff₀ (by positivity)).mpr hmul2.le
    have hl_bd2 : (2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ l * (N : ℝ)) ≤ η := by
      have hB2 : (2 : ℝ) ^ (a + 1) / η < (2 : ℝ) ^ l :=
        lt_of_le_of_lt (le_max_right _ _) h2l_gt
      have hmul2 : (2 : ℝ) ^ (a + 1) < η * (2 : ℝ) ^ l := by
        have := (div_lt_iff₀ hη_pos).mp hB2; linarith
      have h1 : (2 : ℝ) ^ (a + 1) / (2 : ℝ) ^ l ≤ η := (div_le_iff₀ (by positivity)).mpr hmul2.le
      calc (2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ l * (N : ℝ))
          ≤ (2 : ℝ) ^ (a + 1) / (2 : ℝ) ^ l :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) l])
        _ ≤ η := h1
    let g : ℚ[X] := f.map (algebraMap ℤ ℚ) -
      (C (1 / (2 : ℚ) ^ l) * X ^ m + C ((2 : ℚ) ^ a / (N : ℚ))) ^ 2
    refine ⟨N, l, hN_odd, ?_⟩
    have hcoeff_g (j : ℕ) : g.coeff j = (f.coeff j : ℚ) -
        ((if j = d then (1 : ℚ) / (2 : ℚ) ^ (2 * l) else 0) +
         (if j = m then (2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ l * (N : ℚ)) else 0) +
         (if j = 0 then (2 : ℚ) ^ (2 * a) / (N : ℚ) ^ 2 else 0)) := by
      have h1 : (1 / (2 : ℚ) ^ l) * (1 / (2 : ℚ) ^ l) = 1 / (2 : ℚ) ^ (2 * l) := by
        rw [← sq, one_div_pow, ← pow_mul, mul_comm l 2]
      have h2 : (1 / (2 : ℚ) ^ l) * ((2 : ℚ) ^ a / (N : ℚ)) +
          ((2 : ℚ) ^ a / (N : ℚ)) * (1 / (2 : ℚ) ^ l) =
          (2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ l * (N : ℚ)) := by rw [pow_succ]; ring
      have h3 : ((2 : ℚ) ^ a / (N : ℚ)) * ((2 : ℚ) ^ a / (N : ℚ)) =
          (2 : ℚ) ^ (2 * a) / (N : ℚ) ^ 2 := by
        rw [div_mul_div_comm, ← pow_add, two_mul, sq]
      have hsq : (C (1 / (2 : ℚ) ^ l) * X ^ m + C ((2 : ℚ) ^ a / (N : ℚ))) ^ 2 =
          C ((1 : ℚ) / (2 : ℚ) ^ (2 * l)) * X ^ d +
            C ((2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ l * (N : ℚ))) * X ^ m +
            C ((2 : ℚ) ^ (2 * a) / (N : ℚ) ^ 2) := by
        calc (C (1 / (2 : ℚ) ^ l) * X ^ m + C ((2 : ℚ) ^ a / (N : ℚ))) ^ 2
            = (C (1 / (2 : ℚ) ^ l) * C (1 / (2 : ℚ) ^ l)) * (X ^ m * X ^ m) +
                (C (1 / (2 : ℚ) ^ l) * C ((2 : ℚ) ^ a / (N : ℚ)) +
                  C ((2 : ℚ) ^ a / (N : ℚ)) * C (1 / (2 : ℚ) ^ l)) * X ^ m +
                C ((2 : ℚ) ^ a / (N : ℚ)) * C ((2 : ℚ) ^ a / (N : ℚ)) := by ring
          _ = C ((1 : ℚ) / (2 : ℚ) ^ (2 * l)) * X ^ d +
                C ((2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ l * (N : ℚ))) * X ^ m +
                C ((2 : ℚ) ^ (2 * a) / (N : ℚ) ^ 2) := by
              rw [← C_mul, ← pow_add, ← two_mul, ← hd_eq, ← C_mul, ← C_mul, ← C_add,
                ← C_mul, h1, h2, h3]
      dsimp only [g]
      rw [hsq, coeff_sub, coeff_map, eq_intCast, coeff_add, coeff_add,
        coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow, coeff_C]
      simp
    have hg_pos : ∀ t : ℝ, 0 ≤ (g.map (algebraMap ℚ ℝ)).eval t := by
      intro t
      have heval_eq : (g.map (algebraMap ℚ ℝ)).eval t =
          (f.map (algebraMap ℤ ℝ)).eval t -
            (((1 : ℝ) / (2 : ℝ) ^ (2 * l)) * t ^ d +
              ((2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ l * (N : ℝ))) * t ^ m +
              (2 : ℝ) ^ (2 * a) / (N : ℝ) ^ 2) := by
        dsimp only [g]
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, eval_sub, eval_pow, eval_add, eval_mul, eval_C,
          eval_X, map_div₀, map_one, map_pow, map_ofNat, map_natCast, Polynomial.map_map]
        rw [RingHom.ext_int ((algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℝ),
          hd_eq, pow_mul, pow_succ]
        have h4 : ((2 : ℝ) ^ 2) ^ l = (2 : ℝ) ^ (2 * l) := by rw [← pow_mul, mul_comm 2 l]
        rw [h4]; ring
      rw [heval_eq]
      have hres := hpert ((1 : ℝ) / (2 : ℝ) ^ (2 * l))
        ((2 : ℝ) ^ (a + 1) / ((2 : ℝ) ^ l * (N : ℝ)))
        ((2 : ℝ) ^ (2 * a) / (N : ℝ) ^ 2)
        (by rw [abs_of_pos (by positivity)]; exact hl_bd1)
        (by rw [abs_of_pos (by positivity)]; exact hl_bd2)
        (by rw [abs_of_pos (by positivity)]; exact hN_bd) t
      rw [hdeg_R_eq] at hres
      exact hres.le
    let odd₀ : ℤ := 2 * ((4 * (k : ℤ) + 3) * ((N₀ : ℤ) ^ 2 + (N₀ : ℤ)) + (k : ℤ)) + 1
    have hodd₀_unit : IsUnit (odd₀ : ℤ_[2]) :=
      PadicInt.isUnit_intCast_iff.mpr (by dsimp only [odd₀]; omega)
    have hN2_unit : IsUnit ((N : ℤ_[2]) ^ 2) :=
      (PadicInt.isUnit_natCast_iff.mpr (by dsimp only [N]; omega)).pow 2
    have hg0_eq : (algebraMap ℚ ℚ_[2]) (g.coeff 0) =
        (2 : ℚ_[2]) ^ (2 * a + 1 : ℤ) * ((hodd₀_unit.unit / hN2_unit.unit : ℤ_[2]ˣ) : ℚ_[2]) := by
      have hq : g.coeff 0 = ((2 : ℚ) ^ (2 * a + 1) * (odd₀ : ℚ)) / (N : ℚ) ^ 2 := by
        rw [hcoeff_g 0, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd_pos.ne'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm_pos.ne'),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hc0]
        push_cast [N, odd₀]
        have hN_ne : (2 * (N₀ : ℚ) + 1) ≠ 0 := by positivity
        field_simp [hN_ne]; rw [pow_add, pow_one]; ring
      rw [hq]
      simp only [map_div₀, map_mul, map_pow, map_ofNat, map_intCast, map_natCast,
        zpow_add₀ (two_ne_zero : (2 : ℚ_[2]) ≠ 0), zpow_one]
      have hu_val : (((hodd₀_unit.unit / hN2_unit.unit : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) =
          (odd₀ : ℚ_[2]) / (N : ℚ_[2]) ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hmul1 : (((hodd₀_unit.unit * hN2_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) =
            ((hodd₀_unit.unit : ℤ_[2]) : ℚ_[2]) *
              (((hN2_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := rfl
        have hinv2 : (((hN2_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) =
            (((hN2_unit.unit : ℤ_[2]) : ℚ_[2]))⁻¹ := by
          symm
          apply inv_eq_of_mul_eq_one_left
          have h1 : (((hN2_unit.unit⁻¹ * hN2_unit.unit : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 := by
            rw [inv_mul_cancel]; rfl
          exact h1
        rw [hmul1, hinv2, IsUnit.unit_spec, IsUnit.unit_spec]
        push_cast; rfl
      have h2a : (2 : ℚ_[2]) ^ (2 * (a : ℤ)) = (2 : ℚ_[2]) ^ (2 * a) := by exact_mod_cast rfl
      rw [hu_val, h2a]; ring
    have hg0_val : realAddVal ℤ_[2] ℚ_[2] ((algebraMap ℚ ℚ_[2]) (g.coeff 0)) =
        ((2 * a + 1 : ℝ) : WithTop ℝ) := by
      rw [hg0_eq]
      simpa using realAddVal_two_zpow_mul_unit (2 * a + 1 : ℤ) (hodd₀_unit.unit / hN2_unit.unit)
    have hg0_ne : (algebraMap ℚ ℚ_[2]) (g.coeff 0) ≠ 0 := by
      rw [hg0_eq]
      exact mul_ne_zero (zpow_ne_zero _ two_ne_zero)
        (Subtype.coe_injective.ne (Units.ne_zero (hodd₀_unit.unit / hN2_unit.unit)))
    let u_lead_int : ℤ_[2] := (2 : ℤ_[2]) ^ (2 * l) * (f.coeff d : ℤ_[2]) - 1
    have hu_lead : IsUnit u_lead_int := padicInt_two_pow_sub_one_isUnit (by omega) _
    have hgd_eq : (algebraMap ℚ ℚ_[2]) (g.coeff d) =
        (2 : ℚ_[2]) ^ (-(2 * l : ℤ)) * (hu_lead.unit : ℚ_[2]) := by
      have hq : g.coeff d = ((2 : ℚ) ^ (2 * l) * (f.coeff d : ℚ) - 1) / (2 : ℚ) ^ (2 * l) := by
        rw [hcoeff_g d, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd_pos.ne')]
        field_simp [pow_ne_zero (2 * l) two_ne_zero]; ring
      have h2l_z : (2 : ℚ_[2]) ^ (2 * (l : ℤ)) = (2 : ℚ_[2]) ^ (2 * l) := by norm_cast
      rw [hq, div_eq_inv_mul, map_mul, map_inv₀, map_pow, map_ofNat, map_sub, map_mul,
        map_pow, map_ofNat, map_intCast, map_one, zpow_neg, h2l_z, IsUnit.unit_spec]
      dsimp only [u_lead_int]; push_cast; rfl
    have hgd_ne : (algebraMap ℚ ℚ_[2]) (g.coeff d) ≠ 0 := by
      rw [hgd_eq]
      exact mul_ne_zero (zpow_ne_zero _ two_ne_zero)
        (Subtype.coe_injective.ne (Units.ne_zero hu_lead.unit))
    have hg_deg : (g.map (algebraMap ℚ ℚ_[2])).natDegree = d := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero (by simpa using hgd_ne))
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [coeff_map, hcoeff_g j, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), coeff_eq_zero_of_natDegree_lt hj]
      simp
    have hgd_val : realAddVal ℤ_[2] ℚ_[2] (g.map (algebraMap ℚ ℚ_[2])).leadingCoeff =
        ((-2 * l : ℝ) : WithTop ℝ) := by
      rw [leadingCoeff, hg_deg, coeff_map, hgd_eq]
      simpa using realAddVal_two_zpow_mul_unit (-(2 * l : ℤ)) hu_lead.unit
    let k_slope : ℤ := -(2 * l + 2 * a + 1 : ℤ)
    have hlead_slope :
        realAddVal ℤ_[2] ℚ_[2] (g.map (algebraMap ℚ ℚ_[2])).leadingCoeff =
          realAddVal ℤ_[2] ℚ_[2] ((g.map (algebraMap ℚ ℚ_[2])).coeff 0) + (k_slope : ℝ) := by
      rw [hgd_val, coeff_map, hg0_val, ← WithTop.coe_add]
      congr 1; dsimp only [k_slope]; push_cast; ring
    have hN_unit : IsUnit (N : ℤ_[2]) := PadicInt.isUnit_natCast_iff.mpr (by dsimp only [N]; omega)
    have hinter : ∀ n : ℕ,
        (((realAddVal ℤ_[2] ℚ_[2] ((g.map (algebraMap ℚ ℚ_[2])).coeff 0)).untop₀ +
          ((k_slope : ℚ) / ((g.map (algebraMap ℚ ℚ_[2])).natDegree : ℚ) : ℝ) * (n : ℝ) : ℝ) :
          WithTop ℝ) ≤ realAddVal ℤ_[2] ℚ_[2] ((g.map (algebraMap ℚ ℚ_[2])).coeff n) := by
      intro n
      rw [coeff_map, hg0_val, WithTop.untop₀_coe, hg_deg, coeff_map]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · rw [hg0_val]; simp
      · by_cases hnd : n = d
        · subst hnd; rw [hgd_eq]
          rw [realAddVal_two_zpow_mul_unit (-(2 * l : ℤ)) hu_lead.unit, WithTop.coe_le_coe]
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          dsimp only [k_slope]; push_cast; field_simp [hd_ne]; linarith
        · by_cases hnm : n = m
          · subst hnm
            have hgm_eq : (algebraMap ℚ ℚ_[2]) (g.coeff m) = (f.coeff m : ℚ_[2]) +
                (-((2 : ℚ_[2]) ^ ((a + 1 : ℤ) - (l : ℤ)) *
                  ((hN_unit.unit⁻¹ : ℤ_[2]ˣ) : ℚ_[2]))) := by
              have hq : g.coeff m =
                  (f.coeff m : ℚ) - (2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ l * (N : ℚ)) := by
                rw [hcoeff_g m, ite_eq_right_iff.mpr (by omega),
                  ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hm_pos.ne')]
                ring
              have hN_q2_ne : (N : ℚ_[2]) ≠ 0 :=
                Subtype.coe_injective.ne (Units.ne_zero hN_unit.unit)
              have hdiv_eq : (2 : ℚ_[2]) ^ (a + 1) / ((2 : ℚ_[2]) ^ l * (N : ℚ_[2])) =
                  (2 : ℚ_[2]) ^ ((a + 1 : ℤ) - (l : ℤ)) *
                    ((hN_unit.unit⁻¹ : ℤ_[2]ˣ) : ℚ_[2]) := by
                have ha1 : (2 : ℚ_[2]) ^ ((a : ℤ) + 1) = (2 : ℚ_[2]) ^ (a + 1) := by norm_cast
                have hinvN : (((hN_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = (N : ℚ_[2])⁻¹ := by
                  symm
                  apply inv_eq_of_mul_eq_one_left
                  have h1 : (((hN_unit.unit⁻¹ * hN_unit.unit : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 := by
                    rw [inv_mul_cancel]; rfl
                  change (((hN_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
                    ((hN_unit.unit : ℤ_[2]) : ℚ_[2]) = 1 at h1
                  rwa [IsUnit.unit_spec] at h1
                rw [zpow_sub₀ two_ne_zero, ha1, zpow_natCast, hinvN]
                field_simp [pow_ne_zero l (two_ne_zero : (2 : ℚ_[2]) ≠ 0), hN_q2_ne]
              rw [hq, map_sub, map_intCast, map_div₀, map_pow, map_ofNat, map_mul, map_pow,
                map_ofNat, map_natCast, hdiv_eq, sub_eq_add_neg]
            have hterm2_val : realAddVal ℤ_[2] ℚ_[2]
                (-((2 : ℚ_[2]) ^ ((a + 1 : ℤ) - (l : ℤ)) *
                  ((hN_unit.unit⁻¹ : ℤ_[2]ˣ) : ℚ_[2]))) =
                (((a + 1 : ℝ) - (l : ℝ) : ℝ) : WithTop ℝ) := by
              rw [AddValuation.map_neg]
              simpa using realAddVal_two_zpow_mul_unit ((a + 1 : ℤ) - (l : ℤ)) hN_unit.unit⁻¹
            have hmin_le : (((a + 1 : ℝ) - (l : ℝ) : ℝ) : WithTop ℝ) ≤
                realAddVal ℤ_[2] ℚ_[2] ((algebraMap ℚ ℚ_[2]) (g.coeff m)) := by
              rw [hgm_eq]
              refine le_trans ?_ ((realAddVal ℤ_[2] ℚ_[2]).map_add _ _)
              rw [hterm2_val]
              refine le_min ?_ le_rfl
              exact (WithTop.coe_le_coe.mpr (by
                have : (a + 1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ l)
                linarith)).trans (realAddVal_intCast_nonneg (f.coeff m))
            refine le_trans (WithTop.coe_le_coe.mpr ?_) hmin_le
            have hd_R : (d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd_eq
            dsimp only [k_slope]; push_cast; rw [hd_R]
            field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']; linarith
          · have hgn_eq : g.coeff n = (f.coeff n : ℚ) := by
              rw [hcoeff_g n, ite_eq_right_iff.mpr (fun h ↦ absurd h hnd),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnm),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hn_pos.ne')]
              ring
            rw [hgn_eq, map_intCast]
            refine le_trans (WithTop.coe_le_coe.mpr ?_) (realAddVal_intCast_nonneg (f.coeff n))
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
            have hnum_ge : ((2 * a + 1 : ℝ) * (d : ℝ)) ≤ (2 * (l : ℝ) + 2 * (a : ℝ) + 1) := by
              have hM_ge : 2 * a + 1 ≤ 2 * M := by dsimp only [M]; omega
              have h1 : (2 * a + 1) * d ≤ (2 * M) * d := Nat.mul_le_mul_right d hM_ge
              have h2 : (2 * M) * d = 2 * (M * d) := by ring
              have hnat : (2 * a + 1) * d ≤ 2 * l + 2 * a + 1 := by omega
              exact_mod_cast hnat
            have hmul_le : ((2 * a + 1 : ℝ) * (d : ℝ)) * (n : ℝ) ≤
                (2 * (l : ℝ) + 2 * (a : ℝ) + 1) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hnum_ge (by positivity)
            dsimp only [k_slope]; push_cast
            rw [div_eq_mul_inv, neg_mul, neg_mul, ← sub_eq_add_neg, sub_nonpos, mul_assoc,
              mul_comm (d : ℝ)⁻¹ (n : ℝ), ← div_eq_mul_inv, ← mul_div_assoc,
              le_div_iff₀ (by positivity)]
            nlinarith
    have hpure : IsPureNewton (g.map (algebraMap ℚ ℚ_[2]))
        ((k_slope : ℚ) / ((g.map (algebraMap ℚ ℚ_[2])).natDegree : ℚ)) :=
      isPureNewton_of_endpoints (by rw [hg_deg]; exact hd_pos) (by simpa using hg0_ne)
        hlead_slope hinter
    have hcop : k_slope.natAbs.Coprime (g.map (algebraMap ℚ ℚ_[2])).natDegree := by
      rw [hg_deg]
      have habs : k_slope.natAbs = 1 + d * (2 * M) := by
        have hpos_s : 0 < (2 * (l : ℤ) + 2 * (a : ℤ) + 1) := by omega
        have hk_abs : k_slope.natAbs = 2 * l + 2 * a + 1 := by
          dsimp only [k_slope]
          rw [Int.natAbs_neg]
          exact_mod_cast Int.natAbs_of_nonneg hpos_s.le
        have h2Md : d * (2 * M) = 2 * (M * d) := by ring
        omega
      rw [habs]
      exact (Nat.coprime_add_mul_left_left 1 d (2 * M)).mpr (Nat.coprime_one_left d)
    have hirr_g : Irreducible (g.map (algebraMap ℚ ℚ_[2])) :=
      generalized_eisenstein_irreducible hpure hcop
    refine mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo hg_pos ?_
    intro q hq_irr hq_dvd
    exact even_natDegree_dvd_of_irreducible hirr_g (by rw [hg_deg]; exact heven) hq_irr hq_dvd

/-- **Line 266 Corollary (shifted polynomial)**: for $k, N \in \mathbb{N}$ with $N$ odd and
$N > 64$, the shifted integer polynomial $N^2 f_{k,N}(x - 1)$ has constant term $7$ and satisfies
`Theorem \ref{nos}`, hence belongs to $\Sigma_5(\mathbb{Q}[x])$. -/
theorem theorem_nos_cor_shifted {k N : ℕ} (hN_odd : Odd N) (_hN_gt : 64 < N) :
    C ((N : ℚ) ^ 2) * (fknPoly k N).comp (X - 1) ∈ Ring.sumSqBounded ℚ[X] 5 := by
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  let P_base : ℤ[X] := 4 * X ^ (2 * (2 * k + 1)) + X ^ (2 * k + 1) + 4
  let P : ℤ[X] := P_base.comp (X - 1)
  have hP_base_deg : P_base.natDegree = 2 * (2 * k + 1) := by dsimp only [P_base]; compute_degree!
  have hP_deg : P.natDegree = 2 * (2 * k + 1) := by
    dsimp only [P]; rw [natDegree_comp, hP_base_deg, ← C_1, natDegree_X_sub_C, mul_one]
  have hP_even : Even P.natDegree := ⟨2 * k + 1, by rw [hP_deg, two_mul]⟩
  have hP_pos : ∀ t : ℝ, 0 < (P.map (algebraMap ℤ ℝ)).eval t := by
    intro t
    have hev : (P.map (algebraMap ℤ ℝ)).eval t =
        4 * (t - 1) ^ (2 * (2 * k + 1)) + (t - 1) ^ (2 * k + 1) + 4 := by
      dsimp only [P, P_base]
      simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one,
        eval_comp, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_sub, eval_one]
    rw [hev]
    have hodd_bd : -((t - 1) ^ (2 * (2 * k + 1)) + 1) ≤ (t - 1) ^ (2 * k + 1) := by
      rcases le_or_gt |t - 1| 1 with hle1 | hgt1
      · have habs : |(t - 1) ^ (2 * k + 1)| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hle1
        have hsq_nn : 0 ≤ (t - 1) ^ (2 * (2 * k + 1)) := by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
        linarith [(abs_le.mp habs).1]
      · have habs : |(t - 1) ^ (2 * k + 1)| ≤ (t - 1) ^ (2 * (2 * k + 1)) := by
          rw [abs_pow, pow_mul (t - 1) 2, ← sq_abs (t - 1), ← pow_mul]
          exact pow_le_pow_right₀ hgt1.le (by omega)
        linarith [(abs_le.mp habs).1]
    have hsq_nn : 0 ≤ (t - 1) ^ (2 * (2 * k + 1)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    linarith
  have hP_c0 : P.coeff 0 = (2 : ℤ) ^ (2 * 0) * (4 * 1 + 3) := by
    rw [coeff_zero_eq_eval_zero]; dsimp only [P, P_base]
    simp only [eval_comp, eval_sub, eval_X, eval_one, zero_sub, eval_add, eval_mul, eval_pow,
      eval_ofNat]
    rw [Even.neg_one_pow ⟨2 * k + 1, two_mul _⟩, Odd.neg_one_pow ⟨k, rfl⟩]
    norm_num
  obtain ⟨N', l, _, hnos⟩ := theorem_nos hP_even hP_pos hP_c0
  have hP_mem5 : P.map (algebraMap ℤ ℚ) ∈ Ring.sumSqBounded ℚ[X] 5 :=
    sub_sq_mem_sumSqBounded_four_imp_five hnos
  have hP_eq : P.map (algebraMap ℤ ℚ) =
      C ((N : ℚ) ^ 2) * (fknPoly k N).comp (X - 1) := by
    dsimp only [P, P_base]
    rw [fknPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one,
      add_comp, mul_comp, ofNat_comp, X_pow_comp, C_comp, mul_add]
    congr 1
    · congr 1
      · rw [← mul_assoc (C ((N : ℚ) ^ 2)), ← map_mul,
          mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)]
        have h4 : ((4 : ℕ) : ℤ[X]).map (algebraMap ℤ ℚ) = C (4 : ℚ) :=
          (map_natCast (Polynomial.mapRingHom (algebraMap ℤ ℚ)) 4).trans (map_ofNat C 4)
        rw [h4]
      · rw [← mul_assoc (C ((N : ℚ) ^ 2)), ← map_mul,
          mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne), map_one, one_mul]
    · rw [← map_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)]
      exact (map_ofNat (Polynomial.mapRingHom (algebraMap ℤ ℚ)) 4).trans (map_ofNat C 4)
  rwa [← hP_eq]

/-- **Line 266 Corollary**: for $k, N \in \mathbb{N}$ with $N$ odd and $N > 64$, the polynomial
$f_{k, N}(x)$ is a sum of five squares in $\mathbb{Q}[x]$. -/
theorem fknPoly_mem_sumSqBounded_five {k N : ℕ} (hN_odd : Odd N) (hN_gt : 64 < N) :
    fknPoly k N ∈ Ring.sumSqBounded ℚ[X] 5 := by
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  have hshifted := theorem_nos_cor_shifted (k := k) hN_odd hN_gt
  have hscaled : (fknPoly k N).comp (X - 1) ∈ Ring.sumSqBounded ℚ[X] 5 := by
    have heq : (fknPoly k N).comp (X - 1) =
        (C ((N : ℚ) ^ 2) * (fknPoly k N).comp (X - 1)) * (C (1 / (N : ℚ))) ^ 2 := by
      rw [mul_comm (C ((N : ℚ) ^ 2)) ((fknPoly k N).comp (X - 1)),
        mul_assoc ((fknPoly k N).comp (X - 1)),
        ← map_pow, ← map_mul, one_div, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero 2 hN_ne), map_one, mul_one]
    rw [heq]
    exact Ring.mul_sq_mem_sumSqBounded hshifted _
  have hcomp := sumSqBounded_comp 5 hscaled (X + 1)
  rwa [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X] at hcomp

end TheoremNos

/-! ### 2. Hensel Decomposition for Degree $4k$ (`Theorem \ref{gr4}`) -/

section TheoremGr4

/-- **Theorem `\ref{gr4}`**: if $f \in \mathbb{Z}[x]$ is square-free of degree $d = 4k$
($k \in \mathbb{N}$) and $f(t) > 0$ for all $t \in \mathbb{R}$, then there exists
$\ell_0 \in \mathbb{N}$ such that for all $\ell \ge \ell_0$,
$f(x) - \frac{1}{2^{2\ell}}(x^2 + x + 1)^{2k}$ is a sum of four squares in $\mathbb{Q}[x]$. -/
theorem theorem_gr4 {f : ℤ[X]} (hsf : Squarefree (f.map (algebraMap ℤ ℚ)))
    {k : ℕ} (hdeg : f.natDegree = 4 * k)
    (hpos : ∀ t : ℝ, 0 < (f.map (algebraMap ℤ ℝ)).eval t) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀,
      f.map (algebraMap ℤ ℚ) - C (1 / (2 : ℚ) ^ (2 * l)) * (X ^ 2 + X + 1) ^ (2 * k) ∈
        Ring.sumSqBounded ℚ[X] 4 := by
  let fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  let gQ : ℚ[X] := (X ^ 2 + X + 1) ^ (2 * k)
  have hfQ_deg : fQ.natDegree = 4 * k := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hdeg]
  have hgQ_deg : gQ.natDegree = 4 * k := by
    have hquad : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    dsimp only [gQ]; rw [natDegree_pow, hquad]; ring
  have hfQ_pos : ∀ t : ℝ, 0 < (fQ.map (algebraMap ℚ ℝ)).eval t := by
    intro t
    have hcomp : fQ.map (algebraMap ℚ ℝ) = f.map (algebraMap ℤ ℝ) := by
      dsimp only [fQ]
      rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ)) _]
    rw [hcomp]; exact hpos t
  obtain ⟨l₁, hl₁⟩ :=
    exists_dyadic_bound_pos_sub hsf hfQ_pos (by omega : gQ.natDegree ≤ fQ.natDegree)
  refine ⟨max l₁ 1, fun l hl ↦ ?_⟩
  have hl_ge1 : 1 ≤ l := le_trans (le_max_right _ _) hl
  have hl_ge_l₁ : l₁ ≤ l := le_trans (le_max_left _ _) hl
  let G : ℚ[X] := fQ - C (1 / (2 : ℚ) ^ (2 * l)) * gQ
  let H_l : ℤ_[2][X] := C ((2 : ℤ_[2]) ^ (2 * l)) * f.map (algebraMap ℤ ℤ_[2]) -
    (X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k)
  have hu_lead : IsUnit (H_l.coeff (4 * k)) := by
    have hquad : (X ^ 2 + X + 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
    have hcyc_deg : ((X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k)).natDegree = 4 * k := by
      rw [natDegree_pow, hquad]; ring
    have hcyc_lc : ((X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k)).coeff (4 * k) = 1 := by
      rw [← hcyc_deg, ← leadingCoeff]
      refine Monic.pow ?_ (2 * k)
      rw [Monic, leadingCoeff, hquad]; compute_degree!
    dsimp only [H_l]; rw [coeff_sub, coeff_C_mul, coeff_map, eq_intCast, hcyc_lc]
    exact padicInt_two_pow_sub_one_isUnit (by omega) _
  have hHl_deg : H_l.natDegree = 4 * k := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hu_lead.ne_zero)
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    have hquad : (X ^ 2 + X + 1 : ℤ_[2][X]).natDegree = 2 := by compute_degree!
    have hcyc_deg : ((X ^ 2 + X + 1 : ℤ_[2][X]) ^ (2 * k)).natDegree = 4 * k := by
      rw [natDegree_pow, hquad]; ring
    dsimp only [H_l]
    rw [coeff_sub, coeff_C_mul, coeff_map,
      coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hj),
      coeff_eq_zero_of_natDegree_lt (by rw [hcyc_deg]; exact hj)]
    simp
  let u : ℤ_[2]ˣ := hu_lead.unit
  let H_mon : ℤ_[2][X] := C ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * H_l
  have hH_mon_monic : H_mon.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hHl_deg]; exact Units.inv_mul u
  have hmap_H : H_mon.map (algebraMap ℤ_[2] ℚ_[2]) =
      C ((((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (2 * l)) *
        G.map (algebraMap ℚ ℚ_[2]) := by
    dsimp only [H_mon, H_l, G, fQ, gQ]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_map]
    rw [RingHom.ext_int ((algebraMap ℤ_[2] ℚ_[2]).comp (algebraMap ℤ ℤ_[2]))
      ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ))]
    have h2l : (2 : ℚ_[2]) ^ (2 * l) * (algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)) = 1 := by
      simp only [map_div₀, map_one, map_pow, map_ofNat]
      exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)
    have h2l_coe : (algebraMap ℤ_[2] ℚ_[2]) ((2 : ℤ_[2]) ^ (2 * l)) = (2 : ℚ_[2]) ^ (2 * l) := by
      norm_cast
    have hu_coe : (algebraMap ℤ_[2] ℚ_[2]) ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) =
        (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := rfl
    rw [h2l_coe, hu_coe]
    calc C (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
          (C ((2 : ℚ_[2]) ^ (2 * l)) *
            f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
          (X ^ 2 + X + 1) ^ (2 * k))
      _ = C (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) *
            (C ((2 : ℚ_[2]) ^ (2 * l)) *
              f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
            (C ((2 : ℚ_[2]) ^ (2 * l)) * C ((algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l)))) *
              (X ^ 2 + X + 1) ^ (2 * k)) := by
          rw [← C_mul, h2l, map_one, one_mul]
      _ = C ((((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ (2 * l)) *
            (f.map ((algebraMap ℚ ℚ_[2]).comp (algebraMap ℤ ℚ)) -
              C ((algebraMap ℚ ℚ_[2]) (1 / (2 : ℚ) ^ (2 * l))) * (X ^ 2 + X + 1) ^ (2 * k)) := by
          rw [C_mul]; ring
  let π := PadicInt.toZMod (p := 2)
  have hH_mod : H_mon.map π = (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) := by
    have h2l_mod : π ((2 : ℤ_[2]) ^ (2 * l)) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mpr (dvd_pow_self _ (by omega))
    have hHl_mod : H_l.map π = (X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k) := by
      dsimp only [H_l]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, h2l_mod, map_zero,
        zero_mul, zero_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one]
      exact neg_zmod_two_poly_eq_self _
    have hu_mod : π (u : ℤ_[2]) = 1 := by
      have hcu : (u : ℤ_[2]) = H_l.coeff (4 * k) := IsUnit.unit_spec hu_lead
      rw [hcu, ← coeff_map, hHl_mod]
      have hquad : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
      have hdeg_z : ((X ^ 2 + X + 1 : (ZMod 2)[X]) ^ (2 * k)).natDegree = 4 * k := by
        rw [natDegree_pow, hquad]; ring
      rw [← hdeg_z, ← leadingCoeff]
      refine Monic.pow ?_ (2 * k)
      rw [Monic, leadingCoeff, hquad]; compute_degree!
    have hu_inv_mod : π ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
      have h1 : π ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * π (u : ℤ_[2]) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rwa [hu_mod, mul_one] at h1
    dsimp only [H_mon]
    rw [Polynomial.map_mul, Polynomial.map_C, hu_inv_mod, map_one, one_mul, hHl_mod]
  refine mem_sumSqBounded_four_of_pos_of_even_natDegree_padicTwo
    (fun t ↦ (hl₁ l hl_ge_l₁ t).le) fun q hq_irr hq_dvd ↦ ?_
  exact even_natDegree_of_monic_lift_dvd hH_mon_monic hmap_H
    (fun _ hp₀_irr hp₀_mon hp₀_dvd ↦
      even_natDegree_of_dvd_hensel_cyclotomic hH_mon_monic hH_mod hp₀_mon hp₀_irr hp₀_dvd)
    hq_irr hq_dvd

end TheoremGr4

end Papers.arxiv_2511_11783
