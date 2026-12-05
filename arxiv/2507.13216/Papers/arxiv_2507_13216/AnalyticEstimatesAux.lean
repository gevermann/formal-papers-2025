module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.Defs
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import all Papers.arxiv_2507_13216.Defs

/-!
# Small-Divisor Calculus and Maximum-Modulus Estimates

This module establishes the small-divisor monotonicity and Bruno-sequence lemmas (`easylem`)
and the complex exponential trigonometric lower bound (`lem:maxmodulus`) used in the armould
estimates of Fauvet–Menous–Sauzin (`arXiv:2507.13216`, §6.1–6.3).

## Main declarations

- `cDotZ_ofNatSub`, `cPowZ_ofNatSub`, `absWeight_ofNatSub`: index-shift identities on `NIndex`.
- `omegaVF_pos`, `omegaVF_le_one`, `omegaVF_antitone`, `omegaVF_le_norm_cDotZ`: small-divisor
  bounds for vector fields.
- `omegaDiffViaLam_pos`, `omegaDiffViaLam_le_one`, `omegaDiffViaLam_antitone`,
  `omegaDiffViaLam_le_distInt`, `omegaDiffViaLam_eq_omegaDiff`: small-divisor bounds and
  logarithmic-branch invariance for diffeomorphisms.
- `brunoLogSeqVF`, `brunoLogSeqDiff`, `brunoGamma_summable`, `omegaVF_div_strictAnti`,
  `exists_tendsto_inv_mul_brunoLogSeqVF`, `exists_tendsto_inv_mul_brunoLogSeqDiff`:
  monotonicity and subsequence convergence (`easylem`).
- `norm_exp_two_pi_I_sub_one_gt_of_half_lt_abs_im`, `distInt_le_norm_exp_two_pi_I_sub_one`:
  trigonometric small-divisor bounds (`lem:maxmodulus`).

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §6.1–6.2 (`L4288–4313`): small-divisor properties and Bruno sequence lemmas.
- §6.3 (`\label{lem:maxmodulus}`, `L4815–4819`): maximum-modulus estimate and small-divisor bounds.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

/-! ### Multi-integer dot products, powers, and `smallDivisorFinset` (§6.1) -/

/-- Dot product `λ · (m - e_i)` expressed directly as `∑ r, m_r λ_r - λ_i`. -/
theorem cDotZ_ofNatSub {ν : ℕ} (lam : Fin ν → ℂ) (m : Fin ν →₀ ℕ) (i : Fin ν)
    (hm : 2 ≤ m.degree) :
    cDotZ lam (NIndex.ofNatSub m i hm) = (∑ r : Fin ν, (m r : ℂ) * lam r) - lam i := by
  simp only [cDotZ_def, NIndex.ofNatSub_apply, basisVec_apply, Int.cast_sub, Int.cast_natCast]
  have hsub :
      (∑ j : Fin ν, lam j * ((m j : ℂ) - ((if j = i then (1 : ℤ) else 0 : ℤ) : ℂ))) =
        (∑ j : Fin ν, lam j * (m j : ℂ)) -
          ∑ j : Fin ν, lam j * (if j = i then (1 : ℂ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsub]
  have hi : (∑ j : Fin ν, lam j * (if j = i then (1 : ℂ) else 0)) = lam i := by simp
  rw [hi]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Weight monomial `q^(m - e_i)` expressed as `(∏ r, q_r^{m_r}) / q_i` when `q_i ≠ 0`. -/
theorem cPowZ_ofNatSub {ν : ℕ} {q : Fin ν → ℂ} (m : Fin ν →₀ ℕ) (i : Fin ν)
    (hm : 2 ≤ m.degree) (hq : q i ≠ 0) :
    cPowZ q (NIndex.ofNatSub m i hm) = (∏ r : Fin ν, q r ^ m r) / q i := by
  rw [eq_div_iff hq]
  have hsum : (NIndex.ofNatSub m i hm : Fin ν → ℤ) + basisVec ν i = natToIntVec m := by
    ext j
    simp [NIndex.ofNatSub_apply]
  have hprod :
      cPowZ q (NIndex.ofNatSub m i hm) * q i =
        ∏ j : Fin ν, q j ^ ((NIndex.ofNatSub m i hm : Fin ν → ℤ) j + basisVec ν i j) := by
    have hqbas : q i = cPowZ q (basisVec ν i) := (cPowZ_basisVec q i).symm
    conv_lhs => rw [hqbas]
    rw [cPowZ_def, cPowZ_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      exact (zpow_add₀ hq _ _).symm
    · rw [basisVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji), add_zero, zpow_zero,
        mul_one]
  rw [hprod]
  have hsumj : ∀ j, (NIndex.ofNatSub m i hm : Fin ν → ℤ) j + basisVec ν i j = natToIntVec m j :=
    fun j ↦ congr_fun hsum j
  simp_rw [hsumj]
  exact cPowZ_natToIntVec q m

/-- Total weight `|m - e_i|` equals `|m| - 1` when `|m| ≥ 2`. -/
theorem absWeight_ofNatSub {ν : ℕ} (m : Fin ν →₀ ℕ) (i : Fin ν) (hm : 2 ≤ m.degree) :
    (NIndex.ofNatSub m i hm).absWeight = m.degree - 1 := by
  have hcast : ((NIndex.ofNatSub m i hm).absWeight : ℤ) = (m.degree : ℤ) - 1 := by
    rw [NIndex.natCast_absWeight]
    change vecSum (natToIntVec m - basisVec ν i) = (m.degree : ℤ) - 1
    rw [vecSum_sub, vecSum_natToIntVec, vecSum_basisVec]
  omega

/-- Every pair `p ∈ smallDivisorFinset ν k` yields `n ∈ 𝒩` with `|n| ≤ k`. -/
theorem absWeight_ofNatSub_le_of_mem_smallDivisorFinset {ν k : ℕ} {p : Fin ν × (Fin ν →₀ ℕ)}
    (hp : p ∈ smallDivisorFinset ν k) :
    (NIndex.ofNatSub p.2 p.1 (mem_smallDivisorFinset_iff.mp hp).1).absWeight ≤ k := by
  have hmem := mem_smallDivisorFinset_iff.mp hp
  rw [absWeight_ofNatSub]
  omega

/-- Every `n ∈ 𝒩` with `|n| ≤ k` is realized by some pair `p ∈ smallDivisorFinset ν k`. -/
theorem exists_mem_smallDivisorFinset_of_absWeight_le {ν k : ℕ} {n : NIndex ν}
    (hn : n.absWeight ≤ k) :
    ∃ (p : Fin ν × (Fin ν →₀ ℕ)) (hp : p ∈ smallDivisorFinset ν k),
      n = NIndex.ofNatSub p.2 p.1 (mem_smallDivisorFinset_iff.mp hp).1 := by
  rcases n.prop with ⟨m, i, hm, hEq⟩
  have hn_eq : n = NIndex.ofNatSub m i hm := by
    ext j
    rw [hEq, NIndex.ofNatSub_apply]
    rfl
  have hdeg : m.degree - 1 = n.absWeight := by rw [hn_eq, absWeight_ofNatSub]
  have hp : (i, m) ∈ smallDivisorFinset ν k :=
    mem_smallDivisorFinset_iff.mpr ⟨hm, show m.degree ≤ k + 1 by omega⟩
  exact ⟨(i, m), hp, hn_eq⟩

/-! ### Euclidean distance to `ℤ` and exponential branch invariance (§6.1, §6.3) -/

/-- `distInt z` is always non-negative. -/
theorem distInt_nonneg (z : ℂ) : 0 ≤ distInt z := by
  rw [distInt_def]
  exact Metric.infDist_nonneg

/-- `distInt z` is realized by the nearest integer `round z.re`. -/
theorem distInt_eq_norm_sub_round (z : ℂ) : distInt z = ‖z - (round z.re : ℂ)‖ := by
  rw [distInt_def]
  refine le_antisymm ?_ ?_
  · simpa [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := z) (Set.mem_range_self (round z.re))
  · refine (Metric.le_infDist (Set.range_nonempty (Int.cast : ℤ → ℂ))).mpr ?_
    rintro _ ⟨m, rfl⟩
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq : ∀ k : ℤ, ‖z - (k : ℂ)‖ ^ 2 = (z.re - (k : ℝ)) ^ 2 + z.im ^ 2 := by
      intro k
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hsq (round z.re), hsq m]
    gcongr 1
    rw [sq_le_sq]
    by_cases hm : m = round z.re
    · simp [hm]
    · have hdiff : (1 : ℝ) ≤ |(m : ℝ) - (round z.re : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm)
      have htri : |(m : ℝ) - (round z.re : ℝ)| ≤ |z.re - (m : ℝ)| + |z.re - (round z.re : ℝ)| := by
        have heq : (m : ℝ) - (round z.re : ℝ) = (z.re - (round z.re : ℝ)) - (z.re - (m : ℝ)) := by
          ring
        rw [heq]
        linarith [abs_sub (z.re - (round z.re : ℝ)) (z.re - (m : ℝ))]
      have hr : |z.re - (round z.re : ℝ)| ≤ 1 / 2 := abs_sub_round z.re
      linarith

/-- On the vertical strip `|Re z| ≤ 1 / 2`, `distInt z = ‖z‖`. -/
theorem distInt_eq_norm_of_abs_re_le_half {z : ℂ} (hz : |z.re| ≤ (1 / 2 : ℝ)) :
    distInt z = ‖z‖ := by
  rw [distInt_def]
  refine le_antisymm ?_ ?_
  · simpa [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := z) (Set.mem_range_self (f := Int.cast) (0 : ℤ))
  · refine (Metric.le_infDist (Set.range_nonempty (Int.cast : ℤ → ℂ))).mpr ?_
    rintro _ ⟨m, rfl⟩
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq0 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsqm : ‖z - (m : ℂ)‖ ^ 2 = (z.re - (m : ℝ)) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hsq0, hsqm]
    gcongr 1
    rw [sq_le_sq]
    by_cases hm : m = 0
    · simp [hm]
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have htri : |(m : ℝ)| ≤ |z.re - (m : ℝ)| + |z.re| := by
        rw [abs_sub_comm z.re (m : ℝ)]
        simpa [sub_add_cancel] using abs_add_le ((m : ℝ) - z.re) z.re
      linarith

/-- `distInt z = 0` iff `z` is an integer. -/
theorem distInt_eq_zero_iff (z : ℂ) : distInt z = 0 ↔ z ∈ Set.range (Int.cast : ℤ → ℂ) := by
  rw [distInt_eq_norm_sub_round, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨round z.re, h.symm⟩
  · rintro ⟨m, rfl⟩
    have hr : |(m : ℝ) - (round (m : ℝ) : ℝ)| ≤ 1 / 2 := abs_sub_round (m : ℝ)
    have hm : m = round (m : ℝ) := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - (round (m : ℝ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      linarith
    simp only [Complex.intCast_re]
    exact congrArg (Int.cast : ℤ → ℂ) hm

/-- `distInt` is `1`-periodic under integer shifts. -/
theorem distInt_add_intCast (z : ℂ) (k : ℤ) : distInt (z + (k : ℂ)) = distInt z := by
  rw [distInt_def, distInt_def]
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist (Set.range_nonempty (Int.cast : ℤ → ℂ))).mpr ?_
    rintro _ ⟨m, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := z + (k : ℂ))
      (Set.mem_range_self (f := Int.cast) (m + k))
    simpa [dist_eq_norm, add_sub_add_right_eq_sub] using hle
  · refine (Metric.le_infDist (Set.range_nonempty (Int.cast : ℤ → ℂ))).mpr ?_
    rintro _ ⟨m, rfl⟩
    have hle := Metric.infDist_le_dist_of_mem (x := z)
      (Set.mem_range_self (f := Int.cast) (m - k))
    have heq : z - ((m - k : ℤ) : ℂ) = z + (k : ℂ) - (m : ℂ) := by push_cast; ring
    rw [dist_eq_norm] at hle
    rwa [heq, ← dist_eq_norm] at hle

/-- Weight monomial `q^n` expressed via `cDotZ lam n` when `q_j = exp(2πi λ_j)`. -/
theorem cPowZ_eq_complexExp {ν : ℕ} {q lam : Fin ν → ℂ}
    (hq : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * lam j)) (n : Fin ν → ℤ) :
    cPowZ q n = Complex.exp (2 * Real.pi * Complex.I * cDotZ lam n) := by
  rw [cPowZ_def, cDotZ_def, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hq j, ← Complex.exp_int_mul]
  congr 1
  ring

/-- `q^n ≠ 1` iff `distInt (n · λ) ≠ 0` whenever `q_j = exp(2πi λ_j)`. -/
theorem cPowZ_ne_one_iff_distInt_ne_zero {ν : ℕ} {q lam : Fin ν → ℂ}
    (hq : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * lam j)) (n : Fin ν → ℤ) :
    cPowZ q n ≠ 1 ↔ distInt (cDotZ lam n) ≠ 0 := by
  rw [cPowZ_eq_complexExp hq n, ne_eq, ne_eq, Complex.exp_eq_one_iff, distInt_eq_zero_iff]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro hne ⟨k, hk⟩
    apply hne
    refine ⟨k, ?_⟩
    rw [← hk]
    ring
  · intro hne ⟨k, hk⟩
    apply hne
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ h2pi
    rw [hk]
    ring

/-- The canonical lift `logLift q` satisfies `exp(2πi (logLift q)_j) = q_j` when `q_j ≠ 0`. -/
theorem exp_two_pi_I_logLift {ν : ℕ} {q : Fin ν → ℂ} {j : Fin ν} (hq : q j ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * logLift q j) = q j := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [logLift_def, mul_div_cancel₀ _ h2pi, Complex.exp_log hq]

/-- `omegaDiffViaLam lam k` depends only on `q_j = exp(2πi λ_j)`, equaling `omegaDiff q k`. -/
theorem omegaDiffViaLam_eq_omegaDiff {ν : ℕ} {q lam : Fin ν → ℂ}
    (hq : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * lam j)) (k : ℕ) :
    omegaDiffViaLam lam k = omegaDiff q k := by
  have hq0 : ∀ j, q j ≠ 0 := fun j ↦ by rw [hq j]; exact Complex.exp_ne_zero _
  have hdiff : ∀ j : Fin ν, ∃ m : ℤ, lam j - logLift q j = (m : ℂ) := by
    intro j
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (lam j - logLift q j)) = 1 := by
      rw [mul_sub, Complex.exp_sub, ← hq j, exp_two_pi_I_logLift (hq0 j), div_self (hq0 j)]
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    apply mul_left_cancel₀ h2pi
    rw [hm]
    ring
  choose m hm using hdiff
  rw [omegaDiff_def, omegaDiffViaLam_def, omegaDiffViaLam_def]
  split_ifs with hne
  · refine congrArg (min (1 : ℝ)) (Finset.inf'_congr hne rfl fun p _ ↦ ?_)
    let zShift : ℤ := (∑ r : Fin ν, (p.2 r : ℤ) * m r) - m p.1
    have heq :
        ((∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1) =
          ((∑ r : Fin ν, (p.2 r : ℂ) * logLift q r) - logLift q p.1) + (zShift : ℂ) := by
      have hsum :
          (∑ r : Fin ν, (p.2 r : ℂ) * lam r) - (∑ r : Fin ν, (p.2 r : ℂ) * logLift q r) =
            ∑ r : Fin ν, (p.2 r : ℂ) * (m r : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_sub, hm r]
      have hp1 : lam p.1 - logLift q p.1 = (m p.1 : ℂ) := hm p.1
      simp only [zShift, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      linear_combination hsum - hp1
    rw [heq, distInt_add_intCast]
  · rfl

/-! ### Positivity, upper bound, and monotonicity of `omegaVF` and `omegaDiffViaLam` (§6.1–6.3) -/

/-- `0 < omegaVF lam k` whenever `lam` is non-resonant. -/
theorem omegaVF_pos {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam) (k : ℕ) :
    0 < omegaVF lam k := by
  rw [omegaVF_def]
  split_ifs with hne
  · refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hp2 : 2 ≤ p.2.degree := (mem_smallDivisorFinset_iff.mp hp).1
    rw [← cDotZ_ofNatSub lam p.2 p.1 hp2, norm_pos_iff]
    exact (isNonResonantVF_iff_cDotZ.mp hlam) (NIndex.ofNatSub p.2 p.1 hp2)
  · exact zero_lt_one

/-- `omegaVF lam k ≤ 1` for all `k`. -/
theorem omegaVF_le_one {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) : omegaVF lam k ≤ 1 := by
  rw [omegaVF_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- `omegaVF lam` is monotonically non-increasing in `k`. -/
theorem omegaVF_antitone {ν : ℕ} (lam : Fin ν → ℂ) : Antitone (omegaVF lam) := by
  intro a b hab
  rw [omegaVF_def, omegaVF_def]
  split_ifs with hb ha ha
  · refine min_le_min_left 1 ?_
    have hsub : smallDivisorFinset ν a ⊆ smallDivisorFinset ν b := by
      intro p hp
      have hmem := mem_smallDivisorFinset_iff.mp hp
      exact mem_smallDivisorFinset_iff.mpr ⟨hmem.1, le_trans hmem.2 (Nat.add_le_add_right hab 1)⟩
    exact Finset.inf'_mono (fun p : Fin ν × (Fin ν →₀ ℕ) ↦
      ‖(∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1‖) hsub ha
  · exact min_le_left _ _
  · exfalso
    apply hb
    rcases ha with ⟨p, hp⟩
    have hmem := mem_smallDivisorFinset_iff.mp hp
    exact ⟨p, mem_smallDivisorFinset_iff.mpr ⟨hmem.1, le_trans hmem.2 (Nat.add_le_add_right hab 1)⟩⟩
  · exact le_rfl

/-- Every `n ∈ 𝒩` with `|n| ≤ k` satisfies `omegaVF lam k ≤ ‖n · λ‖`. -/
theorem omegaVF_le_norm_cDotZ {ν : ℕ} (lam : Fin ν → ℂ) {n : NIndex ν} {k : ℕ}
    (hn : n.absWeight ≤ k) : omegaVF lam k ≤ ‖cDotZ lam n‖ := by
  rcases exists_mem_smallDivisorFinset_of_absWeight_le hn with ⟨p, hp, hn_eq⟩
  have hne : (smallDivisorFinset ν k).Nonempty := ⟨p, hp⟩
  rw [omegaVF_def, dite_eq_left hne]
  refine le_trans (min_le_right _ _) ?_
  have hinf := Finset.inf'_le (fun r : Fin ν × (Fin ν →₀ ℕ) ↦
    ‖(∑ j : Fin ν, (r.2 j : ℂ) * lam j) - lam r.1‖) hp
  have hp2 : 2 ≤ p.2.degree := (mem_smallDivisorFinset_iff.mp hp).1
  rwa [← cDotZ_ofNatSub lam p.2 p.1 hp2, ← hn_eq] at hinf

/-- `0 < omegaDiffViaLam lam k` whenever `distInt (n · λ) ≠ 0` for all `n ∈ 𝒩`. -/
theorem omegaDiffViaLam_pos {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0) (k : ℕ) :
    0 < omegaDiffViaLam lam k := by
  rw [omegaDiffViaLam_def]
  split_ifs with hne
  · refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    intro p hp
    have hp2 : 2 ≤ p.2.degree := (mem_smallDivisorFinset_iff.mp hp).1
    rw [← cDotZ_ofNatSub lam p.2 p.1 hp2]
    exact lt_of_le_of_ne (distInt_nonneg _) (hlam (NIndex.ofNatSub p.2 p.1 hp2)).symm
  · exact zero_lt_one

/-- `omegaDiffViaLam lam k ≤ 1` for all `k`. -/
theorem omegaDiffViaLam_le_one {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) :
    omegaDiffViaLam lam k ≤ 1 := by
  rw [omegaDiffViaLam_def]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- `omegaDiffViaLam lam` is monotonically non-increasing in `k`. -/
theorem omegaDiffViaLam_antitone {ν : ℕ} (lam : Fin ν → ℂ) : Antitone (omegaDiffViaLam lam) := by
  intro a b hab
  rw [omegaDiffViaLam_def, omegaDiffViaLam_def]
  split_ifs with hb ha ha
  · refine min_le_min_left 1 ?_
    have hsub : smallDivisorFinset ν a ⊆ smallDivisorFinset ν b := by
      intro p hp
      have hmem := mem_smallDivisorFinset_iff.mp hp
      exact mem_smallDivisorFinset_iff.mpr ⟨hmem.1, le_trans hmem.2 (Nat.add_le_add_right hab 1)⟩
    exact Finset.inf'_mono (fun p : Fin ν × (Fin ν →₀ ℕ) ↦
      distInt ((∑ r : Fin ν, (p.2 r : ℂ) * lam r) - lam p.1)) hsub ha
  · exact min_le_left _ _
  · exfalso
    apply hb
    rcases ha with ⟨p, hp⟩
    have hmem := mem_smallDivisorFinset_iff.mp hp
    exact ⟨p, mem_smallDivisorFinset_iff.mpr ⟨hmem.1, le_trans hmem.2 (Nat.add_le_add_right hab 1)⟩⟩
  · exact le_rfl

/-- Every `n ∈ 𝒩` with `|n| ≤ k` satisfies `omegaDiffViaLam lam k ≤ distInt (n · λ)`. -/
theorem omegaDiffViaLam_le_distInt {ν : ℕ} (lam : Fin ν → ℂ) {n : NIndex ν} {k : ℕ}
    (hn : n.absWeight ≤ k) : omegaDiffViaLam lam k ≤ distInt (cDotZ lam n) := by
  rcases exists_mem_smallDivisorFinset_of_absWeight_le hn with ⟨p, hp, hn_eq⟩
  have hne : (smallDivisorFinset ν k).Nonempty := ⟨p, hp⟩
  rw [omegaDiffViaLam_def, dite_eq_left hne]
  refine le_trans (min_le_right _ _) ?_
  have hinf := Finset.inf'_le (fun r : Fin ν × (Fin ν →₀ ℕ) ↦
    distInt ((∑ j : Fin ν, (r.2 j : ℂ) * lam j) - lam r.1)) hp
  have hp2 : 2 ≤ p.2.degree := (mem_smallDivisorFinset_iff.mp hp).1
  rwa [← cDotZ_ofNatSub lam p.2 p.1 hp2, ← hn_eq] at hinf

/-- `0 < omegaDiff q k` when `q` is non-resonant. -/
theorem omegaDiff_pos {ν : ℕ} {q : Fin ν → ℂ} (hq : IsNonResonantDiff q) (k : ℕ) :
    0 < omegaDiff q k := by
  rw [omegaDiff_def]
  refine omegaDiffViaLam_pos (fun n ↦ ?_) k
  have hq0 := (isNonResonantDiff_iff_cPowZ.mp hq).1
  have hcn := (isNonResonantDiff_iff_cPowZ.mp hq).2 n
  have hexp : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * logLift q j) :=
    fun j ↦ (exp_two_pi_I_logLift (hq0 j)).symm
  exact (cPowZ_ne_one_iff_distInt_ne_zero hexp n).mp hcn

/-- `omegaDiff q k ≤ 1` for all `k`. -/
theorem omegaDiff_le_one {ν : ℕ} (q : Fin ν → ℂ) (k : ℕ) : omegaDiff q k ≤ 1 :=
  omegaDiffViaLam_le_one (logLift q) k

/-- `omegaDiff q` is monotonically non-increasing in `k`. -/
theorem omegaDiff_antitone {ν : ℕ} (q : Fin ν → ℂ) : Antitone (omegaDiff q) :=
  omegaDiffViaLam_antitone (logLift q)

/-- Every `n ∈ 𝒩` with `|n| ≤ k` satisfies `omegaDiff q k ≤ distInt (n · logLift q)`. -/
theorem omegaDiff_le_distInt {ν : ℕ} (q : Fin ν → ℂ) {n : NIndex ν} {k : ℕ}
    (hn : n.absWeight ≤ k) : omegaDiff q k ≤ distInt (cDotZ (logLift q) n) :=
  omegaDiffViaLam_le_distInt (logLift q) hn

/-- Every `n ∈ 𝒩` with `|n| ≤ k` satisfies `omegaDiff q k ≤ distInt (n · λ)` for any lift `λ`
with `q_j = exp(2πi λ_j)`. -/
theorem omegaDiff_le_distInt_of_exp {ν : ℕ} {q lam : Fin ν → ℂ}
    (hq : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * lam j)) {n : NIndex ν} {k : ℕ}
    (hn : n.absWeight ≤ k) : omegaDiff q k ≤ distInt (cDotZ lam n) := by
  rw [← omegaDiffViaLam_eq_omegaDiff hq k]
  exact omegaDiffViaLam_le_distInt lam hn

/-! ### Bruno log sequences and `easylem` (§6.2) -/

/-- Logarithmic small-divisor sequence `\tilde{L}_k = \log((k + 2) / Ω_{v.f.}(k))`. -/
noncomputable def brunoLogSeqVF {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) : ℝ :=
  Real.log (((k : ℝ) + 2) / omegaVF lam k)

theorem brunoLogSeqVF_def {ν : ℕ} (lam : Fin ν → ℂ) :
    brunoLogSeqVF lam = fun k : ℕ ↦ Real.log (((k : ℝ) + 2) / omegaVF lam k) := by rfl

@[simp]
theorem brunoLogSeqVF_apply {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) :
    brunoLogSeqVF lam k = Real.log (((k : ℝ) + 2) / omegaVF lam k) := by rfl

/-- Logarithmic small-divisor sequence `L_k = \log((k + 2) / Ω(k))`. -/
noncomputable def brunoLogSeqDiff {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) : ℝ :=
  Real.log (((k : ℝ) + 2) / omegaDiffViaLam lam k)

theorem brunoLogSeqDiff_def {ν : ℕ} (lam : Fin ν → ℂ) :
    brunoLogSeqDiff lam = fun k : ℕ ↦ Real.log (((k : ℝ) + 2) / omegaDiffViaLam lam k) := by rfl

@[simp]
theorem brunoLogSeqDiff_apply {ν : ℕ} (lam : Fin ν → ℂ) (k : ℕ) :
    brunoLogSeqDiff lam k = Real.log (((k : ℝ) + 2) / omegaDiffViaLam lam k) := by rfl

/-- Summability of the numerical series defining `brunoGamma`. -/
theorem brunoGamma_summable :
    Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ) := by
  have hp : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    have hsum : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum
  refine Summable.of_nonneg_of_le ?_ ?_ (hp.mul_left (2 * Real.sqrt 3))
  · intro k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hdiff : 0 ≤ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
      rw [sub_nonneg]
      gcongr
      linarith
    have hlog : 0 ≤ Real.log (k + 3 : ℝ) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    exact mul_nonneg hdiff hlog
  · intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hlog : Real.log (k + 3 : ℝ) ≤ 2 * Real.sqrt (k + 3 : ℝ) := by
      have hr : Real.log (((k + 3 : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((k + 3 : ℝ)) ^ (1 / 2 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hk3] at hr
      rw [Real.sqrt_eq_rpow]
      linarith
    have hsqrt : Real.sqrt (k + 3 : ℝ) ≤ Real.sqrt 3 * Real.sqrt (k + 1 : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    have hsub : 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) = 1 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
      field_simp; ring
    have hrpow : (k + 1 : ℝ) ^ (3 / 2 : ℝ) = (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk1.le (by norm_num)]
      norm_num
    have hmul :
        (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ) ≤
          (1 / (k + 1 : ℝ) ^ 2) * (2 * (Real.sqrt 3 * Real.sqrt (k + 1 : ℝ))) := by
      calc
        (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ)
            = (1 / ((k + 1 : ℝ) * (k + 2 : ℝ))) * Real.log (k + 3 : ℝ) := by rw [hsub]
        _ ≤ (1 / ((k + 1 : ℝ) ^ 2)) * (2 * Real.sqrt (k + 3 : ℝ)) := by
              have hlog0 : 0 ≤ Real.log (k + 3 : ℝ) :=
                Real.log_nonneg (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
              have hsq_le : 1 / ((k + 1 : ℝ) * (k + 2 : ℝ)) ≤ 1 / ((k + 1 : ℝ) ^ 2) := by
                gcongr
                linarith
              exact mul_le_mul hsq_le hlog hlog0 (by positivity)
        _ ≤ (1 / (k + 1 : ℝ) ^ 2) * (2 * (Real.sqrt 3 * Real.sqrt (k + 1 : ℝ))) := by gcongr
    refine le_trans hmul ?_
    rw [hrpow]
    have hsq : Real.sqrt (k + 1 : ℝ) ^ 2 = k + 1 := Real.sq_sqrt hk1.le
    have hring :
        (1 / (k + 1 : ℝ) ^ 2) * (2 * (Real.sqrt 3 * Real.sqrt (k + 1 : ℝ))) =
          2 * Real.sqrt 3 * (1 / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ))) := by
      have hsqrt_pos : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.mpr hk1
      field_simp
      nlinarith [hsq]
    exact le_of_eq hring

/-- Positivity of `Ω_{v.f.}(k + 1) / (k + 3)` for non-resonant `λ`. -/
theorem omegaVF_div_pos {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam) (k : ℕ) :
    0 < omegaVF lam (k + 1) / (k + 3 : ℝ) :=
  div_pos (omegaVF_pos hlam (k + 1)) (by positivity)

/-- Strict monotonicity of `k ↦ Ω_{v.f.}(k + 1) / (k + 3)`. -/
theorem omegaVF_div_strictAnti {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam) :
    StrictAnti (fun k : ℕ ↦ omegaVF lam (k + 1) / (k + 3 : ℝ)) := by
  intro a b hab
  have ha_pos : 0 < omegaVF lam (a + 1) := omegaVF_pos hlam (a + 1)
  have hanti : omegaVF lam (b + 1) ≤ omegaVF lam (a + 1) :=
    omegaVF_antitone lam (Nat.add_le_add_right hab.le 1)
  have hden : (a + 3 : ℝ) < (b + 3 : ℝ) := by exact_mod_cast (by omega : a + 3 < b + 3)
  calc
    omegaVF lam (b + 1) / (b + 3 : ℝ) ≤ omegaVF lam (a + 1) / (b + 3 : ℝ) := by gcongr
    _ < omegaVF lam (a + 1) / (a + 3 : ℝ) := div_lt_div_of_pos_left ha_pos (by positivity) hden

/-- Strict monotonicity of `k ↦ \tilde{L}_{k + 1}`. -/
theorem brunoLogSeqVF_strictMono {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam) :
    StrictMono (fun k : ℕ ↦ brunoLogSeqVF lam (k + 1)) := by
  intro a b hab
  simp only [brunoLogSeqVF_apply]
  have ha_pos : 0 < omegaVF lam (a + 1) / (a + 3 : ℝ) := omegaVF_div_pos hlam a
  have hb_pos : 0 < omegaVF lam (b + 1) / (b + 3 : ℝ) := omegaVF_div_pos hlam b
  have hlt : omegaVF lam (b + 1) / (b + 3 : ℝ) < omegaVF lam (a + 1) / (a + 3 : ℝ) :=
    omegaVF_div_strictAnti hlam hab
  have hinv : (a + 3 : ℝ) / omegaVF lam (a + 1) < (b + 3 : ℝ) / omegaVF lam (b + 1) := by
    simpa [inv_div] using (inv_lt_inv₀ ha_pos hb_pos).mpr hlt
  have ha_cast : (((a + 1 : ℕ) : ℝ) + 2) = (a + 3 : ℝ) := by push_cast; ring
  have hb_cast : (((b + 1 : ℕ) : ℝ) + 2) = (b + 3 : ℝ) := by push_cast; ring
  rw [ha_cast, hb_cast]
  exact Real.log_lt_log (div_pos (by positivity) (omegaVF_pos hlam (a + 1))) hinv

/-- Monotonicity of `k ↦ \tilde{L}_{k + 1}`. -/
theorem brunoLogSeqVF_mono {ν : ℕ} {lam : Fin ν → ℂ} (hlam : IsNonResonantVF lam) :
    Monotone (fun k : ℕ ↦ brunoLogSeqVF lam (k + 1)) :=
  (brunoLogSeqVF_strictMono hlam).monotone

/-- Positivity of `Ω(k + 1) / (k + 3)` for non-resonant lift `λ`. -/
theorem omegaDiffViaLam_div_pos {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0) (k : ℕ) :
    0 < omegaDiffViaLam lam (k + 1) / (k + 3 : ℝ) :=
  div_pos (omegaDiffViaLam_pos hlam (k + 1)) (by positivity)

/-- Strict monotonicity of `k ↦ Ω(k + 1) / (k + 3)`. -/
theorem omegaDiffViaLam_div_strictAnti {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0) :
    StrictAnti (fun k : ℕ ↦ omegaDiffViaLam lam (k + 1) / (k + 3 : ℝ)) := by
  intro a b hab
  have ha_pos : 0 < omegaDiffViaLam lam (a + 1) := omegaDiffViaLam_pos hlam (a + 1)
  have hanti : omegaDiffViaLam lam (b + 1) ≤ omegaDiffViaLam lam (a + 1) :=
    omegaDiffViaLam_antitone lam (Nat.add_le_add_right hab.le 1)
  have hden : (a + 3 : ℝ) < (b + 3 : ℝ) := by exact_mod_cast (by omega : a + 3 < b + 3)
  calc
    omegaDiffViaLam lam (b + 1) / (b + 3 : ℝ) ≤ omegaDiffViaLam lam (a + 1) / (b + 3 : ℝ) := by
      gcongr
    _ < omegaDiffViaLam lam (a + 1) / (a + 3 : ℝ) :=
      div_lt_div_of_pos_left ha_pos (by positivity) hden

/-- Strict monotonicity of `k ↦ L_{k + 1}`. -/
theorem brunoLogSeqDiff_strictMono {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0) :
    StrictMono (fun k : ℕ ↦ brunoLogSeqDiff lam (k + 1)) := by
  intro a b hab
  simp only [brunoLogSeqDiff_apply]
  have ha_pos : 0 < omegaDiffViaLam lam (a + 1) / (a + 3 : ℝ) := omegaDiffViaLam_div_pos hlam a
  have hb_pos : 0 < omegaDiffViaLam lam (b + 1) / (b + 3 : ℝ) := omegaDiffViaLam_div_pos hlam b
  have hlt :
      omegaDiffViaLam lam (b + 1) / (b + 3 : ℝ) < omegaDiffViaLam lam (a + 1) / (a + 3 : ℝ) :=
    omegaDiffViaLam_div_strictAnti hlam hab
  have hinv :
      (a + 3 : ℝ) / omegaDiffViaLam lam (a + 1) < (b + 3 : ℝ) / omegaDiffViaLam lam (b + 1) := by
    simpa [inv_div] using (inv_lt_inv₀ ha_pos hb_pos).mpr hlt
  have ha_cast : (((a + 1 : ℕ) : ℝ) + 2) = (a + 3 : ℝ) := by push_cast; ring
  have hb_cast : (((b + 1 : ℕ) : ℝ) + 2) = (b + 3 : ℝ) := by push_cast; ring
  rw [ha_cast, hb_cast]
  exact Real.log_lt_log (div_pos (by positivity) (omegaDiffViaLam_pos hlam (a + 1))) hinv

/-- Monotonicity of `k ↦ L_{k + 1}`. -/
theorem brunoLogSeqDiff_mono {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0) :
    Monotone (fun k : ℕ ↦ brunoLogSeqDiff lam (k + 1)) :=
  (brunoLogSeqDiff_strictMono hlam).monotone

private theorem exists_tendsto_inv_mul_log_seq {Ω : ℕ → ℝ} (hpos : ∀ k, 0 < Ω k)
    (hle : ∀ k, Ω k ≤ 1)
    (hsum : Summable fun k : ℕ ↦
      (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / Ω (k + 1))) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ n, 1 ≤ K n) ∧
      Filter.Tendsto (fun n ↦ (1 / (K n : ℝ)) * Real.log (((K n : ℝ) + 2) / Ω (K n)))
        Filter.atTop (nhds 0) := by
  let L : ℕ → ℝ := fun k ↦ Real.log (((k : ℝ) + 2) / Ω k)
  have hL_nonneg : ∀ k : ℕ, 0 ≤ L k := by
    intro k
    refine Real.log_nonneg ?_
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    rw [le_div_iff₀ (hpos k)]
    linarith [hle k]
  have hL_sum : Summable fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1) := by
    have heq :
        (fun k : ℕ ↦ (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * L (k + 1)) =
          fun k : ℕ ↦
            (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (k + 3 : ℝ) +
              (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / Ω (k + 1)) := by
      ext k
      have hk3 : (k : ℝ) + 1 + 2 = (k + 3 : ℝ) := by ring
      have hlog : L (k + 1) = Real.log (k + 3 : ℝ) + Real.log (1 / Ω (k + 1)) := by
        dsimp [L]
        push_cast
        rw [hk3, div_eq_mul_one_div,
          Real.log_mul (by positivity) (one_div_pos.mpr (hpos (k + 1))).ne']
      rw [hlog, mul_add]
    rw [heq]
    exact brunoGamma_summable.add hsum
  have hex : ∀ (ε : ℝ), 0 < ε → ∀ (N : ℕ), ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ (1 / (k : ℝ)) * L k < ε := by
    intro ε hε N
    by_contra hno
    push Not at hno
    let M : ℕ := max N 1
    have htail :
        Summable fun k : ℕ ↦
          (1 / ((k + M + 1 : ℕ) : ℝ) - 1 / ((k + M + 2 : ℕ) : ℝ)) * L (k + M + 1) := by
      have hshift := (summable_nat_add_iff M).mpr hL_sum
      refine hshift.congr fun k ↦ ?_
      have hk1 : k + M + 1 = k + 1 + M := by omega
      rw [hk1]
      push_cast
      ring
    have hharm : Summable fun k : ℕ ↦ ε * (1 / ((k + M + 2 : ℕ) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) htail
      have hge1 : 1 ≤ k + M + 1 := by omega
      have hgeN : N ≤ k + M + 1 := le_trans (le_max_left N 1) (by omega)
      have hlower : ε ≤ (1 / ((k + M + 1 : ℕ) : ℝ)) * L (k + M + 1) := hno (k + M + 1) hgeN hge1
      have hposk : (0 : ℝ) < (k + M + 1 : ℕ) := by positivity
      have hεk : ε * ((k + M + 1 : ℕ) : ℝ) ≤ L (k + M + 1) := by
        rwa [one_div, inv_mul_eq_div, le_div_iff₀ hposk] at hlower
      have hdiff :
          (1 / ((k + M + 1 : ℕ) : ℝ) - 1 / ((k + M + 2 : ℕ) : ℝ)) =
            1 / ((k + M + 1 : ℕ) : ℝ) * (1 / ((k + M + 2 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      have hmul :
          ε * (1 / ((k + M + 2 : ℕ) : ℝ)) ≤
            (1 / ((k + M + 1 : ℕ) : ℝ) * (1 / ((k + M + 2 : ℕ) : ℝ))) * L (k + M + 1) := by
        calc
          ε * (1 / ((k + M + 2 : ℕ) : ℝ))
              = (1 / ((k + M + 1 : ℕ) : ℝ) * (1 / ((k + M + 2 : ℕ) : ℝ))) *
                  (ε * ((k + M + 1 : ℕ) : ℝ)) := by field_simp
          _ ≤ (1 / ((k + M + 1 : ℕ) : ℝ) * (1 / ((k + M + 2 : ℕ) : ℝ))) * L (k + M + 1) := by
                gcongr
      rwa [← hdiff] at hmul
    have hinv : Summable fun k : ℕ ↦ ((k + (M + 2) : ℕ) : ℝ)⁻¹ := by
      have hdiv := hharm.mul_left ε⁻¹
      refine hdiv.congr fun k ↦ ?_
      have heq : (k + M + 2 : ℕ) = k + (M + 2) := by omega
      rw [heq]
      field_simp [hε.ne']
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (M + 2)).mp hinv)
  classical
  let K : ℕ → ℕ :=
    Nat.rec (Nat.find (hex 1 zero_lt_one 1)) fun _ prev ↦
      Nat.find (hex (1 / ((prev + 2 : ℕ) : ℝ)) (by positivity) (prev + 1))
  have hK_rec :
      ∀ n : ℕ, K (n + 1) = Nat.find (hex (1 / ((K n + 2 : ℕ) : ℝ)) (by positivity) (K n + 1)) :=
    fun _ ↦ rfl
  have hK_lt : ∀ n : ℕ, K n < K (n + 1) := by
    intro n
    rw [hK_rec n]
    have hspec := Nat.find_spec (hex (1 / ((K n + 2 : ℕ) : ℝ)) (by positivity) (K n + 1))
    omega
  have hK_strict : StrictMono K := strictMono_nat_of_lt_succ hK_lt
  have hK_one : ∀ n : ℕ, 1 ≤ K n := by
    intro n
    induction n with
    | zero => exact (Nat.find_spec (hex 1 zero_lt_one 1)).2.1
    | succ n ih => exact le_trans ih (hK_lt n).le
  have hK_ge : ∀ m : ℕ, m + 1 ≤ K m := by
    intro m
    induction m with
    | zero => exact hK_one 0
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hK_lt m))
  have hK_ub : ∀ n : ℕ, (1 / (Nat.cast (K n) : ℝ)) * L (K n) < 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    cases n with
    | zero => simpa [K] using (Nat.find_spec (hex 1 zero_lt_one 1)).2.2
    | succ n =>
      rw [hK_rec n]
      have hspec := (Nat.find_spec (hex (1 / ((K n + 2 : ℕ) : ℝ)) (by positivity) (K n + 1))).2.2
      have hkn := hK_ge n
      have hcmp : 1 / ((K n + 2 : ℕ) : ℝ) ≤ 1 / ((n + 1 + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : n + 1 + 1 ≤ K n + 2))
      exact lt_of_lt_of_le hspec hcmp
  refine ⟨K, hK_strict, hK_one, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ))
    tendsto_const_nhds ?_ ?_ ?_
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by push_cast; rfl
  · exact Filter.Eventually.of_forall fun n ↦ mul_nonneg (by positivity) (hL_nonneg (K n))
  · exact Filter.Eventually.of_forall fun n ↦ (hK_ub n).le

/-- Subsequence convergence `(1 / K_n) \tilde{L}_{K_n} → 0` for Bruno vector field spectra. -/
theorem exists_tendsto_inv_mul_brunoLogSeqVF {ν : ℕ} {lam : Fin ν → ℂ} (hbr : IsBrunoVF lam) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ n, 1 ≤ K n) ∧
      Filter.Tendsto (fun n ↦ (1 / (K n : ℝ)) * brunoLogSeqVF lam (K n))
        Filter.atTop (nhds 0) := by
  have hnr := (isBrunoVF_def lam ▸ hbr).1
  have hsum := (isBrunoVF_def lam ▸ hbr).2
  simpa [brunoLogSeqVF_apply] using
    exists_tendsto_inv_mul_log_seq (omegaVF_pos hnr) (omegaVF_le_one lam) hsum

/-- Subsequence convergence `(1 / K_n) L_{K_n} → 0` for arbitrary logarithmic branches `λ`. -/
theorem exists_tendsto_inv_mul_brunoLogSeqDiff {ν : ℕ} {lam : Fin ν → ℂ}
    (hlam : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0)
    (hsum : Summable fun k : ℕ ↦
      (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiffViaLam lam (k + 1))) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ n, 1 ≤ K n) ∧
      Filter.Tendsto (fun n ↦ (1 / (K n : ℝ)) * brunoLogSeqDiff lam (K n))
        Filter.atTop (nhds 0) := by
  simpa [brunoLogSeqDiff_apply] using
    exists_tendsto_inv_mul_log_seq (omegaDiffViaLam_pos hlam) (omegaDiffViaLam_le_one lam) hsum

/-- Subsequence convergence `(1 / K_n) L_{K_n} → 0` from `IsBrunoDiff q` for any lift `λ`
with `q_j = exp(2πi λ_j)`. -/
theorem exists_tendsto_inv_mul_brunoLogSeqDiff_of_isBrunoDiff {ν : ℕ} {q lam : Fin ν → ℂ}
    (hq : ∀ j, q j = Complex.exp (2 * Real.pi * Complex.I * lam j)) (hbr : IsBrunoDiff q) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ n, 1 ≤ K n) ∧
      Filter.Tendsto (fun n ↦ (1 / (K n : ℝ)) * brunoLogSeqDiff lam (K n))
        Filter.atTop (nhds 0) := by
  have hnr := (isBrunoDiff_def q ▸ hbr).1
  have hsum := (isBrunoDiff_def q ▸ hbr).2
  have hdist : ∀ n : NIndex ν, distInt (cDotZ lam n) ≠ 0 := fun n ↦
    (cPowZ_ne_one_iff_distInt_ne_zero hq n).mp ((isNonResonantDiff_iff_cPowZ.mp hnr).2 n)
  have hsum_lam :
      Summable fun k : ℕ ↦
        (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) * Real.log (1 / omegaDiffViaLam lam (k + 1)) := by
    refine hsum.congr fun k ↦ ?_
    rw [omegaDiffViaLam_eq_omegaDiff hq (k + 1)]
  exact exists_tendsto_inv_mul_brunoLogSeqDiff hdist hsum_lam

/-! ### Complex exponential trigonometric lower bound (`lem:maxmodulus`, §6.3) -/

private theorem four_lt_exp_pi : (4 : ℝ) < Real.exp Real.pi := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [heq]
    nlinarith
  exact lt_of_lt_of_le hexp2 (Real.exp_le_exp.mpr Real.two_le_pi)

private theorem three_fourths_lt_norm_exp_sub_one_of_half_le_abs_im {z : ℂ}
    (hz : (1 / 2 : ℝ) ≤ |z.im|) :
    (3 / 4 : ℝ) < ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    rw [Complex.norm_exp, hre]
  have h4 : (4 : ℝ) < Real.exp Real.pi := four_lt_exp_pi
  rcases le_abs.mp hz with him | him
  · have harg : -(2 * Real.pi * z.im) ≤ -Real.pi := by nlinarith [Real.pi_pos]
    have hlt : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < 1 / 4 := by
      rw [hnorm]
      calc
        Real.exp (-(2 * Real.pi * z.im)) ≤ Real.exp (-Real.pi) := Real.exp_le_exp.mpr harg
        _ = (Real.exp Real.pi)⁻¹ := Real.exp_neg Real.pi
        _ < 4⁻¹ := inv_strictAnti₀ (by positivity) h4
        _ = 1 / 4 := by norm_num
    have hrev : 1 - ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
      simpa using (norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * Real.pi * Complex.I * z))).trans_eq
        (norm_sub_rev _ _)
    linarith
  · have harg : Real.pi ≤ -(2 * Real.pi * z.im) := by nlinarith [Real.pi_pos]
    have hgt : (4 : ℝ) < ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ := by
      rw [hnorm]
      exact lt_of_lt_of_le h4 (Real.exp_le_exp.mpr harg)
    have hrev : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ - 1 ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
      simpa using norm_sub_norm_le (Complex.exp (2 * Real.pi * Complex.I * z)) (1 : ℂ)
    linarith

/-- Lower bound `1 / 3 < |e^{2πiz} - 1|` when `|Im z| > 1 / 2`. -/
theorem norm_exp_two_pi_I_sub_one_gt_of_half_lt_abs_im {z : ℂ} (hz : (1 / 2 : ℝ) < |z.im|) :
    (1 / 3 : ℝ) < ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
  linarith [three_fourths_lt_norm_exp_sub_one_of_half_le_abs_im hz.le]

private theorem eq_zero_of_exp_two_pi_I_eq_one_of_abs_re_lt_one {w : ℂ} (hre : |w.re| < 1)
    (hzero : Complex.exp (2 * Real.pi * Complex.I * w) = 1) : w = 0 := by
  rcases Complex.exp_eq_one_iff.mp hzero with ⟨k, hk⟩
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hwk : w = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    rw [hk]
    ring
  rw [hwk, Complex.intCast_re] at hre
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    linarith
  simp [hwk, hk0]

private noncomputable def maxModAux (w : ℂ) : ℂ :=
  if w = 0 then (2 * Real.pi * Complex.I)⁻¹
  else w / (Complex.exp (2 * Real.pi * Complex.I * w) - 1)

private theorem maxModAux_differentiableOn_openRect :
    DifferentiableOn ℂ maxModAux {w : ℂ | |w.re| < 3 / 4 ∧ |w.im| < 3 / 4} := by
  let U : Set ℂ := {w : ℂ | |w.re| < 3 / 4 ∧ |w.im| < 3 / 4}
  have hU_open : IsOpen U := by
    have hre : IsOpen {w : ℂ | |w.re| < 3 / 4} := by
      rw [show {w : ℂ | |w.re| < 3 / 4} = Complex.re ⁻¹' Set.Ioo (-(3 / 4)) (3 / 4) by
        ext w; simp [abs_lt]]
      exact isOpen_Ioo.preimage Complex.continuous_re
    have him : IsOpen {w : ℂ | |w.im| < 3 / 4} := by
      rw [show {w : ℂ | |w.im| < 3 / 4} = Complex.im ⁻¹' Set.Ioo (-(3 / 4)) (3 / 4) by
        ext w; simp [abs_lt]]
      exact isOpen_Ioo.preimage Complex.continuous_im
    exact hre.inter him
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU_open.mem_nhds h0U)]
  constructor
  · have hdiff_quot :
        DifferentiableOn ℂ (fun w ↦ w / (Complex.exp (2 * Real.pi * Complex.I * w) - 1))
          (U \ {0}) := by
      refine DifferentiableOn.div differentiableOn_id ?_ ?_
      · exact ((Complex.differentiable_exp.comp
          (differentiable_id.const_mul _)).sub_const 1).differentiableOn
      · intro w hw hzero
        rw [sub_eq_zero] at hzero
        exact hw.2 (eq_zero_of_exp_two_pi_I_eq_one_of_abs_re_lt_one (by linarith [hw.1.1]) hzero)
    refine hdiff_quot.congr fun w hw ↦ ?_
    have hw0 : w ≠ 0 := hw.2
    simp [maxModAux, hw0]
  · rw [continuousAt_iff_punctured_nhds]
    let h : ℂ → ℂ := fun w ↦ Complex.exp (2 * Real.pi * Complex.I * w) - 1
    have hderiv : HasDerivAt h (2 * Real.pi * Complex.I) 0 := by
      have hid : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * w)
          (2 * Real.pi * Complex.I) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * (Real.pi : ℂ) * Complex.I)
      have hexp := (Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * 0)).comp 0 hid
      simpa [h] using hexp.sub_const (1 : ℂ)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hinv : Filter.Tendsto (fun w ↦ (slope h 0 w)⁻¹) (nhdsWithin 0 {0}ᶜ)
        (nhds (2 * Real.pi * Complex.I)⁻¹) := hslope.inv₀ h2pi
    have hev : (fun w ↦ (slope h 0 w)⁻¹) =ᶠ[nhdsWithin 0 {0}ᶜ] maxModAux := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : w ≠ 0 := hw
      have h0 : h 0 = 0 := by simp [h]
      simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, h0, inv_mul_eq_div]
      rw [inv_div]
      simp [maxModAux, h, hw0]
    simpa [maxModAux] using hinv.congr' hev

private theorem norm_maxModAux_le_one_on_square {w : ℂ} (hw : |w.re| ≤ 1 / 2 ∧ |w.im| ≤ 1 / 2) :
    ‖maxModAux w‖ ≤ 1 := by
  let U : Set ℂ := {z : ℂ | |z.re| < 3 / 4 ∧ |z.im| < 3 / 4}
  let V : Set ℂ := {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2}
  let C : Set ℂ := {z : ℂ | |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 1 / 2}
  have hV_open : IsOpen V := by
    have hre : IsOpen {z : ℂ | |z.re| < 1 / 2} := by
      rw [show {z : ℂ | |z.re| < 1 / 2} = Complex.re ⁻¹' Set.Ioo (-(1 / 2)) (1 / 2) by
        ext z; simp [abs_lt]]
      exact isOpen_Ioo.preimage Complex.continuous_re
    have him : IsOpen {z : ℂ | |z.im| < 1 / 2} := by
      rw [show {z : ℂ | |z.im| < 1 / 2} = Complex.im ⁻¹' Set.Ioo (-(1 / 2)) (1 / 2) by
        ext z; simp [abs_lt]]
      exact isOpen_Ioo.preimage Complex.continuous_im
    exact hre.inter him
  have hC_closed : IsClosed C := by
    have hre : IsClosed {z : ℂ | |z.re| ≤ 1 / 2} := by
      rw [show {z : ℂ | |z.re| ≤ 1 / 2} = Complex.re ⁻¹' Set.Icc (-(1 / 2)) (1 / 2) by
        ext z; simp [abs_le]]
      exact isClosed_Icc.preimage Complex.continuous_re
    have him : IsClosed {z : ℂ | |z.im| ≤ 1 / 2} := by
      rw [show {z : ℂ | |z.im| ≤ 1 / 2} = Complex.im ⁻¹' Set.Icc (-(1 / 2)) (1 / 2) by
        ext z; simp [abs_le]]
      exact isClosed_Icc.preimage Complex.continuous_im
    exact hre.inter him
  have hVC : V ⊆ C := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  have hclV_sub : closure V ⊆ C := closure_minimal hVC hC_closed
  have hC_sub_clV : C ⊆ closure V := by
    intro z hz
    refine mem_closure_of_tendsto (b := Filter.atTop)
      (f := fun n : ℕ ↦ (1 - 1 / ((n + 2 : ℕ) : ℝ)) • z) ?_ ?_
    · have ht : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))
          Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ))
            Filter.atTop (nhds 0) := by
          have hadd : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact (hadd.const_div_atTop 1).congr fun n ↦ by push_cast; rfl
        simpa using tendsto_const_nhds.sub h0
      simpa using ht.smul (tendsto_const_nhds (x := z))
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      have hc0 : 0 < (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
        have hlt : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]
          exact_mod_cast (by omega : 1 < n + 2)
        linarith
      have hc1 : (1 : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) < 1 := by
        have hpos : 0 < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
        linarith
      simp only [V, Set.mem_ofPred_eq, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, abs_mul,
        abs_of_pos hc0]
      exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.1 hc0.le) (by linarith [hc1]),
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.2 hc0.le) (by linarith [hc1])⟩
  have hV_sub_U : V ⊆ U := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hclV_sub_U : closure V ⊆ U := fun z hz ↦
    ⟨by linarith [(hclV_sub hz).1], by linarith [(hclV_sub hz).2]⟩
  have hbd : Bornology.IsBounded V := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg z) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    have hre2 : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hz.1]
    have him2 : z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hz.2]
    nlinarith
  have hd : DiffContOnCl ℂ maxModAux V :=
    ⟨maxModAux_differentiableOn_openRect.mono hV_sub_U,
      (maxModAux_differentiableOn_openRect.mono hclV_sub_U).continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd (fun z hz ↦ ?_) (hC_sub_clV hw)
  rw [hV_open.frontier_eq] at hz
  have hzC : z ∈ C := hclV_sub hz.1
  have hz_not_V : z ∉ V := hz.2
  have hz_norm_sq : ‖z‖ ^ 2 ≤ 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre2 : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hzC.1]
    have him2 : z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_le.mp hzC.2]
    nlinarith
  have hz0 : z ≠ 0 := by
    intro h0
    apply hz_not_V
    simp [V, h0]
  rw [show maxModAux z = z / (Complex.exp (2 * Real.pi * Complex.I * z) - 1) by
    simp [maxModAux, hz0], norm_div]
  have hexp_ge : ‖z‖ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
    by_cases hre_eq : |z.re| = 1 / 2
    · have hexp_re : Complex.exp (2 * Real.pi * Complex.I * (z.re : ℂ)) = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hre_eq with hpos | hneg
        · rw [hpos]
          have heq : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
              Real.pi * Complex.I := by
            push_cast; ring
          rw [heq, Complex.exp_pi_mul_I]
        · rw [hneg]
          have heq : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) =
              -(Real.pi * Complex.I) := by
            push_cast; ring
          rw [heq, Complex.exp_neg, Complex.exp_pi_mul_I]
          norm_num
      have hexp_split :
          Complex.exp (2 * Real.pi * Complex.I * z) - 1 =
            -((1 + Real.exp (-2 * Real.pi * z.im) : ℝ) : ℂ) := by
        have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        have harg :
            2 * (Real.pi : ℂ) * Complex.I * z =
              2 * Real.pi * Complex.I * (z.re : ℂ) + ((-2 * Real.pi * z.im : ℝ) : ℂ) := by
          conv_lhs => rw [hz_eq]
          push_cast
          ring_nf
          simp [Complex.I_sq]
          ring
        rw [harg, Complex.exp_add, hexp_re, ← Complex.ofReal_exp]
        push_cast
        ring
      have hnorm_ge_one : 1 ≤ ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
        rw [hexp_split, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.exp_pos (-2 * Real.pi * z.im)]
      have hnorm_z_le_one : ‖z‖ ≤ 1 := by
        rw [← sq_le_sq₀ (norm_nonneg z) zero_le_one]
        linarith
      exact le_trans hnorm_z_le_one hnorm_ge_one
    · have him_eq : |z.im| = 1 / 2 := by
        by_contra hne
        apply hz_not_V
        exact ⟨lt_of_le_of_ne hzC.1 hre_eq, lt_of_le_of_ne hzC.2 hne⟩
      have h34 := three_fourths_lt_norm_exp_sub_one_of_half_le_abs_im him_eq.ge
      rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg _)]
      nlinarith
  have hden_pos : 0 < ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hz0) hexp_ge
  exact (div_le_one hden_pos).mpr hexp_ge

/-- Lower bound `d(z, ℤ) ≤ |e^{2πiz} - 1|` on the horizontal strip `|Im z| ≤ 1 / 2`. -/
theorem distInt_le_norm_exp_two_pi_I_sub_one {z : ℂ} (hz : |z.im| ≤ (1 / 2 : ℝ)) :
    distInt z ≤ ‖Complex.exp (2 * Real.pi * Complex.I * z) - 1‖ := by
  let k : ℤ := round z.re
  let w : ℂ := z - (k : ℂ)
  have hw_re : |w.re| ≤ 1 / 2 := by
    simpa [w, Complex.sub_re, Complex.intCast_re] using abs_sub_round z.re
  have hw_im : |w.im| ≤ 1 / 2 := by
    simpa [w, Complex.sub_im, Complex.intCast_im] using hz
  have hdist : distInt z = ‖w‖ := distInt_eq_norm_sub_round z
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * z) = Complex.exp (2 * Real.pi * Complex.I * w) := by
    have hsplit :
        2 * (Real.pi : ℂ) * Complex.I * z =
          2 * Real.pi * Complex.I * w + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [w]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [hdist, hexp]
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hle : ‖maxModAux w‖ ≤ 1 := norm_maxModAux_le_one_on_square ⟨hw_re, hw_im⟩
    rw [show maxModAux w = w / (Complex.exp (2 * Real.pi * Complex.I * w) - 1) by
      simp [maxModAux, hw0], norm_div] at hle
    have hden : Complex.exp (2 * Real.pi * Complex.I * w) - 1 ≠ 0 := by
      intro hzero
      rw [sub_eq_zero] at hzero
      exact hw0 (eq_zero_of_exp_two_pi_I_eq_one_of_abs_re_lt_one (by linarith) hzero)
    exact (div_le_one (norm_pos_iff.mpr hden)).mp hle

end

end Papers.arxiv_2507_13216
