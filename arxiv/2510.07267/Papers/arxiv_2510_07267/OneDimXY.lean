module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.OneDimXYSpectrum
public import Papers.arxiv_2510_07267.GenericAPBase

import PaperLib.Analysis.Analytic.FaaDiBruno
import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Absence of 3-APs and Degeneracies in the 1D Periodic XY+Z Model

This module formalizes the generic absence of $3$-term arithmetic progressions and repeated
eigenvalues for the 1D periodic XY+Z spin chain (`thm:1D XY+Z`) and arbitrary Hermitian
perturbations by it (`thm:perturbation by 1D XY+Z`) from `arXiv:2510.07267v1`, together with the
even-length counterexample at $n = 2, H_0 = 0$ documenting Erratum 3.

## Main declarations

- `Papers.arxiv_2510_07267.claim_one_dim_xy_z`: $\mathbb{Z}$-linear independence of the
  Bogoliubov mode functions `J ↦ keatingMode n J k` for odd primes `n`.
- `Papers.arxiv_2510_07267.oneDimXYZ_badSet_one_countable`,
  `Papers.arxiv_2510_07267.oneDimXYZ_badSet_one_measure_zero`: countability and Lebesgue
  measure-zero of the bad coupling set at `h = 1` for odd primes `n`.
- `Papers.arxiv_2510_07267.thm_1D_XYZ`: 2D Lebesgue measure-zero of bad `(J, h)` pairs for the
  pure 1D periodic XY+Z Hamiltonian at odd prime `n` (`thm:1D XY+Z`).
- `Papers.arxiv_2510_07267.thm_perturbation_by_1D_XYZ`: 2D Lebesgue measure-zero of bad `(J, h)`
  pairs for `H₀ + oneDimXYZHamiltonian n J h` at odd prime `n` (`thm:perturbation by 1D XY+Z`).
- `Papers.arxiv_2510_07267.oneDimXYZ_perturbation_even_counterexample`: Case-1 Erratum-3
  counterexample at `n = 2, H₀ = 0`, where every `(J, h) ∈ ℝ²` has repeated eigenvalue `0` and a
  multiset 3-AP, and every `(J, h) ≠ (0, 0)` has a proper 3-AP.

## Source correspondence

- `absence_of_long_arithmetic_progression.tex`:
  - Claim (`absence_of_long_arithmetic_progression.tex:169-171`): `claim_one_dim_xy_z`
  - `\label{thm:1D XY+Z}` (`absence_of_long_arithmetic_progression.tex:47-53`):
    `oneDimXYZ_badSet_one_countable`, `oneDimXYZ_badSet_one_measure_zero`, `thm_1D_XYZ`
  - `\label{thm:perturbation by 1D XY+Z}` (`absence_of_long_arithmetic_progression.tex:55-60`):
    `thm_perturbation_by_1D_XYZ`, `oneDimXYZ_perturbation_even_counterexample`

## Formalization Notes

See `README.md#formalization-notes` Section 3: `thm:perturbation by 1D XY+Z` omits the
odd-prime hypothesis on `n` inherited from `thm:1D XY+Z`.
`oneDimXYZ_perturbation_even_counterexample` witnesses the failure at `n = 2, H₀ = 0`, and
`thm_perturbation_by_1D_XYZ` proves the repaired statement for odd primes `n`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2510_07267

section KeatingModeIndependence

private def oddPairEquiv {n : ℕ} (hn : Odd n) :
    Unit ⊕ (Fin ((n - 1) / 2) × Bool) ≃ Fin n where
  toFun
    | Sum.inl () => ⟨0, hn.pos⟩
    | Sum.inr (j, false) => ⟨j.1 + 1, by obtain ⟨m, rfl⟩ := hn; omega⟩
    | Sum.inr (j, true) => ⟨n - (j.1 + 1), by obtain ⟨m, rfl⟩ := hn; omega⟩
  invFun k :=
    if h0 : k.1 = 0 then Sum.inl ()
    else if hle : k.1 ≤ (n - 1) / 2 then
      Sum.inr (⟨k.1 - 1, by obtain ⟨m, rfl⟩ := hn; omega⟩, false)
    else Sum.inr (⟨n - 1 - k.1, by obtain ⟨m, rfl⟩ := hn; omega⟩, true)
  left_inv x := by
    obtain ⟨m, rfl⟩ := hn
    rcases x with ⟨⟩ | ⟨j, b⟩
    · simp
    · cases b with
      | false =>
        have h1 : j.1 + 1 ≠ 0 := by omega
        have h2 : j.1 + 1 ≤ (2 * m + 1 - 1) / 2 := by have := j.isLt; omega
        simp only [h1, ↓reduceDIte, h2, Sum.inr.injEq, Prod.mk.injEq, and_true]
        ext; dsimp only; omega
      | true =>
        have h1 : 2 * m + 1 - (j.1 + 1) ≠ 0 := by have := j.isLt; omega
        have h2 : ¬ (2 * m + 1 - (j.1 + 1) ≤ (2 * m + 1 - 1) / 2) := by
          have := j.isLt; omega
        simp only [h1, ↓reduceDIte, h2, Sum.inr.injEq, Prod.mk.injEq, and_true]
        ext; dsimp only; have := j.isLt; omega
  right_inv k := by
    obtain ⟨m, rfl⟩ := hn
    by_cases h0 : k.1 = 0
    · simp only [h0, ↓reduceDIte]; ext; exact h0.symm
    · by_cases hle : k.1 ≤ (2 * m + 1 - 1) / 2
      · simp only [h0, ↓reduceDIte, hle]; ext; dsimp only; omega
      · simp only [h0, ↓reduceDIte, hle]; ext; dsimp only; have := k.isLt; omega

private lemma sum_fin_odd_pair {n : ℕ} (hn : Odd n) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k =
      f ⟨0, hn.pos⟩ +
        ∑ j : Fin ((n - 1) / 2),
          (f ⟨j.1 + 1, by obtain ⟨m, rfl⟩ := hn; omega⟩ +
            f ⟨n - (j.1 + 1), by obtain ⟨m, rfl⟩ := hn; omega⟩) := by
  rw [← (oddPairEquiv hn).sum_comp, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

private lemma keatingFreq_zero {n : ℕ} (hn0 : 0 < n) :
    keatingFreq n ⟨0, hn0⟩ = 0 := by
  simp [keatingFreq_def]

private lemma keatingMode_zero {n : ℕ} (hn0 : 0 < n) (J : ℝ) :
    keatingMode n J ⟨0, hn0⟩ = -1 := by
  simp [keatingMode_def, keatingFreq_zero hn0]

private lemma keatingFreq_sub_eq_neg {n : ℕ} {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    keatingFreq n ⟨n - k, by omega⟩ = -keatingFreq n ⟨k, hkn⟩ := by
  have hneg : negMod (⟨k, hkn⟩ : Fin n) = ⟨n - k, by omega⟩ := by
    ext; simp [val_negMod, Nat.mod_eq_of_lt (by omega : n - k < n)]
  rw [← hneg, keatingFreq_negMod]

private lemma keatingFreq_nonneg_of_le_half {n : ℕ} (hn : Odd n) (j : Fin ((n - 1) / 2)) :
    0 ≤ keatingFreq n ⟨j.1 + 1, by obtain ⟨m, rfl⟩ := hn; omega⟩ := by
  obtain ⟨m, rfl⟩ := hn
  rw [keatingFreq_def]
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · positivity
  · have hj : j.1 < m := by have := j.isLt; omega
    have hle : (2 * ((j.1 + 1 : ℕ) : ℝ)) ≤ (2 * m + 1 : ℕ) := by
      exact_mod_cast (by omega : 2 * (j.1 + 1) ≤ 2 * m + 1)
    have hpos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
    rw [div_le_iff₀ hpos]
    push_cast at hle ⊢
    nlinarith [Real.pi_pos]

private lemma hasDerivAt_keatingMode_zero (n : ℕ) (k : Fin n) :
    HasDerivAt (fun J : ℝ ↦ keatingMode n J k) (keatingFreq n k) 0 := by
  have hlin : HasDerivAt (fun J : ℝ ↦ J * keatingFreq n k) (keatingFreq n k) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (keatingFreq n k)
  have hsq : HasDerivAt (fun J : ℝ ↦ (J * keatingFreq n k) ^ 2 + 1) 0 0 := by
    have h1 := (hlin.pow 2).add_const (1 : ℝ)
    simpa using h1
  have hsqrt : HasDerivAt (fun J : ℝ ↦ Real.sqrt ((J * keatingFreq n k) ^ 2 + 1)) 0 0 := by
    have hne : ((0 : ℝ) * keatingFreq n k) ^ 2 + 1 ≠ 0 := by norm_num
    simpa using hsq.sqrt hne
  have hsub : HasDerivAt (fun J : ℝ ↦ J * keatingFreq n k -
      Real.sqrt ((J * keatingFreq n k) ^ 2 + 1)) (keatingFreq n k) 0 := by
    simpa only [sub_zero] using hlin.fun_sub hsqrt
  simpa only [keatingMode_def] using hsub

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- $\mathbb{Z}$-linear independence of the Bogoliubov mode functions `J ↦ keatingMode n J k`
for an odd prime `n` (`absence_of_long_arithmetic_progression.tex:169-171`). -/
theorem claim_one_dim_xy_z {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n)
    (d : Fin n → ℤ)
    (hd : ∀ J : ℝ, ∑ k : Fin n, (d k : ℝ) * keatingMode n J k = 0) :
    ∀ k : Fin n, d k = 0 := by
  have hn0 : 0 < n := hp.pos
  let posIdx : Fin ((n - 1) / 2) → Fin n := fun j ↦
    ⟨j.1 + 1, by obtain ⟨m, rfl⟩ := hp_odd; omega⟩
  let negIdx : Fin ((n - 1) / 2) → Fin n := fun j ↦
    ⟨n - (j.1 + 1), by obtain ⟨m, rfl⟩ := hp_odd; omega⟩
  have hderiv : HasDerivAt (fun J : ℝ ↦ ∑ k : Fin n, (d k : ℝ) * keatingMode n J k)
      (∑ k : Fin n, (d k : ℝ) * keatingFreq n k) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ ↦ (hasDerivAt_keatingMode_zero n k).const_mul (d k : ℝ))
  have hderiv0 : HasDerivAt (fun J : ℝ ↦ ∑ k : Fin n, (d k : ℝ) * keatingMode n J k) 0 0 := by
    simpa only [hd] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hsum_freq : ∑ k : Fin n, (d k : ℝ) * keatingFreq n k = 0 :=
    hderiv.unique hderiv0
  have hpair_freq :
      ∑ j : Fin ((n - 1) / 2),
        (((d (posIdx j) - d (negIdx j) : ℤ) : ℝ) *
          Real.sin (2 * Real.pi * (j.1 + 1 : ℕ) / n)) = 0 := by
    rw [sum_fin_odd_pair hp_odd] at hsum_freq
    rw [keatingFreq_zero hn0, mul_zero, zero_add] at hsum_freq
    rw [← hsum_freq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg : keatingFreq n (negIdx j) = -keatingFreq n (posIdx j) :=
      keatingFreq_sub_eq_neg (Nat.succ_pos j.1) (posIdx j).isLt
    have hsin : keatingFreq n (posIdx j) = Real.sin (2 * Real.pi * (j.1 + 1 : ℕ) / n) := by
      simp [keatingFreq_def, posIdx]
    rw [hneg, hsin]; push_cast; ring
  have hd_symm : ∀ j : Fin ((n - 1) / 2), d (posIdx j) = d (negIdx j) := fun j ↦
    sub_eq_zero.mp (sin_two_pi_div_prime_zLinearIndependent hp hp_odd
      (fun i ↦ d (posIdx i) - d (negIdx i)) hpair_freq j)
  have hpaired_eq : ∀ J : ℝ,
      -(d ⟨0, hn0⟩ : ℝ) -
        2 * ∑ j : Fin ((n - 1) / 2),
          (d (posIdx j) : ℝ) * Real.sqrt ((J * keatingFreq n (posIdx j)) ^ 2 + 1) = 0 := by
    intro J
    have hJ := hd J
    rw [sum_fin_odd_pair hp_odd, keatingMode_zero hn0 J] at hJ
    have hterm : ∀ j : Fin ((n - 1) / 2),
        (d (posIdx j) : ℝ) * keatingMode n J (posIdx j) +
          (d (negIdx j) : ℝ) * keatingMode n J (negIdx j) =
        -(2 * ((d (posIdx j) : ℝ) * Real.sqrt ((J * keatingFreq n (posIdx j)) ^ 2 + 1))) := by
      intro j
      have hneg : keatingFreq n (negIdx j) = -keatingFreq n (posIdx j) :=
        keatingFreq_sub_eq_neg (Nat.succ_pos j.1) (posIdx j).isLt
      rw [← hd_symm j, keatingMode_def, keatingMode_def, hneg]
      have hsq : (J * -keatingFreq n (posIdx j)) ^ 2 + 1 =
          (J * keatingFreq n (posIdx j)) ^ 2 + 1 := by ring
      rw [hsq]; ring
    have hsum_eq :
        (∑ j : Fin ((n - 1) / 2),
          ((d (posIdx j) : ℝ) * keatingMode n J (posIdx j) +
            (d (negIdx j) : ℝ) * keatingMode n J (negIdx j))) =
          -(2 * ∑ j : Fin ((n - 1) / 2),
            (d (posIdx j) : ℝ) * Real.sqrt ((J * keatingFreq n (posIdx j)) ^ 2 + 1)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change (d ⟨0, hn0⟩ : ℝ) * -1 +
        (∑ j : Fin ((n - 1) / 2),
          ((d (posIdx j) : ℝ) * keatingMode n J (posIdx j) +
            (d (negIdx j) : ℝ) * keatingMode n J (negIdx j))) = 0 at hJ
    rw [hsum_eq] at hJ
    linarith
  let F : ℝ → ℝ := fun J ↦
    -(d ⟨0, hn0⟩ : ℝ) / J -
      2 * ∑ j : Fin ((n - 1) / 2),
        (d (posIdx j) : ℝ) * Real.sqrt (keatingFreq n (posIdx j) ^ 2 + (1 / J) ^ 2)
  have hF_zero : ∀ᶠ J : ℝ in atTop, F J = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJpos
    have hdiv := congrArg (· / J) (hpaired_eq J)
    rw [zero_div, sub_div, mul_div_assoc, Finset.sum_div] at hdiv
    rw [← hdiv]
    dsimp only [F]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc]
    congr 1
    calc Real.sqrt (keatingFreq n (posIdx j) ^ 2 + (1 / J) ^ 2)
        = Real.sqrt (((J * keatingFreq n (posIdx j)) ^ 2 + 1) / J ^ 2) := by
          congr 1; field_simp [hJpos.ne']
      _ = Real.sqrt ((J * keatingFreq n (posIdx j)) ^ 2 + 1) / Real.sqrt (J ^ 2) :=
          Real.sqrt_div (by positivity) _
      _ = Real.sqrt ((J * keatingFreq n (posIdx j)) ^ 2 + 1) / J := by
          rw [Real.sqrt_sq hJpos.le]
  have hF_lim : Tendsto F atTop
      (𝓝 (0 - 2 * ∑ j : Fin ((n - 1) / 2),
        (d (posIdx j) : ℝ) * keatingFreq n (posIdx j))) := by
    have hinv : Tendsto (fun J : ℝ ↦ 1 / J) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hfirst : Tendsto (fun J : ℝ ↦ -(d ⟨0, hn0⟩ : ℝ) / J) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum_lim : Tendsto
        (fun J : ℝ ↦ ∑ j : Fin ((n - 1) / 2),
          (d (posIdx j) : ℝ) * Real.sqrt (keatingFreq n (posIdx j) ^ 2 + (1 / J) ^ 2))
        atTop (𝓝 (∑ j : Fin ((n - 1) / 2), (d (posIdx j) : ℝ) * keatingFreq n (posIdx j))) := by
      refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
      have hsq : Tendsto (fun J : ℝ ↦ keatingFreq n (posIdx j) ^ 2 + (1 / J) ^ 2) atTop
          (𝓝 (keatingFreq n (posIdx j) ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hinv.pow 2)
      have hrt : Tendsto
          (fun J : ℝ ↦ Real.sqrt (keatingFreq n (posIdx j) ^ 2 + (1 / J) ^ 2))
          atTop (𝓝 (keatingFreq n (posIdx j))) := by
        have hnn : 0 ≤ keatingFreq n (posIdx j) := keatingFreq_nonneg_of_le_half hp_odd j
        simpa [Real.sqrt_sq hnn] using hsq.sqrt
      exact hrt.const_mul (d (posIdx j) : ℝ)
    exact hfirst.sub (hsum_lim.const_mul 2)
  have hlim_zero : 0 - 2 * ∑ j : Fin ((n - 1) / 2),
      (d (posIdx j) : ℝ) * keatingFreq n (posIdx j) = 0 :=
    tendsto_nhds_unique hF_lim (tendsto_const_nhds.congr' (hF_zero.mono fun _ h ↦ h.symm))
  have hsum_pos : ∑ j : Fin ((n - 1) / 2),
      (d (posIdx j) : ℝ) * Real.sin (2 * Real.pi * (j.1 + 1 : ℕ) / n) = 0 := by
    have h0 : ∑ j : Fin ((n - 1) / 2), (d (posIdx j) : ℝ) * keatingFreq n (posIdx j) = 0 := by
      linarith
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [keatingFreq_def, posIdx]
  have hd_pos : ∀ j : Fin ((n - 1) / 2), d (posIdx j) = 0 :=
    sin_two_pi_div_prime_zLinearIndependent hp hp_odd (fun j ↦ d (posIdx j)) hsum_pos
  have hd_neg : ∀ j : Fin ((n - 1) / 2), d (negIdx j) = 0 := fun j ↦ by
    rw [← hd_symm j, hd_pos j]
  have hd_zero : d ⟨0, hn0⟩ = 0 := by
    have h0 := hpaired_eq 0
    have hsum0 : ∑ j : Fin ((n - 1) / 2),
        (d (posIdx j) : ℝ) * Real.sqrt ((0 * keatingFreq n (posIdx j)) ^ 2 + 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hd_pos j]
    rw [hsum0, mul_zero, sub_zero, neg_eq_zero] at h0
    exact Int.cast_eq_zero.mp h0
  intro k
  obtain ⟨m, hm⟩ := hp_odd
  by_cases hk0 : k.1 = 0
  · have : k = ⟨0, hn0⟩ := Fin.ext hk0
    rw [this]; exact hd_zero
  · by_cases hle : k.1 ≤ (n - 1) / 2
    · let j : Fin ((n - 1) / 2) := ⟨k.1 - 1, by omega⟩
      have : k = posIdx j := Fin.ext (by simp [posIdx, j]; omega)
      rw [this]; exact hd_pos j
    · let j : Fin ((n - 1) / 2) := ⟨n - 1 - k.1, by have := k.isLt; omega⟩
      have : k = negIdx j := Fin.ext (by simp [negIdx, j]; have := k.isLt; omega)
      rw [this]; exact hd_neg j

end KeatingModeIndependence

section PureOneDimXYZ

private def keatingEig (n : ℕ) (J : ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ k : Fin n, QuantumInformation.bitSpin (z k) * keatingMode n J k

private def bitSpinInt (b : Bool) : ℤ :=
  if b then -1 else 1

private lemma bitSpinInt_cast (b : Bool) : (bitSpinInt b : ℝ) = QuantumInformation.bitSpin b := by
  cases b <;> simp [bitSpinInt]

private lemma analyticOnNhd_keatingMode (n : ℕ) (k : Fin n) :
    AnalyticOnNhd ℝ (fun J : ℝ ↦ keatingMode n J k) Set.univ := by
  intro J _
  have hlin : AnalyticAt ℝ (fun t : ℝ ↦ t * keatingFreq n k) J :=
    analyticAt_id.mul analyticAt_const
  have hpoly : AnalyticAt ℝ (fun t : ℝ ↦ (t * keatingFreq n k) ^ 2 + 1) J :=
    (hlin.pow 2).add analyticAt_const
  have hpos : 0 < (J * keatingFreq n k) ^ 2 + 1 := by positivity
  have hsqrt : AnalyticAt ℝ (fun t : ℝ ↦ Real.sqrt ((t * keatingFreq n k) ^ 2 + 1)) J := by
    have h := PowerSeries.analyticAt_rpow_of_pos (θ := (1 / 2 : ℝ)) hpoly hpos
    simpa only [← Real.sqrt_eq_rpow] using h
  exact (hlin.sub hsqrt).congr (Eventually.of_forall fun t ↦ by simp [keatingMode_def])

private lemma analyticOnNhd_keatingEig (n : ℕ) (z : Fin n → Bool) :
    AnalyticOnNhd ℝ (fun J : ℝ ↦ keatingEig n J z) Set.univ :=
  Finset.analyticOnNhd_fun_sum Finset.univ fun k _ ↦
    analyticOnNhd_const.mul (analyticOnNhd_keatingMode n k)

private lemma exists_keatingEig_ap3_ne_zero {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n)
    {v w z : Fin n → Bool} (hvw : v ≠ w) :
    ∃ J : ℝ, keatingEig n J v + keatingEig n J w - 2 * keatingEig n J z ≠ 0 := by
  by_contra h
  push Not at h
  let d : Fin n → ℤ := fun k ↦ bitSpinInt (v k) + bitSpinInt (w k) - 2 * bitSpinInt (z k)
  have hd : ∀ J : ℝ, ∑ k : Fin n, (d k : ℝ) * keatingMode n J k = 0 := fun J ↦ by
    have hJ := h J
    rw [← hJ]
    dsimp only [keatingEig, d]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [bitSpinInt_cast, bitSpinInt_cast, bitSpinInt_cast]
    ring
  have hd0 := claim_one_dim_xy_z hp hp_odd d hd
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hvw
  have hdk := hd0 k
  dsimp only [d] at hdk
  cases hv : v k <;> cases hw : w k <;> cases hz : z k <;>
    simp [hv, hw, hz, bitSpinInt] at hk hdk

private lemma exists_keatingEig_sub_ne_zero {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n)
    {v w : Fin n → Bool} (hvw : v ≠ w) :
    ∃ J : ℝ, keatingEig n J v - keatingEig n J w ≠ 0 := by
  by_contra h
  push Not at h
  let d : Fin n → ℤ := fun k ↦ bitSpinInt (v k) - bitSpinInt (w k)
  have hd : ∀ J : ℝ, ∑ k : Fin n, (d k : ℝ) * keatingMode n J k = 0 := fun J ↦ by
    have hJ := h J
    rw [← hJ]
    dsimp only [keatingEig, d]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [bitSpinInt_cast, bitSpinInt_cast]
    ring
  have hd0 := claim_one_dim_xy_z hp hp_odd d hd
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hvw
  have hdk := hd0 k
  dsimp only [d] at hdk
  cases hv : v k <;> cases hw : w k <;> simp [hv, hw, bitSpinInt] at hk hdk

/-- At `h = 1` and odd prime `n`, the set of couplings `J : ℝ` where `oneDimXYZHamiltonian n J 1`
has a multiset 3-AP or repeated eigenvalues is countable. -/
theorem oneDimXYZ_badSet_one_countable {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n) :
    {J : ℝ | HasMultisetAP (specMultiset (oneDimXYZHamiltonian n J 1)) 3 ∨
      ¬ HasSimpleSpectrum (oneDimXYZHamiltonian n J 1)}.Countable := by
  let T3 : Set ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
    {t | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let T2 : Set ((Fin n → Bool) × (Fin n → Bool)) := {p | p.1 ≠ p.2}
  let U3 : Set ℝ := ⋃ t ∈ T3,
    {J ∈ (Set.univ : Set ℝ) | keatingEig n J t.1 + keatingEig n J t.2.1 -
      2 * keatingEig n J t.2.2 = 0}
  let U2 : Set ℝ := ⋃ p ∈ T2,
    {J ∈ (Set.univ : Set ℝ) | keatingEig n J p.1 - keatingEig n J p.2 = 0}
  have hU3 : U3.Countable := Set.Countable.biUnion (Set.to_countable T3) fun t ht ↦ by
    have han : AnalyticOnNhd ℝ (fun J ↦ keatingEig n J t.1 + keatingEig n J t.2.1 -
        2 * keatingEig n J t.2.2) Set.univ :=
      ((analyticOnNhd_keatingEig n t.1).add (analyticOnNhd_keatingEig n t.2.1)).sub
        (analyticOnNhd_const.mul (analyticOnNhd_keatingEig n t.2.2))
    obtain ⟨J₀, hJ₀⟩ := exists_keatingEig_ap3_ne_zero hp hp_odd ht.1
    exact han.countable_setOf_eq_zero isPreconnected_univ ⟨J₀, Set.mem_univ _, hJ₀⟩
  have hU2 : U2.Countable := Set.Countable.biUnion (Set.to_countable T2) fun p hp2 ↦ by
    have han : AnalyticOnNhd ℝ (fun J ↦ keatingEig n J p.1 - keatingEig n J p.2) Set.univ :=
      (analyticOnNhd_keatingEig n p.1).sub (analyticOnNhd_keatingEig n p.2)
    obtain ⟨J₀, hJ₀⟩ := exists_keatingEig_sub_ne_zero hp hp_odd hp2
    exact han.countable_setOf_eq_zero isPreconnected_univ ⟨J₀, Set.mem_univ _, hJ₀⟩
  refine (hU3.union hU2).mono fun J hJ ↦ ?_
  have hspec := oneDimXYZ_specMultiset_of_odd n hp_odd hp.ne_one J
  rcases hJ with hap | hns
  · left
    rw [hspec] at hap
    obtain ⟨v, w, z, hvw, hvz, hwz, heq⟩ := exists_triple_of_hasMultisetAP_map hap
    exact Set.mem_biUnion (x := (v, w, z)) ⟨hvw, hvz, hwz⟩ ⟨Set.mem_univ J, heq⟩
  · right
    rw [hasSimpleSpectrum_iff, hspec] at hns
    have hnot_inj : ¬ Function.Injective (keatingEig n J) := fun hinj ↦
      hns ((Multiset.nodup_map_iff_of_injective hinj).mpr Finset.univ.nodup)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, w, heq, hne⟩ := hnot_inj
    exact Set.mem_biUnion (x := (v, w)) hne ⟨Set.mem_univ J, sub_eq_zero.mpr heq⟩

/-- At `h = 1` and odd prime `n`, the set of couplings `J : ℝ` where `oneDimXYZHamiltonian n J 1`
has a multiset 3-AP or repeated eigenvalues has 1D Lebesgue measure zero. -/
theorem oneDimXYZ_badSet_one_measure_zero {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n) :
    (volume : Measure ℝ)
      {J : ℝ | HasMultisetAP (specMultiset (oneDimXYZHamiltonian n J 1)) 3 ∨
        ¬ HasSimpleSpectrum (oneDimXYZHamiltonian n J 1)} = 0 :=
  (oneDimXYZ_badSet_one_countable hp hp_odd).measure_zero volume

private lemma oneDimXYZHamiltonian_eq_smul_div (n : ℕ) (J : ℝ) {h : ℝ} (hh : h ≠ 0) :
    oneDimXYZHamiltonian n J h = (h : ℂ) • oneDimXYZHamiltonian n (J / h) 1 := by
  have hreal : ∀ (r : ℝ) (M : Mat n), r • M = (r : ℂ) • M := fun r M ↦ by
    ext a b; simp [Complex.real_smul]
  simp only [oneDimXYZHamiltonian_def, hreal, smul_add, smul_smul, Complex.ofReal_one, mul_one]
  congr 2
  rw [← Complex.ofReal_mul, mul_div_cancel₀ J hh]

/-- **Proposition (`thm:1D XY+Z`, `absence_of_long_arithmetic_progression.tex:47-53`)**:
for any odd prime `n`, the set of `(J, h) ∈ ℝ²` for which the 1D periodic XY+Z Hamiltonian
`oneDimXYZHamiltonian n J h` has a multiset 3-AP or repeated eigenvalues has 2D Lebesgue measure
zero. -/
theorem thm_1D_XYZ {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n) :
    (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | HasMultisetAP (specMultiset (oneDimXYZHamiltonian n p.1 p.2)) 3 ∨
        ¬ HasSimpleSpectrum (oneDimXYZHamiltonian n p.1 p.2)} = 0 := by
  let B₁ : Set ℝ :=
    {J : ℝ | HasMultisetAP (specMultiset (oneDimXYZHamiltonian n J 1)) 3 ∨
      ¬ HasSimpleSpectrum (oneDimXYZHamiltonian n J 1)}
  have hB₁_ctbl : B₁.Countable := oneDimXYZ_badSet_one_countable hp hp_odd
  let S₀ : Set (ℝ × ℝ) := {p | p.2 = 0}
  let S₁ : Set (ℝ × ℝ) := {p | p.2 ≠ 0 ∧ p.1 / p.2 ∈ B₁}
  have hsub :
      {p : ℝ × ℝ | HasMultisetAP (specMultiset (oneDimXYZHamiltonian n p.1 p.2)) 3 ∨
        ¬ HasSimpleSpectrum (oneDimXYZHamiltonian n p.1 p.2)} ⊆ S₀ ∪ S₁ := by
    intro ⟨J, h⟩ hp_bad
    by_cases hh : h = 0
    · exact Or.inl hh
    · right
      refine ⟨hh, ?_⟩
      have hscale := oneDimXYZHamiltonian_eq_smul_div n J hh
      have hH1 : (oneDimXYZHamiltonian n (J / h) 1).IsHermitian :=
        oneDimXYZHamiltonian_isHermitian n hp.ne_one (J / h) 1
      rcases hp_bad with hap | hns
      · left
        rw [hscale, specMultiset_smul_real hH1 h] at hap
        exact hasMultisetAP_map_mul hh hap
      · right
        intro hs
        exact hns (hscale ▸ hasSimpleSpectrum_smul_real hH1 hh hs)
  have hS₀ : (volume : Measure (ℝ × ℝ)) S₀ = 0 := by
    have heq : S₀ = (Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext ⟨J, h⟩; simp [S₀]
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
      (hB₁_ctbl.measurableSet.preimage (measurable_fst.div measurable_snd))
  have hS₁ : (volume : Measure (ℝ × ℝ)) S₁ = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS₁_meas]
    have hzero : ∀ h : ℝ, (volume : Measure ℝ) ((fun J : ℝ ↦ (J, h)) ⁻¹' S₁) = 0 := by
      intro h
      by_cases hh : h = 0
      · have hempty : (fun J : ℝ ↦ (J, h)) ⁻¹' S₁ = ∅ := by ext J; simp [S₁, hh]
        rw [hempty, measure_empty]
      · have hslice : (fun J : ℝ ↦ (J, h)) ⁻¹' S₁ = (· * h) '' B₁ := by
          ext J
          simp only [Set.mem_preimage, S₁, Set.mem_ofPred_eq, hh, ne_eq, not_false_eq_true,
            true_and, Set.mem_image]
          exact ⟨fun hJ ↦ ⟨J / h, hJ, div_mul_cancel₀ J hh⟩,
            by rintro ⟨x, hx, rfl⟩; rwa [mul_div_cancel_right₀ x hh]⟩
        rw [hslice]
        exact (hB₁_ctbl.image (· * h)).measure_zero volume
    simp_rw [hzero]
    simp
  exact measure_mono_null hsub (measure_union_null hS₀ hS₁)

end PureOneDimXYZ

section PerturbationByOneDimXYZ

/-- **Proposition (`thm:perturbation by 1D XY+Z`,
`absence_of_long_arithmetic_progression.tex:55-60`, repaired with odd prime `n`; see
`README.md#formalization-notes`
Section 3)**: for any odd prime `n` and any Hermitian Hamiltonian `H₀`, the set of `(J, h) ∈ ℝ²`
such that `H₀ + oneDimXYZHamiltonian n J h` has a multiset 3-AP or repeated eigenvalues has 2D
Lebesgue measure zero. -/
theorem thm_perturbation_by_1D_XYZ {n : ℕ} (hp : Nat.Prime n) (hp_odd : Odd n)
    (H₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH₀ : H₀.IsHermitian) :
    (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | HasMultisetAP (specMultiset (H₀ + oneDimXYZHamiltonian n p.1 p.2)) 3 ∨
        ¬ HasSimpleSpectrum (H₀ + oneDimXYZHamiltonian n p.1 p.2)} = 0 := by
  let B₁ : Set ℝ :=
    {J : ℝ | HasMultisetAP (specMultiset (oneDimXYZHamiltonian n J 1)) 3 ∨
      ¬ HasSimpleSpectrum (oneDimXYZHamiltonian n J 1)}
  have hB₁_ne : B₁ ≠ Set.univ := fun h ↦ by
    have h0 : (volume : Measure ℝ) Set.univ = 0 :=
      h ▸ oneDimXYZ_badSet_one_measure_zero hp hp_odd
    simp at h0
  obtain ⟨J₀, hJ₀⟩ := Set.nonempty_compl.mpr hB₁_ne
  have hJ₀_ap : ¬ HasMultisetAP (specMultiset (oneDimXYZHamiltonian n J₀ 1)) 3 :=
    fun h ↦ hJ₀ (Or.inl h)
  have hJ₀_sim : HasSimpleSpectrum (oneDimXYZHamiltonian n J₀ 1) :=
    by_contra fun h ↦ hJ₀ (Or.inr h)
  let M : Fin 2 → Mat n := ![oneDimXYZHamiltonian n 1 0, oneDimXYZHamiltonian n 0 1]
  have hM : ∀ r : Fin 2, (M r).IsHermitian := fun r ↦ by
    fin_cases r
    · exact oneDimXYZHamiltonian_isHermitian n hp.ne_one 1 0
    · exact oneDimXYZHamiltonian_isHermitian n hp.ne_one 0 1
  have hlin : ∀ t : Fin 2 → ℝ,
      (∑ r : Fin 2, (t r : ℂ) • M r) = oneDimXYZHamiltonian n (t 0) (t 1) := fun t ↦ by
    have hreal : ∀ (r : ℝ) (A : Mat n), r • A = (r : ℂ) • A := fun r A ↦ by
      ext a b; simp [Complex.real_smul]
    rw [Fin.sum_univ_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, oneDimXYZHamiltonian_def, hreal,
      Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, zero_add]
  have ht₀_ap : ¬ HasMultisetAP (specMultiset (∑ r : Fin 2, ((![J₀, 1] : Fin 2 → ℝ) r : ℂ) • M r))
      3 := by
    rw [hlin ![J₀, 1]]
    exact hJ₀_ap
  have ht₀_sim : HasSimpleSpectrum (∑ r : Fin 2, ((![J₀, 1] : Fin 2 → ℝ) r : ℂ) • M r) := by
    rw [hlin ![J₀, 1]]
    exact hJ₀_sim
  have hpi := measure_zero_hasMultisetAP_or_not_simple_of_affine hH₀ hM ht₀_ap ht₀_sim
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | HasMultisetAP (specMultiset (H₀ + oneDimXYZHamiltonian n p.1 p.2)) 3 ∨
      ¬ HasSimpleSpectrum (H₀ + oneDimXYZHamiltonian n p.1 p.2)}
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' S =
      {t : Fin 2 → ℝ | HasMultisetAP (specMultiset (H₀ + ∑ r : Fin 2, (t r : ℂ) • M r)) 3 ∨
        ¬ HasSimpleSpectrum (H₀ + ∑ r : Fin 2, (t r : ℂ) • M r)} := by
    ext t
    simp only [Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply, S, Set.mem_ofPred_eq, hlin t]
  rw [← hmp.measure_preimage_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding, hpre]
  exact hpi

end PerturbationByOneDimXYZ

section EvenCounterexample

open QuantumInformation

private lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + (f ![false, true] + (f ![true, false] + f ![true, true])) := by
  have heq : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]; cases x 0 <;> cases x 1 <;> simp
  rw [heq]
  have h1 : (![false, false] : Fin 2 → Bool) ∉
      ({![false, true], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by decide
  have h2 : (![false, true] : Fin 2 → Bool) ∉
      ({![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by decide
  have h3 : (![true, false] : Fin 2 → Bool) ∉
      ({![true, true]} : Finset (Fin 2 → Bool)) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]

private def oneDimXYZ2Entry (J h : ℝ) (a b : Fin 2 → Bool) : ℂ :=
  match a 0, a 1, b 0, b 1 with
  | false, false, false, false => (2 * h : ℂ)
  | true, true, true, true => (-2 * h : ℂ)
  | false, false, true, true => -(2 * (J : ℂ) * Complex.I)
  | true, true, false, false => 2 * (J : ℂ) * Complex.I
  | _, _, _, _ => 0

private lemma oneDimXYZ2_apply (J h : ℝ) (a b : Fin 2 → Bool) :
    oneDimXYZHamiltonian 2 J h a b = oneDimXYZ2Entry J h a b := by
  rw [oneDimXYZHamiltonian_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.sum_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hf0 : finSuccMod (0 : Fin 2) = 1 := Fin.ext (by simp [val_finSuccMod])
  have hf1 : finSuccMod (1 : Fin 2) = 0 := Fin.ext (by simp [val_finSuccMod])
  rw [hf0, hf1]
  have hX0Y1 : ((pauliSiteX (0 : Fin 2) : Mat 2) * (pauliSiteY (1 : Fin 2) : Mat 2)) a b =
      pauliBitMat true false (finTwoEquiv.symm (a 0)) (finTwoEquiv.symm (b 0)) *
        pauliBitMat true true (finTwoEquiv.symm (a 1)) (finTwoEquiv.symm (b 1)) := by
    rw [pauliSiteX_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary, pauliNMat_mul,
      pauliNMat_def, Fin.sum_univ_two, Fin.prod_univ_two]
    simp
  have hX1Y0 : ((pauliSiteX (1 : Fin 2) : Mat 2) * (pauliSiteY (0 : Fin 2) : Mat 2)) a b =
      pauliBitMat true true (finTwoEquiv.symm (a 0)) (finTwoEquiv.symm (b 0)) *
        pauliBitMat true false (finTwoEquiv.symm (a 1)) (finTwoEquiv.symm (b 1)) := by
    rw [pauliSiteX_def, pauliSiteY_def, coe_pauliNUnitary, coe_pauliNUnitary, pauliNMat_mul,
      pauliNMat_def, Fin.sum_univ_two, Fin.prod_univ_two]
    simp
  have hZ0 : (pauliSiteZ (0 : Fin 2) : Mat 2) a b =
      pauliBitMat false true (finTwoEquiv.symm (a 0)) (finTwoEquiv.symm (b 0)) *
        pauliBitMat false false (finTwoEquiv.symm (a 1)) (finTwoEquiv.symm (b 1)) := by
    rw [pauliSiteZ_def, coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_two]
    simp
  have hZ1 : (pauliSiteZ (1 : Fin 2) : Mat 2) a b =
      pauliBitMat false false (finTwoEquiv.symm (a 0)) (finTwoEquiv.symm (b 0)) *
        pauliBitMat false true (finTwoEquiv.symm (a 1)) (finTwoEquiv.symm (b 1)) := by
    rw [pauliSiteZ_def, coe_pauliNUnitary, pauliNMat_def, Fin.prod_univ_two]
    simp
  rw [hX0Y1, hX1Y0, hZ0, hZ1, oneDimXYZ2Entry]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;>
    simp [finTwoEquiv, Complex.real_smul] <;> ring

private def twoSiteEigVec (c s : ℝ) (z i : Fin 2 → Bool) : ℂ :=
  match z 0, z 1, i 0, i 1 with
  | false, false, false, false => (c : ℂ)
  | false, false, true, true => (s : ℂ) * Complex.I
  | false, true, false, true => 1
  | true, false, true, false => 1
  | true, true, false, false => (s : ℂ) * Complex.I
  | true, true, true, true => (c : ℂ)
  | _, _, _, _ => 0

private def twoSiteEigVal (r : ℝ) (z : Fin 2 → Bool) : ℝ :=
  match z 0, z 1 with
  | false, false => 2 * r
  | true, true => -2 * r
  | _, _ => 0

private lemma twoSiteEigVec_ortho {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (z₁ z₂ : Fin 2 → Bool) :
    star (twoSiteEigVec c s z₁) ⬝ᵥ twoSiteEigVec c s z₂ = if z₁ = z₂ then 1 else 0 := by
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hz : z₁ = z₂ ↔ z₁ 0 = z₂ 0 ∧ z₁ 1 = z₂ 1 :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
  rw [dotProduct, sum_fin2_bool]
  simp only [hz, Pi.star_apply, twoSiteEigVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases h10 : z₁ 0 <;> cases h11 : z₁ 1 <;> cases h20 : z₂ 0 <;> cases h21 : z₂ 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      star_zero, star_one, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      zero_mul, mul_zero, add_zero, zero_add, mul_one]
  · linear_combination hcsC - (s : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hcsC - (s : ℂ) ^ 2 * Complex.I_sq

private lemma oneDimXYZ2_isEigenbasisOf (J h : ℝ) :
    ∃ U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ,
      IsEigenbasisOf (oneDimXYZHamiltonian 2 J h) U
        (twoSiteEigVal (Real.sqrt (J ^ 2 + h ^ 2))) := by
  let r : ℝ := Real.sqrt (J ^ 2 + h ^ 2)
  let z : ℂ := (h : ℂ) + (J : ℂ) * Complex.I
  let θ : ℝ := Complex.arg z
  let c : ℝ := Real.cos (θ / 2)
  let s : ℝ := Real.sin (θ / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp [c, s]
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    dsimp only [r]
    congr 1; ring
  have hcos : r * (c ^ 2 - s ^ 2) = h := by
    have h2 : c ^ 2 - s ^ 2 = Real.cos θ := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      exact this.symm
    rw [h2, ← hnorm]
    by_cases hz : z = 0
    · have hh : h = 0 := by
        have := congrArg Complex.re hz; simpa [z] using this
      simp [hz, hh]
    · have hcz := Complex.cos_arg hz
      have hre : z.re = h := by simp [z]
      rw [hcz, hre, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hsin : r * (2 * c * s) = J := by
    have h2 : 2 * c * s = Real.sin θ := by
      have := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    rw [h2, ← hnorm]
    by_cases hz : z = 0
    · have hJ : J = 0 := by
        have := congrArg Complex.im hz; simpa [z] using this
      simp [hz, hJ]
    · have hsz := Complex.sin_arg
      have him : z.im = J := by simp [z]
      rw [hsz, him, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hcosC : (r : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) = (h : ℂ) := by exact_mod_cast hcos
  have hsinC : (r : ℂ) * (2 * (c : ℂ) * (s : ℂ)) = (J : ℂ) := by exact_mod_cast hsin
  have heig : ∀ w : Fin 2 → Bool,
      oneDimXYZHamiltonian 2 J h *ᵥ twoSiteEigVec c s w =
        (twoSiteEigVal r w : ℂ) • twoSiteEigVec c s w := by
    intro w
    ext i
    rw [Matrix.mulVec, dotProduct, sum_fin2_bool, Pi.smul_apply, smul_eq_mul]
    simp only [oneDimXYZ2_apply, oneDimXYZ2Entry, twoSiteEigVec, twoSiteEigVal,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    cases hw0 : w 0 <;> cases hw1 : w 1 <;> cases hi0 : i 0 <;> cases hi1 : i 1 <;>
      simp only [zero_mul, mul_zero, add_zero, mul_one, Complex.ofReal_zero,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    · linear_combination -2 * (c : ℂ) * hcosC - 2 * (s : ℂ) * hsinC +
        2 * (r : ℂ) * (c : ℂ) * hcsC - 2 * (J : ℂ) * (s : ℂ) * Complex.I_sq
    · linear_combination 2 * (s : ℂ) * Complex.I * hcosC - 2 * (c : ℂ) * Complex.I * hsinC +
        2 * (r : ℂ) * (s : ℂ) * Complex.I * hcsC
    · linear_combination -2 * (s : ℂ) * Complex.I * hcosC + 2 * (c : ℂ) * Complex.I * hsinC -
        2 * (r : ℂ) * (s : ℂ) * Complex.I * hcsC
    · linear_combination 2 * (c : ℂ) * hcosC + 2 * (s : ℂ) * hsinC -
        2 * (r : ℂ) * (c : ℂ) * hcsC + 2 * (J : ℂ) * (s : ℂ) * Complex.I_sq
  let Umat : Mat 2 := Matrix.of fun i w ↦ twoSiteEigVec c s w i
  have hU_mem : Umat ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext w₁ w₂
    rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
    change star (twoSiteEigVec c s w₁) ⬝ᵥ twoSiteEigVec c s w₂ = (1 : Mat 2) w₁ w₂
    rw [twoSiteEigVec_ortho hcs w₁ w₂, Matrix.one_apply]
  let U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ := ⟨Umat, hU_mem⟩
  refine ⟨U, (isEigenbasisOf_iff _ U _).mpr ?_⟩
  ext w₁ w₂
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hHU : ∀ i, (oneDimXYZHamiltonian 2 J h * Umat) i w₂ =
      (twoSiteEigVal r w₂ : ℂ) * twoSiteEigVec c s w₂ i := fun i ↦ by
    have hi := congrFun (heig w₂) i
    simpa [Umat, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi
  simp_rw [Matrix.conjTranspose_apply]
  change (∑ i, star (twoSiteEigVec c s w₁ i) * (oneDimXYZHamiltonian 2 J h * Umat) i w₂) =
    Matrix.diagonal (fun w ↦ (twoSiteEigVal r w : ℂ)) w₁ w₂
  simp_rw [hHU, ← mul_assoc]
  rw [show (∑ i, star (twoSiteEigVec c s w₁ i) * (twoSiteEigVal r w₂ : ℂ) *
        twoSiteEigVec c s w₂ i) =
      (twoSiteEigVal r w₂ : ℂ) * (star (twoSiteEigVec c s w₁) ⬝ᵥ twoSiteEigVec c s w₂) by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [twoSiteEigVec_ortho hcs w₁ w₂]
  by_cases hw : w₁ = w₂
  · subst hw; simp
  · simp [hw]

/-- **Case-1 Erratum-3 counterexample (`README.md#formalization-notes` Section 3)**: at even chain
length `n = 2` and
`H₀ = 0`, `oneDimXYZHamiltonian 2 J h` has spectrum multiset
`{-2√(J² + h²), 0, 0, +2√(J² + h²)}`, so every `(J, h) ∈ ℝ²` fails simple spectrum and contains a
multiset 3-AP, every `(J, h) ≠ (0, 0)` contains a proper 3-AP, and the 2D Lebesgue measure of the
bad set is nonzero. -/
theorem oneDimXYZ_perturbation_even_counterexample :
    (0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).IsHermitian ∧
      (∀ p : ℝ × ℝ,
        ¬ HasSimpleSpectrum (oneDimXYZHamiltonian 2 p.1 p.2) ∧
          HasMultisetAP (specMultiset (oneDimXYZHamiltonian 2 p.1 p.2)) 3) ∧
      (∀ p : ℝ × ℝ, p ≠ 0 →
        HasProperAP (specFinset (oneDimXYZHamiltonian 2 p.1 p.2) : Set ℝ) 3) ∧
      (volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | HasMultisetAP
            (specMultiset ((0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
              oneDimXYZHamiltonian 2 p.1 p.2)) 3 ∨
          ¬ HasSimpleSpectrum ((0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
            oneDimXYZHamiltonian 2 p.1 p.2)} ≠ 0 := by
  classical
  have hspec : ∀ p : ℝ × ℝ,
      specMultiset (oneDimXYZHamiltonian 2 p.1 p.2) =
        {2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2), 0, 0, -2 * Real.sqrt (p.1 ^ 2 + p.2 ^ 2)} := by
    intro ⟨J, h⟩
    have hH := oneDimXYZHamiltonian_isHermitian 2 (by decide) J h
    obtain ⟨U, hU⟩ := oneDimXYZ2_isEigenbasisOf J h
    rw [specMultiset_eq_map_of_conj_diagonal hH hU]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx]; cases x 0 <;> cases x 1 <;> simp
    have h1 : (![false, false] : Fin 2 → Bool) ∉
        ({![false, true], ![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by decide
    have h2 : (![false, true] : Fin 2 → Bool) ∉
        ({![true, false], ![true, true]} : Finset (Fin 2 → Bool)) := by decide
    have h3 : (![true, false] : Fin 2 → Bool) ∉
        ({![true, true]} : Finset (Fin 2 → Bool)) := by decide
    rw [huniv, Finset.insert_val_of_notMem h1, Finset.insert_val_of_notMem h2,
      Finset.insert_val_of_notMem h3, Finset.singleton_val]
    simp [twoSiteEigVal]
  have hall : ∀ p : ℝ × ℝ,
      ¬ HasSimpleSpectrum (oneDimXYZHamiltonian 2 p.1 p.2) ∧
        HasMultisetAP (specMultiset (oneDimXYZHamiltonian 2 p.1 p.2)) 3 := by
    intro p
    set r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hsp : specMultiset (oneDimXYZHamiltonian 2 p.1 p.2) = {2 * r, 0, 0, -2 * r} := hspec p
    refine ⟨?_, ?_⟩
    · rw [hasSimpleSpectrum_iff, hsp]
      intro hnd
      have hsub := Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hnd).2
      exact hsub.1 (by simp)
    · rw [hasMultisetAP_iff, hsp]
      refine ⟨-2 * r, 2 * r, ?_⟩
      have hlist : (List.ofFn fun k : Fin 3 ↦ -2 * r + (k : ℝ) * (2 * r)) =
          [-2 * r, 0, 2 * r] := by
        simp only [List.ofFn_succ, Fin.isValue, Fin.val_zero, CharP.cast_eq_zero, zero_mul,
          add_zero, Fin.val_succ, zero_add, Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat,
          List.ofFn_zero]
        refine List.cons_eq_cons.mpr ⟨rfl, List.cons_eq_cons.mpr ⟨by ring,
          List.cons_eq_cons.mpr ⟨by ring, rfl⟩⟩⟩
      rw [hlist]
      change (-2 * r ::ₘ 0 ::ₘ 2 * r ::ₘ 0 : Multiset ℝ) ≤
        2 * r ::ₘ 0 ::ₘ 0 ::ₘ (-2 * r) ::ₘ 0
      rw [Multiset.le_iff_count]
      intro x
      simp only [Multiset.count_cons, Multiset.count_zero]
      split_ifs <;> omega
  refine ⟨Matrix.isHermitian_zero, hall, ?_, ?_⟩
  · intro ⟨J, h⟩ hne
    have hpos : 0 < J ^ 2 + h ^ 2 := by
      have hne' : J ≠ 0 ∨ h ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hne (Prod.ext h0.1 h0.2)
      rcases hne' with hJ | hh <;> positivity
    set r := Real.sqrt (J ^ 2 + h ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hH := oneDimXYZHamiltonian_isHermitian 2 (by decide) J h
    obtain ⟨U, hU⟩ := oneDimXYZ2_isEigenbasisOf J h
    rw [hasProperAP_iff]
    refine ⟨-2 * r, 2 * r, by linarith, fun k ↦ ?_⟩
    fin_cases k
    · have hmem := mem_specFinset_of_isEigenbasisOf hH hU ![true, true]
      simpa [twoSiteEigVal, r] using hmem
    · have hmem := mem_specFinset_of_isEigenbasisOf hH hU ![false, true]
      simpa [twoSiteEigVal] using hmem
    · have hmem := mem_specFinset_of_isEigenbasisOf hH hU ![false, false]
      have hval : -(2 * r) + (2 : ℝ) * (2 * r) = 2 * r := by ring
      simpa [twoSiteEigVal, r, hval] using hmem
  · have huniv :
        {p : ℝ × ℝ | HasMultisetAP
            (specMultiset ((0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
              oneDimXYZHamiltonian 2 p.1 p.2)) 3 ∨
          ¬ HasSimpleSpectrum ((0 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) +
            oneDimXYZHamiltonian 2 p.1 p.2)} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, zero_add, Set.mem_univ, iff_true]
      exact Or.inl (hall p).2
    rw [huniv, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp

end EvenCounterexample

end Papers.arxiv_2510_07267
