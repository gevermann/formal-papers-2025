module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Schmutz, Michael Tait, "Cardinalities
   of $g$-difference sets", arXiv:2501.11736 (v1), https://arxiv.org/abs/2501.11736v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11736.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import PaperLib.Combinatorics.DifferenceSet.Singer
import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Integer $g$-Difference Bases and Kravitz's Limit Theorem

Formalization of Section 2 and Theorem 1 from Eric Schmutz and Michael Tait,
*Cardinalities of $g$-difference sets* (`arXiv:2501.11736v1`), proved under standard Lean axioms.

## Main declarations

* `etaIntRatio`, `sqrt_two_mul_le_liminf_and_limsup_le_four_mul`: normalized ratio
  $\eta_g(n)/\sqrt{n}$ and its $\liminf$/$\limsup$ bounds $\sqrt{2g} \le L \le U \le 4g$.
* `eventually_exists_two_primes_in_Icc_mul`, `eventually_exists_prime_in_Icc_mul`: existence of
  at least two distinct primes $p < q$ in $[X, (1 + \varepsilon) X]$ for all sufficiently large $X$,
  proved via the Prime Number Theorem over $\mathbb{Q}$.
* `exists_singer_int_tuple`: integral Singer tuple $a_0, \dots, a_q \in \{1, \dots, q^2 + q + 1\}$
  whose pairwise differences induce a bijection onto $\{1, \dots, q^2 + q\}$ modulo $q^2 + q + 1$.
* `truncatedSingerProduct`, `not_isDiffBasisFor_truncatedSingerProduct`,
  `exists_singer_counterexample_truncatedSingerProduct`: universal and explicit refutations of the
  truncated $1 \le i \le q$ product indexing.
* `singerProduct`, `card_singerProduct`, `isDiffBasisFor_singerProduct`: repaired $(q + 1)$-row
  Singer product construction giving a $g$-difference basis for $[1, (q^2 + q + 1) v]$.
* `etaInt_le_add_one_mul_etaInt`, `exists_N0_cond1_cond2_and_etaInt_le_mul`: prime growth bounds
  $\eta_g(n) \le (p + 1) \eta_g(v) \le q_n \eta_g(v)$ and Conditions 1–2.
* `kravitzLimit`, `tendsto_etaIntRatio_kravitzLimit`, `kravitzLimit_pos`,
  `tendsto_etaInt_div_sqrt`: existence and positivity of $\lim_{n \to \infty} \eta_g(n)/\sqrt{n}$
  for every $g \ge 1$, together with concrete evaluations $\eta_1(1) = 2$, $\eta_2(1) = 3$, and
  $\eta_1(3) = 3$.

## Source correspondence

* Section 1 (`\label{Ntheorem}`, lines 116–118) & Section 2.4 (lines 448–472):
  `kravitzLimit`, `liminf_etaIntRatio_eq_limsup`, `tendsto_etaIntRatio_kravitzLimit`,
  `sqrt_two_mul_le_kravitzLimit`, `kravitzLimit_pos`, `tendsto_etaInt_div_sqrt`.
* Section 2.2 (`\label{LUbounds}`, lines 305–329): `etaIntRatio`, `isBoundedUnder_le_etaIntRatio`,
  `isCoboundedUnder_le_etaIntRatio`, `isBoundedUnder_ge_etaIntRatio`,
  `isCoboundedUnder_ge_etaIntRatio`, `sqrt_two_mul_le_liminf_etaIntRatio`,
  `liminf_etaIntRatio_le_limsup`, `limsup_etaIntRatio_le_four_mul`,
  `sqrt_two_mul_le_liminf_and_limsup_le_four_mul`.
* Section 2.3 (`\label{v*}`, lines 332–370):
  `exists_v_etaIntRatio_lt_liminf_add`, `eventually_exists_two_primes_in_Icc_mul`,
  `eventually_exists_prime_in_Icc_mul`.
* Section 2.3 (`\label{singer}`, lines 375–383): `exists_singer_int_tuple`.
* Section 2.3 (`\label{product}`, lines 385–427): `singerProduct`, `card_singerProduct_le`,
  `card_singerProduct`, `isDiffBasisFor_singerProduct`.
* Section 2.3 (`\label{gbound}`, lines 433–444): `etaInt_le_add_one_mul_etaInt_of_le`,
  `etaInt_le_add_one_mul_etaInt`, `exists_N0_cond1_cond2_and_etaInt_le_mul`.

## Formalization Notes

* Section 2.3, Lemma 4 (`\label{product}`, `arXiv:2501.11736v1`, line 387) defines the product set
  using $1 \le i \le q$, omitting $a_0$. For every prime $q$, $v \ge 1$, $g \ge 1$, tuple
  $a : \mathrm{Fin}\,(q + 1) \to \mathbb{Z}$, and finite $B \subset \mathbb{Z}$, the omitted-index
  set `truncatedSingerProduct` fails to be a $g$-difference basis for $[1, (q^2 + q + 1) v]$
  (`not_isDiffBasisFor_truncatedSingerProduct`,
  `exists_singer_counterexample_truncatedSingerProduct`).
  Indexing over all $0 \le i \le q$ (`singerProduct`) yields a $g$-difference basis of size
  $(q + 1)|B|$ (`isDiffBasisFor_singerProduct`, `card_singerProduct`).
-/

@[expose] public section

namespace Papers.arxiv_2501_11736

open Finset Filter
open scoped NumberField Topology

section LiminfLimsupBounds

/-- Normalized ratio `etaInt g n / Real.sqrt n` studied in Kravitz's conjecture. -/
noncomputable def etaIntRatio (g n : ℕ) : ℝ := (etaInt g n : ℝ) / Real.sqrt (n : ℝ)

/-- Definitional equality unfolding `etaIntRatio`. -/
theorem etaIntRatio_def (g n : ℕ) :
    etaIntRatio g n = (etaInt g n : ℝ) / Real.sqrt (n : ℝ) := rfl

/-- At `g = 0`, `etaIntRatio 0 n = 0`. -/
@[simp] theorem etaIntRatio_zero_left (n : ℕ) : etaIntRatio 0 n = 0 := by
  simp [etaIntRatio_def]

/-- At `n = 0`, `etaIntRatio g 0 = 0`. -/
@[simp] theorem etaIntRatio_zero_right (g : ℕ) : etaIntRatio g 0 = 0 := by
  simp [etaIntRatio_def]

/-- Nonnegativity of `etaIntRatio g n`. -/
theorem etaIntRatio_nonneg (g n : ℕ) : 0 ≤ etaIntRatio g n := by
  rw [etaIntRatio_def]; positivity

/-- Lower bound `Real.sqrt (2 * g) ≤ etaIntRatio g n` for `1 ≤ n`. -/
theorem sqrt_two_mul_le_etaIntRatio {g n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * (g : ℝ)) ≤ etaIntRatio g n := by
  rw [etaIntRatio_def]; exact sqrt_two_mul_le_etaInt_div_sqrt_of_pos hn

/-- Upper bound `etaIntRatio g n ≤ 2 * (1 + 1 / Real.sqrt n) * g` for `1 ≤ n`. -/
theorem etaIntRatio_le_two_mul {g n : ℕ} (hn : 1 ≤ n) :
    etaIntRatio g n ≤ 2 * (1 + 1 / Real.sqrt (n : ℝ)) * (g : ℝ) := by
  rw [etaIntRatio_def]; exact etaInt_div_sqrt_le hn

/-- Uniform upper bound `etaIntRatio g n ≤ 4 * g` for all `g, n : ℕ`. -/
theorem etaIntRatio_le_four_mul (g n : ℕ) : etaIntRatio g n ≤ 4 * (g : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [etaIntRatio_zero_right]; positivity
  · have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt hn1
    have hdiv : 1 / Real.sqrt (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hsqrt
    have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    calc etaIntRatio g n ≤ 2 * (1 + 1 / Real.sqrt (n : ℝ)) * (g : ℝ) :=
          etaIntRatio_le_two_mul hn
      _ ≤ 2 * (1 + 1) * (g : ℝ) := by nlinarith
      _ = 4 * (g : ℝ) := by ring

/-- Upper boundedness of `etaIntRatio g` along `Filter.atTop`. -/
theorem isBoundedUnder_le_etaIntRatio (g : ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (etaIntRatio g) :=
  Filter.isBoundedUnder_of ⟨4 * (g : ℝ), etaIntRatio_le_four_mul g⟩

/-- Upper coboundedness of `etaIntRatio g` along `Filter.atTop`. -/
theorem isCoboundedUnder_le_etaIntRatio (g : ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (etaIntRatio g) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (etaIntRatio_nonneg g)

/-- Lower boundedness of `etaIntRatio g` along `Filter.atTop`. -/
theorem isBoundedUnder_ge_etaIntRatio (g : ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (etaIntRatio g) :=
  Filter.isBoundedUnder_of ⟨0, etaIntRatio_nonneg g⟩

/-- Lower coboundedness of `etaIntRatio g` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_etaIntRatio (g : ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (etaIntRatio g) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (etaIntRatio_le_four_mul g)

/-- Asymptotic lower bound `Real.sqrt (2 * g) ≤ liminf (etaIntRatio g) atTop`. -/
theorem sqrt_two_mul_le_liminf_etaIntRatio (g : ℕ) :
    Real.sqrt (2 * (g : ℝ)) ≤ Filter.liminf (etaIntRatio g) Filter.atTop := by
  refine Filter.le_liminf_of_le (isCoboundedUnder_ge_etaIntRatio g) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact sqrt_two_mul_le_etaIntRatio hn

/-- Ordering `liminf (etaIntRatio g) atTop ≤ limsup (etaIntRatio g) atTop`. -/
theorem liminf_etaIntRatio_le_limsup (g : ℕ) :
    Filter.liminf (etaIntRatio g) Filter.atTop ≤ Filter.limsup (etaIntRatio g) Filter.atTop :=
  Filter.liminf_le_limsup (isBoundedUnder_le_etaIntRatio g) (isBoundedUnder_ge_etaIntRatio g)

/-- Asymptotic upper bound `limsup (etaIntRatio g) atTop ≤ 4 * g`. -/
theorem limsup_etaIntRatio_le_four_mul (g : ℕ) :
    Filter.limsup (etaIntRatio g) Filter.atTop ≤ 4 * (g : ℝ) :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_etaIntRatio g)
    (Filter.Eventually.of_forall (etaIntRatio_le_four_mul g))

/-- Combined bounds `Real.sqrt (2 * g) ≤ liminf ≤ limsup ≤ 4 * g` for `etaIntRatio g`. -/
theorem sqrt_two_mul_le_liminf_and_limsup_le_four_mul (g : ℕ) :
    Real.sqrt (2 * (g : ℝ)) ≤ Filter.liminf (etaIntRatio g) Filter.atTop ∧
      Filter.liminf (etaIntRatio g) Filter.atTop ≤ Filter.limsup (etaIntRatio g) Filter.atTop ∧
      Filter.limsup (etaIntRatio g) Filter.atTop ≤ 4 * (g : ℝ) :=
  ⟨sqrt_two_mul_le_liminf_etaIntRatio g, liminf_etaIntRatio_le_limsup g,
    limsup_etaIntRatio_le_four_mul g⟩

/-- Strict positivity of `liminf (etaIntRatio g) atTop` when `1 ≤ g`. -/
theorem liminf_etaIntRatio_pos {g : ℕ} (hg : 1 ≤ g) :
    0 < Filter.liminf (etaIntRatio g) Filter.atTop := by
  have hg0 : (0 : ℝ) < 2 * (g : ℝ) := by positivity
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hg0) (sqrt_two_mul_le_liminf_etaIntRatio g)

end LiminfLimsupBounds

section PrimesInInterval

private lemma primeCount_rat_univ_eq_card_Icc (x : ℝ) (hx : 0 ≤ x) :
    TauCeti.primeCount ℚ Set.univ x = (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card]
  congr 1
  refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Set.mem_univ, and_true] at hv
    have hle : (Ideal.absNorm v.asIdeal : ℝ) ≤ x :=
      (TauCeti.mem_normLE
        (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mp hv
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hle⟩, hp⟩
  · intro v₁ _ v₂ _ heq
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at heq
    have hpeq : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₁ =
        Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v₂ := Subtype.ext heq
    exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective hpeq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
    refine ⟨v, Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE
      (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm w.asIdeal)).mpr ?_,
      Set.mem_univ v⟩, hv⟩
    rw [hv]
    exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hx)

private lemma tendsto_primeCount_rat_univ_div_div_log :
    Filter.Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ Set.univ x / (x / Real.log x))
      Filter.atTop (nhds 1) := by
  have hlo := NumberField.Chebotarev.primeCount_primesCongruent_sub_mul_logIntegral_isLittleO
    1 0 (isUnit_of_subsingleton _)
  have hset : {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) |
      Ideal.absNorm 𝔭.asIdeal % 1 = 0 % 1} = Set.univ := by
    ext 𝔭; simp [Nat.mod_one]
  rw [hset, Nat.totient_one, Nat.cast_one, inv_one] at hlo
  have hnd : NumberField.Set.HasNaturalDensity (K := ℚ) Set.univ 1 :=
    (NumberField.Set.hasNaturalDensity_iff_isLittleO_logIntegral).2 hlo
  exact (NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log).1 hnd

private lemma tendsto_log_div_log_mul_const {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.log (a * x)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun x : ℝ ↦ Real.log a * (Real.log x)⁻¹ + 1)
      Filter.atTop (nhds (Real.log a * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log a)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul ha.ne' hx0.ne']
  field_simp [hlogx]

/-- For every `ε > 0`, for all sufficiently large `X : ℝ`, there exist at least two distinct
primes `p < q` in `[X, (1 + ε) * X]`. -/
theorem eventually_exists_two_primes_in_Icc_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ X ≤ (p : ℝ) ∧ p < q ∧ (q : ℝ) ≤ (1 + ε) * X := by
  have ha : 0 < 1 + ε := by linarith
  have hPNT := tendsto_primeCount_rat_univ_div_div_log
  have hPNTa : Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.primeCount ℚ Set.univ ((1 + ε) * x) /
        (((1 + ε) * x) / Real.log ((1 + ε) * x)))
      Filter.atTop (nhds 1) :=
    hPNT.comp (Filter.tendsto_id.const_mul_atTop ha)
  have hratio_a : Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.primeCount ℚ Set.univ ((1 + ε) * x) / (x / Real.log x))
      Filter.atTop (nhds (1 + ε)) := by
    have hprod := (hPNTa.mul (tendsto_log_div_log_mul_const ha)).const_mul (1 + ε)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max 2 (2 / (1 + ε)))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hx2a : 2 / (1 + ε) ≤ x := (le_max_right _ _).trans hx
    have hax2 : 2 ≤ (1 + ε) * x := (div_le_iff₀' ha).mp hx2a
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogax : Real.log ((1 + ε) * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx0, hlogx, hlogax, ha.ne']
  have hdiff : Filter.Tendsto
      (fun x : ℝ ↦ (TauCeti.primeCount ℚ Set.univ ((1 + ε) * x) -
        TauCeti.primeCount ℚ Set.univ x) / (x / Real.log x))
      Filter.atTop (nhds ε) := by
    have hsub := hratio_a.sub hPNT
    rw [add_sub_cancel_left] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  have hev_ratio : ∀ᶠ x : ℝ in Filter.atTop,
      ε / 2 ≤ (TauCeti.primeCount ℚ Set.univ ((1 + ε) * x) -
        TauCeti.primeCount ℚ Set.univ x) / (x / Real.log x) :=
    (hdiff.eventually (eventually_ge_nhds (by linarith : ε / 2 < ε)))
  have hev_xlog : ∀ᶠ x : ℝ in Filter.atTop, 4 / ε ≤ x / Real.log x :=
    TauCeti.Real.tendsto_div_log_atTop.eventually_ge_atTop (4 / ε)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hev_ratio.and hev_xlog)
  refine ⟨max 2 B, by linarith [le_max_left (2 : ℝ) B], fun X hX ↦ ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXB : B ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 ≤ X := by linarith
  have haX0 : 0 ≤ (1 + ε) * X := by positivity
  obtain ⟨hrat, hdiv_ge⟩ := hB X hXB
  have hdiv_pos : 0 < X / Real.log X := div_pos (by linarith) (Real.log_pos (by linarith))
  have hdiff_ge2 : (2 : ℝ) ≤
      TauCeti.primeCount ℚ Set.univ ((1 + ε) * X) - TauCeti.primeCount ℚ Set.univ X := by
    have h1 : (ε / 2) * (X / Real.log X) ≤
        TauCeti.primeCount ℚ Set.univ ((1 + ε) * X) - TauCeti.primeCount ℚ Set.univ X :=
      (le_div_iff₀ hdiv_pos).mp hrat
    have h2 : (2 : ℝ) ≤ (ε / 2) * (X / Real.log X) := by
      have hmul := mul_le_mul_of_nonneg_left hdiv_ge (by positivity : 0 ≤ ε / 2)
      have hconst : (ε / 2) * (4 / ε) = 2 := by field_simp [hε.ne']; norm_num
      linarith
    linarith
  rw [primeCount_rat_univ_eq_card_Icc ((1 + ε) * X) haX0,
    primeCount_rat_univ_eq_card_Icc X hX0] at hdiff_ge2
  let S₁ := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let S₂ := (Finset.Icc 1 ⌊(1 + ε) * X⌋₊).filter Nat.Prime
  let D := (Finset.Ioc ⌊X⌋₊ ⌊(1 + ε) * X⌋₊).filter Nat.Prime
  have hfloor_le : ⌊X⌋₊ ≤ ⌊(1 + ε) * X⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hsub : S₁ ⊆ S₂ := Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hfloor_le)
  have hD_eq : S₂ \ S₁ = D := by
    ext p
    simp only [S₁, S₂, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hp : p.Prime <;> simp [hp]; omega
  have hcard_D : 2 ≤ #D := by
    have hdiff_nat : 2 ≤ #S₂ - #S₁ := by
      have hle_card : #S₁ ≤ #S₂ := Finset.card_le_card hsub
      have hreal : (2 : ℝ) ≤ ((#S₂ - #S₁ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle_card]; exact hdiff_ge2
      exact_mod_cast hreal
    rwa [← hD_eq, Finset.card_sdiff_of_subset hsub]
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #D)
  simp only [D, Finset.mem_filter, Finset.mem_Ioc] at hu hv
  have hmem : ∀ w : ℕ, ⌊X⌋₊ < w → w ≤ ⌊(1 + ε) * X⌋₊ →
      X ≤ (w : ℝ) ∧ (w : ℝ) ≤ (1 + ε) * X := fun w hlo hhi ↦ by
    have hlt : X < (w : ℝ) := by
      have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have h2 : (⌊X⌋₊ + 1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hlo
      linarith
    exact ⟨hlt.le, (Nat.cast_le.mpr hhi).trans (Nat.floor_le haX0)⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨hXu, _⟩ := hmem u hu.1.1 hu.1.2
    obtain ⟨_, hvhi⟩ := hmem v hv.1.1 hv.1.2
    exact ⟨u, v, hu.2, hv.2, hXu, hlt, hvhi⟩
  · obtain ⟨hXv, _⟩ := hmem v hv.1.1 hv.1.2
    obtain ⟨_, huhi⟩ := hmem u hu.1.1 hu.1.2
    exact ⟨v, u, hv.2, hu.2, hXv, hgt, huhi⟩

/-- For every `ε > 0`, for all sufficiently large `X : ℝ`, there exists a prime `q` in
`[X, (1 + ε) * X]`. -/
theorem eventually_exists_prime_in_Icc_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∃ q : ℕ, q.Prime ∧ X ≤ (q : ℝ) ∧ (q : ℝ) ≤ (1 + ε) * X := by
  obtain ⟨X₀, hX₀, hex⟩ := eventually_exists_two_primes_in_Icc_mul hε
  refine ⟨X₀, hX₀, fun X hX ↦ ?_⟩
  obtain ⟨p, q, _, hq, hXp, hpq, hqhi⟩ := hex X hX
  exact ⟨q, hq, le_trans hXp (by exact_mod_cast hpq.le), hqhi⟩

end PrimesInInterval

section SingerIntegerTuple

private noncomputable def liftZModToIcc (m : ℕ) (z : ZMod m) : ℤ :=
  if z = 0 then (m : ℤ) else (z.val : ℤ)

private lemma liftZModToIcc_cast {m : ℕ} (hm : 0 < m) (z : ZMod m) :
    ((liftZModToIcc m z : ℤ) : ZMod m) = z := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [liftZModToIcc]
  split_ifs with hz
  · subst hz; simp
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma liftZModToIcc_mem_Icc {m : ℕ} (hm : 0 < m) (z : ZMod m) :
    liftZModToIcc m z ∈ Set.Icc (1 : ℤ) (m : ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [liftZModToIcc, Set.mem_Icc]
  split_ifs with hz
  · exact ⟨by exact_mod_cast hm, le_rfl⟩
  · have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦ hz ((ZMod.val_eq_zero z).mp h0)
    have hlt : z.val < m := ZMod.val_lt z
    exact ⟨by exact_mod_cast hpos, by exact_mod_cast hlt.le⟩

private lemma liftZModToIcc_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (liftZModToIcc m) := by
  intro z₁ z₂ hEq
  have hc := congrArg (Int.cast : ℤ → ZMod m) hEq
  simpa only [liftZModToIcc_cast hm] using hc

/-- Singer's difference set as an injective `(q + 1)`-tuple of integers in `{1, ..., q^2 + q + 1}`
whose off-diagonal differences modulo `q^2 + q + 1` form a bijection onto `{1, ..., q^2 + q}`. -/
theorem exists_singer_int_tuple {q : ℕ} (hq : q.Prime) :
    ∃ a : Fin (q + 1) → ℤ,
      Function.Injective a ∧
      (∀ i : Fin (q + 1), a i ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q + 1 : ℕ) : ℤ)) ∧
      (∀ r ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ),
        ∃ i j : Fin (q + 1), i ≠ j ∧ a i - a j ≡ r [ZMOD ((q ^ 2 + q + 1 : ℕ) : ℤ)]) ∧
      Set.BijOn (fun p : Fin (q + 1) × Fin (q + 1) ↦
          (a p.1 - a p.2) % ((q ^ 2 + q + 1 : ℕ) : ℤ))
        {p : Fin (q + 1) × Fin (q + 1) | p.1 ≠ p.2}
        (Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ)) := by
  classical
  let m : ℕ := q ^ 2 + q + 1
  have hm_pos : 0 < m := by positivity
  have : NeZero m := ⟨hm_pos.ne'⟩
  let D : Finset (ZMod m) := Finset.singerDifferenceSet q
  have hD : D.IsDifferenceSet m (q + 1) 1 :=
    Finset.isDifferenceSet_singerDifferenceSet hq.isPrimePow
  have hDcard : #D = q + 1 := Finset.card_singerDifferenceSet hq.isPrimePow
  let e : D ≃ Fin (q + 1) := D.equivFinOfCardEq hDcard
  let d : Fin (q + 1) → ZMod m := fun i ↦ (e.symm i).1
  have hd_mem : ∀ i : Fin (q + 1), d i ∈ D := fun i ↦ (e.symm i).2
  have hd_inj : Function.Injective d :=
    fun i₁ i₂ hEq ↦ e.symm.injective (Subtype.ext hEq)
  let a : Fin (q + 1) → ℤ := fun i ↦ liftZModToIcc m (d i)
  have ha_inj : Function.Injective a := (liftZModToIcc_injective hm_pos).comp hd_inj
  have ha_mem : ∀ i : Fin (q + 1), a i ∈ Set.Icc (1 : ℤ) (m : ℤ) :=
    fun i ↦ liftZModToIcc_mem_Icc hm_pos (d i)
  have ha_cast : ∀ i : Fin (q + 1), (a i : ZMod m) = d i :=
    fun i ↦ liftZModToIcc_cast hm_pos (d i)
  have ha_cov : ∀ r ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ),
      ∃ i j : Fin (q + 1), i ≠ j ∧ a i - a j ≡ r [ZMOD (m : ℤ)] := by
    intro r hr
    rw [Set.mem_Icc] at hr
    have hr_ne : (r : ZMod m) ≠ 0 := by
      intro hz
      have hdvd : (m : ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r m).mp hz
      have hle : (m : ℤ) ≤ r := Int.le_of_dvd (by omega) hdvd
      have hm_gt : (q ^ 2 + q : ℕ) < m := by dsimp [m]; omega
      omega
    have hcard1 : #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = (r : ZMod m)) = 1 :=
      hD.card_filter_sub_eq hr_ne
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp (hcard1 ▸ zero_lt_one)
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    let i : Fin (q + 1) := e ⟨x, hxy.1.1⟩
    let j : Fin (q + 1) := e ⟨y, hxy.1.2⟩
    have hdi : d i = x := by simp [d, i]
    have hdj : d j = y := by simp [d, j]
    have hij : i ≠ j := by
      intro hEq
      have hxy_eq : x = y := by rw [← hdi, ← hdj, hEq]
      exact hr_ne (by simpa [hxy_eq] using hxy.2.symm)
    refine ⟨i, j, hij, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast [ha_cast i, ha_cast j, hdi, hdj]
    exact hxy.2
  have hbij : Set.BijOn (fun p : Fin (q + 1) × Fin (q + 1) ↦ (a p.1 - a p.2) % (m : ℤ))
      {p : Fin (q + 1) × Fin (q + 1) | p.1 ≠ p.2} (Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ hij
      change i ≠ j at hij
      have hm_ne0 : (m : ℤ) ≠ 0 := by positivity
      have hmod_nonneg : 0 ≤ (a i - a j) % (m : ℤ) := Int.emod_nonneg _ hm_ne0
      have hmod_lt : (a i - a j) % (m : ℤ) < (m : ℤ) :=
        Int.emod_lt_of_pos _ (by positivity)
      have hmod_ne0 : (a i - a j) % (m : ℤ) ≠ 0 := by
        intro h0
        have hdvd : (m : ℤ) ∣ (a i - a j) := Int.dvd_of_emod_eq_zero h0
        have hcast0 : ((a i - a j : ℤ) : ZMod m) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdvd
        push_cast [ha_cast i, ha_cast j] at hcast0
        exact hij (hd_inj (sub_eq_zero.mp hcast0))
      dsimp only
      rw [Set.mem_Icc]
      have hm_sub : (m : ℤ) - 1 = ((q ^ 2 + q : ℕ) : ℤ) := by dsimp [m]; ring
      rw [← hm_sub]
      exact ⟨by omega, by omega⟩
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hEq
      change i₁ ≠ j₁ at h₁; change i₂ ≠ j₂ at h₂
      have hmod : a i₁ - a j₁ ≡ a i₂ - a j₂ [ZMOD (m : ℤ)] := hEq
      rw [← ZMod.intCast_eq_intCast_iff] at hmod
      push_cast [ha_cast i₁, ha_cast j₁, ha_cast i₂, ha_cast j₂] at hmod
      have h1_mem : (d i₁, d j₁) ∈ (D.offDiag : Set (ZMod m × ZMod m)) := by
        rw [Finset.mem_coe, Finset.mem_offDiag]
        exact ⟨hd_mem i₁, hd_mem j₁, fun h ↦ h₁ (hd_inj h)⟩
      have h2_mem : (d i₂, d j₂) ∈ (D.offDiag : Set (ZMod m × ZMod m)) := by
        rw [Finset.mem_coe, Finset.mem_offDiag]
        exact ⟨hd_mem i₂, hd_mem j₂, fun h ↦ h₂ (hd_inj h)⟩
      have hp := hD.injOn_sub_of_one h1_mem h2_mem hmod
      exact Prod.ext (hd_inj (Prod.mk.inj hp).1) (hd_inj (Prod.mk.inj hp).2)
    · intro r hr
      obtain ⟨i, j, hij, hmod⟩ := ha_cov r hr
      refine ⟨(i, j), hij, ?_⟩
      rw [Set.mem_Icc] at hr
      have hrm : 0 ≤ r ∧ r < (m : ℤ) := by
        have hm_eq : (m : ℤ) = ((q ^ 2 + q : ℕ) : ℤ) + 1 := rfl
        omega
      exact Eq.trans hmod (Int.emod_eq_of_lt hrm.1 hrm.2)
  exact ⟨a, ha_inj, ha_mem, ha_cov, hbij⟩

end SingerIntegerTuple

section SingerProductAndErratum

/-- Truncated Singer product `\{a_i + m b : 1 \le i \le q,\, b \in B\}` omitting index `0`. -/
def truncatedSingerProduct (q : ℕ) (a : Fin (q + 1) → ℤ) (B : Finset ℤ) : Finset ℤ :=
  ((Finset.univ.erase (0 : Fin (q + 1)) ×ˢ B).image fun p : Fin (q + 1) × ℤ ↦
    a p.1 + ((q ^ 2 + q + 1 : ℕ) : ℤ) * p.2)

/-- Definitional equality unfolding `truncatedSingerProduct`. -/
theorem truncatedSingerProduct_def (q : ℕ) (a : Fin (q + 1) → ℤ) (B : Finset ℤ) :
    truncatedSingerProduct q a B =
      ((Finset.univ.erase (0 : Fin (q + 1)) ×ˢ B).image fun p : Fin (q + 1) × ℤ ↦
        a p.1 + ((q ^ 2 + q + 1 : ℕ) : ℤ) * p.2) := rfl

/-- Universal refutation of the `1 ≤ i ≤ q` indexing in the Singer product: for every prime `q`,
every `v ≥ 1`, every `g ≥ 1`, every tuple `a : Fin (q + 1) → ℤ`, and every `B : Finset ℤ`,
`truncatedSingerProduct q a B` is not a `g`-difference basis for `[1, (q^2 + q + 1) * v]`. -/
theorem not_isDiffBasisFor_truncatedSingerProduct {q v g : ℕ} (hq : q.Prime) (hv : 1 ≤ v)
    (hg : 1 ≤ g) (a : Fin (q + 1) → ℤ) (B : Finset ℤ) :
    ¬ IsDiffBasisFor g (Set.Icc (1 : ℤ) (((q ^ 2 + q + 1) * v : ℕ) : ℤ))
      (truncatedSingerProduct q a B) := by
  classical
  intro hbasis
  let m : ℕ := q ^ 2 + q + 1
  have hm_pos : 0 < m := by positivity
  have : NeZero m := ⟨hm_pos.ne'⟩
  let I : Finset (Fin (q + 1)) := Finset.univ.erase (0 : Fin (q + 1))
  have hI_card : #I = q := by simp [I]
  let S : Finset (ZMod m) := I.image fun i ↦ (a i : ZMod m)
  have hS_card : #S ≤ q := (Finset.card_image_le).trans_eq hI_card
  let D : Finset (ZMod m) := S.offDiag.image fun p ↦ p.1 - p.2
  have hD_card : #D ≤ q * (q - 1) := by
    calc #D ≤ #S.offDiag := Finset.card_image_le
      _ = #S * (#S - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      _ ≤ q * (q - 1) := Nat.mul_le_mul hS_card (Nat.sub_le_sub_right hS_card 1)
  have h0D_card : #(insert (0 : ZMod m) D) ≤ q * (q - 1) + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hD_card 1)
  have hlt_m : #(insert (0 : ZMod m) D) < m := by
    have hq2 : 2 ≤ q := hq.two_le
    have h1 : q * (q - 1) + 1 < m := by
      dsimp [m]; zify [hq.pos]; nlinarith
    exact lt_of_le_of_lt h0D_card h1
  have hne_sdiff : ((Finset.univ : Finset (ZMod m)) \ insert 0 D).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ZMod.card]
    omega
  obtain ⟨z, hz⟩ := hne_sdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
  obtain ⟨hz0, hzD⟩ := hz.2
  let r : ℤ := (z.val : ℤ)
  have hz_val_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦ hz0 ((ZMod.val_eq_zero z).mp h0)
  have hr_mem : r ∈ Set.Icc (1 : ℤ) ((m * v : ℕ) : ℤ) := by
    have hz_lt : z.val < m := ZMod.val_lt z
    have hmv : m ≤ m * v := Nat.le_mul_of_pos_right m hv
    rw [Set.mem_Icc]
    exact ⟨by dsimp [r]; exact_mod_cast hz_val_pos,
      by dsimp [r]; exact_mod_cast hz_lt.le.trans hmv⟩
  have hr_pos : 0 < diffRep (truncatedSingerProduct q a B) r :=
    Nat.lt_of_lt_of_le hg ((isDiffBasisFor_iff.mp hbasis) r hr_mem)
  obtain ⟨x, hx, y, hy, hxy⟩ := (diffRep_pos_iff (truncatedSingerProduct q a B) r).mp hr_pos
  rw [truncatedSingerProduct_def, Finset.mem_image] at hx hy
  obtain ⟨⟨i₁, b₁⟩, h₁, rfl⟩ := hx
  obtain ⟨⟨i₂, b₂⟩, h₂, rfl⟩ := hy
  rw [Finset.mem_product] at h₁ h₂
  have hmod : (a i₁ : ZMod m) - (a i₂ : ZMod m) = z := by
    have hc := congrArg (Int.cast : ℤ → ZMod m) hxy
    have hm_eq : ((q ^ 2 + q + 1 : ℕ) : ℤ) = (m : ℤ) := rfl
    rw [hm_eq] at hc
    push_cast at hc
    simpa [r, ZMod.natCast_self, ZMod.natCast_zmod_val] using hc
  have hne : (a i₁ : ZMod m) ≠ (a i₂ : ZMod m) := fun heq ↦ by
    rw [heq, sub_self] at hmod
    exact hz0 hmod.symm
  have hmem_D : z ∈ D := by
    rw [← hmod]
    refine Finset.mem_image.mpr ⟨((a i₁ : ZMod m), (a i₂ : ZMod m)), ?_, rfl⟩
    rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_image_of_mem _ h₁.1, Finset.mem_image_of_mem _ h₂.1, hne⟩
  exact hzD hmem_D

/-- Explicit `q = 2, v = 1, g = 1` counterexample to the truncated `1 ≤ i ≤ q` indexing, using
a Singer tuple satisfying all conditions of Singer's lemma and an optimal `1`-difference basis
`B` for `{1}` of size `etaInt 1 1`. -/
theorem exists_singer_counterexample_truncatedSingerProduct :
    ∃ a : Fin 3 → ℤ, ∃ B : Finset ℤ,
      Function.Injective a ∧
      (∀ i : Fin 3, a i ∈ Set.Icc (1 : ℤ) 7) ∧
      (∀ r ∈ Set.Icc (1 : ℤ) 6, ∃ i j : Fin 3, i ≠ j ∧ a i - a j ≡ r [ZMOD 7]) ∧
      IsDiffBasisFor 1 (Set.Icc (1 : ℤ) 1) B ∧
      #B = etaInt 1 1 ∧
      ¬ IsDiffBasisFor 1 (Set.Icc (1 : ℤ) 7) (truncatedSingerProduct 2 a B) := by
  obtain ⟨a, ha_inj, ha_mem, ha_cov, _⟩ := exists_singer_int_tuple Nat.prime_two
  obtain ⟨B, hB, hBcard⟩ := exists_isDiffBasisFor_card_eq_etaInt 1 1
  exact ⟨a, B, ha_inj, by simpa using ha_mem, by simpa using ha_cov, hB, hBcard,
    not_isDiffBasisFor_truncatedSingerProduct Nat.prime_two le_rfl le_rfl a B⟩

/-- Repaired Singer product `\{a_i + (q^2 + q + 1) b : 0 \le i \le q,\, b \in B\}` including
all `q + 1` indices. -/
def singerProduct (q : ℕ) (a : Fin (q + 1) → ℤ) (B : Finset ℤ) : Finset ℤ :=
  ((Finset.univ ×ˢ B).image fun p : Fin (q + 1) × ℤ ↦
    a p.1 + ((q ^ 2 + q + 1 : ℕ) : ℤ) * p.2)

/-- Definitional equality unfolding `singerProduct`. -/
theorem singerProduct_def (q : ℕ) (a : Fin (q + 1) → ℤ) (B : Finset ℤ) :
    singerProduct q a B = ((Finset.univ ×ˢ B).image fun p : Fin (q + 1) × ℤ ↦
      a p.1 + ((q ^ 2 + q + 1 : ℕ) : ℤ) * p.2) := rfl

/-- Membership characterization for `singerProduct`. -/
theorem mem_singerProduct_iff {q : ℕ} {a : Fin (q + 1) → ℤ} {B : Finset ℤ} {z : ℤ} :
    z ∈ singerProduct q a B ↔
      ∃ i : Fin (q + 1), ∃ b ∈ B, a i + ((q ^ 2 + q + 1 : ℕ) : ℤ) * b = z := by
  simp only [singerProduct_def, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists]

/-- Unconditional cardinality upper bound `#(singerProduct q a B) ≤ (q + 1) * #B`. -/
theorem card_singerProduct_le (q : ℕ) (a : Fin (q + 1) → ℤ) (B : Finset ℤ) :
    #(singerProduct q a B) ≤ (q + 1) * #B := by
  rw [singerProduct_def]
  exact Finset.card_image_le.trans_eq
    (by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin])

/-- Exact cardinality `#(singerProduct q a B) = (q + 1) * #B` when `a` is injective with values
in `{1, ..., q^2 + q + 1}`. -/
theorem card_singerProduct {q : ℕ} {a : Fin (q + 1) → ℤ} (ha_inj : Function.Injective a)
    (ha_mem : ∀ i : Fin (q + 1), a i ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q + 1 : ℕ) : ℤ))
    (B : Finset ℤ) :
    #(singerProduct q a B) = (q + 1) * #B := by
  let m : ℕ := q ^ 2 + q + 1
  have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
  have hinj : Function.Injective fun p : Fin (q + 1) × ℤ ↦ a p.1 + (m : ℤ) * p.2 := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq
    have hi₁ := Set.mem_Icc.mp (ha_mem i₁)
    have hi₂ := Set.mem_Icc.mp (ha_mem i₂)
    have hdiff : a i₁ - a i₂ = (m : ℤ) * (b₂ - b₁) := by linear_combination hEq
    have hb_eq : b₁ = b₂ := by
      by_contra hne
      have hlt : b₂ - b₁ ≤ -1 ∨ 1 ≤ b₂ - b₁ := by omega
      rcases hlt with hneg | hpos
      · have h1 : (m : ℤ) * (b₂ - b₁) ≤ -(m : ℤ) := by nlinarith
        omega
      · have h1 : (m : ℤ) ≤ (m : ℤ) * (b₂ - b₁) := by nlinarith
        omega
    subst hb_eq
    rw [sub_self, mul_zero] at hdiff
    exact Prod.ext (ha_inj (sub_eq_zero.mp hdiff)) rfl
  rw [singerProduct_def, Finset.card_image_of_injective _ hinj, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]

private lemma singer_tuple_eq_or_sub_eq {q : ℕ} {a : Fin (q + 1) → ℤ}
    (ha_mem : ∀ i : Fin (q + 1), a i ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q + 1 : ℕ) : ℤ))
    (ha_cov : ∀ r ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ),
      ∃ i j : Fin (q + 1), i ≠ j ∧ a i - a j ≡ r [ZMOD ((q ^ 2 + q + 1 : ℕ) : ℤ)])
    {r : ℤ} (hr1 : 1 ≤ r) (hrm : r < ((q ^ 2 + q + 1 : ℕ) : ℤ)) :
    ∃ h l : Fin (q + 1), a h - a l = r ∨ a h - a l = r - ((q ^ 2 + q + 1 : ℕ) : ℤ) := by
  let m : ℕ := q ^ 2 + q + 1
  have hr_mem : r ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ) := by
    rw [Set.mem_Icc]
    have hm_eq : (m : ℤ) = ((q ^ 2 + q : ℕ) : ℤ) + 1 := rfl
    omega
  obtain ⟨h, l, _, hmod⟩ := ha_cov r hr_mem
  have hh := Set.mem_Icc.mp (ha_mem h)
  have hl := Set.mem_Icc.mp (ha_mem l)
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
  have hdiff_lo : -((m : ℤ) - 1) ≤ a h - a l := by omega
  have hdiff_hi : a h - a l ≤ (m : ℤ) - 1 := by omega
  have ht_bounds : -1 ≤ t ∧ t ≤ 0 := by
    constructor
    · by_contra hlt; have ht2 : t ≤ -2 := by omega
      have hmul : (m : ℤ) * t ≤ -2 * (m : ℤ) := by nlinarith
      linarith
    · by_contra hgt; have ht1 : 1 ≤ t := by omega
      have hmul : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
      linarith
  rcases eq_or_lt_of_le ht_bounds.2 with ht0 | ht_neg
  · rw [ht0, mul_zero] at ht
    exact ⟨h, l, Or.inl (by omega)⟩
  · have ht_eq : t = -1 := by omega
    rw [ht_eq, mul_neg_one] at ht
    exact ⟨h, l, Or.inr (by omega)⟩

/-- Repaired Singer product lemma: if `a` takes values in `{1, ..., q^2 + q + 1}` and covers all
residues `1, ..., q^2 + q` modulo `q^2 + q + 1`, and `B` is a `g`-difference basis for `[1, v]`
with `v ≥ 1`, then `singerProduct q a B` is a `g`-difference basis for `[1, (q^2 + q + 1) * v]`. -/
theorem isDiffBasisFor_singerProduct {q v g : ℕ} (hv : 1 ≤ v)
    {a : Fin (q + 1) → ℤ}
    (ha_mem : ∀ i : Fin (q + 1), a i ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q + 1 : ℕ) : ℤ))
    (ha_cov : ∀ r ∈ Set.Icc (1 : ℤ) ((q ^ 2 + q : ℕ) : ℤ),
      ∃ i j : Fin (q + 1), i ≠ j ∧ a i - a j ≡ r [ZMOD ((q ^ 2 + q + 1 : ℕ) : ℤ)])
    {B : Finset ℤ} (hB : IsDiffBasisFor g (Set.Icc (1 : ℤ) v) B) :
    IsDiffBasisFor g (Set.Icc (1 : ℤ) (((q ^ 2 + q + 1) * v : ℕ) : ℤ))
      (singerProduct q a B) := by
  classical
  let m : ℕ := q ^ 2 + q + 1
  have hm_pos : 0 < m := by positivity
  have hm_ne : (m : ℤ) ≠ 0 := by positivity
  let F := singerProduct q a B
  have diff_ge_of_eq : ∀ s : ℤ, ∀ h l : Fin (q + 1), ∀ t : ℤ,
      t ∈ Set.Icc (1 : ℤ) v → s = (a h - a l) + (m : ℤ) * t → g ≤ diffRep F s := by
    intro s h l t ht hs
    have hgt : g ≤ diffRep B t := (isDiffBasisFor_iff.mp hB) t ht
    rw [diffRep_eq_card_filter] at hgt ⊢
    refine hgt.trans (Finset.card_le_card_of_injOn
      (fun p : ℤ × ℤ ↦ (a h + (m : ℤ) * p.1, a l + (m : ℤ) * p.2)) ?_ ?_)
    · rintro ⟨b₁, b₂⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨mem_singerProduct_iff.mpr ⟨h, b₁, hp.1.1, rfl⟩,
        mem_singerProduct_iff.mpr ⟨l, b₂, hp.1.2, rfl⟩⟩, ?_⟩
      linear_combination -hs + (m : ℤ) * hp.2
    · rintro ⟨b₁, b₂⟩ _ ⟨b₁', b₂'⟩ _ hEq
      have h1 : (m : ℤ) * b₁ = (m : ℤ) * b₁' := by linarith [(Prod.mk.inj hEq).1]
      have h2 : (m : ℤ) * b₂ = (m : ℤ) * b₂' := by linarith [(Prod.mk.inj hEq).2]
      exact Prod.ext (mul_left_cancel₀ hm_ne h1) (mul_left_cancel₀ hm_ne h2)
  rw [isDiffBasisFor_iff]
  intro s hs
  rw [Set.mem_Icc] at hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · exact diff_ge_of_eq ((m * v : ℕ) : ℤ) 0 0 v ⟨Int.ofNat_le.mpr hv, le_rfl⟩
      (by push_cast; ring)
  · lift s to ℕ using (by omega)
    have hs_lt_nat : s < m * v := by exact_mod_cast hs_lt
    let k : ℕ := s / m
    let r : ℕ := s % m
    have hdiv : s = k * m + r := by simpa [Nat.mul_comm] using (Nat.div_add_mod s m).symm
    have hr_lt : r < m := Nat.mod_lt s hm_pos
    have hk_lt : k < v := Nat.div_lt_of_lt_mul hs_lt_nat
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hk_pos : 1 ≤ k := by
        refine Nat.pos_of_ne_zero fun hk0 ↦ ?_
        rw [hk0, hr0, zero_mul, add_zero] at hdiv
        omega
      exact diff_ge_of_eq (s : ℤ) 0 0 k
        ⟨by exact_mod_cast hk_pos, by exact_mod_cast hk_lt.le⟩
        (by
          rw [sub_self, zero_add]
          exact_mod_cast (show s = m * k by rw [hr0, add_zero, mul_comm] at hdiv; exact hdiv))
    · obtain ⟨h, l, hhl⟩ := singer_tuple_eq_or_sub_eq ha_mem ha_cov
        (by exact_mod_cast hr_pos : (1 : ℤ) ≤ r) (by exact_mod_cast hr_lt : (r : ℤ) < m)
      rcases hhl with hsub | hsub
      · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · have hs_eq_r : (s : ℤ) = (r : ℤ) := by
            exact_mod_cast (show s = r by rw [hk0, zero_mul, zero_add] at hdiv; exact hdiv)
          have hgB : g ≤ #B := card_ge_of_isDiffBasisFor_Icc hv hB
          rw [diffRep_eq_card_filter]
          refine hgB.trans (Finset.card_le_card_of_injOn
            (fun b : ℤ ↦ (a h + (m : ℤ) * b, a l + (m : ℤ) * b)) ?_ ?_)
          · intro b hb
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨mem_singerProduct_iff.mpr ⟨h, b, hb, rfl⟩,
              mem_singerProduct_iff.mpr ⟨l, b, hb, rfl⟩⟩, ?_⟩
            linear_combination hsub - hs_eq_r
          · intro b₁ _ b₂ _ hEq
            have h1 : (m : ℤ) * b₁ = (m : ℤ) * b₂ := by linarith [(Prod.mk.inj hEq).1]
            exact mul_left_cancel₀ hm_ne h1
        · exact diff_ge_of_eq (s : ℤ) h l k
            ⟨by exact_mod_cast hk_pos, by exact_mod_cast hk_lt.le⟩
            (by
              have hs_z : (s : ℤ) = (k : ℤ) * (m : ℤ) + (r : ℤ) := by exact_mod_cast hdiv
              linarith)
      · exact diff_ge_of_eq (s : ℤ) h l (k + 1 : ℕ)
          ⟨by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k), by exact_mod_cast hk_lt⟩
          (by
            have hs_z : (s : ℤ) = (k : ℤ) * (m : ℤ) + (r : ℤ) := by exact_mod_cast hdiv
            push_cast; linarith)

end SingerProductAndErratum

section CorollaryAndConditions

/-- Prime product upper bound `etaInt g n ≤ (q + 1) * etaInt g v` whenever `q` is prime,
`1 ≤ v`, and `n ≤ (q^2 + q + 1) * v`. -/
theorem etaInt_le_add_one_mul_etaInt_of_le {q v : ℕ} (hq : q.Prime) (hv : 1 ≤ v) (g : ℕ)
    {n : ℕ} (hn : n ≤ (q ^ 2 + q + 1) * v) :
    etaInt g n ≤ (q + 1) * etaInt g v := by
  obtain ⟨a, ha_inj, ha_mem, ha_cov, _⟩ := exists_singer_int_tuple hq
  obtain ⟨B, hB, hBcard⟩ := exists_isDiffBasisFor_card_eq_etaInt g v
  have hF := isDiffBasisFor_singerProduct hv ha_mem ha_cov hB
  calc etaInt g n ≤ etaInt g ((q ^ 2 + q + 1) * v) := etaInt_mono_right g hn
    _ ≤ #(singerProduct q a B) := etaInt_le_card_of_isDiffBasisFor hF
    _ = (q + 1) * #B := card_singerProduct ha_inj ha_mem B
    _ = (q + 1) * etaInt g v := by rw [hBcard]

/-- Prime product upper bound `etaInt g n ≤ (q + 1) * etaInt g v` whenever `q` is prime,
`1 ≤ v`, and `Real.sqrt (n / v) ≤ q`. -/
theorem etaInt_le_add_one_mul_etaInt {q v : ℕ} (hq : q.Prime) (hv : 1 ≤ v) (g n : ℕ)
    (hsqrt : Real.sqrt ((n : ℝ) / (v : ℝ)) ≤ (q : ℝ)) :
    etaInt g n ≤ (q + 1) * etaInt g v := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hdiv_nonneg : 0 ≤ (n : ℝ) / (v : ℝ) := div_nonneg (Nat.cast_nonneg n) hv_pos.le
  have hsq : (n : ℝ) / (v : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt hdiv_nonneg] at hpow
  have hnv : (n : ℝ) ≤ (q : ℝ) ^ 2 * (v : ℝ) := (div_le_iff₀ hv_pos).mp hsq
  have hn_nat : n ≤ (q ^ 2 + q + 1) * v := by
    have h1 : n ≤ q ^ 2 * v := by exact_mod_cast hnv
    exact h1.trans (Nat.mul_le_mul_right v (by omega))
  exact etaInt_le_add_one_mul_etaInt_of_le hq hv g hn_nat

/-- For any `δ > 0` and `1 ≤ g`, there exists `v ≥ 1` with
`etaIntRatio g v < liminf + δ / (10 g)`. -/
theorem exists_v_etaIntRatio_lt_liminf_add {g : ℕ} (hg : 1 ≤ g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ, 1 ≤ v ∧
      etaIntRatio g v < Filter.liminf (etaIntRatio g) Filter.atTop + δ / (10 * (g : ℝ)) := by
  have hlt : Filter.liminf (etaIntRatio g) Filter.atTop <
      Filter.liminf (etaIntRatio g) Filter.atTop + δ / (10 * (g : ℝ)) := by
    have hpos : 0 < δ / (10 * (g : ℝ)) := by positivity
    linarith
  have hfreq := Filter.frequently_lt_of_liminf_lt (isCoboundedUnder_ge_etaIntRatio g) hlt
  exact Filter.frequently_atTop.mp hfreq 1

/-- Simultaneous realization of Conditions 1 and 2 and the multiplicative prime bound
`etaInt g n ≤ q_n * etaInt g v` for all `n > N₀`, using two distinct primes `p_n < q_n` in
`[Real.sqrt (n / v), (1 + δ / (10 g)) * Real.sqrt (n / v)]`. -/
theorem exists_N0_cond1_cond2_and_etaInt_le_mul {g v : ℕ} (hg : 1 ≤ g) (hv : 1 ≤ v) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n →
      (etaInt g v : ℝ) / Real.sqrt (n : ℝ) < δ / (10 * (g : ℝ)) ∧
      ∃ q_n : ℕ, q_n.Prime ∧
        Real.sqrt ((n : ℝ) / (v : ℝ)) ≤ (q_n : ℝ) ∧
        (q_n : ℝ) ≤ (1 + δ / (10 * (g : ℝ))) * Real.sqrt ((n : ℝ) / (v : ℝ)) ∧
        etaInt g n ≤ q_n * etaInt g v := by
  let ε : ℝ := δ / (10 * (g : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨X₀, _, hex_primes⟩ := eventually_exists_two_primes_in_Icc_mul hε
  let N₁ : ℕ := ⌈((etaInt g v : ℝ) / ε) ^ 2⌉₊
  let N₂ : ℕ := ⌈X₀ ^ 2 * (v : ℝ)⌉₊
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hcond1 : (etaInt g v : ℝ) / Real.sqrt (n : ℝ) < ε := by
    have hceil : ((etaInt g v : ℝ) / ε) ^ 2 ≤ (N₁ : ℝ) := Nat.le_ceil _
    have hn_gt : ((etaInt g v : ℝ) / ε) ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt hceil (by exact_mod_cast hn1)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hn1)
    have hdiv_lt : (etaInt g v : ℝ) / ε < Real.sqrt (n : ℝ) :=
      (Real.lt_sqrt (by positivity)).mpr hn_gt
    exact (div_lt_iff₀ hsqrt_pos).mpr ((div_lt_iff₀' hε).mp hdiv_lt)
  have hX_ge : X₀ ≤ Real.sqrt ((n : ℝ) / (v : ℝ)) := by
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hceil : X₀ ^ 2 * (v : ℝ) ≤ (N₂ : ℝ) := Nat.le_ceil _
    have hn_gt : X₀ ^ 2 * (v : ℝ) ≤ (n : ℝ) := hceil.trans (by exact_mod_cast hn2.le)
    have hsq : X₀ ^ 2 ≤ (n : ℝ) / (v : ℝ) := (le_div_iff₀ hv_pos).mpr hn_gt
    exact (Real.le_sqrt_of_sq_le hsq)
  obtain ⟨p, q_n, hp, hq, hXp, hpq, hq_hi⟩ := hex_primes (Real.sqrt ((n : ℝ) / (v : ℝ))) hX_ge
  have hbound : etaInt g n ≤ q_n * etaInt g v := by
    have h1 := etaInt_le_add_one_mul_etaInt hp hv g n hXp
    exact h1.trans (Nat.mul_le_mul_right _ hpq)
  exact ⟨hcond1, q_n, hq, le_trans hXp (by exact_mod_cast hpq.le), hq_hi, hbound⟩

end CorollaryAndConditions

section Theorem1AndWitnesses

/-- Kravitz's limit $\lim_{n \to \infty} \eta_g(n)/\sqrt{n}$ defined via `limUnder`. -/
noncomputable def kravitzLimit (g : ℕ) : ℝ := limUnder Filter.atTop (etaIntRatio g)

/-- Definitional equality unfolding `kravitzLimit`. -/
theorem kravitzLimit_def (g : ℕ) :
    kravitzLimit g = limUnder Filter.atTop (etaIntRatio g) := rfl

/-- Equality `liminf (etaIntRatio g) atTop = limsup (etaIntRatio g) atTop` for all `g : ℕ`. -/
theorem liminf_etaIntRatio_eq_limsup (g : ℕ) :
    Filter.liminf (etaIntRatio g) Filter.atTop = Filter.limsup (etaIntRatio g) Filter.atTop := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have h0 : etaIntRatio 0 = fun _ ↦ (0 : ℝ) := funext etaIntRatio_zero_left
    rw [h0, Filter.liminf_const, Filter.limsup_const]
  refine le_antisymm (liminf_etaIntRatio_le_limsup g) ?_
  by_contra! hlt
  set L : ℝ := Filter.liminf (etaIntRatio g) Filter.atTop
  set U : ℝ := Filter.limsup (etaIntRatio g) Filter.atTop
  set δ : ℝ := (U - L) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbounds := sqrt_two_mul_le_liminf_and_limsup_le_four_mul g
  have hL_pos : 0 < L := liminf_etaIntRatio_pos hg
  have hL_le : L ≤ 4 * (g : ℝ) := hbounds.2.1.trans hbounds.2.2
  have hU_le : U ≤ 4 * (g : ℝ) := hbounds.2.2
  have hδ_le : δ ≤ 4 * (g : ℝ) := by dsimp [δ]; linarith
  obtain ⟨v, hv, hv_lt⟩ := exists_v_etaIntRatio_lt_liminf_add hg hδ
  obtain ⟨N₀, hN₀⟩ := exists_N0_cond1_cond2_and_etaInt_le_mul hg hv hδ
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop, etaIntRatio g n ≤ L + δ := by
    filter_upwards [Filter.eventually_gt_atTop N₀, Filter.eventually_ge_atTop 1] with n hn hn1
    obtain ⟨_, q_n, _, _, hq_hi, hη_le⟩ := hN₀ n hn
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsqrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_v : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
    have hfac_pos : 0 ≤ 1 + δ / (10 * (g : ℝ)) := by positivity
    have h1 : etaIntRatio g n ≤ (q_n : ℝ) * (etaInt g v : ℝ) / Real.sqrt (n : ℝ) := by
      rw [etaIntRatio_def]
      refine div_le_div_of_nonneg_right ?_ hsqrt_n.le
      exact_mod_cast hη_le
    have h2 : (q_n : ℝ) * (etaInt g v : ℝ) / Real.sqrt (n : ℝ) ≤
        (1 + δ / (10 * (g : ℝ))) * etaIntRatio g v := by
      have hsqrt_div : Real.sqrt ((n : ℝ) / (v : ℝ)) / Real.sqrt (n : ℝ) =
          1 / Real.sqrt (v : ℝ) := by
        rw [Real.sqrt_div hn_pos.le, div_div, mul_comm (Real.sqrt (v : ℝ)), ← div_div,
          div_self hsqrt_n.ne']
      calc (q_n : ℝ) * (etaInt g v : ℝ) / Real.sqrt (n : ℝ)
          ≤ ((1 + δ / (10 * (g : ℝ))) * Real.sqrt ((n : ℝ) / (v : ℝ))) * (etaInt g v : ℝ) /
              Real.sqrt (n : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hq_hi (Nat.cast_nonneg _)) hsqrt_n.le
        _ = (1 + δ / (10 * (g : ℝ))) * ((etaInt g v : ℝ) *
              (Real.sqrt ((n : ℝ) / (v : ℝ)) / Real.sqrt (n : ℝ))) := by ring
        _ = (1 + δ / (10 * (g : ℝ))) * etaIntRatio g v := by
            rw [hsqrt_div, etaIntRatio_def]; ring
    have h3 : (1 + δ / (10 * (g : ℝ))) * etaIntRatio g v ≤
        (1 + δ / (10 * (g : ℝ))) * (L + δ / (10 * (g : ℝ))) :=
      mul_le_mul_of_nonneg_left hv_lt.le hfac_pos
    have h4 : (1 + δ / (10 * (g : ℝ))) * (L + δ / (10 * (g : ℝ))) =
        L + δ * (L / (10 * (g : ℝ)) + 1 / (10 * (g : ℝ)) + δ / (10 * (g : ℝ)) ^ 2) := by
      field_simp [hg_pos.ne']
      ring
    have hcoeff1 : L / (10 * (g : ℝ)) ≤ 4 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcoeff2 : 1 / (10 * (g : ℝ)) ≤ 1 / 10 := by
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hcoeff3 : δ / (10 * (g : ℝ)) ^ 2 ≤ 4 / 100 := by
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      have hsq : (g : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hcoeff_lt : L / (10 * (g : ℝ)) + 1 / (10 * (g : ℝ)) + δ / (10 * (g : ℝ)) ^ 2 ≤ 1 := by
      linarith
    have h5 : L + δ * (L / (10 * (g : ℝ)) + 1 / (10 * (g : ℝ)) + δ / (10 * (g : ℝ)) ^ 2) ≤
        L + δ * 1 := by
      linarith [mul_le_mul_of_nonneg_left hcoeff_lt hδ.le]
    linarith
  have hU_le_Lδ : U ≤ L + δ :=
    Filter.limsup_le_of_le (isCoboundedUnder_le_etaIntRatio g) hev_le
  dsimp [δ] at hU_le_Lδ
  linarith

/-- Convergence of `etaIntRatio g` to `kravitzLimit g` along `Filter.atTop`. -/
theorem tendsto_etaIntRatio_kravitzLimit (g : ℕ) :
    Filter.Tendsto (etaIntRatio g) Filter.atTop (nhds (kravitzLimit g)) := by
  have htend : Filter.Tendsto (etaIntRatio g) Filter.atTop
      (nhds (Filter.liminf (etaIntRatio g) Filter.atTop)) :=
    tendsto_of_le_liminf_of_limsup_le le_rfl (liminf_etaIntRatio_eq_limsup g).ge
      (isBoundedUnder_le_etaIntRatio g) (isBoundedUnder_ge_etaIntRatio g)
  rwa [kravitzLimit_def, htend.limUnder_eq]

/-- Lower bound `Real.sqrt (2 * g) ≤ kravitzLimit g`. -/
theorem sqrt_two_mul_le_kravitzLimit (g : ℕ) :
    Real.sqrt (2 * (g : ℝ)) ≤ kravitzLimit g := by
  have htend := tendsto_etaIntRatio_kravitzLimit g
  have hlim : Filter.liminf (etaIntRatio g) Filter.atTop = kravitzLimit g := htend.liminf_eq
  rw [← hlim]
  exact sqrt_two_mul_le_liminf_etaIntRatio g

/-- Upper bound `kravitzLimit g ≤ 4 * g`. -/
theorem kravitzLimit_le_four_mul (g : ℕ) :
    kravitzLimit g ≤ 4 * (g : ℝ) := by
  have htend := tendsto_etaIntRatio_kravitzLimit g
  have hlim : Filter.limsup (etaIntRatio g) Filter.atTop = kravitzLimit g := htend.limsup_eq
  rw [← hlim]
  exact limsup_etaIntRatio_le_four_mul g

/-- Positivity of `kravitzLimit g` for every positive integer `g`. -/
theorem kravitzLimit_pos {g : ℕ} (hg : 1 ≤ g) : 0 < kravitzLimit g := by
  have hg0 : (0 : ℝ) < 2 * (g : ℝ) := by positivity
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hg0) (sqrt_two_mul_le_kravitzLimit g)

/-- **Kravitz's conjecture**: for every positive integer `g`, the limit
$\lim_{n \to \infty} \eta_g(n) / \sqrt{n}$ exists and is a positive real number. -/
theorem tendsto_etaInt_div_sqrt {g : ℕ} (hg : 1 ≤ g) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ ↦ (etaInt g n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds c) :=
  ⟨kravitzLimit g, kravitzLimit_pos hg, tendsto_etaIntRatio_kravitzLimit g⟩

/-- Concrete intended-domain evaluation: `etaInt 1 1 = 2` (realized by `{0, 1}`). -/
theorem etaInt_one_one : etaInt 1 1 = 2 := by
  have hlo : 2 ≤ etaInt 1 1 := add_one_le_etaInt le_rfl le_rfl
  have hB : IsDiffBasisFor 1 (Set.Icc (1 : ℤ) 1) ({0, 1} : Finset ℤ) := by
    rw [isDiffBasisFor_iff]
    intro x hx
    rw [Set.mem_Icc] at hx
    have hx1 : x = 1 := by omega
    subst hx1
    rw [Nat.succ_le_iff, diffRep_pos_iff]
    exact ⟨1, by simp, 0, by simp, by norm_num⟩
  have hhi : etaInt 1 1 ≤ #({0, 1} : Finset ℤ) := etaInt_le_card_of_isDiffBasisFor hB
  have hcard : #({0, 1} : Finset ℤ) = 2 := by decide
  omega

/-- Concrete intended-domain evaluation: `etaInt 2 1 = 3` (realized by `{0, 1, 2}`). -/
theorem etaInt_two_one : etaInt 2 1 = 3 := by
  have hlo : 3 ≤ etaInt 2 1 := add_one_le_etaInt (by omega) le_rfl
  have hB : IsDiffBasisFor 2 (Set.Icc (1 : ℤ) 1) ({0, 1, 2} : Finset ℤ) := by
    rw [isDiffBasisFor_iff]
    intro x hx
    rw [Set.mem_Icc] at hx
    have hx1 : x = 1 := by omega
    subst hx1
    rw [diffRep_eq_card_filter]
    have hsub : ({(1, 0), (2, 1)} : Finset (ℤ × ℤ)) ⊆
        (({0, 1, 2} : Finset ℤ) ×ˢ ({0, 1, 2} : Finset ℤ)).filter fun p ↦ p.1 - p.2 = 1 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    have h2 : #({(1, 0), (2, 1)} : Finset (ℤ × ℤ)) = 2 := by decide
    exact h2 ▸ Finset.card_le_card hsub
  have hhi : etaInt 2 1 ≤ #({0, 1, 2} : Finset ℤ) := etaInt_le_card_of_isDiffBasisFor hB
  have hcard : #({0, 1, 2} : Finset ℤ) = 3 := by decide
  omega

/-- Concrete intended-domain evaluation: `etaInt 1 3 = 3` (realized by `{0, 1, 3}`). -/
theorem etaInt_one_three : etaInt 1 3 = 3 := by
  have hlo : 3 ≤ etaInt 1 3 := by
    have hsq := two_mul_le_etaInt_mul_pred 1 3
    by_contra hlt
    have hle2 : etaInt 1 3 ≤ 2 := by omega
    have hmul := Nat.mul_le_mul hle2 (Nat.sub_le_sub_right hle2 1)
    omega
  have hB : IsDiffBasisFor 1 (Set.Icc (1 : ℤ) 3) ({0, 1, 3} : Finset ℤ) := by
    rw [isDiffBasisFor_iff]
    intro x hx
    rw [Set.mem_Icc] at hx
    rw [Nat.succ_le_iff, diffRep_pos_iff]
    have hx_cases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx_cases with rfl | rfl | rfl
    · exact ⟨1, by simp, 0, by simp, by norm_num⟩
    · exact ⟨3, by simp, 1, by simp, by norm_num⟩
    · exact ⟨3, by simp, 0, by simp, by norm_num⟩
  have hhi : etaInt 1 3 ≤ #({0, 1, 3} : Finset ℤ) := etaInt_le_card_of_isDiffBasisFor hB
  have hcard : #({0, 1, 3} : Finset ℤ) = 3 := by decide
  omega

end Theorem1AndWitnesses

end Papers.arxiv_2501_11736
