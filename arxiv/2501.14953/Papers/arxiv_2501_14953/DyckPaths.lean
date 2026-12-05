module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dyck Walk Decomposition, Binomial Weights, and Generating Functions

Combinatorial decomposition of Dyck words into elementary excursions and axis contacts, explicit
Figure 1 witness, binomial weight positivity and inverses, convergent generating functions for
excursions, ensembles, and contacts, and Bernoulli bridge identities.

## Main declarations

1. **Excursion/contact enumeration & Figure 1**: `dyckNumExcursions`, `dyckNumContacts`,
   `card_elementaryExcursions`, `card_dyckWord_semilength_excursions`, `fig1DyckWord`,
   `fig1DyckWord_props`.
2. **Binomial weights & inverses (Eqs. (39)--(44))**: `dyckExcursionWeight_eq_centralBinom`,
   `dyckExcursionWeight_eq_binomial`, `binomialWeight_pos`, `hasSum_binomialWeight`,
   `binomialGenFun_left_inv`, `binomialGenFun_right_inv`, `dyckExcursionGenFun_left_inv`,
   `dyckExcursionGenFun_right_inv`, `dyckExcursionGenFun_quad`, `dyckExcursionGenFun_mul_one_sub`.
3. **Generating-function series (Eqs. (37)--(38), (43))**: `hasSum_dyckExcursionGenFun`,
   `hasSum_dyck_pow`, `summable_dyckEnsemble_norm`, `hasSum_dyckExcursionEnsembleGenFun`,
   `hasSum_dyckContactGenFun`, `asepConvRadius_neg_quarter`, `asepConvRadius_I_div_four`.
4. **Bernoulli bridges (Eqs. (53)--(54))**: `bernoulliBridgeGenFun_eq_two_mul`,
   `probBridgeGenFun_four_mul`, `hasSum_bernoulliBridgeWeight`, `probBridgeWeight_eq`,
   `hasSum_probBridgeWeight`, `canonicalPartition_bernoulliBridge_eq`,
   `fixedParticlePartition_bernoulliBridge_eq`, `bernoulliBridgeEnsembleGenFun_eq`,
   `hasSum_bernoulliBridgeEnsembleGenFun`.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 5,
  Equations (37)--(44), (53)--(54), and Figure `fig1` (lines 344--443, 532--549).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators

/-! ### Combinatorial Dyck Walk Decomposition by Excursions and Contacts -/

/-- Number of elementary excursions above the horizontal axis in a Dyck word `p`: `0` for `0`,
and `1 + dyckNumExcursions p.outsidePart` for `p ≠ 0`. -/
def dyckNumExcursions (p : DyckWord) : ℕ :=
  if hp : p = 0 then 0 else 1 + dyckNumExcursions p.outsidePart
termination_by p.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt hp

@[simp] theorem dyckNumExcursions_zero : dyckNumExcursions 0 = 0 := by rw [dyckNumExcursions]; simp

theorem dyckNumExcursions_of_ne_zero {p : DyckWord} (hp : p ≠ 0) :
    dyckNumExcursions p = 1 + dyckNumExcursions p.outsidePart := by
  rw [dyckNumExcursions, dite_eq_right_iff.mpr (fun h ↦ absurd h hp)]

@[simp] theorem dyckNumExcursions_nest_add (q r : DyckWord) :
    dyckNumExcursions (q.nest + r) = 1 + dyckNumExcursions r := by
  have hne : q.nest + r ≠ 0 := fun h0 ↦ by
    have hs := congrArg DyckWord.semilength h0; simp at hs
  rw [dyckNumExcursions_of_ne_zero hne, DyckWord.outsidePart_add DyckWord.nest_ne_zero,
    DyckWord.outsidePart_nest, zero_add]

@[simp] theorem dyckNumExcursions_nest (q : DyckWord) : dyckNumExcursions q.nest = 1 := by
  simpa using dyckNumExcursions_nest_add q 0

/-- Number of contacts of a Dyck word `p` with the horizontal axis (`dyckNumExcursions p + 1`). -/
def dyckNumContacts (p : DyckWord) : ℕ := dyckNumExcursions p + 1

@[simp] theorem dyckNumContacts_apply (p : DyckWord) :
    dyckNumContacts p = dyckNumExcursions p + 1 := by rfl

private theorem dyckNumExcursions_eq_zero_iff (p : DyckWord) :
    dyckNumExcursions p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dyckNumExcursions_zero⟩
  by_contra hp; rw [dyckNumExcursions_of_ne_zero hp] at h; omega

/-- A Dyck word has a single excursion if and only if it is the nesting `q.nest` of a Dyck
word `q`. -/
theorem dyckNumExcursions_eq_one_iff_exists_nest (p : DyckWord) :
    dyckNumExcursions p = 1 ↔ ∃ q : DyckWord, p = q.nest := by
  refine ⟨fun h ↦ ?_, by rintro ⟨q, rfl⟩; exact dyckNumExcursions_nest q⟩
  have hp : p ≠ 0 := by rintro rfl; simp at h
  rw [dyckNumExcursions_of_ne_zero hp] at h
  have hout : p.outsidePart = 0 := (dyckNumExcursions_eq_zero_iff p.outsidePart).mp (by omega)
  have hdecomp := DyckWord.nest_insidePart_add_outsidePart hp
  rw [hout, add_zero] at hdecomp; exact ⟨p.insidePart, hdecomp.symm⟩

/-- Finiteness of elementary Dyck excursions of semilength `s`. -/
noncomputable scoped instance instFintypeElementaryExcursion (s : ℕ) :
    Fintype {p : DyckWord // p.semilength = s ∧ dyckNumExcursions p = 1} := by
  classical
  exact Fintype.ofEquiv {p : {p : DyckWord // p.semilength = s} // dyckNumExcursions p.1 = 1}
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : DyckWord ↦ p.semilength = s) (fun p : DyckWord ↦ dyckNumExcursions p = 1))

private def elementaryExcursionEquiv (n : ℕ) :
    {q : DyckWord // q.semilength = n} ≃
      {p : DyckWord // p.semilength = n + 1 ∧ dyckNumExcursions p = 1} where
  toFun q := ⟨q.1.nest, by simp [q.2], dyckNumExcursions_nest q.1⟩
  invFun p := ⟨p.1.insidePart, by
    obtain ⟨q, hq⟩ := (dyckNumExcursions_eq_one_iff_exists_nest p.1).mp p.2.2
    have hp := p.2.1; rw [hq, DyckWord.semilength_nest] at hp
    rw [hq, DyckWord.insidePart_nest]; omega⟩
  left_inv _ := Subtype.ext DyckWord.insidePart_nest
  right_inv p := by
    obtain ⟨q, hq⟩ := (dyckNumExcursions_eq_one_iff_exists_nest p.1).mp p.2.2
    exact Subtype.ext (by simp [hq])

/-- The number of elementary Dyck excursions of semilength `s` (`2s` steps) equals
`dyckExcursionWeight s`. -/
theorem card_elementaryExcursions (s : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = s ∧ dyckNumExcursions p = 1} =
      dyckExcursionWeight s := by
  cases s with
  | zero =>
    rw [dyckExcursionWeight_zero, Fintype.card_eq_zero_iff]
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨q, hq⟩ := (dyckNumExcursions_eq_one_iff_exists_nest p.1).mp p.2.2
    have hp := p.2.1; rw [hq, DyckWord.semilength_nest] at hp; omega
  | succ n =>
    rw [dyckExcursionWeight_succ, ← Fintype.card_congr (elementaryExcursionEquiv n),
      DyckWord.card_dyckWord_semilength_eq_catalan]

private theorem dyckNumExcursions_le_semilength :
    ∀ (N : ℕ) (p : DyckWord), dyckNumExcursions p = N → N ≤ p.semilength
  | 0, _, _ => Nat.zero_le _
  | N + 1, p, h => by
    have hp : p ≠ 0 := by rintro rfl; simp at h
    rw [dyckNumExcursions_of_ne_zero hp] at h
    have ih := dyckNumExcursions_le_semilength N p.outsidePart (by omega)
    have h1 := congrArg DyckWord.semilength (DyckWord.nest_insidePart_add_outsidePart hp)
    simp only [DyckWord.semilength_add, DyckWord.semilength_nest] at h1; omega

private def excursionSplitEquiv (S N s : ℕ) (hs : s ∈ Finset.Icc 1 (S - N)) :
    {p : {p : DyckWord // p.semilength = S} //
        dyckNumExcursions p.1 = N + 1 ∧ p.1.insidePart.nest.semilength = s} ≃
      {q : DyckWord // q.semilength = s ∧ dyckNumExcursions q = 1} ×
        {r : {r : DyckWord // r.semilength = S - s} // dyckNumExcursions r.1 = N} where
  toFun p :=
    have hp0 : p.1.1 ≠ 0 := fun h0 ↦ by
      have h1 := p.2.1; rw [h0, dyckNumExcursions_zero] at h1; omega
    have hsum := congrArg DyckWord.semilength (DyckWord.nest_insidePart_add_outsidePart hp0)
    (⟨p.1.1.insidePart.nest, p.2.2, dyckNumExcursions_nest _⟩,
      ⟨⟨p.1.1.outsidePart, by rw [DyckWord.semilength_add, p.1.2] at hsum; omega⟩, by
        change dyckNumExcursions p.1.1.outsidePart = N
        have h1 := p.2.1; rw [dyckNumExcursions_of_ne_zero hp0] at h1; omega⟩)
  invFun qr :=
    have hq := (dyckNumExcursions_eq_one_iff_exists_nest qr.1.1).mp qr.1.2.2
    ⟨⟨qr.1.1 + qr.2.1.1, by
        rw [Finset.mem_Icc] at hs; rw [DyckWord.semilength_add, qr.1.2.1, qr.2.1.2]; omega⟩,
      by rcases hq with ⟨q₀, hq₀⟩; simp [hq₀, qr.2.2, Nat.add_comm],
      by
        rcases hq with ⟨q₀, hq₀⟩
        have hqs : q₀.semilength + 1 = s := by
          have h := qr.1.2.1; rw [hq₀, DyckWord.semilength_nest] at h; exact h
        simp [hq₀, DyckWord.insidePart_add DyckWord.nest_ne_zero, hqs]⟩
  left_inv p := Subtype.ext (Subtype.ext (DyckWord.nest_insidePart_add_outsidePart
    (fun h0 ↦ by have h1 := p.2.1; rw [h0, dyckNumExcursions_zero] at h1; omega)))
  right_inv qr := by
    obtain ⟨q₀, hq₀⟩ := (dyckNumExcursions_eq_one_iff_exists_nest qr.1.1).mp qr.1.2.2
    ext <;> simp [hq₀, DyckWord.insidePart_add DyckWord.nest_ne_zero,
      DyckWord.outsidePart_add DyckWord.nest_ne_zero]

private theorem card_dyckWord_semilength_excursions_nat (S : ℕ) :
    ∀ N : ℕ,
      (Finset.univ.filter
        (fun p : {p : DyckWord // p.semilength = S} ↦ dyckNumExcursions p.1 = N)).card =
        if N = 0 then (if S = 0 then 1 else 0)
        else ∑ s ∈ Finset.Icc 1 (S - (N - 1)), dyckExcursionWeight s *
          (Finset.univ.filter (fun r : {r : DyckWord // r.semilength = S - s} ↦
            dyckNumExcursions r.1 = N - 1)).card
  | 0 => by
    classical
    simp only [ite_true]
    cases S with
    | zero =>
      have huniq : ∀ p : {p : DyckWord // p.semilength = 0}, p = ⟨0, rfl⟩ := by
        rintro ⟨p, hp⟩; apply Subtype.ext
        rw [← DyckWord.toList_eq_nil, ← List.length_eq_zero_iff,
          ← DyckWord.two_mul_semilength_eq_length, hp]
      have hfilt : Finset.univ.filter
          (fun p : {p : DyckWord // p.semilength = 0} ↦ dyckNumExcursions p.1 = 0) =
          Finset.univ := by ext p; simp [huniq p]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hfilt, Finset.card_univ]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, huniq⟩
    | succ n =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro p _ h0
      have hp := p.2; rw [(dyckNumExcursions_eq_zero_iff p.1).mp h0, DyckWord.semilength_zero] at hp
      omega
  | N + 1 => by
    classical
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    set E := Finset.univ.filter
      (fun p : {p : DyckWord // p.semilength = S} ↦ dyckNumExcursions p.1 = N + 1)
    let fiber (s : ℕ) :=
      E.filter (fun p : {p : DyckWord // p.semilength = S} ↦ p.1.insidePart.nest.semilength = s)
    have hunion : E = (Finset.Icc 1 (S - N)).biUnion fiber := by
      ext p; simp only [E, fiber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_Icc]
      refine ⟨fun hp ↦ ⟨p.1.insidePart.nest.semilength, ?_, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      have hp0 : p.1 ≠ 0 := by rintro h0; rw [h0, dyckNumExcursions_zero] at hp; omega
      rw [dyckNumExcursions_of_ne_zero hp0] at hp
      have hout := dyckNumExcursions_le_semilength N p.1.outsidePart (by omega)
      have hsum := congrArg DyckWord.semilength (DyckWord.nest_insidePart_add_outsidePart hp0)
      rw [DyckWord.semilength_add, DyckWord.semilength_nest, p.2] at hsum
      rw [DyckWord.semilength_nest]; omega
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (S - N) : Set ℕ) fiber := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2; simp only [fiber, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
    rw [hunion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard_eq : (fiber s).card = Fintype.card {p : {p : DyckWord // p.semilength = S} //
        dyckNumExcursions p.1 = N + 1 ∧ p.1.insidePart.nest.semilength = s} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun p ↦ by simp [fiber, E])
    rw [hcard_eq, Fintype.card_congr (excursionSplitEquiv S N s hs), Fintype.card_prod,
      card_elementaryExcursions, Fintype.card_subtype]

/-- The number of Dyck words of semilength `S` decomposed into `N` excursions equals the
canonical random-allocation partition function `Z_{S,N}` with single-box weights
`w(s) = dyckExcursionWeight s`. -/
theorem card_dyckWord_semilength_excursions (S N : ℕ) :
    ((Finset.univ.filter
      (fun p : {p : DyckWord // p.semilength = S} ↦ dyckNumExcursions p.1 = N)).card : ℂ) =
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N := by
  induction N generalizing S with
  | zero => rw [card_dyckWord_semilength_excursions_nat S 0]; simp only [ite_true]; cases S <;> simp
  | succ N ih =>
    rw [card_dyckWord_semilength_excursions_nat S (N + 1), canonicalPartition_succ_boxes]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [ih (S - s)]

/-! ### Explicit Witness for Figure 1 -/

/-- Explicit `DyckWord` corresponding to Figure 1 (`arxiv-final.tex`, `fig1`, lines 354--358):
step sequence `(0,0)→(1,1)→(2,0)→(3,1)→(4,2)→(5,1)→(6,0)→(8,2)→(9,1)→(10,2)→(12,0)`. -/
def fig1DyckWord : DyckWord :=
  (0 : DyckWord).nest + (0 : DyckWord).nest.nest +
    ((0 : DyckWord).nest + (0 : DyckWord).nest).nest

theorem fig1DyckWord_def :
    fig1DyckWord =
      (0 : DyckWord).nest + (0 : DyckWord).nest.nest +
        ((0 : DyckWord).nest + (0 : DyckWord).nest).nest := by rfl

/-- Figure 1 path invariants: semilength `6` (`12` steps), `3` excursions, and `4` contacts. -/
theorem fig1DyckWord_props :
    fig1DyckWord.semilength = 6 ∧
      dyckNumExcursions fig1DyckWord = 3 ∧
      dyckNumContacts fig1DyckWord = 4 := by
  rw [fig1DyckWord_def, add_assoc]
  refine ⟨by simp, by simp, by simp⟩

/-! ### Binomial Weights, Inverses, and Generating Functions -/

/-- Exact central binomial identity `2(2s - 1) w_D(s) = choose(2s, s)` for `s ≥ 1` (Eq. (39)). -/
theorem dyckExcursionWeight_eq_centralBinom {s : ℕ} (hs : 1 ≤ s) :
    2 * (2 * s - 1) * dyckExcursionWeight s = Nat.choose (2 * s) s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 1 n, dyckExcursionWeight_succ, ← Nat.centralBinom_eq_two_mul_choose]
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  have h1 : (n + 1) * (2 * (2 * (n + 1) - 1) * catalan n) =
      2 * (2 * n + 1) * ((n + 1) * catalan n) := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring
  rw [h1, succ_mul_catalan_eq_centralBinom, ← Nat.succ_mul_centralBinom_succ]

private theorem ring_choose_succ_field {R : Type*} [Field R] [CharZero R] (r : R) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * ((r - (k : R)) / ((k + 1 : ℕ) : R)) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_zero, pow_one, smul_eq_mul, smul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have hk : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  ring

private theorem catalan_eq_binomial (n : ℕ) :
    (catalan n : ℝ) =
      (1 / 2 : ℝ) * 4 ^ (n + 1) * (-1 : ℝ) ^ (n + 2) * Ring.choose (1 / 2 : ℝ) (n + 1) := by
  induction n with
  | zero => rw [catalan_zero, Nat.cast_one, Ring.choose_one_right]; norm_num
  | succ n ih =>
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hcat_nat : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
      rw [succ_mul_catalan_eq_centralBinom (n + 1)]
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      rw [← Nat.succ_eq_add_one, Nat.succ_mul_centralBinom_succ n, Nat.succ_eq_add_one,
        ← succ_mul_catalan_eq_centralBinom n]
      ring
    have hcat_real : (catalan (n + 1) : ℝ) =
        (2 * (2 * (n : ℝ) + 1) / ((n + 2 : ℕ) : ℝ)) * (catalan n : ℝ) := by
      have hcast : (((n + 2) * catalan (n + 1) : ℕ) : ℝ) =
          ((2 * (2 * n + 1) * catalan n : ℕ) : ℝ) := by exact_mod_cast hcat_nat
      push_cast at hcast ⊢; field_simp [hn2]; linarith
    rw [hcat_real, ih, ring_choose_succ_field (1 / 2 : ℝ) (n + 1),
      pow_succ (-1 : ℝ) (n + 2), pow_succ (4 : ℝ) (n + 1)]
    push_cast; field_simp [hn2]; ring

/-- Binomial representation `w_D(s) = (1/2) 4^s (-1)^{s+1} choose(1/2, s)` for `s ≥ 1`
(Eq. (39)). -/
theorem dyckExcursionWeight_eq_binomial {s : ℕ} (hs : 1 ≤ s) :
    (dyckExcursionWeight s : ℝ) =
      (1 / 2 : ℝ) * 4 ^ s * (-1 : ℝ) ^ (s + 1) * Ring.choose (1 / 2 : ℝ) s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 1 n, dyckExcursionWeight_succ]; exact catalan_eq_binomial n

/-- Positivity of binomial weights `w(s) > 0` for `θ ∈ (0, 1)`, `a, σ > 0`, and `s ≥ 1`
(Eq. (40)). -/
theorem binomialWeight_pos {θ a σ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hσ : 0 < σ)
    {s : ℕ} (hs : 1 ≤ s) : 0 < binomialWeight θ a σ s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs; rw [Nat.add_comm 1 n]; clear hs
  induction n with
  | zero =>
    rw [binomialWeight_succ, Ring.choose_one_right]; simp only [zero_add, pow_one]; norm_num
    exact mul_pos (div_pos ha hσ) hθ0
  | succ n ih =>
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hstep : binomialWeight θ a σ (n + 2) =
        binomialWeight θ a σ (n + 1) * ((((n + 1 : ℕ) : ℝ) - θ) / (σ * ((n + 2 : ℕ) : ℝ))) := by
      rw [binomialWeight_succ, binomialWeight_succ, ring_choose_succ_field θ (n + 1),
        pow_succ (-1 : ℝ) (n + 2), pow_succ σ (n + 1)]
      field_simp [hσ.ne', hn2]; ring
    rw [hstep]
    exact mul_pos ih (div_pos (by push_cast; linarith) (mul_pos hσ (by positivity)))

/-- Convergent generating-function expansion `f(z) = ∑'_{s ≥ 1} w(s) z^s = a (1 - (1 - z/σ)^θ)`
for binomial weights with `σ > 0` and `‖z‖ < σ` (Eqs. (40)--(41)). -/
theorem hasSum_binomialWeight {θ a σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : ‖z‖ < σ) :
    HasSum (fun s : ℕ ↦ (binomialWeight θ a σ (s + 1) : ℂ) * z ^ (s + 1))
      (binomialGenFun θ a σ z) := by
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (θ : ℂ))
  let w : ℂ := -z / (σ : ℂ)
  have hw_mem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simp only [w, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    exact (div_lt_one hσ).mpr hz
  have hsum0 := (hasSum_nat_add_iff' 1).mpr (hfps.hasSum_sub hw_mem)
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ← Complex.ofReal_choose, Finset.sum_range_one, Ring.choose_zero_right, Complex.ofReal_one,
    pow_zero, mul_one] at hsum0
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  convert hsum0.mul_left (-(a : ℂ)) using 1
  · ext s; rw [binomialWeight_succ]; push_cast
    simp only [w, neg_div, neg_pow (z / (σ : ℂ)) (s + 1), div_pow, pow_succ (-1 : ℂ) (s + 1)]
    field_simp [hσ_ne]
  · simp only [binomialGenFun_apply, w, neg_div, ← sub_eq_add_neg]; ring

/-- Left inverse `f⁻¹(f(z)) = z` for binomial generating functions with `θ ∈ (0, 1]`, `a ≠ 0`,
`σ > 0`, and `‖z‖ < σ` (Eqs. (41)--(42)). -/
theorem binomialGenFun_left_inv {θ a σ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ha : a ≠ 0)
    (hσ : 0 < σ) {z : ℂ} (hz : ‖z‖ < σ) :
    binomialGenFunInv θ a σ (binomialGenFun θ a σ z) = z := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  set u : ℂ := 1 - z / (σ : ℂ)
  have hu_norm : ‖z / (σ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hσ.le]; exact (div_lt_one hσ).mpr hz
  have hu_re : 0 < u.re := by
    have hre := Complex.re_le_norm (z / (σ : ℂ)); simp only [u, Complex.sub_re, Complex.one_re]
    linarith
  have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
  have him : (Complex.log u * (θ : ℂ)).im = u.arg * θ := by simp [Complex.mul_im, Complex.log_im]
  have hpow : (u ^ (θ : ℂ)) ^ ((1 / θ : ℝ) : ℂ) = u := by
    rw [← Complex.cpow_mul _ (by rw [him]; nlinarith [(abs_lt.mp harg).1, Real.pi_pos])
        (by rw [him]; nlinarith [(abs_lt.mp harg).2, Real.pi_pos]),
      show (θ : ℂ) * ((1 / θ : ℝ) : ℂ) = 1 by
        push_cast; exact mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hθ0.ne'),
      Complex.cpow_one]
  simp only [binomialGenFunInv_apply, binomialGenFun_apply]
  rw [show 1 - (a : ℂ) * (1 - u ^ (θ : ℂ)) / (a : ℂ) = u ^ (θ : ℂ) by
      field_simp [ha_ne]; ring,
    hpow]
  simp only [u]; field_simp [hσ_ne]; ring

/-- Right inverse `f(f⁻¹(w)) = w` for binomial generating functions with `θ > 0`, `a ≠ 0`,
`σ ≠ 0`, and `|arg(1 - w / a)| < min π (θ π)` (Eqs. (41)--(42)). -/
theorem binomialGenFun_right_inv {θ a σ : ℝ} (hθ0 : 0 < θ) (ha : a ≠ 0) (hσ : σ ≠ 0) {w : ℂ}
    (harg : |Complex.arg (1 - w / (a : ℂ))| < min Real.pi (θ * Real.pi)) :
    binomialGenFun θ a σ (binomialGenFunInv θ a σ w) = w := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  set u : ℂ := 1 - w / (a : ℂ)
  have harg_th : |u.arg| < θ * Real.pi := lt_of_lt_of_le harg (min_le_right _ _)
  have him : (Complex.log u * ((1 / θ : ℝ) : ℂ)).im = u.arg / θ := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, mul_zero, zero_add]
    ring
  have hpow : (u ^ ((1 / θ : ℝ) : ℂ)) ^ (θ : ℂ) = u := by
    rw [← Complex.cpow_mul _ (by rw [him, lt_div_iff₀ hθ0]; linarith [(abs_lt.mp harg_th).1])
        (by rw [him, div_le_iff₀ hθ0]; linarith [(abs_lt.mp harg_th).2]),
      show ((1 / θ : ℝ) : ℂ) * (θ : ℂ) = 1 by
        push_cast; exact one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hθ0.ne'),
      Complex.cpow_one]
  simp only [binomialGenFun_apply, binomialGenFunInv_apply]
  rw [show 1 - (σ : ℂ) * (1 - u ^ ((1 / θ : ℝ) : ℂ)) / (σ : ℂ) =
      u ^ ((1 / θ : ℝ) : ℂ) by field_simp [hσ_ne]; ring,
    hpow]
  simp only [u]; field_simp [ha_ne]; ring

/-- Convergent generating-function expansion `f_D(z) = ∑'_{s ≥ 1} w_D(s) z^s` on `‖z‖ < 1/4`
(Eq. (43)). -/
theorem hasSum_dyckExcursionWeight {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun s : ℕ ↦ (dyckExcursionWeight (s + 1) : ℂ) * z ^ (s + 1))
      (dyckExcursionGenFun z) := by
  convert hasSum_binomialWeight (θ := 1 / 2) (a := 1 / 2) (σ := 1 / 4) (by norm_num) hz using 1
  · ext s; congr 1
    have hw := dyckExcursionWeight_eq_binomial (s := s + 1) (by omega)
    rw [binomialWeight_succ, ← Complex.ofReal_natCast, hw]
    congr 1; rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, inv_pow, div_inv_eq_mul]; ring
  · simp only [dyckExcursionGenFun_apply, binomialGenFun_apply]; push_cast; ring_nf

/-- Left inverse `f_D⁻¹(f_D(z)) = z` for all `z : ℂ` (Eqs. (43)--(44)). -/
theorem dyckExcursionGenFun_left_inv (z : ℂ) :
    dyckExcursionGenFunInv (dyckExcursionGenFun z) = z := by
  simp only [dyckExcursionGenFunInv_apply, dyckExcursionGenFun_apply]
  rw [show 1 - 2 * ((1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)) / 2) =
    (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ) by ring]
  have hsq : ((1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = 1 - 4 * z := by
    by_cases hu : 1 - 4 * z = 0
    · rw [hu, Complex.zero_cpow (by norm_num)]; norm_num
    · rw [sq, ← Complex.cpow_add _ _ hu]; push_cast; norm_num
  rw [hsq]; ring

/-- Right inverse `f_D(f_D⁻¹(w)) = w` on the half-plane `Re(1 - 2w) > 0` (Eqs. (43)--(44)). -/
theorem dyckExcursionGenFun_right_inv {w : ℂ} (hw : 0 < (1 - 2 * w).re) :
    dyckExcursionGenFun (dyckExcursionGenFunInv w) = w := by
  simp only [dyckExcursionGenFun_apply, dyckExcursionGenFunInv_apply]
  set u : ℂ := 1 - 2 * w
  rw [show 1 - 4 * ((1 - u ^ 2) / 4) = u ^ 2 by ring]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have harg : |u.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  have hcpow : (u ^ 2) ^ ((1 / 2 : ℝ) : ℂ) = u := by
    rw [sq, Complex.cpow_def_of_ne_zero (mul_ne_zero hu_ne hu_ne),
      Complex.log_mul hu_ne hu_ne ⟨by linarith [(abs_lt.mp harg).1],
        by linarith [(abs_lt.mp harg).2]⟩,
      show (Complex.log u + Complex.log u) * ((1 / 2 : ℝ) : ℂ) = Complex.log u by
        push_cast; ring,
      Complex.exp_log hu_ne]
  rw [hcpow]; simp only [u]; ring

/-- Contact-weighted Dyck walk generating function `G_D(z, c) = c F_D(z, c)` (Eqs. (37)--(38)). -/
theorem dyckContactGenFun_eq_mul_ensemble (z c : ℂ) :
    dyckContactGenFun z c = c * dyckExcursionEnsembleGenFun z c := by
  simp only [dyckContactGenFun_apply, dyckExcursionEnsembleGenFun_apply, mul_one_div]

/-- Unconstrained Bernoulli bridge excursion generating function `f̃_D(z) = 2 f_D(z)` (Eq. (53)). -/
theorem bernoulliBridgeGenFun_eq_two_mul (z : ℂ) :
    bernoulliBridgeGenFun z = 2 * dyckExcursionGenFun z := by
  simp only [bernoulliBridgeGenFun_apply, dyckExcursionGenFun_apply]; ring

/-- Probabilistic Bernoulli bridge generating function `f̂_D(4z) = 2 f_D(z)` (Eq. (54)). -/
theorem probBridgeGenFun_four_mul (z : ℂ) :
    probBridgeGenFun (4 * z) = 2 * dyckExcursionGenFun z := by
  simp only [probBridgeGenFun_apply, dyckExcursionGenFun_apply]; ring

/-! ### Power-Series Expansions for Dyck Ensembles and Bernoulli Bridges -/

private theorem succ_mul_catalan (k : ℕ) : (k + 1) * catalan k = Nat.choose (2 * k) k := by
  rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]

/-- Exponential bound `catalan k ≤ 4^k` for all `k : ℕ`. -/
theorem catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  refine le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) ?_
  rw [succ_mul_catalan, show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  exact Nat.choose_le_two_pow (2 * k) k

/-- Factored algebraic equation `f_D(z) (1 - f_D(z)) = z` (Eqs. (43)--(44)). -/
theorem dyckExcursionGenFun_mul_one_sub (z : ℂ) :
    dyckExcursionGenFun z * (1 - dyckExcursionGenFun z) = z := by
  have h := dyckExcursionGenFun_left_inv z
  simp only [dyckExcursionGenFunInv_apply] at h
  linear_combination h

/-- Quadratic functional equation `f_D(z) = z + f_D(z)^2` (Eqs. (43)--(44)). -/
theorem dyckExcursionGenFun_quad (z : ℂ) :
    dyckExcursionGenFun z = z + (dyckExcursionGenFun z) ^ 2 := by
  linear_combination dyckExcursionGenFun_mul_one_sub z

/-- Positivity of `Re(w^{1/2})` on the right half-plane `Re w > 0`. -/
theorem re_cpow_half_pos {w : ℂ} (hw : 0 < w.re) : 0 < (w ^ ((1 / 2 : ℝ) : ℂ)).re := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re,
    show (Complex.log w * ((1 / 2 : ℝ) : ℂ)).im = w.arg / 2 by simp [Complex.log_im]; ring]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp harg], by linarith [abs_lt.mp harg]⟩)

private theorem ofReal_dyck_mul (s : ℕ) (t : ℝ) :
    (dyckExcursionWeight s : ℂ) * (t : ℂ) ^ s =
      (((dyckExcursionWeight s : ℝ) * t ^ s : ℝ) : ℂ) := by push_cast; rfl

private theorem hasSum_ofReal_dyck {t : ℝ} {s0 : ℂ}
    (hs : HasSum (fun s : ℕ ↦ (dyckExcursionWeight s : ℂ) * (t : ℂ) ^ s) s0) :
    HasSum (fun s : ℕ ↦ (dyckExcursionWeight s : ℝ) * t ^ s) s0.re := by
  simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hs).congr_fun fun s ↦ by
    rw [Complex.reCLM_apply, ofReal_dyck_mul, Complex.ofReal_re]

/-- Nonnegativity of `Re Z_{S,N}` for Dyck excursion weights. -/
theorem canonicalPartition_dyck_re_nonneg (N p : ℕ) :
    0 ≤ (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p).re := by
  induction N using Nat.strong_induction_on generalizing p with
  | _ N ihN =>
    cases p with
    | zero => cases N <;> simp [canonicalPartition_zero_zero, canonicalPartition_succ_zero]
    | succ p =>
      rw [canonicalPartition_succ_boxes, Complex.re_sum]
      refine Finset.sum_nonneg fun s hs ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (ihN (N - s) (by omega) p)

/-- Vanishing of `Im Z_{S,N}` for Dyck excursion weights. -/
theorem canonicalPartition_dyck_im_zero (N p : ℕ) :
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p).im = 0 := by
  induction N using Nat.strong_induction_on generalizing p with
  | _ N ihN =>
    cases p with
    | zero => cases N <;> simp [canonicalPartition_zero_zero, canonicalPartition_succ_zero]
    | succ p =>
      rw [canonicalPartition_succ_boxes, Complex.im_sum]
      exact Finset.sum_eq_zero fun s hs ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
        simp [Complex.mul_im, ihN (N - s) (by omega) p]

private theorem norm_canonicalPartition_dyck (N p : ℕ) :
    ‖canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p‖ =
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p).re := by
  rw [Complex.norm_def, Complex.normSq_apply, canonicalPartition_dyck_im_zero]
  simp only [mul_zero, add_zero, Real.sqrt_mul_self (canonicalPartition_dyck_re_nonneg N p)]

private theorem ofReal_canonicalPartition_dyck_mul (N p : ℕ) (t : ℝ) :
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * (t : ℂ) ^ N =
      (((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p).re * t ^ N : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re, ← Complex.ofReal_pow]
  · simp [Complex.mul_im, ← Complex.ofReal_pow, canonicalPartition_dyck_im_zero N p]

/-- Generating-function series `f_D(z) = ∑'_{s ≥ 0} w_D(s) z^s` on `‖z‖ < 1 / 4` (Eq. (43)). -/
theorem hasSum_dyckExcursionGenFun {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun s : ℕ ↦ (dyckExcursionWeight s : ℂ) * z ^ s) (dyckExcursionGenFun z) := by
  rw [← hasSum_nat_add_iff' 1]; simpa [Finset.sum_range_one] using hasSum_dyckExcursionWeight hz

/-- Fixed-excursion-count generating function `f_D(z)^p = ∑'_{S ≥ 0} Z_{S,p} z^S` on
`‖z‖ < 1 / 4`. -/
theorem hasSum_dyck_pow {z : ℂ} (hz : ‖z‖ < 1 / 4) (p : ℕ) :
    HasSum (fun N : ℕ ↦ canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * z ^ N)
      ((dyckExcursionGenFun z) ^ p) := by
  let wD : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  induction p generalizing z with
  | zero =>
    rw [pow_zero, show (fun N : ℕ ↦ canonicalPartition wD N 0 * z ^ N) =
      fun N : ℕ ↦ if N = 0 then (1 : ℂ) else 0 from funext fun N ↦ by
        cases N <;> simp [canonicalPartition_zero_zero, canonicalPartition_succ_zero]]
    exact hasSum_ite_eq 0 1
  | succ p ih =>
    rw [pow_succ']
    have hf : Summable fun N : ℕ ↦ ‖(dyckExcursionWeight N : ℂ) * z ^ N‖ :=
      (hasSum_ofReal_dyck (hasSum_dyckExcursionGenFun (z := (‖z‖ : ℂ))
        (by simpa using hz))).summable.congr fun N ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hg : Summable fun N : ℕ ↦ ‖canonicalPartition wD N p * z ^ N‖ := by
      have hr := (Complex.reCLM.hasSum (ih (z := (‖z‖ : ℂ)) (by simpa using hz))).congr_fun
        fun N ↦ by rw [Complex.reCLM_apply, ofReal_canonicalPartition_dyck_mul, Complex.ofReal_re]
      exact hr.summable.congr fun N ↦ by rw [norm_mul, norm_pow, norm_canonicalPartition_dyck N p]
    have hprod := hasSum_sum_range_mul_of_summable_norm hf hg
    rw [(hasSum_dyckExcursionGenFun hz).tsum_eq, (ih hz).tsum_eq] at hprod
    refine hprod.congr_fun fun N ↦ ?_
    rw [canonicalPartition_succ_boxes_Icc, Finset.sum_mul, Finset.sum_range_succ']
    simp only [wD, dyckExcursionWeight_zero, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_nbij' (fun s ↦ s - 1) (fun k ↦ k + 1)
      (fun _ hs ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢; omega)
      (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
      (fun _ hs ↦ by simp only [Finset.mem_Icc] at hs; omega) (fun _ _ ↦ by omega) fun s hs ↦ ?_
    have hs' := Finset.mem_Icc.mp hs
    have hzp : z ^ s * z ^ (N - s) = z ^ N := by rw [← pow_add]; congr 1; omega
    rw [show s - 1 + 1 = s by omega]
    linear_combination (wD s * canonicalPartition wD (N - s) p) * hzp.symm

private theorem dyckExcursionGenFun_ofReal_eq {r : ℝ} (hr : r ≤ 1 / 4) :
    dyckExcursionGenFun (r : ℂ) = (((1 - Real.sqrt (1 - 4 * r)) / 2 : ℝ) : ℂ) := by
  rw [dyckExcursionGenFun_apply, show 1 - 4 * (r : ℂ) = (((1 - 4 * r : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_cpow (by linarith), Real.sqrt_eq_rpow]
  push_cast; rfl

private noncomputable def asepConvRadiusInner (α : ℂ) : ℝ :=
  if ‖α‖ < 1 / 2 then ‖α‖ * (1 - ‖α‖) else 1 / 4

private theorem asepConvRadiusInner_pos {α : ℂ} (hα : α ≠ 0) :
    0 < asepConvRadiusInner α := by
  dsimp [asepConvRadiusInner]
  split_ifs with h
  · exact mul_pos (norm_pos_iff.mpr hα) (by linarith)
  · norm_num

private theorem asepConvRadiusInner_le_quarter (α : ℂ) :
    asepConvRadiusInner α ≤ 1 / 4 := by
  dsimp [asepConvRadiusInner]
  split_ifs with h
  · nlinarith [norm_nonneg α]
  · exact le_rfl

private theorem asepConvRadiusInner_le_asepConvRadius (α : ℂ) :
    asepConvRadiusInner α ≤ asepConvRadius α := by
  rw [asepConvRadius_def]
  split_ifs with h
  · have hhalf : ‖α‖ < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hsq1 : 1 / 4 < ‖1 - α‖ ^ 2 := by
        have hns : ‖α‖ ^ 2 = α.re * α.re + α.im * α.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hns1 : ‖1 - α‖ ^ 2 = (1 - α.re) * (1 - α.re) + (-α.im) * (-α.im) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
        have hid : ‖1 - α‖ ^ 2 = 1 - 2 * α.re + ‖α‖ ^ 2 := by rw [hns1, hns]; ring
        have hre := h.1
        have hsqα : 1 / 4 ≤ ‖α‖ ^ 2 := by nlinarith
        linarith
      have hsq2 : (1 / 4 : ℝ) ^ 2 < ‖α * (1 - α)‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have hsqα : 1 / 4 ≤ ‖α‖ ^ 2 := by nlinarith
        nlinarith
      have hlt : ‖α * (1 - α)‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h.2 (norm_nonneg _) two_ne_zero
      linarith
    rw [asepConvRadiusInner, ite_eq_left_iff.mpr (fun hneg ↦ absurd hhalf hneg), norm_mul]
    have htri : 1 - ‖α‖ ≤ ‖1 - α‖ := by
      have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - α‖ + ‖α‖ := by
        simpa [sub_add_cancel] using norm_add_le (1 - α) α
      rw [norm_one] at h1; linarith
    exact mul_le_mul_of_nonneg_left htri (norm_nonneg α)
  · exact asepConvRadiusInner_le_quarter α

private theorem norm_mul_fR_lt_one {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadiusInner u⁻¹) :
    ‖u‖ * ((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2) < 1 := by
  rw [← lt_div_iff₀' (norm_pos_iff.mpr hu), one_div, ← norm_inv]
  by_cases hhalf : ‖u⁻¹‖ < 1 / 2
  · have hzu : ‖z‖ < ‖u⁻¹‖ * (1 - ‖u⁻¹‖) := by
      simpa only [asepConvRadiusInner, hhalf, ↓reduceIte] using hz
    have hroot : 1 - 2 * ‖u⁻¹‖ < Real.sqrt (1 - 4 * ‖z‖) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * ‖u⁻¹‖)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith
  · have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le hz (asepConvRadiusInner_le_quarter u⁻¹)
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - 4 * ‖z‖), not_lt.mp hhalf]

private theorem summable_dyckEnsemble_double {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadiusInner u⁻¹) :
    Summable fun x : ℕ × ℕ ↦
      ‖canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * u ^ x.2 * z ^ x.1‖ := by
  have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le hz (asepConvRadiusInner_le_quarter u⁻¹)
  have hsq_le : Real.sqrt (1 - 4 * ‖z‖) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [norm_nonneg z]⟩
  have hfR_nn : 0 ≤ (1 - Real.sqrt (1 - 4 * ‖z‖)) / 2 := by linarith
  have hrow : ∀ p : ℕ, HasSum
      (fun N : ℕ ↦ ‖canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p * z ^ N‖)
      (((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2 * ‖u‖) ^ p) := fun p ↦ by
    have hpow := Complex.reCLM.hasSum (hasSum_dyck_pow (z := (‖z‖ : ℂ)) (by simpa using hz4) p)
    rw [dyckExcursionGenFun_ofReal_eq hz4.le, ← Complex.ofReal_pow, Complex.reCLM_apply,
      Complex.ofReal_re] at hpow
    rw [mul_pow]
    refine (hpow.mul_right (‖u‖ ^ p)).congr_fun fun N ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_canonicalPartition_dyck, Complex.reCLM_apply,
      ofReal_canonicalPartition_dyck_mul, Complex.ofReal_re]
    ring
  have hcol : Summable fun p : ℕ ↦
      ∑' N : ℕ, ‖canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p * z ^ N‖ := by
    simp_rw [fun p ↦ (hrow p).tsum_eq]
    exact summable_geometric_of_lt_one (mul_nonneg hfR_nn (norm_nonneg u))
      (by rw [mul_comm]; exact norm_mul_fR_lt_one hu hz)
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun p ↦ (hrow p).summable, hcol⟩)

private theorem hasSum_dyckExcursionEnsembleGenFun_inner {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadiusInner u⁻¹) :
    HasSum
      (fun N : ℕ ↦
        (∑ p ∈ Finset.range (N + 1),
          canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p) * z ^ N)
      (dyckExcursionEnsembleGenFun z u) := by
  let g : ℕ × ℕ → ℂ := fun x ↦
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * u ^ x.2 * z ^ x.1
  have hg : Summable g := (summable_dyckEnsemble_double hu hz).of_norm
  have hgN : HasSum
      (fun N : ℕ ↦ (∑ p ∈ Finset.range (N + 1),
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p) * z ^ N)
      (∑' x : ℕ × ℕ, g x) := by
    refine hg.hasSum.prod_fiberwise fun N ↦ ?_
    rw [Finset.sum_mul]
    exact hasSum_sum_of_ne_finset_zero fun p hp ↦ by
      simp [g, canonicalPartition_eq_zero_of_lt _ (Nat.not_lt.mp (Finset.mem_range.not.mp hp))]
  have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le hz (asepConvRadiusInner_le_quarter u⁻¹)
  have hgp : HasSum (fun p : ℕ ↦ (u * dyckExcursionGenFun z) ^ p) (∑' x : ℕ × ℕ, g x) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hg.hasSum).prod_fiberwise fun p ↦ ?_
    rw [mul_pow]; refine ((hasSum_dyck_pow hz4 p).mul_left (u ^ p)).congr_fun fun N ↦ ?_
    dsimp [g]; ring
  have hnorm_lt : ‖u * dyckExcursionGenFun z‖ < 1 := by
    have hre := hasSum_ofReal_dyck
      (hasSum_dyckExcursionGenFun (z := (‖z‖ : ℂ)) (by simpa using hz4))
    rw [dyckExcursionGenFun_ofReal_eq hz4.le, Complex.ofReal_re] at hre
    have hle : ‖dyckExcursionGenFun z‖ ≤ (1 - Real.sqrt (1 - 4 * ‖z‖)) / 2 := by
      rw [← (hasSum_dyckExcursionGenFun hz4).tsum_eq, ← hre.tsum_eq]
      exact (norm_tsum_le_tsum_norm (hre.summable.congr fun s ↦ by simp [norm_pow])).trans_eq
        (tsum_congr fun s ↦ by simp [norm_pow])
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (norm_nonneg u)) (norm_mul_fR_lt_one hu hz)
  rw [dyckExcursionEnsembleGenFun_apply, one_div,
    ← hgp.unique (hasSum_geometric_of_norm_lt_one hnorm_lt)]
  exact hgN

private lemma one_sub_mul_dyckGenFun_ne_zero {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadius u⁻¹) :
    1 - u * dyckExcursionGenFun z ≠ 0 := by
  intro h0
  have hfz : dyckExcursionGenFun z = u⁻¹ :=
    mul_left_cancel₀ hu (by rw [mul_inv_cancel₀ hu]; linear_combination -h0)
  have hz_eq : z = u⁻¹ * (1 - u⁻¹) := by
    have h1 := (dyckExcursionGenFun_mul_one_sub z).symm
    rwa [hfz] at h1
  have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le hz (asepConvRadius_le_quarter u⁻¹)
  have h14re : 0 < (1 - 4 * z).re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hhalf_pos : 0 < ((1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)).re := re_cpow_half_pos h14re
  have hre_uinv : u⁻¹.re < 1 / 2 := by
    have h2 : (1 - 2 * dyckExcursionGenFun z).re = ((1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)).re := by
      rw [dyckExcursionGenFun_apply]
      congr 1; ring
    rw [hfz] at h2
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h2
    linarith
  rw [asepConvRadius_def] at hz
  split_ifs at hz with h
  · rw [← hz_eq] at hz; exact lt_irrefl _ hz
  · exact h ⟨hre_uinv, by rwa [← hz_eq]⟩

private theorem differentiableOn_dyckExcursionEnsembleGenFun (u : ℂ) :
    DifferentiableOn ℂ (fun z ↦ dyckExcursionEnsembleGenFun z u)
      (Metric.ball 0 (asepConvRadius u⁻¹)) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hu : u ≠ 0 := by
    intro h0
    have hr0 : asepConvRadius u⁻¹ = 0 := by
      rw [h0, inv_zero, asepConvRadius_def]
      simp
    rw [hr0] at hz
    linarith [norm_nonneg z]
  have hz4 : ‖z‖ < 1 / 4 := lt_of_lt_of_le hz (asepConvRadius_le_quarter u⁻¹)
  have h14re : 0 < (1 - 4 * z).re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hslit : 1 - 4 * z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl h14re)
  have hdiff_cpow : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - 4 * w) ^ ((1 / 2 : ℝ) : ℂ)) z :=
    ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (4 : ℂ)).mul differentiableAt_id)).cpow_const hslit
  have hdiff_f : DifferentiableAt ℂ dyckExcursionGenFun z := by
    have : dyckExcursionGenFun = fun w : ℂ ↦ (1 - (1 - 4 * w) ^ ((1 / 2 : ℝ) : ℂ)) / 2 :=
      funext dyckExcursionGenFun_apply
    rw [this]
    exact ((differentiableAt_const (1 : ℂ)).sub hdiff_cpow).div_const (2 : ℂ)
  have hdiff_den : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - u * dyckExcursionGenFun w) z :=
    (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const u).mul hdiff_f)
  have hdiff_ens : DifferentiableAt ℂ (fun w : ℂ ↦ dyckExcursionEnsembleGenFun w u) z := by
    have : (fun w : ℂ ↦ dyckExcursionEnsembleGenFun w u) =
        fun w ↦ 1 / (1 - u * dyckExcursionGenFun w) :=
      funext fun w ↦ dyckExcursionEnsembleGenFun_apply w u
    rw [this]
    exact (differentiableAt_const (1 : ℂ)).div hdiff_den (one_sub_mul_dyckGenFun_ne_zero hu hz)
  exact hdiff_ens.differentiableWithinAt

private theorem hasFPowerSeriesOnBall_dyckEnsemble_of_lt {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadius u⁻¹) :
    ∃ r : NNReal, ‖z‖ < r ∧
      HasFPowerSeriesOnBall (fun w ↦ dyckExcursionEnsembleGenFun w u)
        (FormalMultilinearSeries.ofScalars ℂ fun N ↦
          ∑ p ∈ Finset.range (N + 1),
            canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p)
        0 r := by
  let c : ℕ → ℂ := fun N ↦
    ∑ p ∈ Finset.range (N + 1),
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p
  have hinner_pos : 0 < asepConvRadiusInner u⁻¹ := asepConvRadiusInner_pos (inv_ne_zero hu)
  have hinner_le : asepConvRadiusInner u⁻¹ ≤ asepConvRadius u⁻¹ :=
    asepConvRadiusInner_le_asepConvRadius u⁻¹
  have hm_lt : max ‖z‖ (asepConvRadiusInner u⁻¹ / 2) < asepConvRadius u⁻¹ :=
    max_lt hz (lt_of_lt_of_le (half_lt_self hinner_pos) hinner_le)
  let r : ℝ := (max ‖z‖ (asepConvRadiusInner u⁻¹ / 2) + asepConvRadius u⁻¹) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ max ‖z‖ (asepConvRadiusInner u⁻¹ / 2) :=
      le_trans (norm_nonneg z) (le_max_left _ _)
    have : 0 < asepConvRadius u⁻¹ := lt_of_lt_of_le hinner_pos hinner_le
    dsimp [r]; linarith
  have hz_lt_r : ‖z‖ < r := by
    have := le_max_left ‖z‖ (asepConvRadiusInner u⁻¹ / 2)
    dsimp [r]; linarith
  have hr_lt_R : r < asepConvRadius u⁻¹ := by dsimp [r]; linarith
  let rnn : NNReal := ⟨r, hr_pos.le⟩
  have hrnn_pos : (0 : NNReal) < rnn := hr_pos
  have hsub :
      Metric.closedBall (0 : ℂ) (rnn : ℝ) ⊆ Metric.ball (0 : ℂ) (asepConvRadius u⁻¹) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hw hr_lt_R
  have hfps : HasFPowerSeriesOnBall (fun w ↦ dyckExcursionEnsembleGenFun w u)
      (cauchyPowerSeries (fun w ↦ dyckExcursionEnsembleGenFun w u) 0 rnn) 0 rnn :=
    ((differentiableOn_dyckExcursionEnsembleGenFun u).diffContOnCl_ball hsub).hasFPowerSeriesOnBall
      hrnn_pos
  let r0 : ℝ := min r (asepConvRadiusInner u⁻¹) / 2
  have hr0_pos : 0 < r0 := half_pos (lt_min hr_pos hinner_pos)
  have hr0_lt_min : r0 < min r (asepConvRadiusInner u⁻¹) :=
    half_lt_self (lt_min hr_pos hinner_pos)
  have hr0_lt_inner : r0 < asepConvRadiusInner u⁻¹ :=
    lt_of_lt_of_le hr0_lt_min (min_le_right _ _)
  let r0nn : NNReal := ⟨r0, hr0_pos.le⟩
  have hr0nn_pos : (0 : NNReal) < r0nn := hr0_pos
  have hsum_r0 : Summable fun N : ℕ ↦ ‖c N * (r0 : ℂ) ^ N‖ := by
    have hrow := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1
      (summable_dyckEnsemble_double hu (z := (r0 : ℂ))
        (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0_pos.le] using hr0_lt_inner))).2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrow
    dsimp [c]; rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans_eq (Eq.symm (tsum_eq_sum fun p hp ↦ ?_))
    simp only [Finset.mem_range, not_lt] at hp
    rw [canonicalPartition_eq_zero_of_lt _ hp, zero_mul, zero_mul, norm_zero]
  have hrad_r0 : (r0nn : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine hsum_r0.congr fun N ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0_pos.le]
    rfl
  have hfps_inner : HasFPowerSeriesOnBall (fun w ↦ dyckExcursionEnsembleGenFun w u)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 r0nn := by
    refine ⟨hrad_r0, ENNReal.coe_pos.mpr hr0nn_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal] at hy
    change ENNReal.ofReal ‖y‖ < ENNReal.ofReal r0 at hy
    rw [ENNReal.ofReal_lt_ofReal_iff hr0_pos] at hy
    have hy_inner : ‖y‖ < asepConvRadiusInner u⁻¹ := lt_trans hy hr0_lt_inner
    rw [zero_add]
    refine (hasSum_dyckExcursionEnsembleGenFun_inner hu hy_inner).congr_fun fun N ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hp_eq : cauchyPowerSeries (fun w ↦ dyckExcursionEnsembleGenFun w u) 0 rnn =
      FormalMultilinearSeries.ofScalars ℂ c :=
    hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_inner.hasFPowerSeriesAt
  refine ⟨rnn, hz_lt_r, ?_⟩
  rwa [← hp_eq]

/-- Absolute summability of the grand-canonical Dyck excursion ensemble series on
`‖z‖ < asepConvRadius u⁻¹`. -/
theorem summable_dyckEnsemble_norm {z u : ℂ} (hu : u ≠ 0) (hz : ‖z‖ < asepConvRadius u⁻¹) :
    Summable fun N : ℕ ↦
      ‖(∑ p ∈ Finset.range (N + 1),
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p) * z ^ N‖ := by
  let c : ℕ → ℂ := fun N ↦
    ∑ p ∈ Finset.range (N + 1),
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p
  obtain ⟨r, hz_lt_r, hfps⟩ := hasFPowerSeriesOnBall_dyckEnsemble_of_lt hu hz
  have hr_pos : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg z) hz_lt_r
  have hz_eb : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff hr_pos]
    exact hz_lt_r
  have hz_rad : z ∈ Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ c).radius :=
    lt_of_lt_of_le hz_eb hfps.r_le
  refine ((FormalMultilinearSeries.ofScalars ℂ c).summable_norm_apply hz_rad).congr fun N ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Grand-canonical Dyck excursion ensemble expansion `F_D(z, u) = 1 + ∑_{S ≥ 1} Z_S(u) z^S` on
`‖z‖ < asepConvRadius u⁻¹` (Eq. (38)). -/
theorem hasSum_dyckExcursionEnsembleGenFun {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadius u⁻¹) :
    HasSum
      (fun N : ℕ ↦
        (∑ p ∈ Finset.range (N + 1),
          canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) N p * u ^ p) * z ^ N)
      (dyckExcursionEnsembleGenFun z u) := by
  obtain ⟨r, hz_lt_r, hfps⟩ := hasFPowerSeriesOnBall_dyckEnsemble_of_lt hu hz
  have hr_pos : (0 : ℝ) < r := lt_of_le_of_lt (norm_nonneg z) hz_lt_r
  have hz_eb : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff hr_pos]
    exact hz_lt_r
  have hs := hfps.hasSum hz_eb
  rw [zero_add] at hs
  refine hs.congr_fun fun N ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Sanity witness: `asepConvRadius (-1 / 4) = 1 / 4` (even though `‖-1 / 4‖ < 1 / 2`). -/
theorem asepConvRadius_neg_quarter : asepConvRadius (-1 / 4) = 1 / 4 := by
  rw [asepConvRadius_def, ite_eq_right_iff]
  intro ⟨_, hnorm⟩
  have hval : (-1 / 4 : ℂ) * (1 - (-1 / 4 : ℂ)) = ((-5 / 16 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.norm_real] at hnorm
  norm_num at hnorm

/-- Sanity witness: `asepConvRadius (I / 4) = 1 / 4` (even though `‖I / 4‖ < 1 / 2`). -/
theorem asepConvRadius_I_div_four : asepConvRadius (Complex.I / 4) = 1 / 4 := by
  rw [asepConvRadius_def, ite_eq_right_iff]
  intro ⟨_, hnorm⟩
  have hsq : ‖Complex.I / 4 * (1 - Complex.I / 4)‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hnorm (norm_nonneg _) two_ne_zero
  have hval : Complex.I / 4 * (1 - Complex.I / 4) =
      (((1 / 16 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.I / 4 * (1 - Complex.I / 4)
          = Complex.I / 4 - (Complex.I * Complex.I) / 16 := by ring
      _ = (((1 / 16 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.I_mul_I]; push_cast; ring
  rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp at hsq; norm_num at hsq

private theorem sum_range_cp (w : ℕ → ℂ) (K : ℕ) (u : ℂ) :
    ∑ p ∈ Finset.range (K + 2), canonicalPartition w (K + 1) p * u ^ p =
      fixedParticlePartition w (K + 1) u := by
  rw [fixedParticlePartition_def, Finset.sum_range_succ', canonicalPartition_succ_zero, zero_mul,
    add_zero]
  exact Finset.sum_nbij' (fun p ↦ p + 1) (fun N ↦ N - 1)
    (fun _ hp ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega)
    (fun _ hN ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hN ⊢; omega)
    (fun _ _ ↦ by omega) (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega) fun _ _ ↦ rfl

/-- Contact-weighted Dyck walk power series `G_D(z, c) = c + ∑_{S ≥ 1} c Z_S(c) z^S` on
`‖z‖ < asepConvRadius c⁻¹` (Eq. (37)). -/
theorem hasSum_dyckContactGenFun {z c : ℂ} (hc : c ≠ 0) (hz : ‖z‖ < asepConvRadius c⁻¹) :
    HasSum
      (fun S : ℕ ↦
        (if S = 0 then c
        else c * fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S c) * z ^ S)
      (dyckContactGenFun z c) := by
  rw [dyckContactGenFun_eq_mul_ensemble]
  refine ((hasSum_dyckExcursionEnsembleGenFun hc hz).mul_left c).congr_fun fun S ↦ ?_
  cases S with
  | zero => simp [canonicalPartition_zero_zero]
  | succ K => simp [sum_range_cp, mul_assoc]

/-- Convergent generating-function series `f̃_D(z) = ∑'_{s ≥ 1} w̃_D(s) z^s` on `‖z‖ < 1 / 4`
for unconstrained Bernoulli bridges (Eq. (53)). -/
theorem hasSum_bernoulliBridgeWeight {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun s : ℕ ↦ (bernoulliBridgeWeight (s + 1) : ℂ) * z ^ (s + 1))
      (bernoulliBridgeGenFun z) := by
  rw [bernoulliBridgeGenFun_eq_two_mul]
  refine ((hasSum_dyckExcursionWeight hz).mul_left 2).congr_fun fun s ↦ ?_
  rw [bernoulliBridgeWeight_succ, dyckExcursionWeight_succ]; push_cast; ring

/-- Exact probabilistic Bernoulli bridge weight relation `ŵ_D(s) = w̃_D(s) / 2^{2s}` for `s ≥ 1`
(Eq. (54)). -/
theorem probBridgeWeight_eq {s : ℕ} (hs : 1 ≤ s) :
    probBridgeWeight s = (bernoulliBridgeWeight s : ℝ) / 2 ^ (2 * s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_comm 1 n, probBridgeWeight_succ, bernoulliBridgeWeight_succ, Nat.cast_mul,
    Nat.cast_ofNat, ← dyckExcursionWeight_succ, dyckExcursionWeight_eq_binomial (by omega),
    show (2 : ℝ) ^ (2 * (n + 1)) = 4 ^ (n + 1) by rw [pow_mul]; norm_num]
  have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [h4]

/-- Convergent probabilistic Bernoulli bridge excursion series `f̂_D(z) = ∑'_{s ≥ 1} ŵ_D(s) z^s`
on `‖z‖ < 1` (Eq. (54)). -/
theorem hasSum_probBridgeWeight {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun s : ℕ ↦ (probBridgeWeight (s + 1) : ℂ) * z ^ (s + 1))
      (probBridgeGenFun z) := by
  convert hasSum_binomialWeight (θ := 1 / 2) (a := 1) (σ := 1) (by norm_num) hz using 1
  · ext s; simp [binomialWeight_succ, probBridgeWeight_succ]
  · simp [binomialGenFun_apply, probBridgeGenFun_apply]

/-- Canonical partition identity `Z_{S,N}(w̃_D) = 2^N Z_{S,N}(w_D)` for Bernoulli bridges
(Eq. (53)). -/
theorem canonicalPartition_bernoulliBridge_eq (S N : ℕ) :
    canonicalPartition (fun s ↦ (bernoulliBridgeWeight s : ℂ)) S N =
      (2 : ℂ) ^ N * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N := by
  induction N generalizing S with
  | zero => cases S <;> simp
  | succ N ih =>
    simp only [canonicalPartition_succ_boxes, pow_succ', mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hs).1
    rw [Nat.add_comm 1 k, bernoulliBridgeWeight_succ, dyckExcursionWeight_succ, ih (S - (k + 1))]
    push_cast; ring

/-- Fixed-particle partition identity `Z_S(w̃_D; u) = Z_S(w_D; 2u)` (Eq. (53)). -/
theorem fixedParticlePartition_bernoulliBridge_eq (S : ℕ) (u : ℂ) :
    fixedParticlePartition (fun s ↦ (bernoulliBridgeWeight s : ℂ)) S u =
      fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (2 * u) := by
  simp only [fixedParticlePartition_def]
  exact Finset.sum_congr rfl fun N _ ↦ by rw [canonicalPartition_bernoulliBridge_eq, mul_pow]; ring

/-- Grand-canonical Bernoulli bridge identity `F̃_D(z, u) = F_D(z, 2u)` (Eq. (53)). -/
theorem bernoulliBridgeEnsembleGenFun_eq (z u : ℂ) :
    bernoulliBridgeEnsembleGenFun z u = dyckExcursionEnsembleGenFun z (2 * u) := by
  simp only [bernoulliBridgeEnsembleGenFun_apply, dyckExcursionEnsembleGenFun_apply,
    bernoulliBridgeGenFun_eq_two_mul]
  ring

/-- Grand-canonical Bernoulli bridge expansion `F̃_D(z, u) = 1 + ∑_{S ≥ 1} Z_S(w̃_D; u) z^S` on
`‖z‖ < asepConvRadius (2 * u)⁻¹` (Eq. (53)). -/
theorem hasSum_bernoulliBridgeEnsembleGenFun {z u : ℂ} (hu : u ≠ 0)
    (hz : ‖z‖ < asepConvRadius (2 * u)⁻¹) :
    HasSum
      (fun S : ℕ ↦
        (if S = 0 then (1 : ℂ)
        else fixedParticlePartition (fun s ↦ (bernoulliBridgeWeight s : ℂ)) S u) * z ^ S)
      (bernoulliBridgeEnsembleGenFun z u) := by
  rw [bernoulliBridgeEnsembleGenFun_eq]
  refine (hasSum_dyckExcursionEnsembleGenFun (mul_ne_zero two_ne_zero hu) hz).congr_fun
    fun S ↦ ?_
  cases S with
  | zero => simp [canonicalPartition_zero_zero]
  | succ K => simp [fixedParticlePartition_bernoulliBridge_eq, sum_range_cp]

end Papers.arxiv_2501_14953
