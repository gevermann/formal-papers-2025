module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Imre Péter Tóth,
"Lonely passenger problem: the more buses there are, the more lonely passengers there will be",
arXiv:2501.05758 (v1), https://arxiv.org/abs/2501.05758v1.
Original paper copyright (c) 2025 Imre Péter Tóth, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import TauCeti.Probability.StochasticOrder

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Probability.UniformSampling

/-!
# Lonely Passenger Model, Stochastic Dominance, and Conditioning Reductions

This module formalizes the probability spaces, random variables, stochastic dominance relations,
and conditioning reductions for the lonely passenger problem of Imre Péter Tóth
(`arXiv:2501.05758v1`).

Given `n` passengers choosing independently and uniformly among `k` buses, `BusConfig k n`
(`Fin n → Fin k`) carries the uniform probability measure `busProb k n`. As passengers arrive
at times `m = 0, 1, …, n`, we track the set `occupiedBuses k n m` of occupied buses, its
cardinality `nonemptyBusCount k n m` ($N^{(k)}_m$), per-bus counts `busOccupancy k n m`, and the
count `lonelyCount k n m` ($L^{(k)}_m$) of passengers currently travelling alone. We establish
the one-step transition identities, the prime-power non-coincidence lemma between `k`-bus and
`(k + 1)`-bus event probabilities, the conditioned no-empty-buses law `noEmptyProb k n`, and the
symmetry reduction identifying `busProb k n` conditioned on $\{N^{(k)}_n = l\}$ with
`noEmptyProb l n` on permutation-invariant observables.

## Main declarations

- `Papers.arxiv_2501_05758.BusConfig`, `Papers.arxiv_2501_05758.busChoice`,
  `Papers.arxiv_2501_05758.busProb`, `Papers.arxiv_2501_05758.iIndepFun_busChoice`,
  `Papers.arxiv_2501_05758.hasLaw_busChoice`: finite configuration space $\Omega^{(k,n)}$ and
  uniform law $\mathbb{P}_{k,n}$.
- `Papers.arxiv_2501_05758.occupiedBuses`, `Papers.arxiv_2501_05758.nonemptyBusCount`,
  `Papers.arxiv_2501_05758.busOccupancy`, `Papers.arxiv_2501_05758.lonelyCount`,
  `Papers.arxiv_2501_05758.somePassengerLonelyProb`: arrival-time occupancy and lonely-passenger
  random variables $N^{(k)}_m$, $L^{(k)}_m$, and $p_{n,k}$.
- `Papers.arxiv_2501_05758.StochDomRV`, `Papers.arxiv_2501_05758.StrictStochDomRV`,
  `Papers.arxiv_2501_05758.StochDomNat`, `Papers.arxiv_2501_05758.StochDomProc`: first-order
  stochastic dominance for real random variables, $\mathbb{N}$-valued random variables, and
  finite-horizon $\mathbb{N}$-valued stochastic processes.
- `Papers.arxiv_2501_05758.busProb_real_eq_zero_or_one_of_eq`,
  `Papers.arxiv_2501_05758.busProb_real_ne`: coprime denominator non-equality between
  $\mathbb{P}_{k,n}(A)$ and $\mathbb{P}_{k+1,n}(B)$.
- `Papers.arxiv_2501_05758.noEmptyEvent`, `Papers.arxiv_2501_05758.noEmptyProb`,
  `Papers.arxiv_2501_05758.tildeN`, `Papers.arxiv_2501_05758.tildeL`,
  `Papers.arxiv_2501_05758.busProb_cond_nonemptyBusCount_eq_noEmptyProb`,
  `Papers.arxiv_2501_05758.busProb_cond_map_nonemptyBusCount_eq_noEmptyProb`: the no-empty-buses
  model $\mathbb{P}^{\mathrm{NE}}_{k,n}$ and the conditioning reduction from $\{N^{(k)}_n = l\}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2501.05758v1`):

- `\label{sec:statement}` and `\label{sec:model}` (`§1.1` and `§2.1`): `BusConfig`, `busChoice`,
  `busProb`, `occupiedBuses`, `nonemptyBusCount`, `busOccupancy`,
  `lonelyCount`, `somePassengerLonelyProb`, `StochDomRV`, `StrictStochDomRV`, `StochDomNat`,
  `StochDomProc`.
- `\label{lem:prob_not_equal}` (`§2.2`, Lemma 2.3): `busProb_real_eq_zero_or_one_of_eq`,
  `busProb_real_ne`.
- `\label{sec:noempty}` (`§2.3`), `\label{eq:prob-NE-Xx}`: `noEmptyEvent`,
  `noEmptyProb`, `noEmptyProb_eq_cond_busProb`, `noEmptyProb_preimage_eq_cond`.
- `\label{conv:Ntilde}` (`§4`, Convention 4.1 & Proposition 4.5): `tildeN`, `tildeL`.
- `\label{lem:conditioning_on_N_equals_l}` (`§2.4`, Lemma 2.4) and Remark 2.5:
  `busProb_cond_nonemptyBusCount_eq_noEmptyProb`,
  `busProb_cond_real_nonemptyBusCount_eq_noEmptyProb`,
  `busProb_cond_map_nonemptyBusCount_eq_noEmptyProb`,
  `remark_cond_nonemptyBusCount_le_two_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_05758

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

/-! ### Sample space and uniform bus choices -/

/-- The finite configuration space $\Omega^{(k,n)} = \{0, \dots, k - 1\}^n$ assigning each of `n`
passengers to one of `k` buses. -/
abbrev BusConfig (k n : ℕ) : Type := Fin n → Fin k

/-- The bus index $B^{(k)}_u(\omega) = \omega(u)$ chosen by passenger `u : Fin n`. -/
def busChoice (k n : ℕ) (u : Fin n) (ω : BusConfig k n) : Fin k := ω u

theorem busChoice_def (k n : ℕ) (u : Fin n) : busChoice k n u = fun ω ↦ ω u := rfl

@[simp, grind =]
theorem busChoice_apply (k n : ℕ) (u : Fin n) (ω : BusConfig k n) :
    busChoice k n u ω = ω u := rfl

/-- Coordinate bus choice `busChoice k n u` is measurable on `BusConfig k n`. -/
@[fun_prop]
theorem measurable_busChoice (k n : ℕ) (u : Fin n) : Measurable (busChoice k n u) :=
  measurable_pi_apply u

/-- The uniform probability measure $\mathbb{P}_{k,n}$ on `BusConfig k n`. -/
noncomputable def busProb (k n : ℕ) : Measure (BusConfig k n) := uniformOn Set.univ

theorem busProb_def (k n : ℕ) : busProb k n = uniformOn Set.univ := rfl

/-- The uniform configuration measure `busProb k n` is always finite. -/
instance instIsFiniteMeasureBusProb (k n : ℕ) : IsFiniteMeasure (busProb k n) := by
  rw [busProb_def]; infer_instance

/-- When `1 ≤ k`, `busProb k n` is a probability measure on `BusConfig k n`. -/
theorem isProbabilityMeasure_busProb {k n : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (busProb k n) :=
  isProbabilityMeasure_uniformOn Set.finite_univ ⟨fun _ ↦ ⟨0, hk⟩, Set.mem_univ _⟩

/-- Typeclass instance providing `IsProbabilityMeasure (busProb k n)` whenever `[NeZero k]`. -/
instance instIsProbabilityMeasureBusProb (k n : ℕ) [NeZero k] :
    IsProbabilityMeasure (busProb k n) :=
  isProbabilityMeasure_busProb (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

/-- For `1 ≤ k`, the extended-nonnegative-real mass of `A` under `busProb k n` is the number of
configurations in `A` divided by `k ^ n`. -/
theorem busProb_apply {k n : ℕ} (hk : 1 ≤ k) (A : Set (BusConfig k n))
    [DecidablePred (· ∈ A)] :
    busProb k n A =
      (#(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ A) : ℝ≥0∞) / (k : ℝ≥0∞) ^ n := by
  have hk_ne : (k : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have hk_top : (k : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  let sA : Finset (BusConfig k n) := Finset.univ.filter fun ω ↦ ω ∈ A
  have hsA : (sA : Set (BusConfig k n)) = A := by ext ω; simp [sA]
  have hcard : #(Finset.univ : Finset (BusConfig k n)) = k ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [ENNReal.eq_div_iff hk_ne hk_top]
  conv_lhs => rw [busProb_def, ← hsA, ← Finset.coe_univ, uniformOn_apply_finset]
  rw [Finset.univ_inter sA, hcard, Nat.cast_pow, mul_comm ((k : ℝ≥0∞) ^ n),
    ENNReal.div_mul_cancel hk_ne hk_top]

/-- For `1 ≤ k`, the real-valued probability of `A` under `busProb k n` equals the cardinality of
configurations in `A` divided by `(k : ℝ) ^ n`. -/
theorem busProb_real_apply {k n : ℕ} (hk : 1 ≤ k) (A : Set (BusConfig k n))
    [DecidablePred (· ∈ A)] :
    (busProb k n).real A =
      (#(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ A) : ℝ) / (k : ℝ) ^ n := by
  rw [Measure.real, busProb_apply hk A, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Decidability-free form of `busProb_real_apply` in terms of `Set.ncard`. -/
theorem busProb_real_apply_ncard {k n : ℕ} (hk : 1 ≤ k) (A : Set (BusConfig k n)) :
    (busProb k n).real A = (A.ncard : ℝ) / (k : ℝ) ^ n := by
  classical
  rw [busProb_real_apply hk A, Set.ncard_eq_toFinset_card _ (Set.toFinite A)]
  have hfin : A.toFinite.toFinset = Finset.univ.filter (fun ω : BusConfig k n ↦ ω ∈ A) := by
    ext ω; simp
  rw [hfin]

/-- For `1 ≤ k`, every single configuration has `busProb k n`-mass `1 / k ^ n`. -/
theorem busProb_singleton {k n : ℕ} (hk : 1 ≤ k) (ω : BusConfig k n) :
    busProb k n {ω} = 1 / (k : ℝ≥0∞) ^ n := by
  classical
  rw [busProb_apply hk {ω}]
  have hfilt :
      (Finset.univ.filter fun ω' : BusConfig k n ↦ ω' ∈ ({ω} : Set (BusConfig k n))) = {ω} := by
    ext ω'; simp
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- For `1 ≤ k`, every single configuration has real probability `1 / (k : ℝ) ^ n` under
`busProb k n`. -/
theorem busProb_real_singleton {k n : ℕ} (hk : 1 ≤ k) (ω : BusConfig k n) :
    (busProb k n).real {ω} = 1 / (k : ℝ) ^ n := by
  rw [Measure.real, busProb_singleton hk ω, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- When `1 ≤ k`, `busProb k n` coincides with the `n`-fold product of the uniform probability
measure on `Fin k`. -/
theorem busProb_eq_pi {k n : ℕ} (hk : 1 ≤ k) :
    busProb k n = Measure.pi (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin k))) := by
  let μ₀ : Measure (Fin k) := uniformOn Set.univ
  let _ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hk⟩, Set.mem_univ _⟩
  have hμ₀_sing : ∀ b : Fin k, μ₀ {b} = 1 / (k : ℝ≥0∞) := fun b ↦ by
    have hb : ({b} : Set (Fin k)) = (({b} : Finset (Fin k)) : Set (Fin k)) := by simp
    rw [show μ₀ = uniformOn (Finset.univ : Finset (Fin k)) by simp [μ₀], hb,
      uniformOn_apply_finset]
    simp
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [busProb_singleton hk ω]
  have hset : ({ω} : Set (BusConfig k n)) = Set.univ.pi (fun u : Fin n ↦ {ω u}) := by
    ext ω'; simp [funext_iff]
  rw [hset, Measure.pi_pi]
  change 1 / (k : ℝ≥0∞) ^ n = ∏ u : Fin n, μ₀ {ω u}
  simp_rw [hμ₀_sing]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, one_div, ENNReal.inv_pow]

/-- Under `busProb k n` for `1 ≤ k`, the passenger bus choices `busChoice k n` are mutually
independent. -/
theorem iIndepFun_busChoice {k n : ℕ} (hk : 1 ≤ k) :
    iIndepFun (busChoice k n) (busProb k n) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hk⟩, Set.mem_univ _⟩
  rw [busProb_eq_pi hk]
  exact iIndepFun_pi fun _ : Fin n ↦ (aemeasurable_id : AEMeasurable id _)

/-- Under `busProb k n` for `1 ≤ k`, each passenger's choice `busChoice k n u` has the uniform
distribution on `Fin k`. -/
theorem hasLaw_busChoice {k n : ℕ} (hk : 1 ≤ k) (u : Fin n) :
    HasLaw (busChoice k n u) (uniformOn (Set.univ : Set (Fin k))) (busProb k n) := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin k))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hk⟩, Set.mem_univ _⟩
  rw [busProb_eq_pi hk]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin k))) u).hasLaw

/-! ### Occupied buses, nonempty bus counts, and lonely passenger counts -/

/-- The finite set of buses occupied by at least one of the first `m` arriving passengers. -/
def occupiedBuses (k n m : ℕ) (ω : BusConfig k n) : Finset (Fin k) :=
  (Finset.univ.filter fun u : Fin n ↦ u.1 < m).image ω

theorem occupiedBuses_def (k n m : ℕ) (ω : BusConfig k n) :
    occupiedBuses k n m ω = (Finset.univ.filter fun u : Fin n ↦ u.1 < m).image ω := rfl

@[simp, grind =]
theorem mem_occupiedBuses {k n m : ℕ} {ω : BusConfig k n} {b : Fin k} :
    b ∈ occupiedBuses k n m ω ↔ ∃ u : Fin n, u.1 < m ∧ ω u = b := by
  simp [occupiedBuses_def]

@[simp]
theorem occupiedBuses_zero (k n : ℕ) (ω : BusConfig k n) : occupiedBuses k n 0 ω = ∅ := by
  ext b; simp

/-- At time `m = n`, `occupiedBuses k n n ω` is the full image of `ω`. -/
theorem occupiedBuses_self (k n : ℕ) (ω : BusConfig k n) :
    occupiedBuses k n n ω = Finset.univ.image ω := by
  ext b; simp

/-- When passenger `m < n` arrives, `occupiedBuses` inserts `ω ⟨m, hm⟩`. -/
theorem occupiedBuses_succ_of_lt {k n m : ℕ} (hm : m < n) (ω : BusConfig k n) :
    occupiedBuses k n (m + 1) ω = insert (ω ⟨m, hm⟩) (occupiedBuses k n m ω) := by
  have hfilt : (Finset.univ.filter fun u : Fin n ↦ u.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun u : Fin n ↦ u.1 < m) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [occupiedBuses_def, occupiedBuses_def, hfilt, Finset.image_insert]

/-- For `n ≤ m`, all `n` passengers have already arrived, so `occupiedBuses k n m ω` equals
`occupiedBuses k n n ω`. -/
theorem occupiedBuses_of_le {k n m : ℕ} (hnm : n ≤ m) (ω : BusConfig k n) :
    occupiedBuses k n m ω = occupiedBuses k n n ω := by
  ext b
  simp only [mem_occupiedBuses]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, u.2, hu⟩, fun ⟨u, hu, hω⟩ ↦ ⟨u, lt_of_lt_of_le hu hnm, hω⟩⟩

/-- The number $N^{(k)}_m(\omega)$ of nonempty buses after `m` passengers have arrived. -/
def nonemptyBusCount (k n m : ℕ) (ω : BusConfig k n) : ℕ := #(occupiedBuses k n m ω)

theorem nonemptyBusCount_def (k n m : ℕ) (ω : BusConfig k n) :
    nonemptyBusCount k n m ω = #(occupiedBuses k n m ω) := rfl

@[simp]
theorem nonemptyBusCount_zero (k n : ℕ) (ω : BusConfig k n) : nonemptyBusCount k n 0 ω = 0 := by
  simp [nonemptyBusCount_def]

/-- After the first passenger arrives (`1 ≤ n`), exactly one bus is nonempty. -/
theorem nonemptyBusCount_one {k n : ℕ} (hn : 1 ≤ n) (ω : BusConfig k n) :
    nonemptyBusCount k n 1 ω = 1 := by
  rw [nonemptyBusCount_def, occupiedBuses_succ_of_lt hn, occupiedBuses_zero]; simp

/-- One-step recursion for `nonemptyBusCount`: when passenger `m < n` arrives, the count of
nonempty buses stays unchanged if `ω ⟨m, hm⟩` was already occupied and increases by `1`
otherwise. -/
theorem nonemptyBusCount_succ_of_lt {k n m : ℕ} (hm : m < n) (ω : BusConfig k n) :
    nonemptyBusCount k n (m + 1) ω =
      nonemptyBusCount k n m ω + if ω ⟨m, hm⟩ ∈ occupiedBuses k n m ω then 0 else 1 := by
  rw [nonemptyBusCount_def, nonemptyBusCount_def, occupiedBuses_succ_of_lt hm]
  by_cases h : ω ⟨m, hm⟩ ∈ occupiedBuses k n m ω
  · simp only [h, ↓reduceIte, Finset.insert_eq_of_mem, add_zero]
  · simp only [h, ↓reduceIte, not_false_eq_true, Finset.card_insert_of_notMem]

/-- Each arriving passenger increases `nonemptyBusCount` by either `0` or `1` (pure birth step). -/
theorem nonemptyBusCount_le_step {k n m : ℕ} (hm : m < n) (ω : BusConfig k n) :
    nonemptyBusCount k n m ω ≤ nonemptyBusCount k n (m + 1) ω ∧
      nonemptyBusCount k n (m + 1) ω ≤ nonemptyBusCount k n m ω + 1 := by
  rw [nonemptyBusCount_succ_of_lt hm]; split_ifs <;> omega

/-- After `m` arrivals, at most `m` buses can be nonempty. -/
theorem nonemptyBusCount_le_time (k n m : ℕ) (ω : BusConfig k n) :
    nonemptyBusCount k n m ω ≤ m := by
  rw [nonemptyBusCount_def, occupiedBuses_def]
  refine Finset.card_image_le.trans ?_
  have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  rw [← Finset.card_image_of_injective _ hinj]
  refine (Finset.card_le_card (t := Finset.range m) fun x hx ↦ ?_).trans (by simp)
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2

/-- The number of nonempty buses is at most the total number `k` of buses. -/
theorem nonemptyBusCount_le_buses (k n m : ℕ) (ω : BusConfig k n) :
    nonemptyBusCount k n m ω ≤ k := by
  rw [nonemptyBusCount_def]; exact (Finset.card_le_univ _).trans (by simp)

/-- Whenever `1 ≤ m` and `1 ≤ n`, at least one bus is nonempty at time `m`. -/
theorem nonemptyBusCount_pos {k n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ω : BusConfig k n) :
    1 ≤ nonemptyBusCount k n m ω :=
  Finset.card_pos.mpr ⟨ω ⟨0, hn⟩, mem_occupiedBuses.mpr ⟨⟨0, hn⟩, hm, rfl⟩⟩

/-- Permuting the bus labels leaves `nonemptyBusCount` unchanged at every arrival time `m`. -/
theorem nonemptyBusCount_comp_perm {k n m : ℕ} (π : Equiv.Perm (Fin k)) (ω : BusConfig k n) :
    nonemptyBusCount k n m (π ∘ ω) = nonemptyBusCount k n m ω := by
  rw [nonemptyBusCount_def, nonemptyBusCount_def, occupiedBuses_def, occupiedBuses_def,
    ← Finset.image_image, Finset.card_image_of_injective _ π.injective]

/-- Embedding an `l`-bus configuration into `k` buses (`l ≤ k`) via `Fin.castLE hlk` preserves
`nonemptyBusCount` at every arrival time `m`. -/
theorem nonemptyBusCount_comp_castLE {l k n m : ℕ} (hlk : l ≤ k) (ω : BusConfig l n) :
    nonemptyBusCount k n m (Fin.castLE hlk ∘ ω) = nonemptyBusCount l n m ω := by
  rw [nonemptyBusCount_def, nonemptyBusCount_def, occupiedBuses_def, occupiedBuses_def,
    ← Finset.image_image, Finset.card_image_of_injective _ (Fin.castLE_injective hlk)]

/-- The nonempty bus count `nonemptyBusCount k n m` is measurable on `BusConfig k n`. -/
@[fun_prop]
theorem measurable_nonemptyBusCount (k n m : ℕ) : Measurable (nonemptyBusCount k n m) :=
  Measurable.of_discrete

/-- The number of passengers on bus `b : Fin k` after the first `m` passengers have arrived. -/
def busOccupancy (k n m : ℕ) (ω : BusConfig k n) (b : Fin k) : ℕ :=
  #{u : Fin n | u.1 < m ∧ ω u = b}

theorem busOccupancy_def (k n m : ℕ) (ω : BusConfig k n) (b : Fin k) :
    busOccupancy k n m ω b = #{u : Fin n | u.1 < m ∧ ω u = b} := rfl

@[simp]
theorem busOccupancy_zero (k n : ℕ) (ω : BusConfig k n) (b : Fin k) :
    busOccupancy k n 0 ω b = 0 := by
  simp [busOccupancy_def]

/-- When passenger `m < n` arrives, `busOccupancy` increases by `1` on bus `ω ⟨m, hm⟩` and stays
unchanged on all other buses. -/
theorem busOccupancy_succ_of_lt {k n m : ℕ} (hm : m < n) (ω : BusConfig k n) (b : Fin k) :
    busOccupancy k n (m + 1) ω b =
      busOccupancy k n m ω b + if ω ⟨m, hm⟩ = b then 1 else 0 := by
  rw [busOccupancy_def, busOccupancy_def]
  by_cases hb : ω ⟨m, hm⟩ = b
  · simp only [hb, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun u : Fin n ↦ u.1 < m + 1 ∧ ω u = b) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun u : Fin n ↦ u.1 < m ∧ ω u = b) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun ⟨hu, hω⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hlt, hω⟩
      · rcases h with rfl | ⟨hlt, hω⟩
        · exact ⟨Nat.lt_succ_self m, hb⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hω⟩
    have hnotMem :
        (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun u : Fin n ↦ u.1 < m ∧ ω u = b) := by simp
    rw [hfilt, Finset.card_insert_of_notMem hnotMem]
  · simp only [hb, ↓reduceIte, add_zero]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hu, hω⟩ ↦ ⟨?_, hω⟩, fun ⟨hu, hω⟩ ↦ ⟨Nat.lt_succ_of_lt hu, hω⟩⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with heq | hlt
    · have hu_eq : u = ⟨m, hm⟩ := Fin.ext heq
      exact absurd (hu_eq ▸ hω) hb
    · exact hlt

/-- Bus `b` has positive occupancy at time `m` if and only if `b ∈ occupiedBuses k n m ω`. -/
theorem busOccupancy_pos_iff_mem_occupiedBuses {k n m : ℕ} {ω : BusConfig k n} {b : Fin k} :
    0 < busOccupancy k n m ω b ↔ b ∈ occupiedBuses k n m ω := by
  rw [busOccupancy_def, Finset.card_pos, Finset.Nonempty, mem_occupiedBuses]; simp

theorem busOccupancy_eq_zero_iff_notMem_occupiedBuses {k n m : ℕ} {ω : BusConfig k n}
    {b : Fin k} :
    busOccupancy k n m ω b = 0 ↔ b ∉ occupiedBuses k n m ω := by
  rw [← busOccupancy_pos_iff_mem_occupiedBuses]; omega

/-- The number $L^{(k)}_m(\omega)$ of lonely passengers (passengers who share their bus with none
of the other arrived passengers) after `m` passengers have arrived. -/
def lonelyCount (k n m : ℕ) (ω : BusConfig k n) : ℕ :=
  #{u : Fin n | u.1 < m ∧ ∀ v : Fin n, v.1 < m → v ≠ u → ω u ≠ ω v}

theorem lonelyCount_def (k n m : ℕ) (ω : BusConfig k n) :
    lonelyCount k n m ω =
      #{u : Fin n | u.1 < m ∧ ∀ v : Fin n, v.1 < m → v ≠ u → ω u ≠ ω v} := rfl

@[simp]
theorem lonelyCount_zero (k n : ℕ) (ω : BusConfig k n) : lonelyCount k n 0 ω = 0 := by
  simp [lonelyCount_def]

/-- After the first passenger arrives (`1 ≤ n`), that passenger is alone, so `lonelyCount = 1`. -/
theorem lonelyCount_one {k n : ℕ} (hn : 1 ≤ n) (ω : BusConfig k n) :
    lonelyCount k n 1 ω = 1 := by
  rw [lonelyCount_def]
  have hfilt :
      Finset.univ.filter (fun u : Fin n ↦ u.1 < 1 ∧ ∀ v : Fin n, v.1 < 1 → v ≠ u → ω u ≠ ω v) =
        {⟨0, hn⟩} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    refine ⟨fun ⟨hu, _⟩ ↦ by omega, fun hu ↦ ⟨by omega, fun v hv hne ↦ ?_⟩⟩
    exact absurd (Fin.ext (by omega : v.1 = u.1)) hne
  rw [hfilt, Finset.card_singleton]

/-- Equivalence between `lonelyCount k n m ω` (number of lonely passengers up to time `m`) and the
number of buses of occupancy `1` at time `m`. -/
theorem lonelyCount_eq_card_busOccupancy_eq_one (k n m : ℕ) (ω : BusConfig k n) :
    lonelyCount k n m ω = #{b : Fin k | busOccupancy k n m ω b = 1} := by
  rw [lonelyCount_def]
  refine Finset.card_bij (fun u _ ↦ ω u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hum, huniq⟩ := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [busOccupancy_def]
    have hset : Finset.univ.filter (fun v : Fin n ↦ v.1 < m ∧ ω v = ω u) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hvm, heq⟩ ↦ by_contra fun hne ↦ huniq v hvm hne heq.symm,
        fun hvu ↦ ⟨hvu ▸ hum, congrArg ω hvu⟩⟩
    rw [hset, Finset.card_singleton]
  · intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨_, huniq₁⟩ := (Finset.mem_filter.mp hu₁).2
    obtain ⟨hu₂m, _⟩ := (Finset.mem_filter.mp hu₂).2
    by_contra hne
    exact huniq₁ u₂ hu₂m (Ne.symm hne) heq
  · intro b hb
    have hb1 : busOccupancy k n m ω b = 1 := (Finset.mem_filter.mp hb).2
    rw [busOccupancy_def, Finset.card_eq_one] at hb1
    obtain ⟨u, hu_eq⟩ := hb1
    have hum_mem : u ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m ∧ ω v = b) :=
      hu_eq ▸ Finset.mem_singleton_self u
    obtain ⟨hum, hωu⟩ := (Finset.mem_filter.mp hum_mem).2
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hum, fun v hvm hne hωeq ↦ hne ?_⟩, hωu⟩
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin n ↦ w.1 < m ∧ ω w = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvm, hωeq.symm.trans hωu⟩
    exact Finset.mem_singleton.mp (hu_eq ▸ hv_mem)

/-- Decidability of unique existence `∃! x, p x` over a finite type with decidable equality. -/
instance instDecidableExistsUniqueFintype {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] : Decidable (∃! x : α, p x) :=
  decidable_of_iff (∃ x : α, p x ∧ ∀ y : α, p y → y = x) Iff.rfl

/-- Equivalence between `lonelyCount k n m ω` and the number of buses occupied by a unique
passenger among the first `m` arrivals. -/
theorem lonelyCount_eq_card_unique_bus (k n m : ℕ) (ω : BusConfig k n) :
    lonelyCount k n m ω = #{b : Fin k | ∃! u : {u : Fin n // u.1 < m}, ω u.1 = b} := by
  rw [lonelyCount_eq_card_busOccupancy_eq_one]
  congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, busOccupancy_def, Finset.card_eq_one]
  constructor
  · rintro ⟨u, hu⟩
    have hum_mem : u ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m ∧ ω v = b) :=
      hu ▸ Finset.mem_singleton_self u
    obtain ⟨hum, hωu⟩ := (Finset.mem_filter.mp hum_mem).2
    refine ⟨⟨u, hum⟩, hωu, fun ⟨v, hvm⟩ hωv ↦ Subtype.ext ?_⟩
    have hv_mem : v ∈ Finset.univ.filter (fun w : Fin n ↦ w.1 < m ∧ ω w = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvm, hωv⟩
    exact Finset.mem_singleton.mp (hu ▸ hv_mem)
  · rintro ⟨⟨u, hum⟩, hωu, huniq⟩
    refine ⟨u, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hvm, hωv⟩ ↦ congrArg Subtype.val (huniq ⟨v, hvm⟩ hωv),
      fun hvu ↦ ⟨hvu ▸ hum, hvu ▸ hωu⟩⟩

/-- At time `m = n`, `lonelyCount k n n ω` equals the number of buses occupied by a unique
passenger among all `n` passengers. -/
theorem lonelyCount_self_eq_card_unique_bus (k n : ℕ) (ω : BusConfig k n) :
    lonelyCount k n n ω = #{b : Fin k | ∃! u : Fin n, ω u = b} := by
  rw [lonelyCount_eq_card_unique_bus]
  congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨u, _⟩, hωu, huniq⟩ ↦
      ⟨u, hωu, fun v hωv ↦ congrArg Subtype.val (huniq ⟨v, v.2⟩ hωv)⟩,
    fun ⟨u, hωu, huniq⟩ ↦ ⟨⟨u, u.2⟩, hωu, fun ⟨v, _⟩ hωv ↦ Subtype.ext (huniq v hωv)⟩⟩

/-- Every bus with a lonely passenger is nonempty, so `lonelyCount ≤ nonemptyBusCount`. -/
theorem lonelyCount_le_nonemptyBusCount (k n m : ℕ) (ω : BusConfig k n) :
    lonelyCount k n m ω ≤ nonemptyBusCount k n m ω := by
  rw [lonelyCount_eq_card_busOccupancy_eq_one, nonemptyBusCount_def]
  refine Finset.card_le_card fun b hb ↦ ?_
  have hb1 : busOccupancy k n m ω b = 1 := (Finset.mem_filter.mp hb).2
  exact busOccupancy_pos_iff_mem_occupiedBuses.mp (by omega)

/-- If some bus `b` has occupancy `1` at time `m`, then `1 ≤ lonelyCount k n m ω`. -/
theorem lonelyCount_pos_of_busOccupancy_eq_one {k n m : ℕ} {ω : BusConfig k n} {b : Fin k}
    (hb : busOccupancy k n m ω b = 1) :
    1 ≤ lonelyCount k n m ω := by
  rw [lonelyCount_eq_card_busOccupancy_eq_one]
  exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩

/-- One-step transition identity for `lonelyCount`: when passenger `m < n` chooses bus
`b₀ = ω ⟨m, hm⟩`, `lonelyCount` increases by `1` if `b₀` was empty, decreases by `1` if `b₀` had
occupancy `1`, and remains unchanged if `b₀` had occupancy at least `2`. -/
theorem lonelyCount_succ_of_lt {k n m : ℕ} (hm : m < n) (ω : BusConfig k n) :
    lonelyCount k n (m + 1) ω =
      if busOccupancy k n m ω (ω ⟨m, hm⟩) = 0 then lonelyCount k n m ω + 1
      else if busOccupancy k n m ω (ω ⟨m, hm⟩) = 1 then lonelyCount k n m ω - 1
      else lonelyCount k n m ω := by
  let S : ℕ → Finset (Fin k) := fun t ↦ Finset.univ.filter fun b ↦ busOccupancy k n t ω b = 1
  rw [lonelyCount_eq_card_busOccupancy_eq_one k n (m + 1) ω,
    lonelyCount_eq_card_busOccupancy_eq_one k n m ω]
  change #(S (m + 1)) =
    if busOccupancy k n m ω (ω ⟨m, hm⟩) = 0 then #(S m) + 1
    else if busOccupancy k n m ω (ω ⟨m, hm⟩) = 1 then #(S m) - 1
    else #(S m)
  by_cases h0 : busOccupancy k n m ω (ω ⟨m, hm⟩) = 0
  · simp only [h0, ↓reduceIte]
    have hnotMem : ω ⟨m, hm⟩ ∉ S m := by simp [S, h0]
    have hS : S (m + 1) = insert (ω ⟨m, hm⟩) (S m) := by
      ext b
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        busOccupancy_succ_of_lt hm]
      by_cases hb : b = ω ⟨m, hm⟩
      · subst hb; simp [h0]
      · simp [Ne.symm hb, hb]
    rw [hS, Finset.card_insert_of_notMem hnotMem]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : busOccupancy k n m ω (ω ⟨m, hm⟩) = 1
    · simp only [h1, ↓reduceIte]
      have hMem : ω ⟨m, hm⟩ ∈ S m := by simp [S, h1]
      have hS : S (m + 1) = (S m).erase (ω ⟨m, hm⟩) := by
        ext b
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          busOccupancy_succ_of_lt hm]
        by_cases hb : b = ω ⟨m, hm⟩
        · subst hb; simp [h1]
        · simp [Ne.symm hb, hb]
      rw [hS, Finset.card_erase_of_mem hMem]
    · simp only [h1, ↓reduceIte]
      have h2 : 2 ≤ busOccupancy k n m ω (ω ⟨m, hm⟩) := by omega
      have hS : S (m + 1) = S m := by
        ext b
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, busOccupancy_succ_of_lt hm]
        by_cases hb : b = ω ⟨m, hm⟩
        · subst hb; simp only [↓reduceIte]; omega
        · simp [Ne.symm hb]
      rw [hS]

/-- If passenger `m < n` boards a previously empty bus, `lonelyCount` increases by `1`. -/
theorem lonelyCount_succ_of_notMem_occupiedBuses {k n m : ℕ} (hm : m < n) {ω : BusConfig k n}
    (h : ω ⟨m, hm⟩ ∉ occupiedBuses k n m ω) :
    lonelyCount k n (m + 1) ω = lonelyCount k n m ω + 1 := by
  have h0 : busOccupancy k n m ω (ω ⟨m, hm⟩) = 0 :=
    busOccupancy_eq_zero_iff_notMem_occupiedBuses.mpr h
  rw [lonelyCount_succ_of_lt hm]; simp only [h0, ↓reduceIte]

/-- If passenger `m < n` boards a bus of occupancy `1`, `lonelyCount` decreases by `1`. -/
theorem lonelyCount_succ_of_busOccupancy_eq_one {k n m : ℕ} (hm : m < n) {ω : BusConfig k n}
    (h : busOccupancy k n m ω (ω ⟨m, hm⟩) = 1) :
    lonelyCount k n (m + 1) ω = lonelyCount k n m ω - 1 := by
  rw [lonelyCount_succ_of_lt hm]; simp only [h, Nat.one_ne_zero, ↓reduceIte]

/-- If passenger `m < n` boards a bus of occupancy at least `2`, `lonelyCount` stays unchanged. -/
theorem lonelyCount_succ_of_two_le_busOccupancy {k n m : ℕ} (hm : m < n) {ω : BusConfig k n}
    (h : 2 ≤ busOccupancy k n m ω (ω ⟨m, hm⟩)) :
    lonelyCount k n (m + 1) ω = lonelyCount k n m ω := by
  have h0 : busOccupancy k n m ω (ω ⟨m, hm⟩) ≠ 0 := by omega
  have h1 : busOccupancy k n m ω (ω ⟨m, hm⟩) ≠ 1 := by omega
  rw [lonelyCount_succ_of_lt hm]; simp only [h0, h1, ↓reduceIte]

/-- Permuting the bus labels preserves `lonelyCount` at every arrival time `m`. -/
theorem lonelyCount_comp_perm {k n m : ℕ} (π : Equiv.Perm (Fin k)) (ω : BusConfig k n) :
    lonelyCount k n m (π ∘ ω) = lonelyCount k n m ω := by
  simp only [lonelyCount_def, Function.comp_apply, π.injective.ne_iff]

/-- Embedding an `l`-bus configuration into `k` buses (`l ≤ k`) via `Fin.castLE hlk` preserves
`lonelyCount` at every arrival time `m`. -/
theorem lonelyCount_comp_castLE {l k n m : ℕ} (hlk : l ≤ k) (ω : BusConfig l n) :
    lonelyCount k n m (Fin.castLE hlk ∘ ω) = lonelyCount l n m ω := by
  simp only [lonelyCount_def, Function.comp_apply, (Fin.castLE_injective hlk).ne_iff]

/-- The lonely passenger count `lonelyCount k n m` is measurable on `BusConfig k n`. -/
@[fun_prop]
theorem measurable_lonelyCount (k n m : ℕ) : Measurable (lonelyCount k n m) :=
  Measurable.of_discrete

/-- The probability $p_{n,k} = \mathbb{P}_{k,n}(L^{(k)}_n > 0)$ that at least one passenger travels
alone when `n` passengers choose independently and uniformly among `k` buses. -/
noncomputable def somePassengerLonelyProb (n k : ℕ) : ℝ :=
  (busProb k n).real {ω | 0 < lonelyCount k n n ω}

theorem somePassengerLonelyProb_def (n k : ℕ) :
    somePassengerLonelyProb n k = (busProb k n).real {ω | 0 < lonelyCount k n n ω} := rfl

/-- With a single passenger (`n = 1`) and `1 ≤ k` buses, the probability that someone travels
alone is `1`. -/
theorem somePassengerLonelyProb_one {k : ℕ} (hk : 1 ≤ k) :
    somePassengerLonelyProb 1 k = 1 := by
  let _ := isProbabilityMeasure_busProb (n := 1) hk
  rw [somePassengerLonelyProb_def]
  have huniv : {ω : BusConfig k 1 | 0 < lonelyCount k 1 1 ω} = Set.univ := by
    ext ω; simp [lonelyCount_one le_rfl ω]
  rw [huniv, probReal_univ]

/-! ### Stochastic dominance for real random variables, natural random variables, and processes -/

/-- First-order stochastic dominance $X \succcurlyeq Y$ between real-valued random variables `X`
under `P₁` and `Y` under `P₂`: for every threshold `u : ℝ`,
`P₂.real {ω | u ≤ Y ω} ≤ P₁.real {ω | u ≤ X ω}`. -/
def StochDomRV {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  ∀ u : ℝ, P₂.real {ω | u ≤ Y ω} ≤ P₁.real {ω | u ≤ X ω}

theorem stochDomRV_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StochDomRV P₁ X P₂ Y = ∀ u : ℝ, P₂.real {ω | u ≤ Y ω} ≤ P₁.real {ω | u ≤ X ω} := rfl

@[simp, grind =]
theorem stochDomRV_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X : Ω₁ → ℝ} {P₂ : Measure Ω₂} {Y : Ω₂ → ℝ} :
    StochDomRV P₁ X P₂ Y ↔ ∀ u : ℝ, P₂.real {ω | u ≤ Y ω} ≤ P₁.real {ω | u ≤ X ω} := Iff.rfl

/-- Strict first-order stochastic dominance $X \succ Y$ between real-valued random variables:
`StochDomRV P₁ X P₂ Y` holds and the laws `P₁.map X` and `P₂.map Y` are distinct. -/
def StrictStochDomRV {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  StochDomRV P₁ X P₂ Y ∧ P₁.map X ≠ P₂.map Y

theorem strictStochDomRV_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℝ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StrictStochDomRV P₁ X P₂ Y = (StochDomRV P₁ X P₂ Y ∧ P₁.map X ≠ P₂.map Y) := rfl

@[simp, grind =]
theorem strictStochDomRV_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X : Ω₁ → ℝ} {P₂ : Measure Ω₂} {Y : Ω₂ → ℝ} :
    StrictStochDomRV P₁ X P₂ Y ↔ StochDomRV P₁ X P₂ Y ∧ P₁.map X ≠ P₂.map Y := Iff.rfl

private theorem cdf_map_le_of_stochDomRV {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hdom : StochDomRV P₁ X P₂ Y) (x : ℝ) :
    cdf (P₁.map X) x ≤ cdf (P₂.map Y) x := by
  let μ₁ := P₁.map X
  let μ₂ := P₂.map Y
  have hIci : ∀ u : ℝ, μ₂ (Set.Ici u) ≤ μ₁ (Set.Ici u) := fun u ↦ by
    have hreal : P₂.real (Y ⁻¹' Set.Ici u) ≤ P₁.real (X ⁻¹' Set.Ici u) := hdom u
    rw [← map_measureReal_apply hY measurableSet_Ici,
      ← map_measureReal_apply hX measurableSet_Ici] at hreal
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ₂ _) (measure_ne_top μ₁ _)).mp hreal
  have hUnion : Set.Ioi x = ⋃ m : ℕ, Set.Ici (x + 1 / ((m : ℝ) + 1)) := by
    ext y; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
    refine ⟨fun hxy ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
      exact ⟨m, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone (fun m : ℕ ↦ Set.Ici (x + 1 / ((m : ℝ) + 1))) := fun a b hab y hy ↦ by
    simp only [Set.mem_Ici] at hy ⊢
    have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have htend₁ := MeasureTheory.tendsto_measure_iUnion_atTop hmono (μ := μ₁)
  have htend₂ := MeasureTheory.tendsto_measure_iUnion_atTop hmono (μ := μ₂)
  rw [← hUnion] at htend₁ htend₂
  have hIoi : μ₂ (Set.Ioi x) ≤ μ₁ (Set.Ioi x) :=
    le_of_tendsto_of_tendsto htend₂ htend₁ (Filter.Eventually.of_forall fun m ↦ hIci _)
  have hcompl (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      cdf μ x = 1 - μ.real (Set.Ioi x) := by
    rw [cdf_eq_real, ← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  rw [hcompl μ₁, hcompl μ₂]
  have hIoi_real : μ₂.real (Set.Ioi x) ≤ μ₁.real (Set.Ioi x) :=
    ENNReal.toReal_mono (measure_ne_top μ₁ _) hIoi
  linarith

/-- For measurable real random variables on probability spaces, strict stochastic dominance holds
if and only if weak stochastic dominance holds and strict tail inequality holds at some threshold
`u : ℝ`. -/
theorem strictStochDomRV_iff_exists_lt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    StrictStochDomRV P₁ X P₂ Y ↔
      StochDomRV P₁ X P₂ Y ∧ ∃ u : ℝ, P₂.real {ω | u ≤ Y ω} < P₁.real {ω | u ≤ X ω} := by
  refine ⟨fun ⟨hdom, hne⟩ ↦ ⟨hdom, ?_⟩, fun ⟨hdom, ⟨u, hlt⟩⟩ ↦ ⟨hdom, fun heq ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    exact hne <| Measure.eq_of_cdf_le_cdf_le (P₁.map X) (P₂.map Y)
      (cdf_map_le_of_stochDomRV hY hX hno) (cdf_map_le_of_stochDomRV hX hY hdom)
  · have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ici u)) heq
    rw [map_measureReal_apply hX measurableSet_Ici,
      map_measureReal_apply hY measurableSet_Ici] at hmap
    exact hlt.ne hmap.symm

/-- First-order stochastic dominance $X \succcurlyeq Y$ between $\mathbb{N}$-valued random
variables: for every `i : ℕ`, `P₂.real {ω | i ≤ Y ω} ≤ P₁.real {ω | i ≤ X ω}`. -/
def StochDomNat {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℕ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℕ) : Prop :=
  ∀ i : ℕ, P₂.real {ω | i ≤ Y ω} ≤ P₁.real {ω | i ≤ X ω}

theorem stochDomNat_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℕ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℕ) :
    StochDomNat P₁ X P₂ Y = ∀ i : ℕ, P₂.real {ω | i ≤ Y ω} ≤ P₁.real {ω | i ≤ X ω} := rfl

@[simp, grind =]
theorem stochDomNat_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X : Ω₁ → ℕ} {P₂ : Measure Ω₂} {Y : Ω₂ → ℕ} :
    StochDomNat P₁ X P₂ Y ↔ ∀ i : ℕ, P₂.real {ω | i ≤ Y ω} ≤ P₁.real {ω | i ≤ X ω} := Iff.rfl

/-- Stochastic dominance of $\mathbb{N}$-valued random variables agrees with real stochastic
dominance of their casts to `ℝ`. -/
theorem stochDomRV_natCast_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Ω₁ → ℕ) (P₂ : Measure Ω₂) (Y : Ω₂ → ℕ) :
    StochDomRV P₁ (fun ω ↦ (X ω : ℝ)) P₂ (fun ω ↦ (Y ω : ℝ)) ↔ StochDomNat P₁ X P₂ Y := by
  simp only [stochDomRV_iff, stochDomNat_iff]
  refine ⟨fun h i ↦ by simpa only [Nat.cast_le] using h (i : ℝ), fun h u ↦ ?_⟩
  have hsetY : {ω : Ω₂ | u ≤ (Y ω : ℝ)} = {ω : Ω₂ | ⌈u⌉₊ ≤ Y ω} := by ext ω; simp [Nat.ceil_le]
  have hsetX : {ω : Ω₁ | u ≤ (X ω : ℝ)} = {ω : Ω₁ | ⌈u⌉₊ ≤ X ω} := by ext ω; simp [Nat.ceil_le]
  rw [hsetY, hsetX]; exact h ⌈u⌉₊

/-- Coupling characterization of `StochDomNat` on probability spaces: `StochDomNat P₁ X P₂ Y`
holds if and only if there exists a coupling `π` of `P₁.map X` and `P₂.map Y` on `ℕ × ℕ`
concentrated on pairs `(z.1, z.2)` with `z.2 ≤ z.1`. -/
theorem stochDomNat_iff_exists_isCoupling {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℕ} {Y : Ω₂ → ℕ} (hX : Measurable X) (hY : Measurable Y) :
    StochDomNat P₁ X P₂ Y ↔
      ∃ π : Measure (ℕ × ℕ), TauCeti.IsCoupling π (P₁.map X) (P₂.map Y) ∧ ∀ᵐ z ∂π, z.2 ≤ z.1 := by
  constructor
  · intro hdom
    have hdomR : StochDomRV P₁ (fun ω ↦ (X ω : ℝ)) P₂ (fun ω ↦ (Y ω : ℝ)) :=
      (stochDomRV_natCast_iff P₁ X P₂ Y).mpr hdom
    have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
    have hXR : Measurable (fun ω ↦ (X ω : ℝ)) := hcast.comp hX
    have hYR : Measurable (fun ω ↦ (Y ω : ℝ)) := hcast.comp hY
    have hcdf : ∀ x : ℝ, cdf (P₁.map fun ω ↦ (X ω : ℝ)) x ≤ cdf (P₂.map fun ω ↦ (Y ω : ℝ)) x :=
      cdf_map_le_of_stochDomRV hXR hYR hdomR
    obtain ⟨πR, hπR, hleR⟩ := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le
      (P₂.map fun ω ↦ (Y ω : ℝ)) (P₁.map fun ω ↦ (X ω : ℝ))).mpr hcdf
    have hfl : Measurable (Nat.floor : ℝ → ℕ) := Nat.floor_mono.measurable
    let π : Measure (ℕ × ℕ) := (πR.map Prod.swap).map (Prod.map Nat.floor Nat.floor)
    have hid : (Nat.floor : ℝ → ℕ) ∘ (Nat.cast : ℕ → ℝ) = id := by ext m; simp
    have hmapX : (P₁.map fun ω ↦ (X ω : ℝ)).map Nat.floor = P₁.map X := by
      rw [show P₁.map (fun ω ↦ (X ω : ℝ)) = (P₁.map X).map (Nat.cast : ℕ → ℝ) from
        (Measure.map_map hcast hX).symm, Measure.map_map hfl hcast, hid, Measure.map_id]
    have hmapY : (P₂.map fun ω ↦ (Y ω : ℝ)).map Nat.floor = P₂.map Y := by
      rw [show P₂.map (fun ω ↦ (Y ω : ℝ)) = (P₂.map Y).map (Nat.cast : ℕ → ℝ) from
        (Measure.map_map hcast hY).symm, Measure.map_map hfl hcast, hid, Measure.map_id]
    have hπ : TauCeti.IsCoupling π (P₁.map X) (P₂.map Y) := by
      have hc := hπR.swap.map hfl hfl; rwa [hmapX, hmapY] at hc
    have hle : ∀ᵐ z ∂π, z.2 ≤ z.1 := by
      rw [show π = πR.map (Prod.map Nat.floor Nat.floor ∘ Prod.swap) from
        Measure.map_map (hfl.prodMap hfl) measurable_swap]
      refine (ae_map_iff ((hfl.prodMap hfl).comp measurable_swap).aemeasurable
        (measurableSet_le measurable_snd measurable_fst)).mpr ?_
      filter_upwards [hleR] with z hz using Nat.floor_mono hz
    exact ⟨π, hπ, hle⟩
  · rintro ⟨π, hπ, hle⟩ i
    let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hsub : (Set.univ ×ˢ Set.Ici i : Set (ℕ × ℕ)) ≤ᵐ[π] (Set.Ici i ×ˢ Set.univ) := by
      filter_upwards [hle] with z hz hzi using ⟨le_trans hzi.2 hz, Set.mem_univ _⟩
    change P₂.real (Y ⁻¹' Set.Ici i) ≤ P₁.real (X ⁻¹' Set.Ici i)
    rw [← map_measureReal_apply hY measurableSet_Ici,
      ← map_measureReal_apply hX measurableSet_Ici, Measure.real, Measure.real,
      ← hπ.measure_univ_prod measurableSet_Ici, ← hπ.measure_prod_univ measurableSet_Ici]
    exact ENNReal.toReal_mono (measure_ne_top π _) (measure_mono_ae hsub)

/-- Monotone expectation inequality for `StochDomNat`: if `X` stochastically dominates `Y` on
probability spaces and `g : ℕ → ℝ` is monotone, then `∫ ω, g (Y ω) ∂P₂ ≤ ∫ ω, g (X ω) ∂P₁`. -/
theorem StochDomNat.integral_le_of_monotone {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℕ} {Y : Ω₂ → ℕ} (h : StochDomNat P₁ X P₂ Y)
    (hX : Measurable X) (hY : Measurable Y) {g : ℕ → ℝ} (hg : Monotone g)
    (hintX : Integrable (fun ω ↦ g (X ω)) P₁) (hintY : Integrable (fun ω ↦ g (Y ω)) P₂) :
    ∫ ω, g (Y ω) ∂P₂ ≤ ∫ ω, g (X ω) ∂P₁ := by
  obtain ⟨π, hπ, hle⟩ := (stochDomNat_iff_exists_isCoupling hX hY).mp h
  have hg_meas : Measurable g := Measurable.of_discrete
  have hintX' : Integrable g (P₁.map X) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hX.aemeasurable).mpr hintX
  have hintY' : Integrable g (P₂.map Y) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hY.aemeasurable).mpr hintY
  rw [← integral_map hX.aemeasurable hg_meas.aestronglyMeasurable,
    ← integral_map hY.aemeasurable hg_meas.aestronglyMeasurable,
    ← hπ.integral_comp_fst hg_meas.aestronglyMeasurable,
    ← hπ.integral_comp_snd hg_meas.aestronglyMeasurable]
  refine integral_mono_ae (hπ.integrable_comp_snd hintY') (hπ.integrable_comp_fst hintX') ?_
  filter_upwards [hle] with z hz using hg hz

/-- Stochastic dominance $X_\bullet \succcurlyeq Y_\bullet$ between finite-horizon
$\mathbb{N}$-valued processes indexed by `Fin (n + 1)`: existence of a trajectory coupling `π` on
`(Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)` concentrated on coordinatewise ordered trajectories
`∀ m, z.2 m ≤ z.1 m`. -/
def StochDomProc {n : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Fin (n + 1) → Ω₁ → ℕ)
    (P₂ : Measure Ω₂) (Y : Fin (n + 1) → Ω₂ → ℕ) : Prop :=
  ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
    TauCeti.IsCoupling π (P₁.map fun ω m ↦ X m ω) (P₂.map fun ω m ↦ Y m ω) ∧
      ∀ᵐ z ∂π, ∀ m : Fin (n + 1), z.2 m ≤ z.1 m

theorem stochDomProc_def {n : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (X : Fin (n + 1) → Ω₁ → ℕ)
    (P₂ : Measure Ω₂) (Y : Fin (n + 1) → Ω₂ → ℕ) :
    StochDomProc P₁ X P₂ Y =
      ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
        TauCeti.IsCoupling π (P₁.map fun ω m ↦ X m ω) (P₂.map fun ω m ↦ Y m ω) ∧
          ∀ᵐ z ∂π, ∀ m : Fin (n + 1), z.2 m ≤ z.1 m := rfl

@[simp]
theorem stochDomProc_iff {n : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X : Fin (n + 1) → Ω₁ → ℕ}
    {P₂ : Measure Ω₂} {Y : Fin (n + 1) → Ω₂ → ℕ} :
    StochDomProc P₁ X P₂ Y ↔
      ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
        TauCeti.IsCoupling π (P₁.map fun ω m ↦ X m ω) (P₂.map fun ω m ↦ Y m ω) ∧
          ∀ᵐ z ∂π, ∀ m : Fin (n + 1), z.2 m ≤ z.1 m := Iff.rfl

/-- Process stochastic dominance implies marginal stochastic dominance
`StochDomNat P₁ (X m) P₂ (Y m)` at every time index `m : Fin (n + 1)`. -/
theorem StochDomProc.stochDomNat {n : ℕ} {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {X : Fin (n + 1) → Ω₁ → ℕ}
    {P₂ : Measure Ω₂} {Y : Fin (n + 1) → Ω₂ → ℕ}
    (h : StochDomProc P₁ X P₂ Y)
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m)) (m : Fin (n + 1)) :
    StochDomNat P₁ (X m) P₂ (Y m) := by
  obtain ⟨π, hπ, hle⟩ := h
  intro i
  have hfX : Measurable (fun ω k ↦ X k ω) := measurable_pi_iff.mpr hX
  have hfY : Measurable (fun ω k ↦ Y k ω) := measurable_pi_iff.mpr hY
  let _ : IsFiniteMeasure (P₁.map fun ω k ↦ X k ω) := inferInstance
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let πm : Measure (ℕ × ℕ) := π.map (Prod.map (fun z ↦ z m) (fun z ↦ z m))
  have hπm : TauCeti.IsCoupling πm (P₁.map (X m)) (P₂.map (Y m)) := by
    have hc := hπ.map (measurable_pi_apply m) (measurable_pi_apply m)
    rwa [Measure.map_map (measurable_pi_apply m) hfX,
      Measure.map_map (measurable_pi_apply m) hfY] at hc
  let _ : IsFiniteMeasure πm := inferInstance
  have hsub : (Set.univ ×ˢ Set.Ici i : Set (ℕ × ℕ)) ≤ᵐ[πm] (Set.Ici i ×ˢ Set.univ) := by
    have hle_m : ∀ᵐ z ∂πm, z.2 ≤ z.1 := by
      refine (ae_map_iff ((measurable_pi_apply m).prodMap (measurable_pi_apply m)).aemeasurable
        (measurableSet_le measurable_snd measurable_fst)).mpr ?_
      filter_upwards [hle] with z hz using hz m
    filter_upwards [hle_m] with z hz hzi using ⟨le_trans hzi.2 hz, Set.mem_univ _⟩
  change P₂.real (Y m ⁻¹' Set.Ici i) ≤ P₁.real (X m ⁻¹' Set.Ici i)
  rw [← map_measureReal_apply (hY m) measurableSet_Ici,
    ← map_measureReal_apply (hX m) measurableSet_Ici, Measure.real, Measure.real,
    ← hπm.measure_univ_prod measurableSet_Ici, ← hπm.measure_prod_univ measurableSet_Ici]
  exact ENNReal.toReal_mono (measure_ne_top πm _) (measure_mono_ae hsub)

/-- `StochDomProc` is invariant under replacing either process by another process with the same
joint trajectory distribution. -/
theorem StochDomProc.congr_law {n : ℕ} {Ω₁ Ω₂ Ω₁' Ω₂' : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂']
    {P₁ : Measure Ω₁} {X : Fin (n + 1) → Ω₁ → ℕ}
    {P₂ : Measure Ω₂} {Y : Fin (n + 1) → Ω₂ → ℕ}
    {P₁' : Measure Ω₁'} {X' : Fin (n + 1) → Ω₁' → ℕ}
    {P₂' : Measure Ω₂'} {Y' : Fin (n + 1) → Ω₂' → ℕ}
    (h : StochDomProc P₁ X P₂ Y)
    (h₁ : P₁.map (fun ω m ↦ X m ω) = P₁'.map (fun ω m ↦ X' m ω))
    (h₂ : P₂.map (fun ω m ↦ Y m ω) = P₂'.map (fun ω m ↦ Y' m ω)) :
    StochDomProc P₁' X' P₂' Y' := by
  rwa [stochDomProc_iff, ← h₁, ← h₂]

/-- Reversing time via `Fin.rev` preserves `StochDomProc` in both directions for measurable
processes. -/
theorem stochDomProc_comp_rev_iff {n : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X : Fin (n + 1) → Ω₁ → ℕ}
    {P₂ : Measure Ω₂} {Y : Fin (n + 1) → Ω₂ → ℕ}
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m)) :
    StochDomProc P₁ (fun m ω ↦ X m.rev ω) P₂ (fun m ω ↦ Y m.rev ω) ↔
      StochDomProc P₁ X P₂ Y := by
  let revT : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) := fun z m ↦ z m.rev
  have hrev_meas : Measurable revT := measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.rev
  have hfX : Measurable (fun ω m ↦ X m ω) := measurable_pi_iff.mpr hX
  have hfY : Measurable (fun ω m ↦ Y m ω) := measurable_pi_iff.mpr hY
  have hfXr : Measurable (fun ω (m : Fin (n + 1)) ↦ X m.rev ω) :=
    measurable_pi_iff.mpr fun m ↦ hX m.rev
  have hfYr : Measurable (fun ω (m : Fin (n + 1)) ↦ Y m.rev ω) :=
    measurable_pi_iff.mpr fun m ↦ hY m.rev
  have hmeas_ord :
      MeasurableSet {z : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) | ∀ m, z.2 m ≤ z.1 m} :=
    MeasurableSet.of_discrete
  constructor
  · rintro ⟨π, hπ, hle⟩
    refine ⟨π.map (Prod.map revT revT), ?_, ?_⟩
    · have hc := hπ.map hrev_meas hrev_meas
      rw [Measure.map_map hrev_meas hfXr, Measure.map_map hrev_meas hfYr] at hc
      simpa only [revT, Function.comp_def, Fin.rev_rev] using hc
    · refine (ae_map_iff (hrev_meas.prodMap hrev_meas).aemeasurable hmeas_ord).mpr ?_
      filter_upwards [hle] with z hz m using hz m.rev
  · rintro ⟨π, hπ, hle⟩
    refine ⟨π.map (Prod.map revT revT), ?_, ?_⟩
    · have hc := hπ.map hrev_meas hrev_meas
      rwa [Measure.map_map hrev_meas hfX, Measure.map_map hrev_meas hfY] at hc
    · refine (ae_map_iff (hrev_meas.prodMap hrev_meas).aemeasurable hmeas_ord).mpr ?_
      filter_upwards [hle] with z hz m using hz m.rev

/-- Expectation monotonicity under `StochDomProc`: if `X` stochastically dominates `Y` as a
finite-horizon process, both trajectory laws are almost surely supported on a set `S` of
trajectories on which `R : (Fin (n + 1) → ℕ) → ℝ` is coordinatewise monotone (`MonotoneOn R S`),
and both composite observables are integrable, then
`∫ ω, R (fun m ↦ Y m ω) ∂P₂ ≤ ∫ ω, R (fun m ↦ X m ω) ∂P₁`. -/
theorem StochDomProc.integral_le_of_monotone_on {n : ℕ} {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {X : Fin (n + 1) → Ω₁ → ℕ}
    {P₂ : Measure Ω₂} {Y : Fin (n + 1) → Ω₂ → ℕ}
    (h : StochDomProc P₁ X P₂ Y)
    (hX : ∀ m, Measurable (X m)) (hY : ∀ m, Measurable (Y m))
    {S : Set (Fin (n + 1) → ℕ)} {R : (Fin (n + 1) → ℕ) → ℝ}
    (hmono : MonotoneOn R S)
    (hXS : ∀ᵐ ω ∂P₁, (fun m ↦ X m ω) ∈ S)
    (hYS : ∀ᵐ ω ∂P₂, (fun m ↦ Y m ω) ∈ S)
    (hintX : Integrable (fun ω ↦ R (fun m ↦ X m ω)) P₁)
    (hintY : Integrable (fun ω ↦ R (fun m ↦ Y m ω)) P₂) :
    ∫ ω, R (fun m ↦ Y m ω) ∂P₂ ≤ ∫ ω, R (fun m ↦ X m ω) ∂P₁ := by
  obtain ⟨π, hπ, hle⟩ := h
  have hfX : Measurable (fun ω m ↦ X m ω) := measurable_pi_iff.mpr hX
  have hfY : Measurable (fun ω m ↦ Y m ω) := measurable_pi_iff.mpr hY
  have hR_meas : Measurable R := Measurable.of_discrete
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hintX' : Integrable R (P₁.map fun ω m ↦ X m ω) :=
    (integrable_map_measure hR_meas.aestronglyMeasurable hfX.aemeasurable).mpr hintX
  have hintY' : Integrable R (P₂.map fun ω m ↦ Y m ω) :=
    (integrable_map_measure hR_meas.aestronglyMeasurable hfY.aemeasurable).mpr hintY
  have hπX : ∀ᵐ z ∂π, z.1 ∈ S :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      ((ae_map_iff hfX.aemeasurable hS_meas).mpr hXS)
  have hπY : ∀ᵐ z ∂π, z.2 ∈ S :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae
      ((ae_map_iff hfY.aemeasurable hS_meas).mpr hYS)
  rw [← integral_map hfX.aemeasurable hR_meas.aestronglyMeasurable,
    ← integral_map hfY.aemeasurable hR_meas.aestronglyMeasurable,
    ← hπ.integral_comp_fst hR_meas.aestronglyMeasurable,
    ← hπ.integral_comp_snd hR_meas.aestronglyMeasurable]
  refine integral_mono_ae (hπ.integrable_comp_snd hintY') (hπ.integrable_comp_fst hintX') ?_
  filter_upwards [hπX, hπY, hle] with z hzX hzY hzle using hmono hzY hzX hzle

/-! ### Non-equality of nontrivial `k`-bus and `(k + 1)`-bus event probabilities -/

/-- If an event `A` in the `k`-bus model (`1 ≤ k`) and an event `B` in the `(k + 1)`-bus model
have equal probability, then both probabilities equal `0` or both equal `1`. -/
theorem busProb_real_eq_zero_or_one_of_eq {k n : ℕ} (hk : 1 ≤ k)
    (A : Set (BusConfig k n)) (B : Set (BusConfig (k + 1) n))
    (heq : (busProb k n).real A = (busProb (k + 1) n).real B) :
    ((busProb k n).real A = 0 ∧ (busProb (k + 1) n).real B = 0) ∨
      ((busProb k n).real A = 1 ∧ (busProb (k + 1) n).real B = 1) := by
  classical
  let a : ℕ := #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ A)
  let b : ℕ := #(Finset.univ.filter fun ω : BusConfig (k + 1) n ↦ ω ∈ B)
  have ha_prob : (busProb k n).real A = (a : ℝ) / (k : ℝ) ^ n := busProb_real_apply hk A
  have hb_prob : (busProb (k + 1) n).real B = (b : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n :=
    busProb_real_apply (by omega) B
  have hk_pos : 0 < k ^ n := Nat.pow_pos hk
  have hk_ne : (k : ℝ) ^ n ≠ 0 := by positivity
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ^ n ≠ 0 := by positivity
  have hreal_mul : (a : ℝ) * ((k + 1 : ℕ) : ℝ) ^ n = (b : ℝ) * (k : ℝ) ^ n :=
    (div_eq_div_iff hk_ne hk1_ne).mp (ha_prob.symm.trans (heq.trans hb_prob))
  have hnat_mul : a * (k + 1) ^ n = b * k ^ n := by exact_mod_cast hreal_mul
  have hcop : Nat.Coprime (k ^ n) ((k + 1) ^ n) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)).pow n n
  have hdvd : k ^ n ∣ a := hcop.dvd_of_dvd_mul_right ⟨b, by rw [hnat_mul, mul_comm]⟩
  have ha_le : a ≤ k ^ n := by
    have hcard : #(Finset.univ : Finset (BusConfig k n)) = k ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Finset.card_le_univ _).trans_eq hcard
  obtain ⟨c, hc⟩ := hdvd
  rcases c with _ | _ | c
  · left
    have h0 : (busProb k n).real A = 0 := by rw [ha_prob, hc, mul_zero]; simp
    exact ⟨h0, heq.symm.trans h0⟩
  · right
    have ha1 : a = k ^ n := by rw [hc]; ring
    have h1 : (busProb k n).real A = 1 := by
      rw [ha_prob, ha1, Nat.cast_pow, div_self hk_ne]
    exact ⟨h1, heq.symm.trans h1⟩
  · exfalso
    have hgt : k ^ n < a := by
      rw [hc]
      exact lt_mul_of_one_lt_right hk_pos (by omega)
    omega

/-- Events `A` in `BusConfig k n` (`1 ≤ k`) and `B` in `BusConfig (k + 1) n` have distinct
probabilities unless both probabilities are `0` or both are `1`. -/
theorem busProb_real_ne {k n : ℕ} (hk : 1 ≤ k)
    (A : Set (BusConfig k n)) (B : Set (BusConfig (k + 1) n))
    (h : ¬ (((busProb k n).real A = 0 ∧ (busProb (k + 1) n).real B = 0) ∨
      ((busProb k n).real A = 1 ∧ (busProb (k + 1) n).real B = 1))) :
    (busProb k n).real A ≠ (busProb (k + 1) n).real B :=
  fun heq ↦ h (busProb_real_eq_zero_or_one_of_eq hk A B heq)

/-- If `(busProb k n).real A` (`1 ≤ k`) is strictly away from `0` and `1`, it cannot equal the
probability of any event `B` in `BusConfig (k + 1) n`. -/
theorem busProb_real_ne_of_ne_zero_of_ne_one_left {k n : ℕ} (hk : 1 ≤ k)
    {A : Set (BusConfig k n)} (B : Set (BusConfig (k + 1) n))
    (hA0 : (busProb k n).real A ≠ 0) (hA1 : (busProb k n).real A ≠ 1) :
    (busProb k n).real A ≠ (busProb (k + 1) n).real B :=
  busProb_real_ne hk A B (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction)

/-- If `(busProb (k + 1) n).real B` (`1 ≤ k`) is strictly away from `0` and `1`, it cannot equal
the probability of any event `A` in `BusConfig k n`. -/
theorem busProb_real_ne_of_ne_zero_of_ne_one_right {k n : ℕ} (hk : 1 ≤ k)
    (A : Set (BusConfig k n)) {B : Set (BusConfig (k + 1) n)}
    (hB0 : (busProb (k + 1) n).real B ≠ 0) (hB1 : (busProb (k + 1) n).real B ≠ 1) :
    (busProb k n).real A ≠ (busProb (k + 1) n).real B :=
  busProb_real_ne hk A B (by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> contradiction)

/-! ### No-empty-buses model and conditioning on a fixed number of nonempty buses -/

/-- The event $\Omega^{(k,n,\mathrm{NE})} = \{N^{(k)}_n = k\}$ that none of the `k` buses remains
empty after all `n` passengers have arrived. -/
def noEmptyEvent (k n : ℕ) : Set (BusConfig k n) := {ω | nonemptyBusCount k n n ω = k}

theorem noEmptyEvent_def (k n : ℕ) : noEmptyEvent k n = {ω | nonemptyBusCount k n n ω = k} := rfl

@[simp, grind =]
theorem mem_noEmptyEvent {k n : ℕ} {ω : BusConfig k n} :
    ω ∈ noEmptyEvent k n ↔ nonemptyBusCount k n n ω = k := Iff.rfl

/-- Decidability of membership in `noEmptyEvent k n`. -/
instance instDecidablePredMemNoEmptyEvent (k n : ℕ) : DecidablePred (· ∈ noEmptyEvent k n) :=
  fun ω ↦ inferInstanceAs (Decidable (nonemptyBusCount k n n ω = k))

/-- A configuration belongs to `noEmptyEvent k n` if and only if all `k` buses are occupied at
time `n`. -/
theorem mem_noEmptyEvent_iff_occupiedBuses_eq_univ {k n : ℕ} {ω : BusConfig k n} :
    ω ∈ noEmptyEvent k n ↔ occupiedBuses k n n ω = Finset.univ := by
  rw [mem_noEmptyEvent, nonemptyBusCount_def]
  have hcard : #(occupiedBuses k n n ω) = k ↔ #(occupiedBuses k n n ω) = Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
  rw [hcard, Finset.card_eq_iff_eq_univ]

/-- A configuration belongs to `noEmptyEvent k n` if and only if `ω : Fin n → Fin k` is
surjective. -/
theorem mem_noEmptyEvent_iff_surjective {k n : ℕ} {ω : BusConfig k n} :
    ω ∈ noEmptyEvent k n ↔ Function.Surjective ω := by
  rw [mem_noEmptyEvent_iff_occupiedBuses_eq_univ, occupiedBuses_self, Finset.eq_univ_iff_forall]
  simp [Function.Surjective]

/-- The number of configurations in `noEmptyEvent k n` equals `k! * n.stirlingSecond k`. -/
theorem card_filter_mem_noEmptyEvent (k n : ℕ) :
    #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ noEmptyEvent k n) =
      k.factorial * n.stirlingSecond k := by
  have hfilt : (Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ noEmptyEvent k n) =
      Finset.univ.filter (fun ω : Fin n → Fin k ↦ Function.Surjective ω) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_noEmptyEvent_iff_surjective
  rw [hfilt, Finset.card_filter_surjective, Fintype.card_fin, Fintype.card_fin]

/-- When `1 ≤ k` and `k ≤ n`, `noEmptyEvent k n` is nonempty. -/
theorem nonempty_noEmptyEvent {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (noEmptyEvent k n).Nonempty := by
  let ω₀ : BusConfig k n := fun u ↦ if h : u.1 < k then ⟨u.1, h⟩ else ⟨0, hk⟩
  refine ⟨ω₀, mem_noEmptyEvent_iff_surjective.mpr fun b ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hkn⟩, ?_⟩⟩
  simp [ω₀, b.2]

/-- For `1 ≤ k` and `k ≤ n`, the Stirling number of the second kind `n.stirlingSecond k` is
strictly positive. -/
theorem stirlingSecond_pos_of_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < n.stirlingSecond k := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_noEmptyEvent hk hkn
  have hpos : 0 < #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ noEmptyEvent k n) :=
    Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, hω₀⟩⟩
  rw [card_filter_mem_noEmptyEvent] at hpos
  exact Nat.pos_of_mul_pos_left hpos

/-- For `1 ≤ k` and `k ≤ n`, `noEmptyEvent k n` has strictly positive measure under
`busProb k n`. -/
theorem busProb_noEmptyEvent_ne_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    busProb k n (noEmptyEvent k n) ≠ 0 := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_noEmptyEvent hk hkn
  have hsing : busProb k n {ω₀} ≠ 0 := by
    rw [busProb_singleton hk ω₀, one_div, ENNReal.inv_ne_zero]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  exact fun h0 ↦ hsing (measure_mono_null (Set.singleton_subset_iff.mpr hω₀) h0)

/-- The uniform probability measure $\mathbb{P}^{\mathrm{NE}}_{k,n}$ on `noEmptyEvent k n`. -/
noncomputable def noEmptyProb (k n : ℕ) : Measure (BusConfig k n) :=
  uniformOn (noEmptyEvent k n)

theorem noEmptyProb_def (k n : ℕ) : noEmptyProb k n = uniformOn (noEmptyEvent k n) := rfl

/-- The conditioned measure `noEmptyProb k n` is always finite. -/
instance instIsFiniteMeasureNoEmptyProb (k n : ℕ) : IsFiniteMeasure (noEmptyProb k n) := by
  rw [noEmptyProb_def]; infer_instance

/-- For `1 ≤ k` and `k ≤ n`, `noEmptyProb k n` is a probability measure on `BusConfig k n`. -/
theorem isProbabilityMeasure_noEmptyProb {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsProbabilityMeasure (noEmptyProb k n) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (nonempty_noEmptyEvent hk hkn)

/-- The uniform measure `noEmptyProb k n` coincides with `busProb k n` conditioned on
`noEmptyEvent k n`. -/
theorem noEmptyProb_eq_cond_busProb (k n : ℕ) :
    noEmptyProb k n = (busProb k n)[|noEmptyEvent k n] := by
  classical
  by_cases hse : noEmptyEvent k n = ∅
  · rw [noEmptyProb_def, hse, uniformOn_empty_meas, cond_empty]
  · ext A _
    obtain ⟨ω₀, hω₀⟩ := Set.nonempty_iff_ne_empty.mpr hse
    let s : Finset (BusConfig k n) := Finset.univ.filter (· ∈ noEmptyEvent k n)
    let t : Finset (BusConfig k n) := Finset.univ.filter (· ∈ A)
    have hs : (s : Set (BusConfig k n)) = noEmptyEvent k n := by ext ω; simp [s]
    have ht : (t : Set (BusConfig k n)) = A := by ext ω; simp [t]
    have hU_ne : (#(Finset.univ : Finset (BusConfig k n)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨ω₀, Finset.mem_univ ω₀⟩)
    have hU_top : (#(Finset.univ : Finset (BusConfig k n)) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [noEmptyProb_def, busProb_def, cond_apply MeasurableSet.of_discrete, ← hs, ← ht,
      ← Finset.coe_univ, ← Finset.coe_inter, uniformOn_apply_finset, uniformOn_apply_finset,
      uniformOn_apply_finset, Finset.univ_inter, Finset.univ_inter,
      ENNReal.inv_div (.inl hU_top) (.inl hU_ne), div_eq_mul_inv (#(s ∩ t) : ℝ≥0∞),
      div_eq_mul_inv (#(Finset.univ : Finset _) : ℝ≥0∞),
      mul_comm (#(Finset.univ : Finset _) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_div_cancel hU_ne hU_top, mul_comm]

/-- For any observable `X : BusConfig k n → S` and value `x : S`, the probability of `{X = x}`
under `noEmptyProb k n` equals the conditional probability of `{X = x}` under `busProb k n` given
`noEmptyEvent k n`. -/
theorem noEmptyProb_preimage_eq_cond (k n : ℕ) {S : Type*} (X : BusConfig k n → S) (x : S) :
    noEmptyProb k n (X ⁻¹' {x}) = ((busProb k n)[|noEmptyEvent k n]) (X ⁻¹' {x}) := by
  rw [noEmptyProb_eq_cond_busProb]

/-- Real-valued probability of an event `A` under `noEmptyProb k n` (`1 ≤ k`, `k ≤ n`), expressed
via the surjection count `k! * n.stirlingSecond k`. -/
theorem noEmptyProb_real_apply {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (A : Set (BusConfig k n))
    [DecidablePred (· ∈ A)] :
    (noEmptyProb k n).real A =
      (#(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ noEmptyEvent k n ∧ ω ∈ A) : ℝ) /
        (k.factorial * n.stirlingSecond k : ℕ) := by
  have hden_pos : 0 < k.factorial * n.stirlingSecond k :=
    Nat.mul_pos k.factorial_pos (stirlingSecond_pos_of_le hk hkn)
  have hden_ne : ((k.factorial * n.stirlingSecond k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  rw [eq_div_iff hden_ne, Measure.real, noEmptyProb_def, TauCeti.Probability.uniformOn_toReal]
  have hnum : Nat.card {ω : BusConfig k n // ω ∈ noEmptyEvent k n ∩ A} =
      #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ noEmptyEvent k n ∧ ω ∈ A) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hden : Nat.card {ω : BusConfig k n // ω ∈ noEmptyEvent k n} =
      k.factorial * n.stirlingSecond k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_mem_noEmptyEvent]
  rw [hnum, hden, div_mul_cancel₀ _ hden_ne]

/-- Decidability-free form of `noEmptyProb_real_apply` in terms of `Set.ncard`. -/
theorem noEmptyProb_real_apply_ncard {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Set (BusConfig k n)) :
    (noEmptyProb k n).real A =
      ((noEmptyEvent k n ∩ A).ncard : ℝ) / (k.factorial * n.stirlingSecond k : ℕ) := by
  classical
  rw [noEmptyProb_real_apply hk hkn A,
    Set.ncard_eq_toFinset_card _ (Set.toFinite (noEmptyEvent k n ∩ A))]
  have hfin : (noEmptyEvent k n ∩ A).toFinite.toFinset =
      Finset.univ.filter (fun ω : BusConfig k n ↦ ω ∈ noEmptyEvent k n ∧ ω ∈ A) := by
    ext ω; simp
  rw [hfin]

/-- The nonempty bus count process $\tilde{N}^{(l,n)}_\bullet$ indexed by `m : Fin (n + 1)` on
`BusConfig l n` (viewed under `noEmptyProb l n`). -/
def tildeN (l n : ℕ) (m : Fin (n + 1)) (ω : BusConfig l n) : ℕ := nonemptyBusCount l n m.1 ω

theorem tildeN_def (l n : ℕ) (m : Fin (n + 1)) : tildeN l n m = nonemptyBusCount l n m.1 := rfl

@[simp, grind =]
theorem tildeN_apply (l n : ℕ) (m : Fin (n + 1)) (ω : BusConfig l n) :
    tildeN l n m ω = nonemptyBusCount l n m.1 ω := rfl

/-- Each coordinate `tildeN l n m` of the conditioned nonempty bus count process is measurable. -/
@[fun_prop]
theorem measurable_tildeN (l n : ℕ) (m : Fin (n + 1)) : Measurable (tildeN l n m) :=
  Measurable.of_discrete

/-- The lonely passenger count process $\tilde{L}^{(l,n)}_\bullet$ indexed by `m : Fin (n + 1)` on
`BusConfig l n` (viewed under `noEmptyProb l n`). -/
def tildeL (l n : ℕ) (m : Fin (n + 1)) (ω : BusConfig l n) : ℕ := lonelyCount l n m.1 ω

theorem tildeL_def (l n : ℕ) (m : Fin (n + 1)) : tildeL l n m = lonelyCount l n m.1 := rfl

@[simp, grind =]
theorem tildeL_apply (l n : ℕ) (m : Fin (n + 1)) (ω : BusConfig l n) :
    tildeL l n m ω = lonelyCount l n m.1 ω := rfl

/-- Each coordinate `tildeL l n m` of the conditioned lonely passenger count process is
measurable. -/
@[fun_prop]
theorem measurable_tildeL (l n : ℕ) (m : Fin (n + 1)) : Measurable (tildeL l n m) :=
  Measurable.of_discrete

/-- For `1 ≤ l`, `l ≤ n`, and `l ≤ k`, the event `{ω | nonemptyBusCount k n n ω = l}` has strictly
positive probability under `busProb k n`. -/
theorem busProb_nonemptyBusCount_eq_ne_zero {k l n : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hlk : l ≤ k) :
    busProb k n {ω | nonemptyBusCount k n n ω = l} ≠ 0 := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_noEmptyEvent hl1 hln
  let ω' : BusConfig k n := Fin.castLE hlk ∘ ω₀
  have hmem : ω' ∈ {ω : BusConfig k n | nonemptyBusCount k n n ω = l} := by
    simp only [Set.mem_ofPred_eq, ω', nonemptyBusCount_comp_castLE]
    exact mem_noEmptyEvent.mp hω₀
  have hsing : busProb k n {ω'} ≠ 0 := by
    rw [busProb_singleton (hl1.trans hlk) ω', one_div, ENNReal.inv_ne_zero]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  exact fun h0 ↦ hsing (measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0)

private theorem exists_perm_image_eq {k : ℕ} {U U₀ : Finset (Fin k)} (hcard : #U = #U₀) :
    ∃ π : Equiv.Perm (Fin k), U.image π = U₀ := by
  have hcard_coe : Fintype.card U = Fintype.card U₀ := by
    rw [Fintype.card_coe, Fintype.card_coe, hcard]
  have hcard_compl : Fintype.card (Uᶜ : Finset (Fin k)) = Fintype.card (U₀ᶜ : Finset (Fin k)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hcard]
  let e₁ : {x : Fin k // x ∈ U} ≃ {x : Fin k // x ∈ U₀} := Fintype.equivOfCardEq hcard_coe
  let e₂ : {x : Fin k // x ∉ U} ≃ {x : Fin k // x ∉ U₀} :=
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm).trans <|
      (Fintype.equivOfCardEq hcard_compl).trans
        (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let π : Equiv.Perm (Fin k) :=
    (Equiv.sumCompl (· ∈ U)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ U₀)))
  refine ⟨π, ?_⟩
  ext y; simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hπx : π x = (e₁ ⟨x, hx⟩).1 := by simp [π, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hπx]; exact (e₁ ⟨x, hx⟩).2
  · intro hy
    let x := e₁.symm ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    have hπx : π x.1 = (e₁ x).1 := by simp [π, Equiv.sumCompl_symm_apply_of_pos x.2]
    rw [hπx]; simp [x]

private theorem busProb_preimage_comp_perm {k n : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k))
    (E : Set (BusConfig k n)) :
    busProb k n ((fun ω : BusConfig k n ↦ π ∘ ω) ⁻¹' E) = busProb k n E := by
  classical
  rw [busProb_apply hk, busProb_apply hk]; congr 2
  refine Finset.card_bij (fun ω _ ↦ π ∘ ω)
    (fun ω hω ↦ by simpa using hω)
    (fun ω₁ _ ω₂ _ h ↦ funext fun u ↦ π.injective (congrFun h u))
    (fun ω hω ↦ ⟨π.symm ∘ ω, ?_, funext fun u ↦ π.apply_symm_apply (ω u)⟩)
  have heq : (π ∘ (π.symm ∘ ω)) = ω := funext fun u ↦ π.apply_symm_apply (ω u)
  simpa [Set.mem_preimage, heq] using hω

/-- Conditioning reduction on `{N^{(k)}_n = l}`: for `1 ≤ l ≤ n, k` and any function
`f : BusConfig k n → S` invariant under all bus-label permutations `π : Equiv.Perm (Fin k)`, the
conditional probability of `{f = s}` under `busProb k n` given `{nonemptyBusCount k n n = l}`
equals the probability of `{ω ↦ f (Fin.castLE hlk ∘ ω) = s}` under `noEmptyProb l n`. -/
theorem busProb_cond_nonemptyBusCount_eq_noEmptyProb {k l n : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hlk : l ≤ k) {S : Type*}
    (f : BusConfig k n → S)
    (hf : ∀ (π : Equiv.Perm (Fin k)) (ω : BusConfig k n), f (π ∘ ω) = f ω) (s : S) :
    ((busProb k n)[|{ω | nonemptyBusCount k n n ω = l}]) (f ⁻¹' {s}) =
      noEmptyProb l n ((fun ω : BusConfig l n ↦ f (Fin.castLE hlk ∘ ω)) ⁻¹' {s}) := by
  classical
  have hk : 1 ≤ k := hl1.trans hlk
  let emb : BusConfig l n → BusConfig k n := fun ω₀ ↦ Fin.castLE hlk ∘ ω₀
  let U₀ : Finset (Fin k) := Finset.univ.image (Fin.castLE hlk)
  have hU₀_card : #U₀ = l := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hlk), Finset.card_univ,
      Fintype.card_fin]
  let E : Finset (Fin k) → Set (BusConfig k n) := fun U ↦ {ω | occupiedBuses k n n ω = U}
  let p₀ : ℝ≥0∞ := noEmptyProb l n ((fun ω₀ : BusConfig l n ↦ f (emb ω₀)) ⁻¹' {s})
  have hcard_slice : ∀ P : BusConfig k n → Prop, [DecidablePred P] →
      #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ E U₀ ∧ P ω) =
        #(Finset.univ.filter fun ω₀ : BusConfig l n ↦ ω₀ ∈ noEmptyEvent l n ∧ P (emb ω₀)) := by
    intro P _; symm
    refine Finset.card_bij (fun ω₀ _ ↦ emb ω₀) ?_ ?_ ?_
    · intro ω₀ hω₀
      obtain ⟨hne, hP⟩ := (Finset.mem_filter.mp hω₀).2
      rw [mem_noEmptyEvent_iff_occupiedBuses_eq_univ] at hne
      have hocc : occupiedBuses k n n (emb ω₀) = U₀ := by
        rw [occupiedBuses_self, ← Finset.image_image, ← occupiedBuses_self l n ω₀, hne]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hocc, hP⟩
    · exact fun ω₁ _ ω₂ _ heq ↦ funext fun u ↦ Fin.castLE_injective hlk (congrFun heq u)
    · intro ω hω
      obtain ⟨hocc, hP⟩ := (Finset.mem_filter.mp hω).2
      change occupiedBuses k n n ω = U₀ at hocc
      have hlt : ∀ u : Fin n, (ω u).1 < l := fun u ↦ by
        have hmem : ω u ∈ U₀ := by
          rw [← hocc, occupiedBuses_self]; exact Finset.mem_image_of_mem ω (Finset.mem_univ u)
        rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
        exact hb ▸ b.2
      let ω₀ : BusConfig l n := fun u ↦ ⟨(ω u).1, hlt u⟩
      have hemb : emb ω₀ = ω := funext fun _ ↦ Fin.ext rfl
      have hne : ω₀ ∈ noEmptyEvent l n := by
        rw [mem_noEmptyEvent, ← nonemptyBusCount_comp_castLE hlk ω₀]
        change nonemptyBusCount k n n (emb ω₀) = l
        rw [hemb, nonemptyBusCount_def, hocc, hU₀_card]
      exact ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hemb.symm ▸ hP⟩, hemb⟩
  have hslice_U₀ : busProb k n (E U₀ ∩ f ⁻¹' {s}) = p₀ * busProb k n (E U₀) := by
    let N₀ : ℕ := #(Finset.univ.filter fun ω₀ : BusConfig l n ↦ ω₀ ∈ noEmptyEvent l n)
    let M₀ : ℕ :=
      #(Finset.univ.filter fun ω₀ : BusConfig l n ↦ ω₀ ∈ noEmptyEvent l n ∧ f (emb ω₀) = s)
    have hN₀_ne : (N₀ : ℝ≥0∞) ≠ 0 := by
      obtain ⟨ω₀, hω₀⟩ := nonempty_noEmptyEvent hl1 hln
      exact Nat.cast_ne_zero.mpr
        (Finset.card_ne_zero.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀⟩⟩)
    have hN₀_top : (N₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N₀
    have hp₀ : p₀ = (M₀ : ℝ≥0∞) / (N₀ : ℝ≥0∞) := by
      let sNE : Finset (BusConfig l n) := Finset.univ.filter (· ∈ noEmptyEvent l n)
      let sT : Finset (BusConfig l n) := Finset.univ.filter fun ω₀ ↦ f (emb ω₀) = s
      have hsNE : (sNE : Set (BusConfig l n)) = noEmptyEvent l n := by ext x; simp [sNE]
      have hsT : (sT : Set (BusConfig l n)) = (fun ω₀ ↦ f (emb ω₀)) ⁻¹' {s} := by
        ext x; simp [sT]
      change uniformOn (noEmptyEvent l n) ((fun ω₀ ↦ f (emb ω₀)) ⁻¹' {s}) = _
      rw [← hsNE, ← hsT, uniformOn_apply_finset]
      have hinter : sNE ∩ sT =
          Finset.univ.filter (fun ω₀ : BusConfig l n ↦ ω₀ ∈ noEmptyEvent l n ∧ f (emb ω₀) = s) := by
        ext x; simp [sNE, sT]
      rw [hinter]
    have hEU₀ : busProb k n (E U₀) = (N₀ : ℝ≥0∞) / (k : ℝ≥0∞) ^ n := by
      rw [busProb_apply hk]
      have hc := hcard_slice (fun _ ↦ True)
      simp only [and_true] at hc; rw [hc]
    have hEU₀_inter : busProb k n (E U₀ ∩ f ⁻¹' {s}) = (M₀ : ℝ≥0∞) / (k : ℝ≥0∞) ^ n := by
      rw [busProb_apply hk]
      have hc := hcard_slice (fun ω ↦ f ω = s)
      have hfilt : (Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ E U₀ ∩ f ⁻¹' {s}) =
          Finset.univ.filter (fun ω : BusConfig k n ↦ ω ∈ E U₀ ∧ f ω = s) := by ext ω; simp
      rw [hfilt, hc]
    rw [hEU₀_inter, hp₀, hEU₀]
    simp only [div_eq_mul_inv]
    rw [mul_assoc, ← mul_assoc (N₀ : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hN₀_ne hN₀_top, one_mul]
  let H : Finset (Finset (Fin k)) := Finset.powersetCard l Finset.univ
  have hslice_U : ∀ U ∈ H, busProb k n (E U ∩ f ⁻¹' {s}) = p₀ * busProb k n (E U) := by
    intro U hU
    have hU_card : #U = #U₀ := by rw [hU₀_card, (Finset.mem_powersetCard.mp hU).2]
    obtain ⟨π, hπU⟩ := exists_perm_image_eq hU_card
    have hpre_E : (fun ω : BusConfig k n ↦ π ∘ ω) ⁻¹' E U₀ = E U := by
      ext ω
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, occupiedBuses_self, ← Finset.image_image]
      rw [← hπU]
      exact ⟨fun h ↦ Finset.ext fun b ↦ by
          have hm := Finset.ext_iff.mp h (π b)
          simpa [π.injective.eq_iff] using hm,
        fun h ↦ congrArg (Finset.image π) h⟩
    have hpre_inter :
        (fun ω : BusConfig k n ↦ π ∘ ω) ⁻¹' (E U₀ ∩ f ⁻¹' {s}) = E U ∩ f ⁻¹' {s} := by
      ext ω
      change ω ∈ (fun ω' : BusConfig k n ↦ π ∘ ω') ⁻¹' E U₀ ∧ f (π ∘ ω) = s ↔
        ω ∈ E U ∧ f ω = s
      rw [hpre_E, hf π ω]
    rw [← hpre_inter, busProb_preimage_comp_perm hk π, hslice_U₀,
      ← busProb_preimage_comp_perm hk π (E U₀), hpre_E]
  have hpart : {ω : BusConfig k n | nonemptyBusCount k n n ω = l} = ⋃ U ∈ H, E U := by
    ext ω; simp [H, E, nonemptyBusCount_def, Finset.mem_powersetCard]
  have hpart_inter :
      {ω : BusConfig k n | nonemptyBusCount k n n ω = l} ∩ f ⁻¹' {s} =
        ⋃ U ∈ H, E U ∩ f ⁻¹' {s} := by
    rw [hpart, Set.iUnion₂_inter]
  have hdisj : (H : Set (Finset (Fin k))).PairwiseDisjoint E := fun U₁ _ U₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisj_inter : (H : Set (Finset (Fin k))).PairwiseDisjoint (fun U ↦ E U ∩ f ⁻¹' {s}) :=
    fun U₁ h₁ U₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsum_denom :
      busProb k n {ω | nonemptyBusCount k n n ω = l} = ∑ U ∈ H, busProb k n (E U) := by
    rw [hpart, measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete]
  have hsum_num :
      busProb k n ({ω | nonemptyBusCount k n n ω = l} ∩ f ⁻¹' {s}) =
        p₀ * busProb k n {ω | nonemptyBusCount k n n ω = l} := by
    rw [hpart_inter, measure_biUnion_finset hdisj_inter fun _ _ ↦ MeasurableSet.of_discrete,
      Finset.sum_congr rfl hslice_U, ← Finset.mul_sum, ← hsum_denom]
  have hne0 := busProb_nonemptyBusCount_eq_ne_zero hl1 hln hlk
  have htop := measure_ne_top (busProb k n) {ω | nonemptyBusCount k n n ω = l}
  rw [cond_apply MeasurableSet.of_discrete, hsum_num, mul_comm p₀, ← mul_assoc,
    ENNReal.inv_mul_cancel hne0 htop, one_mul]

/-- Real-valued version of `busProb_cond_nonemptyBusCount_eq_noEmptyProb`. -/
theorem busProb_cond_real_nonemptyBusCount_eq_noEmptyProb {k l n : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hlk : l ≤ k) {S : Type*}
    (f : BusConfig k n → S)
    (hf : ∀ (π : Equiv.Perm (Fin k)) (ω : BusConfig k n), f (π ∘ ω) = f ω) (s : S) :
    ((busProb k n)[|{ω | nonemptyBusCount k n n ω = l}]).real (f ⁻¹' {s}) =
      (noEmptyProb l n).real ((fun ω : BusConfig l n ↦ f (Fin.castLE hlk ∘ ω)) ⁻¹' {s}) := by
  simp only [Measure.real, busProb_cond_nonemptyBusCount_eq_noEmptyProb hl1 hln hlk f hf s]

/-- Pushforward (`Measure.map`) version of `busProb_cond_nonemptyBusCount_eq_noEmptyProb`: for any
measurable space `S` and any permutation-invariant map `f : BusConfig k n → S`, pushing forward
`busProb k n` conditioned on `{nonemptyBusCount k n n = l}` along `f` agrees with pushing forward
`noEmptyProb l n` along `ω ↦ f (Fin.castLE hlk ∘ ω)`. -/
theorem busProb_cond_map_nonemptyBusCount_eq_noEmptyProb {k l n : ℕ}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hlk : l ≤ k) {S : Type*} [MeasurableSpace S]
    (f : BusConfig k n → S)
    (hf : ∀ (π : Equiv.Perm (Fin k)) (ω : BusConfig k n), f (π ∘ ω) = f ω) :
    ((busProb k n)[|{ω | nonemptyBusCount k n n ω = l}]).map f =
      (noEmptyProb l n).map (fun ω : BusConfig l n ↦ f (Fin.castLE hlk ∘ ω)) := by
  classical
  ext T hT
  rw [Measure.map_apply Measurable.of_discrete hT, Measure.map_apply Measurable.of_discrete hT]
  let p : BusConfig k n → Bool := fun ω ↦ decide (f ω ∈ T)
  have hp_inv : ∀ (π : Equiv.Perm (Fin k)) (ω : BusConfig k n), p (π ∘ ω) = p ω :=
    fun π ω ↦ by simp [p, hf π ω]
  have hpre₁ : f ⁻¹' T = p ⁻¹' {true} := by ext ω; simp [p]
  have hpre₂ : (fun ω : BusConfig l n ↦ f (Fin.castLE hlk ∘ ω)) ⁻¹' T =
      (fun ω : BusConfig l n ↦ p (Fin.castLE hlk ∘ ω)) ⁻¹' {true} := by ext ω; simp [p]
  rw [hpre₁, hpre₂]
  exact busProb_cond_nonemptyBusCount_eq_noEmptyProb hl1 hln hlk p hp_inv true

/-! ### Benchmark sanity check on conditioning (`n = 3`, `k = 3`, `l = 2`) -/

/-- Concrete benchmark check at `n = 3, k = 3, l = 2`: conditioning `busProb 3 3` on at most `2`
buses being nonempty gives probability `3 / 7` that the first two passengers share a bus, whereas
conditioning on all occupied buses lying among `{0, 1}` gives probability `1 / 2` (`3 / 7 ≠ 1 / 2`),
contrasting with the exact-equality conditioning identity (`1 / 3 = 1 / 3`) at `l = 2`. -/
theorem remark_cond_nonemptyBusCount_le_two_three :
    ((busProb 3 3)[|{ω | nonemptyBusCount 3 3 3 ω ≤ 2}]).real
        {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} = 3 / 7 ∧
      ((busProb 3 3)[|{ω | occupiedBuses 3 3 3 ω ⊆ {0, 1}}]).real
        {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} = 1 / 2 ∧
      ((busProb 3 3)[|{ω | nonemptyBusCount 3 3 3 ω ≤ 2}]).real
        {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} ≠
      ((busProb 3 3)[|{ω | occupiedBuses 3 3 3 ω ⊆ {0, 1}}]).real
        {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} ∧
      ((busProb 3 3)[|{ω | nonemptyBusCount 3 3 3 ω = 2}]).real
        {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} = 1 / 3 := by
  have hcond_calc : ∀ (C A : Set (BusConfig 3 3)) [DecidablePred (· ∈ C)] [DecidablePred (· ∈ A)],
      ((busProb 3 3)[|C]).real A =
        (#(Finset.univ.filter fun ω : BusConfig 3 3 ↦ ω ∈ C ∧ ω ∈ A) : ℝ) /
          (#(Finset.univ.filter fun ω : BusConfig 3 3 ↦ ω ∈ C) : ℝ) := by
    intro C A _ _
    have hk : (1 : ℕ) ≤ 3 := by omega
    rw [Measure.real, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← Measure.real, ← Measure.real, busProb_real_apply hk C, busProb_real_apply hk (C ∩ A)]
    have hfilt : (Finset.univ.filter fun ω : BusConfig 3 3 ↦ ω ∈ C ∩ A) =
        Finset.univ.filter (fun ω : BusConfig 3 3 ↦ ω ∈ C ∧ ω ∈ A) := by ext ω; simp
    rw [hfilt]
    by_cases hc0 : (#(Finset.univ.filter fun ω : BusConfig 3 3 ↦ ω ∈ C) : ℝ) = 0
    · simp [hc0]
    · field_simp
  have h1 : ((busProb 3 3)[|{ω | nonemptyBusCount 3 3 3 ω ≤ 2}]).real
      {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} = 3 / 7 := by
    rw [hcond_calc]
    have hc1 : #(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        nonemptyBusCount 3 3 3 ω ≤ 2 ∧ busChoice 3 3 0 ω = busChoice 3 3 1 ω) = 9 := by decide
    have hc2 : #(Finset.univ.filter fun ω : BusConfig 3 3 ↦ nonemptyBusCount 3 3 3 ω ≤ 2) = 21 := by
      decide
    change ((#(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        nonemptyBusCount 3 3 3 ω ≤ 2 ∧ busChoice 3 3 0 ω = busChoice 3 3 1 ω) : ℕ) : ℝ) /
      ((#(Finset.univ.filter fun ω : BusConfig 3 3 ↦ nonemptyBusCount 3 3 3 ω ≤ 2) : ℕ) : ℝ) = 3 / 7
    rw [hc1, hc2]; norm_num
  have h2 : ((busProb 3 3)[|{ω | occupiedBuses 3 3 3 ω ⊆ {0, 1}}]).real
      {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} = 1 / 2 := by
    rw [hcond_calc]
    have hc1 : #(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        occupiedBuses 3 3 3 ω ⊆ {0, 1} ∧ busChoice 3 3 0 ω = busChoice 3 3 1 ω) = 4 := by decide
    have hc2 : #(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        occupiedBuses 3 3 3 ω ⊆ {0, 1}) = 8 := by decide
    change ((#(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        occupiedBuses 3 3 3 ω ⊆ {0, 1} ∧ busChoice 3 3 0 ω = busChoice 3 3 1 ω) : ℕ) : ℝ) /
      ((#(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        occupiedBuses 3 3 3 ω ⊆ {0, 1}) : ℕ) : ℝ) = 1 / 2
    rw [hc1, hc2]; norm_num
  have h3 : ((busProb 3 3)[|{ω | nonemptyBusCount 3 3 3 ω = 2}]).real
      {ω | busChoice 3 3 0 ω = busChoice 3 3 1 ω} = 1 / 3 := by
    rw [hcond_calc]
    have hc1 : #(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        nonemptyBusCount 3 3 3 ω = 2 ∧ busChoice 3 3 0 ω = busChoice 3 3 1 ω) = 6 := by decide
    have hc2 : #(Finset.univ.filter fun ω : BusConfig 3 3 ↦ nonemptyBusCount 3 3 3 ω = 2) = 18 := by
      decide
    change ((#(Finset.univ.filter fun ω : BusConfig 3 3 ↦
        nonemptyBusCount 3 3 3 ω = 2 ∧ busChoice 3 3 0 ω = busChoice 3 3 1 ω) : ℕ) : ℝ) /
      ((#(Finset.univ.filter fun ω : BusConfig 3 3 ↦ nonemptyBusCount 3 3 3 ω = 2) : ℕ) : ℝ) = 1 / 3
    rw [hc1, hc2]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num, h3⟩

end Papers.arxiv_2501_05758
