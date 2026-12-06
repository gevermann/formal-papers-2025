module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Towell, "The Beautiful Deception:
   How 256 Bits Pretend to be Infinity", arXiv:2510.12802, https://arxiv.org/abs/2510.12802.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2510_12802.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cycle Length Bounds, Birthday Asymptotics, and Counter-Mode Analysis (`arXiv:2510.12802`)

Formalizes **Lemma (Cycle Length Bounds)** (`main.tex:122-129`) and **Observation**
(`main.tex:219-221`) of Alexander Towell's *"The Beautiful Deception: How 256 Bits Pretend to be
Infinity"* (`arXiv:2510.12802`, compiled `main.tex`).

## Main definitions

* `rhoLength`, `rhoPreperiod`, `rhoCycleLength`: first repeat time `T = μ + λ`, preperiod `μ`,
  and cycle length `λ` of an iterated finite-state map `f : S → S` from seed `s₀`.
* `expectedRhoLength`, `expectedCycleLength`: exact expectations of `T = μ + λ` and `λ` for a
  uniformly random transition function `f : Fin N → Fin N`.
* `EventuallyPeriodic`: eventual periodicity of an infinite stream `ℕ → α`.

## Main results

* `one_le_rhoCycleLength`, `rhoCycleLength_le_card`, `rhoLength_le_card`,
  `iterate_add_rhoCycleLength`, `rhoCycleLength_const_eq_one`,
  `exists_full_cycle_bitString`: deterministic cycle bounds `1 ≤ λ ≤ 2^b` with sharpness at both
  endpoints (`main.tex:124-128`).
* `expectedRhoLength_eq_sum`, `expectedCycleLength_eq_half_add_one`: exact Ramanujan `Q`-function
  formulas `E[μ + λ] = ∑_{k=1}^N N^{k↓} / N^k` and `E[λ] = (E[μ + λ] + 1) / 2`.
* `tendsto_expectedRhoLength_div_sqrt`, `tendsto_expectedCycleLength_div_sqrt`,
  `tendsto_expectedCycleLength_two_pow_div_sqrt`: asymptotic limits `E[μ + λ] / √N → √(π / 2)`
  and `E[λ] / √N → √(π / 8)` (`main.tex:126`), plus finite and asymptotic discrepancy witnesses
  (`expectedCycleLength_two_lt_sqrt_pi`,
  `not_tendsto_expectedCycleLength_two_pow_div_sqrt_pi_div_two`).
* `not_eventuallyPeriodic_counterMode_lazyDigest`, `exists_no_repeat_two_pow_queries`,
  `exists_repeat_two_pow_succ_queries`, `exists_byte_repeat_257`: counterexample showing that
  counter-mode `LazyDigest` over `ℕ` need not enter a cycle, paired with the sharp pigeonhole and
  iterated-state bounds (`main.tex:219-221`).
-/

public section

namespace Papers.arxiv_2510_12802

open Cslib Finset Filter MeasureTheory Real
open scoped Topology

/-! ### Deterministic Cycle Length Bounds (`main.tex:122-129`) -/

private theorem exists_iterate_repeat {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    ∃ t : ℕ, 0 < t ∧ ∃ i < t, f^[t] s₀ = f^[i] s₀ := by
  have _ := Fintype.ofFinite S
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card S + 1) => f^[i.1] s₀) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact ⟨b.1, by omega, a.1, h, hfab.symm⟩
  · exact ⟨a.1, by omega, b.1, h, hfab⟩

/-- First repeat time `T = μ + λ` of the orbit `t ↦ f^[t] s₀` on a finite state space `S`. -/
@[nolint defsWithUnderscore]
noncomputable def rhoLength {S : Type*} [Finite S] (f : S → S) (s₀ : S) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_iterate_repeat f s₀)

private theorem rhoLength_spec {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    0 < rhoLength f s₀ ∧ ∃ i < rhoLength f s₀, f^[rhoLength f s₀] s₀ = f^[i] s₀ :=
  @Nat.find_spec _ (Classical.decPred _) (exists_iterate_repeat f s₀)

private theorem rhoLength_min {S : Type*} [Finite S] (f : S → S) (s₀ : S) {m : ℕ}
    (hm : m < rhoLength f s₀) : ¬ (0 < m ∧ ∃ i < m, f^[m] s₀ = f^[i] s₀) :=
  @Nat.find_min _ (Classical.decPred _) (exists_iterate_repeat f s₀) m hm

private theorem rhoLength_min' {S : Type*} [Finite S] (f : S → S) (s₀ : S) {m : ℕ}
    (hm : 0 < m ∧ ∃ i < m, f^[m] s₀ = f^[i] s₀) : rhoLength f s₀ ≤ m :=
  @Nat.find_min' _ (Classical.decPred _) (exists_iterate_repeat f s₀) m hm

/-- `rhoLength f s₀` is at least `1`. -/
theorem one_le_rhoLength {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    1 ≤ rhoLength f s₀ :=
  (rhoLength_spec f s₀).1

/-- At step `rhoLength f s₀`, the orbit repeats an earlier state. -/
theorem exists_lt_rhoLength_iterate_eq {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    ∃ i < rhoLength f s₀, f^[rhoLength f s₀] s₀ = f^[i] s₀ :=
  (rhoLength_spec f s₀).2

/-- All states before `rhoLength f s₀` are pairwise distinct. -/
theorem iterate_inj_lt_rhoLength {S : Type*} [Finite S] (f : S → S) (s₀ : S)
    {i j : ℕ} (hi : i < rhoLength f s₀) (hj : j < rhoLength f s₀)
    (heq : f^[i] s₀ = f^[j] s₀) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact rhoLength_min f s₀ hj ⟨by omega, i, h, heq.symm⟩
  · exact rhoLength_min f s₀ hi ⟨by omega, j, h, heq⟩

/-- Preperiod (tail length) `μ` of the orbit `t ↦ f^[t] s₀`: the unique index `μ < rhoLength f s₀`
with `f^[rhoLength f s₀] s₀ = f^[μ] s₀`. -/
@[nolint defsWithUnderscore]
noncomputable def rhoPreperiod {S : Type*} [Finite S] (f : S → S) (s₀ : S) : ℕ :=
  Classical.choose (exists_lt_rhoLength_iterate_eq f s₀)

/-- `rhoPreperiod f s₀ < rhoLength f s₀`. -/
theorem rhoPreperiod_lt_rhoLength {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    rhoPreperiod f s₀ < rhoLength f s₀ :=
  (Classical.choose_spec (exists_lt_rhoLength_iterate_eq f s₀)).1

/-- Defining repeat equation `f^[rhoLength f s₀] s₀ = f^[rhoPreperiod f s₀] s₀`. -/
theorem iterate_rhoLength_eq {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    f^[rhoLength f s₀] s₀ = f^[rhoPreperiod f s₀] s₀ :=
  (Classical.choose_spec (exists_lt_rhoLength_iterate_eq f s₀)).2

/-- Uniqueness of the preperiod `μ < rhoLength f s₀` matching `f^[rhoLength f s₀] s₀`. -/
theorem eq_rhoPreperiod_of_iterate_eq {S : Type*} [Finite S] (f : S → S) (s₀ : S)
    {i : ℕ} (hi : i < rhoLength f s₀) (heq : f^[rhoLength f s₀] s₀ = f^[i] s₀) :
    i = rhoPreperiod f s₀ :=
  iterate_inj_lt_rhoLength f s₀ hi (rhoPreperiod_lt_rhoLength f s₀)
    (heq.symm.trans (iterate_rhoLength_eq f s₀))

/-- Cycle length `λ = rhoLength f s₀ - rhoPreperiod f s₀` of the orbit `t ↦ f^[t] s₀`. -/
@[nolint defsWithUnderscore]
noncomputable def rhoCycleLength {S : Type*} [Finite S] (f : S → S) (s₀ : S) : ℕ :=
  rhoLength f s₀ - rhoPreperiod f s₀

/-- Decomposition `μ + λ = T`. -/
theorem rhoPreperiod_add_rhoCycleLength {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    rhoPreperiod f s₀ + rhoCycleLength f s₀ = rhoLength f s₀ := by
  have h := rhoPreperiod_lt_rhoLength f s₀
  unfold rhoCycleLength
  omega

/-- **Minimum cycle length** (`main.tex:127`): every finite-state orbit has cycle length `≥ 1`. -/
theorem one_le_rhoCycleLength {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    1 ≤ rhoCycleLength f s₀ := by
  have h := rhoPreperiod_lt_rhoLength f s₀
  unfold rhoCycleLength
  omega

/-- First repeat time is at most `Fintype.card S`. -/
theorem rhoLength_le_card {S : Type*} [Fintype S] (f : S → S) (s₀ : S) :
    rhoLength f s₀ ≤ Fintype.card S := by
  have hinj : Function.Injective fun i : Fin (rhoLength f s₀) => f^[i.1] s₀ := fun a b hab =>
    Fin.ext (iterate_inj_lt_rhoLength f s₀ a.2 b.2 hab)
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Maximum cycle length** (`main.tex:125`): every finite-state orbit has cycle length at most
`Fintype.card S`. -/
theorem rhoCycleLength_le_card {S : Type*} [Fintype S] (f : S → S) (s₀ : S) :
    rhoCycleLength f s₀ ≤ Fintype.card S := by
  have h1 := rhoPreperiod_add_rhoCycleLength f s₀
  have h2 := rhoLength_le_card f s₀
  omega

/-- On a `b`-bit internal state space `BitString b`, `1 ≤ rhoCycleLength f s₀ ≤ 2 ^ b` and
`rhoLength f s₀ ≤ 2 ^ b` (`main.tex:123-128`). -/
theorem rhoCycleLength_bounds_bitString {b : ℕ} (f : BitString b → BitString b)
    (s₀ : BitString b) :
    1 ≤ rhoCycleLength f s₀ ∧ rhoCycleLength f s₀ ≤ 2 ^ b ∧ rhoLength f s₀ ≤ 2 ^ b := by
  have hcard : Fintype.card (BitString b) = 2 ^ b := by simp [BitString]
  refine ⟨one_le_rhoCycleLength f s₀, ?_, ?_⟩
  · simpa [hcard] using rhoCycleLength_le_card f s₀
  · simpa [hcard] using rhoLength_le_card f s₀

/-- Once in the cycle (`k ≥ μ`), the orbit is periodic with exact period `λ = rhoCycleLength`. -/
theorem iterate_add_rhoCycleLength {S : Type*} [Finite S] (f : S → S) (s₀ : S)
    {k : ℕ} (hk : rhoPreperiod f s₀ ≤ k) :
    f^[k + rhoCycleLength f s₀] s₀ = f^[k] s₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : rhoPreperiod f s₀ + m + rhoCycleLength f s₀ = m + rhoLength f s₀ := by
    have hsum := rhoPreperiod_add_rhoCycleLength f s₀
    omega
  rw [h1, Function.iterate_add_apply, iterate_rhoLength_eq, ← Function.iterate_add_apply,
    add_comm]

/-- `rhoCycleLength f s₀` equals the Mathlib `Function.minimalPeriod` of `f` on the cycle entry
point `f^[rhoPreperiod f s₀] s₀`. -/
theorem rhoCycleLength_eq_minimalPeriod {S : Type*} [Finite S] (f : S → S) (s₀ : S) :
    rhoCycleLength f s₀ = Function.minimalPeriod f (f^[rhoPreperiod f s₀] s₀) := by
  have hper : Function.IsPeriodicPt f (rhoCycleLength f s₀) (f^[rhoPreperiod f s₀] s₀) := by
    change f^[rhoCycleLength f s₀] (f^[rhoPreperiod f s₀] s₀) = f^[rhoPreperiod f s₀] s₀
    rw [← Function.iterate_add_apply, add_comm, rhoPreperiod_add_rhoCycleLength,
      iterate_rhoLength_eq]
  have hpos : 0 < rhoCycleLength f s₀ := one_le_rhoCycleLength f s₀
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set p := Function.minimalPeriod f (f^[rhoPreperiod f s₀] s₀)
    have hp_pos : 0 < p := hper.minimalPeriod_pos hpos
    have hp_eq : f^[p] (f^[rhoPreperiod f s₀] s₀) = f^[rhoPreperiod f s₀] s₀ :=
      Function.iterate_minimalPeriod
    rw [← Function.iterate_add_apply, add_comm] at hp_eq
    have hlt_T : rhoPreperiod f s₀ + p < rhoLength f s₀ := by
      have := rhoPreperiod_add_rhoCycleLength f s₀
      omega
    have heq := iterate_inj_lt_rhoLength f s₀ hlt_T (rhoPreperiod_lt_rhoLength f s₀) hp_eq
    omega
  · exact hper.minimalPeriod_le hpos

/-- Sharpness of minimum cycle length `1` (`main.tex:127`): a constant state transition has
`rhoCycleLength = 1`. -/
theorem rhoCycleLength_const_eq_one {S : Type*} [Finite S] (s₀ : S) :
    rhoCycleLength (fun _ : S => s₀) s₀ = 1 := by
  have hT : rhoLength (fun _ : S => s₀) s₀ = 1 := by
    apply le_antisymm
    · exact rhoLength_min' (fun _ : S => s₀) s₀ ⟨Nat.zero_lt_one, 0, Nat.zero_lt_one, rfl⟩
    · exact one_le_rhoLength _ _
  have hμ := rhoPreperiod_lt_rhoLength (fun _ : S => s₀) s₀
  unfold rhoCycleLength
  omega

/-- Sharpness of maximum cycle length `2 ^ b` (`main.tex:125`): there exists a deterministic
transition function `f : BitString b → BitString b` achieving `rhoCycleLength f s₀ = 2 ^ b`. -/
theorem exists_full_cycle_bitString (b : ℕ) (s₀ : BitString b) :
    ∃ f : BitString b → BitString b, rhoCycleLength f s₀ = 2 ^ b := by
  let e : BitString b ≃ Fin (2 ^ b) := BitString.equivFin b
  have hpos : 0 < 2 ^ b := by positivity
  let stepFin : Fin (2 ^ b) → Fin (2 ^ b) := fun x => ⟨(x.1 + 1) % 2 ^ b, Nat.mod_lt _ hpos⟩
  let f : BitString b → BitString b := fun x => e.symm (stepFin (e x))
  have hiter : ∀ k : ℕ, e (f^[k] s₀) = ⟨((e s₀).1 + k) % 2 ^ b, Nat.mod_lt _ hpos⟩ := by
    intro k
    induction k with
    | zero =>
      ext
      simpa using (Nat.mod_eq_of_lt (e s₀).2).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [f, Equiv.apply_symm_apply, stepFin, ih]
      ext
      simp only [Nat.mod_add_mod, add_assoc]
  refine ⟨f, ?_⟩
  have hT_ge : 2 ^ b ≤ rhoLength f s₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hi, heq⟩ := exists_lt_rhoLength_iterate_eq f s₀
    have hval := congrArg (fun x => (e x).1) heq
    rw [hiter, hiter] at hval
    have hdvd : 2 ^ b ∣ rhoLength f s₀ - i := by
      have hmod : ((e s₀).1 + rhoLength f s₀) % 2 ^ b = ((e s₀).1 + i) % 2 ^ b := hval
      have h1 : (e s₀).1 + rhoLength f s₀ = ((e s₀).1 + i) + (rhoLength f s₀ - i) := by omega
      rw [h1] at hmod
      have hcong : (((e s₀).1 + i) + (rhoLength f s₀ - i)) ≡ ((e s₀).1 + i) [MOD 2 ^ b] := hmod
      have hzero : (rhoLength f s₀ - i) ≡ 0 [MOD 2 ^ b] := by
        simpa using Nat.ModEq.add_left_cancel' ((e s₀).1 + i) hcong
      exact Nat.dvd_of_mod_eq_zero hzero
    have hle_pos := Nat.le_of_dvd (by omega) hdvd
    omega
  have hT_eq : rhoLength f s₀ = 2 ^ b :=
    le_antisymm (rhoCycleLength_bounds_bitString f s₀).2.2 hT_ge
  have hμ_zero : rhoPreperiod f s₀ = 0 := by
    have h0 : f^[rhoLength f s₀] s₀ = f^[0] s₀ := by
      apply e.injective
      rw [hT_eq, hiter, hiter]
      ext
      simp
    exact (eq_rhoPreperiod_of_iterate_eq f s₀ (by omega) h0).symm
  unfold rhoCycleLength
  omega

/-! ### Exact Expected Rho Length and Cycle Length on Random Functional Graphs (`main.tex:126`) -/

/-- Exact expected rho length (first repeat time `μ + λ`) of a uniformly random transition
function `f : Fin N → Fin N` starting from `0` (for `N ≥ 1`, `0` if `N = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def expectedRhoLength (N : ℕ) : ℝ :=
  if h : 0 < N then
    (∑ f : Fin N → Fin N, (rhoLength f ⟨0, h⟩ : ℝ)) / (N : ℝ) ^ N
  else 0

/-- Exact expected cycle length `λ` of a uniformly random transition function `f : Fin N → Fin N`
starting from `0` (for `N ≥ 1`, `0` if `N = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def expectedCycleLength (N : ℕ) : ℝ :=
  if h : 0 < N then
    (∑ f : Fin N → Fin N, (rhoCycleLength f ⟨0, h⟩ : ℝ)) / (N : ℝ) ^ N
  else 0

private theorem card_validSeqs_eq {N : ℕ} (s₀ : Fin N) {k : ℕ} (hk1 : 1 ≤ k) :
    (Finset.univ.filter fun seq : Fin k → Fin N =>
        Function.Injective seq ∧ seq ⟨0, by omega⟩ = s₀).card =
      (N - 1).descFactorial (k - 1) := by
  classical
  let validSeqs : Finset (Fin k → Fin N) :=
    Finset.univ.filter fun seq : Fin k → Fin N =>
      Function.Injective seq ∧ seq ⟨0, by omega⟩ = s₀
  let eSeq : {seq : Fin k → Fin N // seq ∈ validSeqs} ≃
      (Fin (k - 1) ↪ {x : Fin N // x ≠ s₀}) :=
    { toFun := fun ⟨seq, hseq⟩ =>
        let hs := (Finset.mem_filter.mp hseq).2
        ⟨fun i => ⟨seq ⟨i.1 + 1, by have := i.2; omega⟩, fun heq => by
            have hfin := hs.1 (heq.trans hs.2.symm)
            have : i.1 + 1 = 0 := congrArg Fin.val hfin
            omega⟩,
          fun a b hab => by
            have ha := a.2
            have hb := b.2
            have hval : seq ⟨a.1 + 1, by omega⟩ = seq ⟨b.1 + 1, by omega⟩ :=
              congrArg Subtype.val hab
            have hfin := hs.1 hval
            have heq : a.1 + 1 = b.1 + 1 := congrArg Fin.val hfin
            exact Fin.ext (by omega)⟩
      invFun := fun emb =>
        ⟨fun i => if hi : i.1 = 0 then s₀ else (emb ⟨i.1 - 1, by have := i.2; omega⟩).1, by
          simp only [validSeqs, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte]
          refine ⟨fun a b hab => ?_, trivial⟩
          have ha2 := a.2
          have hb2 := b.2
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (by omega)
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd hab.symm (emb ⟨b.1 - 1, by omega⟩).2
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd hab (emb ⟨a.1 - 1, by omega⟩).2
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hfin := emb.injective (Subtype.ext hab)
            have heq : a.1 - 1 = b.1 - 1 := congrArg Fin.val hfin
            exact Fin.ext (by omega)⟩
      left_inv := by
        rintro ⟨seq, hseq⟩
        have hs := (Finset.mem_filter.mp hseq).2
        apply Subtype.ext
        funext i
        have hi2 := i.2
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          simp [hi0, hs.2]
        · simp only [hi, ↓reduceDIte]
          change seq ⟨i.1 - 1 + 1, _⟩ = seq i
          exact congrArg seq (Fin.ext (show i.1 - 1 + 1 = i.1 by omega))
      right_inv := by
        intro emb
        ext i
        simp }
  change validSeqs.card = (N - 1).descFactorial (k - 1)
  rw [← Fintype.card_coe, Fintype.card_congr eSeq, Fintype.card_embedding_eq, Fintype.card_fin]
  have hsub : Fintype.card {x : Fin N // x ≠ s₀} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hsub]

/-- Exact count of transition functions `f : Fin N → Fin N` with `rhoLength f s₀ = k` and
`rhoPreperiod f s₀ = j` (for `1 ≤ k ≤ N` and `j < k`). Notice this count is independent of `j`. -/
theorem card_filter_rhoLength_eq_and_rhoPreperiod_eq {N : ℕ} (s₀ : Fin N)
    {k j : ℕ} (hk1 : 1 ≤ k) (hj : j < k) :
    (Finset.univ.filter fun f : Fin N → Fin N =>
        rhoLength f s₀ = k ∧ rhoPreperiod f s₀ = j).card =
      (N - 1).descFactorial (k - 1) * N ^ (N - k) := by
  classical
  let validSeqs : Finset (Fin k → Fin N) :=
    Finset.univ.filter fun seq : Fin k → Fin N =>
      Function.Injective seq ∧ seq ⟨0, by omega⟩ = s₀
  let fiber (seq : Fin k → Fin N) : Finset (Fin N → Fin N) :=
    Finset.univ.filter fun f : Fin N → Fin N =>
      (∀ i : Fin k, f^[i.1] s₀ = seq i) ∧ f (seq ⟨k - 1, by omega⟩) = seq ⟨j, hj⟩
  have hpart : (Finset.univ.filter fun f : Fin N → Fin N =>
      rhoLength f s₀ = k ∧ rhoPreperiod f s₀ = j) = validSeqs.biUnion fiber := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, validSeqs, fiber]
    constructor
    · rintro ⟨hT, hμ⟩
      refine ⟨fun i => f^[i.1] s₀, ⟨fun a b hab =>
        Fin.ext (iterate_inj_lt_rhoLength f s₀ (by omega) (by omega) hab), rfl⟩,
        fun _ => rfl, ?_⟩
      change f (f^[k - 1] s₀) = f^[j] s₀
      rw [← Function.iterate_succ_apply' f, show (k - 1).succ = k by omega, ← hT, ← hμ]
      exact iterate_rhoLength_eq f s₀
    · rintro ⟨seq, ⟨hinj, _⟩, hseq, hback⟩
      have hiter_k : f^[k] s₀ = seq ⟨j, hj⟩ := by
        have hk' : f^[k] s₀ = f^[k - 1 + 1] s₀ := by congr 1; omega
        rw [hk', Function.iterate_succ_apply' f, hseq ⟨k - 1, by omega⟩, hback]
      have hT_le : rhoLength f s₀ ≤ k := by
        refine rhoLength_min' f s₀ ⟨by omega, j, hj, ?_⟩
        rw [hiter_k, hseq ⟨j, hj⟩]
      have hT_ge : k ≤ rhoLength f s₀ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨i, hi, heq⟩ := exists_lt_rhoLength_iterate_eq f s₀
        have h1 := hseq ⟨rhoLength f s₀, hlt⟩
        have h2 := hseq ⟨i, by omega⟩
        have hfin : (⟨rhoLength f s₀, hlt⟩ : Fin k) = ⟨i, by omega⟩ :=
          hinj (h1.symm.trans (heq.trans h2))
        have : rhoLength f s₀ = i := congrArg Fin.val hfin
        omega
      have hT : rhoLength f s₀ = k := le_antisymm hT_le hT_ge
      have hμ : rhoPreperiod f s₀ = j := by
        have hrep : f^[rhoLength f s₀] s₀ = f^[j] s₀ := by
          rw [hT, hiter_k, hseq ⟨j, hj⟩]
        exact (eq_rhoPreperiod_of_iterate_eq f s₀ (by omega) hrep).symm
      exact ⟨hT, hμ⟩
  have hdisj : (validSeqs : Set (Fin k → Fin N)).PairwiseDisjoint fiber := by
    intro s₁ _ s₂ _ hne
    change Disjoint (fiber s₁) (fiber s₂)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    apply hne
    funext i
    exact (hf₁.1 i).symm.trans (hf₂.1 i)
  have hfiber_card : ∀ seq ∈ validSeqs, (fiber seq).card = N ^ (N - k) := by
    intro seq hseq
    simp only [validSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hseq
    obtain ⟨hinj, h0⟩ := hseq
    let img : Finset (Fin N) := Finset.univ.image seq
    have himg_card : img.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let comp : Finset (Fin N) := Finset.univ \ img
    have hcomp_card : comp.card = N - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        himg_card]
    let ofFree : (comp → Fin N) → (Fin N → Fin N) := fun g x =>
      if hx : x ∈ img then
        let i := Classical.choose (Finset.mem_image.mp hx)
        if hi : i.1 + 1 < k then seq ⟨i.1 + 1, hi⟩ else seq ⟨j, hj⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hofFree_spec : ∀ (g : comp → Fin N) (i : Fin k),
        ofFree g (seq i) = if hi : i.1 + 1 < k then seq ⟨i.1 + 1, hi⟩ else seq ⟨j, hj⟩ := by
      intro g i
      have hx : seq i ∈ img := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [ofFree, hx, ↓reduceDIte]
      have hchoose : Classical.choose (Finset.mem_image.mp hx) = i :=
        hinj (Classical.choose_spec (Finset.mem_image.mp hx)).2
      rw [hchoose]
    have hofFree_mem : ∀ g : comp → Fin N, ofFree g ∈ fiber seq := by
      intro g
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiter_seq : ∀ i : Fin k, (ofFree g)^[i.1] s₀ = seq i := by
        intro ⟨m, hm⟩
        induction m with
        | zero => exact h0.symm
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih (by omega), hofFree_spec g ⟨m, by omega⟩]
          simp [hm]
      refine ⟨hiter_seq, ?_⟩
      rw [hofFree_spec g ⟨k - 1, by omega⟩]
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp [hnot]
    have hfib_eq : ∀ f : Fin N → Fin N, f ∈ fiber seq →
        ∀ i : Fin k, f (seq i) =
          if hi : i.1 + 1 < k then seq ⟨i.1 + 1, hi⟩ else seq ⟨j, hj⟩ := by
      intro f hf i
      have hi2 := i.2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      by_cases hi : i.1 + 1 < k
      · simp only [hi, ↓reduceDIte]
        rw [← hf.1 i, ← Function.iterate_succ_apply' f, hf.1 ⟨i.1 + 1, hi⟩]
      · simp only [hi, ↓reduceDIte]
        have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (show i.1 = k - 1 by omega)
        rw [hi_eq, hf.2]
    let e : {f : Fin N → Fin N // f ∈ fiber seq} ≃ (comp → Fin N) :=
      { toFun := fun f x => f.1 x.1
        invFun := fun g => ⟨ofFree g, hofFree_mem g⟩
        left_inv := by
          rintro ⟨f, hf⟩
          apply Subtype.ext
          funext x
          change ofFree (fun y => f y.1) x = f x
          by_cases hx : x ∈ img
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact (hofFree_spec (fun y => f y.1) i).trans (hfib_eq f hf i).symm
          · simp [ofFree, hx]
        right_inv := by
          intro g
          funext ⟨x, hx⟩
          have hnot : x ∉ img := (Finset.mem_sdiff.mp hx).2
          change ofFree g x = g ⟨x, hx⟩
          simp [ofFree, hnot] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hcomp_card]
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
    smul_eq_mul, card_validSeqs_eq s₀ hk1]

/-- Exact count of transition functions `f : Fin N → Fin N` with `rhoLength f s₀ = k`. -/
theorem card_filter_rhoLength_eq {N : ℕ} (s₀ : Fin N) {k : ℕ} (hk1 : 1 ≤ k) :
    (Finset.univ.filter fun f : Fin N → Fin N => rhoLength f s₀ = k).card =
      k * ((N - 1).descFactorial (k - 1) * N ^ (N - k)) := by
  classical
  have hpart : (Finset.univ.filter fun f : Fin N → Fin N => rhoLength f s₀ = k) =
      (Finset.range k).biUnion fun j =>
        Finset.univ.filter fun f : Fin N → Fin N =>
          rhoLength f s₀ = k ∧ rhoPreperiod f s₀ = j := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hT
      exact ⟨rhoPreperiod f s₀, hT ▸ rhoPreperiod_lt_rhoLength f s₀, hT, rfl⟩
    · rintro ⟨_, _, hT, _⟩
      exact hT
  have hdisj : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.univ.filter fun f : Fin N → Fin N =>
        rhoLength f s₀ = k ∧ rhoPreperiod f s₀ = j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hterm : ∀ j ∈ Finset.range k,
      (Finset.univ.filter fun f : Fin N → Fin N =>
        rhoLength f s₀ = k ∧ rhoPreperiod f s₀ = j).card =
      (N - 1).descFactorial (k - 1) * N ^ (N - k) := fun j hj =>
    card_filter_rhoLength_eq_and_rhoPreperiod_eq s₀ hk1 (Finset.mem_range.mp hj)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact count of transition functions `f : Fin N → Fin N` with `k ≤ rhoLength f s₀`:
equals `N.descFactorial k * N ^ (N - k)`. -/
theorem card_filter_le_rhoLength {N : ℕ} (s₀ : Fin N) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (Finset.univ.filter fun f : Fin N → Fin N => k ≤ rhoLength f s₀).card =
      N.descFactorial k * N ^ (N - k) := by
  classical
  let validSeqs : Finset (Fin k → Fin N) :=
    Finset.univ.filter fun seq : Fin k → Fin N =>
      Function.Injective seq ∧ seq ⟨0, by omega⟩ = s₀
  let fiber (seq : Fin k → Fin N) : Finset (Fin N → Fin N) :=
    Finset.univ.filter fun f : Fin N → Fin N => ∀ i : Fin k, f^[i.1] s₀ = seq i
  have hpart : (Finset.univ.filter fun f : Fin N → Fin N => k ≤ rhoLength f s₀) =
      validSeqs.biUnion fiber := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, validSeqs, fiber]
    constructor
    · intro hge
      exact ⟨fun i => f^[i.1] s₀,
        ⟨fun a b hab => Fin.ext (iterate_inj_lt_rhoLength f s₀ (by omega) (by omega) hab), rfl⟩,
        fun _ => rfl⟩
    · rintro ⟨seq, ⟨hinj, _⟩, hseq⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨i, hi, heq⟩ := exists_lt_rhoLength_iterate_eq f s₀
      have hfin := hinj ((hseq ⟨rhoLength f s₀, hlt⟩).symm.trans (heq.trans (hseq ⟨i, by omega⟩)))
      have : rhoLength f s₀ = i := congrArg Fin.val hfin
      omega
  have hdisj : (validSeqs : Set (Fin k → Fin N)).PairwiseDisjoint fiber := by
    intro s₁ _ s₂ _ hne
    change Disjoint (fiber s₁) (fiber s₂)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    apply hne
    funext i
    exact (hf₁ i).symm.trans (hf₂ i)
  have hfiber_card : ∀ seq ∈ validSeqs, (fiber seq).card = N ^ (N - (k - 1)) := by
    intro seq hseq
    simp only [validSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hseq
    obtain ⟨hinj, h0⟩ := hseq
    let img : Finset (Fin N) := Finset.univ.image fun i : Fin (k - 1) => seq ⟨i.1, by omega⟩
    have himg_inj : Function.Injective fun i : Fin (k - 1) => seq ⟨i.1, by omega⟩ :=
      fun a b hab => Fin.ext (by have := congrArg Fin.val (hinj hab); exact this)
    have himg_card : img.card = k - 1 := by
      rw [Finset.card_image_of_injective _ himg_inj, Finset.card_univ, Fintype.card_fin]
    let comp : Finset (Fin N) := Finset.univ \ img
    have hcomp_card : comp.card = N - (k - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        himg_card]
    let ofFree : (comp → Fin N) → (Fin N → Fin N) := fun g x =>
      if hx : x ∈ img then
        let i := Classical.choose (Finset.mem_image.mp hx)
        seq ⟨i.1 + 1, by have := i.2; omega⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hofFree_spec : ∀ (g : comp → Fin N) (i : Fin (k - 1)),
        ofFree g (seq ⟨i.1, by have := i.2; omega⟩) = seq ⟨i.1 + 1, by have := i.2; omega⟩ := by
      intro g i
      have hx : seq ⟨i.1, by have := i.2; omega⟩ ∈ img :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [ofFree, hx, ↓reduceDIte]
      have hchoose : Classical.choose (Finset.mem_image.mp hx) = i :=
        himg_inj (Classical.choose_spec (Finset.mem_image.mp hx)).2
      congr 1
      exact Fin.ext (by dsimp only; rw [congrArg Fin.val hchoose])
    have hofFree_mem : ∀ g : comp → Fin N, ofFree g ∈ fiber seq := by
      intro g
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      intro ⟨m, hm⟩
      induction m with
      | zero => exact h0.symm
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (by omega), hofFree_spec g ⟨m, by omega⟩]
    let e : {f : Fin N → Fin N // f ∈ fiber seq} ≃ (comp → Fin N) :=
      { toFun := fun f x => f.1 x.1
        invFun := fun g => ⟨ofFree g, hofFree_mem g⟩
        left_inv := by
          rintro ⟨f, hf⟩
          have hf' := (Finset.mem_filter.mp hf).2
          apply Subtype.ext
          funext x
          change ofFree (fun y => f y.1) x = f x
          by_cases hx : x ∈ img
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            have hi2 := i.2
            calc ofFree (fun y => f y.1) (seq ⟨i.1, by omega⟩)
                = seq ⟨i.1 + 1, by omega⟩ := hofFree_spec (fun y => f y.1) i
              _ = f^[i.1 + 1] s₀ := (hf' ⟨i.1 + 1, by omega⟩).symm
              _ = f (f^[i.1] s₀) := Function.iterate_succ_apply' f i.1 s₀
              _ = f (seq ⟨i.1, by omega⟩) := by rw [hf' ⟨i.1, by omega⟩]
          · simp [ofFree, hx]
        right_inv := by
          intro g
          funext ⟨x, hx⟩
          have hnot : x ∉ img := (Finset.mem_sdiff.mp hx).2
          change ofFree g x = g ⟨x, hx⟩
          simp [ofFree, hnot] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin, hcomp_card]
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
    smul_eq_mul, card_validSeqs_eq s₀ hk1]
  have hpow : N ^ (N - (k - 1)) = N * N ^ (N - k) := by
    rw [show N - (k - 1) = (N - k) + 1 by omega, pow_succ, mul_comm]
  have hdesc : N.descFactorial k = N * (N - 1).descFactorial (k - 1) := by
    cases N with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ m =>
        simpa only [Nat.add_sub_cancel] using Nat.succ_descFactorial_succ n m
  rw [hpow, hdesc]
  ring

/-- **Exact Ramanujan `Q`-function formula for expected rho length**:
`expectedRhoLength N = ∑ k ∈ Finset.Icc 1 N, (N.descFactorial k : ℝ) / N ^ k`. -/
theorem expectedRhoLength_eq_sum {N : ℕ} (hN : 0 < N) :
    expectedRhoLength N =
      ∑ k ∈ Finset.Icc 1 N, (N.descFactorial k : ℝ) / (N : ℝ) ^ k := by
  classical
  simp only [expectedRhoLength, hN, ↓reduceDIte]
  have hsum : (∑ f : Fin N → Fin N, rhoLength f ⟨0, hN⟩) =
      ∑ k ∈ Finset.Icc 1 N,
        (Finset.univ.filter fun f : Fin N → Fin N => k ≤ rhoLength f ⟨0, hN⟩).card := by
    have hrewrite : ∀ f : Fin N → Fin N,
        rhoLength f ⟨0, hN⟩ =
          ∑ k ∈ Finset.Icc 1 N, if k ≤ rhoLength f ⟨0, hN⟩ then 1 else 0 := by
      intro f
      have hle : rhoLength f ⟨0, hN⟩ ≤ N := by
        simpa [Fintype.card_fin] using rhoLength_le_card f ⟨0, hN⟩
      have hfilt : (Finset.Icc 1 N).filter (fun k => k ≤ rhoLength f ⟨0, hN⟩) =
          Finset.Icc 1 (rhoLength f ⟨0, hN⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ f : Fin N → Fin N, rhoLength f ⟨0, hN⟩)
        = ∑ f : Fin N → Fin N, ∑ k ∈ Finset.Icc 1 N, if k ≤ rhoLength f ⟨0, hN⟩ then 1 else 0 :=
            Finset.sum_congr rfl fun f _ => hrewrite f
      _ = ∑ k ∈ Finset.Icc 1 N, ∑ f : Fin N → Fin N, if k ≤ rhoLength f ⟨0, hN⟩ then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 N,
            (Finset.univ.filter fun f : Fin N → Fin N => k ≤ rhoLength f ⟨0, hN⟩).card := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Finset.sum_boole]
  have hreal : (∑ f : Fin N → Fin N, (rhoLength f ⟨0, hN⟩ : ℝ)) =
      ∑ k ∈ Finset.Icc 1 N, ((N.descFactorial k * N ^ (N - k) : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, hsum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    rw [card_filter_le_rhoLength ⟨0, hN⟩ hk1 hkN]
  rw [hreal, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hNpow : (N : ℝ) ^ N = (N : ℝ) ^ (N - k) * (N : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkN]
  rw [Nat.cast_mul, Nat.cast_pow, hNpow]
  field_simp [hNne]

/-- **Exact relation between expected cycle length and expected rho length**:
for every `N ≥ 1`, `expectedCycleLength N = (expectedRhoLength N + 1) / 2`. -/
theorem expectedCycleLength_eq_half_add_one {N : ℕ} (hN : 0 < N) :
    expectedCycleLength N = (expectedRhoLength N + 1) / 2 := by
  classical
  simp only [expectedCycleLength, expectedRhoLength, hN, ↓reduceDIte]
  have h2sum : 2 * (∑ f : Fin N → Fin N, rhoCycleLength f ⟨0, hN⟩) =
      (∑ f : Fin N → Fin N, rhoLength f ⟨0, hN⟩) + N ^ N := by
    have hmap : ∀ f : Fin N → Fin N, rhoLength f ⟨0, hN⟩ ∈ Finset.Icc 1 N := fun f =>
      Finset.mem_Icc.mpr ⟨one_le_rhoLength f ⟨0, hN⟩,
        by simpa [Fintype.card_fin] using rhoLength_le_card f ⟨0, hN⟩⟩
    have hcyc_part : ∑ f : Fin N → Fin N, rhoCycleLength f ⟨0, hN⟩ =
        ∑ k ∈ Finset.Icc 1 N,
          ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin N => rhoLength f ⟨0, hN⟩ = k),
            rhoCycleLength f ⟨0, hN⟩ :=
      (Finset.sum_fiberwise_of_maps_to (fun f _ => hmap f) _).symm
    have hrho_part : ∑ f : Fin N → Fin N, (rhoLength f ⟨0, hN⟩ + 1) =
        ∑ k ∈ Finset.Icc 1 N,
          ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin N => rhoLength f ⟨0, hN⟩ = k),
            (rhoLength f ⟨0, hN⟩ + 1) :=
      (Finset.sum_fiberwise_of_maps_to (fun f _ => hmap f) _).symm
    have hadd_one : ∑ f : Fin N → Fin N, (rhoLength f ⟨0, hN⟩ + 1) =
        (∑ f : Fin N → Fin N, rhoLength f ⟨0, hN⟩) + N ^ N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [← hadd_one, hcyc_part, hrho_part, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    let fiberK := Finset.univ.filter (fun f : Fin N → Fin N => rhoLength f ⟨0, hN⟩ = k)
    have hmapsJ : ∀ f ∈ fiberK, rhoPreperiod f ⟨0, hN⟩ ∈ Finset.range k := fun f hf => by
      have hT := (Finset.mem_filter.mp hf).2
      exact Finset.mem_range.mpr (hT ▸ rhoPreperiod_lt_rhoLength f ⟨0, hN⟩)
    have hsplit : ∑ f ∈ fiberK, rhoCycleLength f ⟨0, hN⟩ =
        ∑ j ∈ Finset.range k,
          ∑ f ∈ fiberK.filter (fun f => rhoPreperiod f ⟨0, hN⟩ = j),
            rhoCycleLength f ⟨0, hN⟩ :=
      (Finset.sum_fiberwise_of_maps_to hmapsJ _).symm
    have hfiber_val : ∀ j ∈ Finset.range k,
        ∑ f ∈ fiberK.filter (fun f => rhoPreperiod f ⟨0, hN⟩ = j),
          rhoCycleLength f ⟨0, hN⟩ =
        (k - j) * ((N - 1).descFactorial (k - 1) * N ^ (N - k)) := by
      intro j hj
      have hconst : ∀ f ∈ fiberK.filter (fun f => rhoPreperiod f ⟨0, hN⟩ = j),
          rhoCycleLength f ⟨0, hN⟩ = k - j := fun f hf => by
        simp only [fiberK, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rw [rhoCycleLength, hf.1, hf.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      have heq_set : fiberK.filter (fun f => rhoPreperiod f ⟨0, hN⟩ = j) =
          Finset.univ.filter (fun f : Fin N → Fin N =>
            rhoLength f ⟨0, hN⟩ = k ∧ rhoPreperiod f ⟨0, hN⟩ = j) := by
        ext f
        simp [fiberK]
      rw [heq_set, card_filter_rhoLength_eq_and_rhoPreperiod_eq ⟨0, hN⟩ hk1
        (Finset.mem_range.mp hj)]
    have hsum_kj : 2 * ∑ j ∈ Finset.range k, (k - j) = k * (k + 1) := by
      have hrev : ∑ j ∈ Finset.range k, (k - j) = ∑ j ∈ Finset.range k, (j + 1) := by
        rw [← Finset.sum_range_reflect (fun j => j + 1) k]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        omega
      rw [hrev]
      have hgauss := Finset.sum_range_id_mul_two (k + 1)
      rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel] at hgauss
      linarith
    have hrhs_k : ∑ f ∈ fiberK, (rhoLength f ⟨0, hN⟩ + 1) =
        (k + 1) * (k * ((N - 1).descFactorial (k - 1) * N ^ (N - k))) := by
      have hconst : ∀ f ∈ fiberK, rhoLength f ⟨0, hN⟩ + 1 = k + 1 := fun f hf => by
        rw [(Finset.mem_filter.mp hf).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
        card_filter_rhoLength_eq ⟨0, hN⟩ hk1]
    rw [hsplit, Finset.sum_congr rfl hfiber_val, ← Finset.sum_mul, hrhs_k, ← mul_assoc, hsum_kj]
    ring
  have hNne : (N : ℝ) ^ N ≠ 0 := by positivity
  have h2real : 2 * (∑ f : Fin N → Fin N, (rhoCycleLength f ⟨0, hN⟩ : ℝ)) =
      (∑ f : Fin N → Fin N, (rhoLength f ⟨0, hN⟩ : ℝ)) + (N : ℝ) ^ N := by
    exact_mod_cast h2sum
  field_simp [hNne]
  linarith

/-- Concrete discrepancy witness for **Lemma (Cycle Length Bounds)** (`main.tex:126`) at `b = 1`
(`N = 2`): `expectedRhoLength 2 = 3 / 2` and `expectedCycleLength 2 = 5 / 4`, strictly less than
`√(π * 2 / 2) = √π`. -/
theorem expectedCycleLength_two_lt_sqrt_pi :
    expectedRhoLength 2 = 3 / 2 ∧
    expectedCycleLength 2 = 5 / 4 ∧
    expectedCycleLength 2 < Real.sqrt (Real.pi * 2 / 2) := by
  have hrho : expectedRhoLength 2 = 3 / 2 := by
    rw [expectedRhoLength_eq_sum (by omega : 0 < 2)]
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]
    norm_num [Nat.descFactorial]
  have hcyc : expectedCycleLength 2 = 5 / 4 := by
    rw [expectedCycleLength_eq_half_add_one (by omega : 0 < 2), hrho]
    norm_num
  refine ⟨hrho, hcyc, ?_⟩
  rw [hcyc, mul_div_cancel_right₀ Real.pi (by norm_num : (2 : ℝ) ≠ 0)]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsq : ((5 / 4 : ℝ) ^ 2) < Real.pi := by linarith
  exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)).mpr hsq

/-! ### Gaussian Integral Asymptotics (`E[T] / √N → √(π/2)`, `E[λ] / √N → √(π/8)`) -/

private theorem descFactorial_div_pow_eq_prod {N k : ℕ} (hkN : k ≤ N) (hN : 0 < N) :
    (N.descFactorial k : ℝ) / (N : ℝ) ^ k =
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih (by omega), pow_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ N)]
    field_simp [hNne]

private theorem descFactorial_div_pow_le_exp {N k : ℕ} (hkN : k ≤ N) (hN : 0 < N) :
    (N.descFactorial k : ℝ) / (N : ℝ) ^ k ≤
      Real.exp (-((k : ℝ) * ((k : ℝ) - 1) / (2 * (N : ℝ)))) := by
  rw [descFactorial_div_pow_eq_prod hkN hN]
  have hprod_le : ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)) ≤
      ∏ i ∈ Finset.range k, Real.exp (-((i : ℝ) / (N : ℝ))) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hm_nonneg : 0 ≤ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ)) := by
        refine Finset.prod_nonneg fun i hi => ?_
        have : i < m := Finset.mem_range.mp hi
        have hle : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : i ≤ N)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hle
      have hstep : 1 - (m : ℝ) / (N : ℝ) ≤ Real.exp (-((m : ℝ) / (N : ℝ))) := by
        linarith [Real.add_one_le_exp (-((m : ℝ) / (N : ℝ)))]
      have hm_le : 0 ≤ 1 - (m : ℝ) / (N : ℝ) := by
        have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hle
      exact mul_le_mul (ih (by omega)) hstep hm_le (by positivity)
  refine hprod_le.trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  have hgauss : 2 * ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hnat := Finset.sum_range_id_mul_two k
    have hcast : ((∑ i ∈ Finset.range k, i) * 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hcast ⊢
      linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [neg_le_neg_iff]
  have heq : (∑ i ∈ Finset.range k, (i : ℝ)) / (N : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) / (2 * (N : ℝ)) := by
    field_simp [hNpos.ne']
    linarith
  exact le_of_eq heq.symm

private theorem exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have hy : 0 ≤ x + x ^ 2 := by positivity
  have hexp_ge : 1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2 ≤ Real.exp (x + x ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg hy 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at hsum
    norm_num at hsum
    linarith
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    have hdiff : (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) - 1 =
        x ^ 2 / 2 * (1 - x - x ^ 2 - x ^ 3) := by ring
    have hfac : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by nlinarith
    have hprod : 0 ≤ x ^ 2 / 2 * (1 - x - x ^ 2 - x ^ 3) := by positivity
    linarith
  have hmul : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith))
  have hneg : Real.exp (-x - x ^ 2) = (Real.exp (x + x ^ 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hneg]
  exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)

private theorem exp_le_descFactorial_div_pow {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N) :
    Real.exp (-((k : ℝ) ^ 2 / (2 * (N : ℝ))) - (k : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤
      (N.descFactorial k : ℝ) / (N : ℝ) ^ k := by
  rw [descFactorial_div_pow_eq_prod (by omega : k ≤ N) hN]
  have hprod_ge : ∏ i ∈ Finset.range k,
        Real.exp (-((i : ℝ) / (N : ℝ)) - ((i : ℝ) / (N : ℝ)) ^ 2) ≤
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hstep : Real.exp (-((m : ℝ) / (N : ℝ)) - ((m : ℝ) / (N : ℝ)) ^ 2) ≤
          1 - (m : ℝ) / (N : ℝ) := by
        have hx1 : (m : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h2m : (2 * m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ N)
          linarith
        exact exp_neg_sub_sq_le_one_sub (by positivity) hx1
      have hnonneg : 0 ≤ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ)) := by
        refine Finset.prod_nonneg fun i hi => ?_
        have : i < m := Finset.mem_range.mp hi
        have hle : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : i ≤ N)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hle
      exact mul_le_mul (ih (by omega)) hstep (by positivity) hnonneg
  refine le_trans ?_ hprod_ge
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ i ∈ Finset.range k, (i : ℝ) / (N : ℝ) ≤ (k : ℝ) ^ 2 / (2 * (N : ℝ)) := by
    rw [← Finset.sum_div]
    have hnat := Finset.sum_range_id_mul_two k
    have hsum : 2 * ∑ i ∈ Finset.range k, (i : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hcast : ((∑ i ∈ Finset.range k, i) * 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      have hle : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hleR : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [sq]
        exact_mod_cast hle
      push_cast at hleR
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_div_iff₀ hNpos (by positivity)]
    nlinarith
  have h2 : ∑ i ∈ Finset.range k, ((i : ℝ) / (N : ℝ)) ^ 2 ≤ (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by
    calc ∑ i ∈ Finset.range k, ((i : ℝ) / (N : ℝ)) ^ 2
        ≤ ∑ _i ∈ Finset.range k, ((k : ℝ) / (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
          gcongr
      _ = (k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ 2 := by simp
      _ = (k : ℝ) ^ 3 / (N : ℝ) ^ 2 := by ring
  linarith

private theorem integral_gaussian_half_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt (Real.pi / 2) := by
  rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have heq : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [heq]
  have hsq : (Real.sqrt (2 * Real.pi) / 2) ^ 2 = Real.pi / 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) / 2), hsq]

private theorem expectedRhoLength_le_one_add_sqrt {N : ℕ} (hN : 0 < N) :
    expectedRhoLength N ≤ 1 + Real.sqrt (Real.pi * (N : ℝ) / 2) := by
  rw [expectedRhoLength_eq_sum hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hk1 : (N.descFactorial 1 : ℝ) / (N : ℝ) ^ 1 = 1 := by
    simp [hNpos.ne']
  rw [hk1]
  have hterm : ∀ k ∈ Finset.Icc 2 N,
      (N.descFactorial k : ℝ) / (N : ℝ) ^ k ≤
        Real.sqrt (N : ℝ) *
          ∫ t in (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
            (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    intro k hk
    obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hk
    have ha_le_b : ((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k - 2 ≤ k - 1)) hsqrt_pos.le
    have hwidth : ((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) -
        ((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
      rw [← sub_div, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)]
      ring
    have hconst_le : Real.exp (-(1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) ^ 2) ≤
        Real.sqrt (N : ℝ) *
          ∫ t in (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
            (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume
          (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hlow : ((((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) -
            (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))) *
            Real.exp (-(1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) ^ 2) ≤
          ∫ t in (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
            (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        refine intervalIntegral.integral_mono_on ha_le_b intervalIntegrable_const hint
          fun t ht => ?_
        apply Real.exp_le_exp.mpr
        have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
        have hsq : t ^ 2 ≤ (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) ^ 2 := by gcongr; exact ht.2
        linarith
      rw [hwidth] at hlow
      have hmul := mul_le_mul_of_nonneg_left hlow hsqrt_pos.le
      have hcancel : Real.sqrt (N : ℝ) * (1 / Real.sqrt (N : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) ^ 2)) =
          Real.exp (-(1 / 2 : ℝ) * (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)) ^ 2) := by
        field_simp [hsqrt_pos.ne']
      linarith
    refine (descFactorial_div_pow_le_exp hkN hN).trans (le_trans ?_ hconst_le)
    apply Real.exp_le_exp.mpr
    rw [div_pow, Real.sq_sqrt hNpos.le, Nat.cast_sub (by omega : 1 ≤ k)]
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hsq : ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hdiv : ((k : ℝ) - 1) ^ 2 / (2 * (N : ℝ)) ≤ (k : ℝ) * ((k : ℝ) - 1) / (2 * (N : ℝ)) := by
      gcongr
    have hlhs : -(1 / 2 : ℝ) * (((k : ℝ) - (1 : ℕ)) ^ 2 / (N : ℝ)) =
        -(((k : ℝ) - 1) ^ 2 / (2 * (N : ℝ))) := by
      simp only [Nat.cast_one]
      ring
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 2 N, (N.descFactorial k : ℝ) / (N : ℝ) ^ k ≤
      Real.sqrt (N : ℝ) *
        ∫ t in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
          Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    calc ∑ k ∈ Finset.Icc 2 N, (N.descFactorial k : ℝ) / (N : ℝ) ^ k
        ≤ ∑ k ∈ Finset.Icc 2 N, Real.sqrt (N : ℝ) *
            ∫ t in (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
              (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := Finset.sum_le_sum hterm
      _ = Real.sqrt (N : ℝ) * ∑ k ∈ Finset.Icc 2 N,
            ∫ t in (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
              (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [← Finset.mul_sum]
      _ = Real.sqrt (N : ℝ) *
            ∫ t in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          congr 1
          have hreindex : ∑ k ∈ Finset.Icc 2 N,
              ∫ t in (((k - 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
                (((k - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
                Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
              ∑ j ∈ Finset.range (N - 1),
                ∫ t in ((j : ℝ) / Real.sqrt (N : ℝ))..(((j + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
                  Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
            refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
            · intro k hk
              have := Finset.mem_Icc.mp hk
              exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb hab
              have := Finset.mem_Icc.mp ha
              have := Finset.mem_Icc.mp hb
              omega
            · intro j hj
              have := Finset.mem_range.mp hj
              exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              have := Finset.mem_Icc.mp hk
              have hk1 : k - 1 = k - 2 + 1 := by omega
              rw [hk1]
          rw [hreindex]
          have htele := intervalIntegral.sum_integral_adjacent_intervals
            (μ := volume)
            (f := fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
            (a := fun j : ℕ => (j : ℝ) / Real.sqrt (N : ℝ))
            (n := N - 1)
            (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)
          simpa using htele
  have hint_le : ∫ t in (0 : ℝ)..(((N - 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
        Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ Real.sqrt (Real.pi / 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_gaussian_half_Ioi]
    refine setIntegral_mono_set ?_ ?_ ?_
    · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
        (μ := volume) (s := Set.Ioi 0)
    · exact Filter.Eventually.of_forall fun t => by positivity
    · exact Filter.Eventually.of_forall fun t ht => ht.1
  have hprod_eq : Real.sqrt (N : ℝ) * Real.sqrt (Real.pi / 2) =
      Real.sqrt (Real.pi * (N : ℝ) / 2) := by
    rw [← Real.sqrt_mul hNpos.le]
    congr 1
    ring
  linarith [mul_le_mul_of_nonneg_left hint_le hsqrt_pos.le]

/-- **Asymptotic expected rho length (`main.tex:126`)**:
for a uniformly random transition function on `N` states, the expected number of steps `μ + λ`
to the first repeat satisfies `expectedRhoLength N / √N → √(π / 2)` as `N → ∞`. -/
theorem tendsto_expectedRhoLength_div_sqrt :
    Tendsto (fun N : ℕ => expectedRhoLength N / Real.sqrt (N : ℝ))
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlimM : Tendsto (fun M : ℝ => ∫ t in (0 : ℝ)..M, Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
    rw [← integral_gaussian_half_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn tendsto_id
  obtain ⟨M, hM_pos, hM_int⟩ : ∃ M : ℝ, 1 ≤ M ∧
      Real.sqrt (Real.pi / 2) - ε / 3 ≤ ∫ t in (0 : ℝ)..M, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    have hev := hlimM.eventually (Ici_mem_nhds (by linarith :
      Real.sqrt (Real.pi / 2) - ε / 3 < Real.sqrt (Real.pi / 2)))
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
    exact ⟨max M₀ 1, le_max_right _ _, hM₀ _ (le_max_left _ _)⟩
  have hsqrt_tendsto : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun N => by simp [Real.sqrt_eq_rpow]
  have hinv_tendsto : Tendsto (fun N : ℕ => (1 : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_tendsto
  have hexp_tendsto : Tendsto (fun N : ℕ => Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => -(M ^ 3 / Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M ^ 3).div_atTop hsqrt_tendsto).neg
    have hcomp := (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp h0
    simpa [Function.comp_def, Real.exp_zero] using hcomp
  set I := ∫ t in (0 : ℝ)..M, Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hlow_tendsto : Tendsto
      (fun N : ℕ => Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) * (I - 1 / Real.sqrt (N : ℝ)))
      atTop (𝓝 I) := by
    have := hexp_tendsto.mul (tendsto_const_nhds (x := I).sub hinv_tendsto)
    simpa using this
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hinv_tendsto.eventually (Iio_mem_nhds hε))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hlow_tendsto.eventually (Ioi_mem_nhds (by linarith : I - ε / 3 < I)))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hsqrt_tendsto.eventually (Filter.eventually_ge_atTop (2 * M + 2)))
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_big : 2 * M + 2 ≤ Real.sqrt (N : ℝ) := hN₃ N hN3
  have hupper : expectedRhoLength N / Real.sqrt (N : ℝ) < Real.sqrt (Real.pi / 2) + ε := by
    have h1 := expectedRhoLength_le_one_add_sqrt hNpos
    have h2 : expectedRhoLength N / Real.sqrt (N : ℝ) ≤
        1 / Real.sqrt (N : ℝ) + Real.sqrt (Real.pi / 2) := by
      rw [div_le_iff₀ hsqrt_pos]
      have hprod : (1 / Real.sqrt (N : ℝ) + Real.sqrt (Real.pi / 2)) * Real.sqrt (N : ℝ) =
          1 + Real.sqrt (Real.pi * (N : ℝ) / 2) := by
        have hmul : Real.sqrt (Real.pi / 2) * Real.sqrt (N : ℝ) =
            Real.sqrt (Real.pi * (N : ℝ) / 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; ring
        field_simp [hsqrt_pos.ne']
        linarith
      linarith
    have h3 : 1 / Real.sqrt (N : ℝ) < ε := hN₁ N hN1
    linarith
  set K : ℕ := Nat.floor (M * Real.sqrt (N : ℝ))
  have hK_le_R : (K : ℝ) ≤ M * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
  have hM_lt_K1 : M * Real.sqrt (N : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2K_le_N : 2 * K ≤ N := by
    have h1 : (2 * K : ℝ) ≤ 2 * (M * Real.sqrt (N : ℝ)) := by linarith
    have h2 : 2 * (M * Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
      nlinarith
    rw [Real.mul_self_sqrt (by positivity)] at h2
    exact_mod_cast (h1.trans h2)
  have hKN : K ≤ N := by omega
  have hlower_sum : Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) * (I - 1 / Real.sqrt (N : ℝ)) ≤
      expectedRhoLength N / Real.sqrt (N : ℝ) := by
    rw [expectedRhoLength_eq_sum hNpos, Finset.sum_div]
    have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hKN
    have hge_trunc :
        ∑ k ∈ Finset.Icc 1 K, ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) / Real.sqrt (N : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 N, ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) / Real.sqrt (N : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    refine le_trans ?_ hge_trunc
    have hterm_ge : ∀ k ∈ Finset.Icc 1 K,
        Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
          ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
        ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) / Real.sqrt (N : ℝ) := by
      intro k hk
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      have h2kN : 2 * k ≤ N := by omega
      have hdesc := exp_le_descFactorial_div_pow h2kN hNpos
      have hk_le_M : (k : ℝ) ≤ M * Real.sqrt (N : ℝ) :=
        le_trans (by exact_mod_cast hkK) hK_le_R
      have hcube : (k : ℝ) ^ 3 / (N : ℝ) ^ 2 ≤ M ^ 3 / Real.sqrt (N : ℝ) := by
        have h1 : (k : ℝ) ^ 3 ≤ (M * Real.sqrt (N : ℝ)) ^ 3 := by gcongr
        have h2 : (M * Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2 = M ^ 3 / Real.sqrt (N : ℝ) := by
          have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
          have h4 : Real.sqrt (N : ℝ) ^ 4 = (N : ℝ) ^ 2 := by
            calc Real.sqrt (N : ℝ) ^ 4 = (Real.sqrt (N : ℝ) ^ 2) ^ 2 := by ring
              _ = (N : ℝ) ^ 2 := by rw [hsq]
          rw [mul_pow, ← h4]
          field_simp [hsqrt_pos.ne']
        calc (k : ℝ) ^ 3 / (N : ℝ) ^ 2
            ≤ (M * Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2 := by gcongr
          _ = M ^ 3 / Real.sqrt (N : ℝ) := h2
      have hexp_ge : Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
            Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / Real.sqrt (N : ℝ)) ^ 2) ≤
          (N.descFactorial k : ℝ) / (N : ℝ) ^ k := by
        refine le_trans ?_ hdesc
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [div_pow, Real.sq_sqrt (by positivity)]
        have : -(1 / 2 : ℝ) * ((k : ℝ) ^ 2 / (N : ℝ)) = -((k : ℝ) ^ 2 / (2 * (N : ℝ))) := by ring
        linarith
      have hint_le_rect :
          ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
          (1 / Real.sqrt (N : ℝ)) *
            Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / Real.sqrt (N : ℝ)) ^ 2) := by
        have ha_le_b : (k : ℝ) / Real.sqrt (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hsqrt_pos.le
        have hwidth : ((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) - (k : ℝ) / Real.sqrt (N : ℝ) =
            1 / Real.sqrt (N : ℝ) := by
          rw [← sub_div, Nat.cast_add, Nat.cast_one]
          ring
        rw [← hwidth, ← smul_eq_mul, ← intervalIntegral.integral_const]
        refine intervalIntegral.integral_mono_on ha_le_b
          (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const fun t ht => ?_
        apply Real.exp_le_exp.mpr
        have hk0 : 0 ≤ (k : ℝ) / Real.sqrt (N : ℝ) := by positivity
        have hsq : ((k : ℝ) / Real.sqrt (N : ℝ)) ^ 2 ≤ t ^ 2 := by gcongr; exact ht.1
        linarith
      calc Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
            ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2)
          ≤ Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
              ((1 / Real.sqrt (N : ℝ)) *
                Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / Real.sqrt (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hint_le_rect (by positivity)
        _ = (Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
              Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / Real.sqrt (N : ℝ)) ^ 2)) / Real.sqrt (N : ℝ) := by
            ring
        _ ≤ ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) / Real.sqrt (N : ℝ) := by gcongr
    have hsum_int :
        I - 1 / Real.sqrt (N : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 K,
            ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      have htele :
          ∑ k ∈ Finset.Icc 1 K,
            ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
          ∫ t in (1 / Real.sqrt (N : ℝ))..(((K + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        have hreindex :
            ∑ k ∈ Finset.Icc 1 K,
              ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
                Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
            ∑ j ∈ Finset.range K,
              ∫ t in (((j + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ))..
                ((((j + 1) + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
                Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
          · intro j hj; have := Finset.mem_range.mp hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; have := Finset.mem_Icc.mp hk
            have h1 : k - 1 + 1 = k := by omega
            simp [h1]
        rw [hreindex]
        have hadj := intervalIntegral.sum_integral_adjacent_intervals
          (μ := volume)
          (f := fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
          (a := fun j : ℕ => ((j + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ))
          (n := K)
          (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)
        simpa using hadj
      rw [htele]
      have hM_le_K1 : M ≤ ((K + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ) := by
        rw [le_div_iff₀ hsqrt_pos, Nat.cast_add, Nat.cast_one]
        exact le_of_lt hM_lt_K1
      have h0_le_1 : (0 : ℝ) ≤ 1 / Real.sqrt (N : ℝ) := by positivity
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume)
        (f := fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (a := 0) (b := 1 / Real.sqrt (N : ℝ)) (c := M)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hfirst : ∫ t in (0 : ℝ)..(1 / Real.sqrt (N : ℝ)),
          Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ 1 / Real.sqrt (N : ℝ) := by
        have hconst : ∫ _t in (0 : ℝ)..(1 / Real.sqrt (N : ℝ)), (1 : ℝ) =
            1 / Real.sqrt (N : ℝ) := by simp
        refine le_trans ?_ (le_of_eq hconst)
        refine intervalIntegral.integral_mono_on h0_le_1
          ((show Continuous (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) by
            fun_prop).intervalIntegrable _ _)
          (intervalIntegrable_const (μ := volume)) fun t _ => ?_
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hsecond : ∫ t in (1 / Real.sqrt (N : ℝ))..M, Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤
          ∫ t in (1 / Real.sqrt (N : ℝ))..(((K + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume)
          (f := fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
          (a := 1 / Real.sqrt (N : ℝ)) (b := M) (c := ((K + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ))
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        have htail : 0 ≤ ∫ t in M..(((K + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
          intervalIntegral.integral_nonneg hM_le_K1 fun _ _ => by positivity
        linarith
      linarith
    calc Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) * (I - 1 / Real.sqrt (N : ℝ))
        ≤ Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
            ∑ k ∈ Finset.Icc 1 K,
              ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
                Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_int (by positivity)
      _ = ∑ k ∈ Finset.Icc 1 K, Real.exp (-(M ^ 3 / Real.sqrt (N : ℝ))) *
            ∫ t in ((k : ℝ) / Real.sqrt (N : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (N : ℝ)),
              Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ((N.descFactorial k : ℝ) / (N : ℝ) ^ k) / Real.sqrt (N : ℝ) :=
          Finset.sum_le_sum hterm_ge
  have hlow_strict : Real.sqrt (Real.pi / 2) - ε < expectedRhoLength N / Real.sqrt (N : ℝ) := by
    have h2 := hN₂ N hN2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Asymptotic expected cycle length (`main.tex:126`, exact constant)**:
for a uniformly random transition function on `N` states, the expected cycle length `λ`
satisfies `expectedCycleLength N / √N → √(π / 8) = (1 / 2) √(π / 2)` as `N → ∞`. -/
theorem tendsto_expectedCycleLength_div_sqrt :
    Tendsto (fun N : ℕ => expectedCycleLength N / Real.sqrt (N : ℝ))
      atTop (𝓝 (Real.sqrt (Real.pi / 8))) := by
  have hsqrt_tendsto : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).congr
      fun N => by simp [Real.sqrt_eq_rpow]
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    have := tendsto_const_nhds (x := (1 : ℝ) / 2).div_atTop hsqrt_tendsto
    refine this.congr fun N => ?_
    ring
  have hcomb : Tendsto
      (fun N : ℕ => (expectedRhoLength N / Real.sqrt (N : ℝ)) / 2 + 1 / (2 * Real.sqrt (N : ℝ)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) / 2 + 0)) :=
    (tendsto_expectedRhoLength_div_sqrt.div_const 2).add hinv
  have hlim : Real.sqrt (Real.pi / 2) / 2 + 0 = Real.sqrt (Real.pi / 8) := by
    rw [add_zero]
    have hsq : (Real.sqrt (Real.pi / 2) / 2) ^ 2 = Real.pi / 8 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.pi / 2) / 2), hsq]
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [expectedCycleLength_eq_half_add_one (by omega : 0 < N)]
  ring

/-- **Asymptotic expected cycle length on `b`-bit state spaces (`main.tex:126`)**:
`expectedCycleLength (2 ^ b) / √(2 ^ b) → √(π / 8)` as `b → ∞`. -/
theorem tendsto_expectedCycleLength_two_pow_div_sqrt :
    Tendsto (fun b : ℕ => expectedCycleLength (2 ^ b) / Real.sqrt ((2 ^ b : ℕ) : ℝ))
      atTop (𝓝 (Real.sqrt (Real.pi / 8))) := by
  refine tendsto_expectedCycleLength_div_sqrt.comp ?_
  rw [tendsto_atTop_atTop]
  exact fun n => ⟨n, fun b hb => le_trans hb Nat.lt_two_pow_self.le⟩

/-- **Asymptotic refutation of `√(π · 2^b / 2)` for expected cycle length (`main.tex:126`)**:
`expectedCycleLength (2 ^ b) / √(2 ^ b)` does **not** converge to `√(π / 2)` as `b → ∞`. -/
theorem not_tendsto_expectedCycleLength_two_pow_div_sqrt_pi_div_two :
    ¬ Tendsto (fun b : ℕ => expectedCycleLength (2 ^ b) / Real.sqrt ((2 ^ b : ℕ) : ℝ))
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  intro h
  have heq : Real.sqrt (Real.pi / 8) = Real.sqrt (Real.pi / 2) :=
    tendsto_nhds_unique tendsto_expectedCycleLength_two_pow_div_sqrt h
  have hsq : Real.pi / 8 = Real.pi / 2 := by
    have h1 := congrArg (· ^ 2) heq
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
  linarith [Real.pi_pos]

/-! ### `Observation` (`main.tex:219-221`): Counter-Mode Aperiodicity & Sharp Pigeonhole Bounds -/

/-- A stream `s : ℕ → α` is eventually periodic (enters a cycle) iff there exist a preperiod
`μ` and positive period `p > 0` such that `s (i + p) = s i` for all `i ≥ μ`. -/
@[nolint defsWithUnderscore]
def EventuallyPeriodic {α : Type*} (s : ℕ → α) : Prop :=
  ∃ μ p : ℕ, 0 < p ∧ ∀ i ≥ μ, s (i + p) = s i

/-- Explicit computable 256-bit hash function witnessing that counter-mode `LazyDigest` over
unbounded indices `i : ℕ` need not enter a cycle: outputs `256` `true` bits iff the encoded
index length is a perfect square, and `256` `false` bits otherwise. -/
@[nolint defsWithUnderscore]
def aperiodicHash (_seed query : List Bool) : List Bool :=
  if Nat.sqrt query.length * Nat.sqrt query.length = query.length then
    List.replicate 256 true
  else
    List.replicate 256 false

/-- `aperiodicHash` always produces a 256-bit digest. -/
theorem length_aperiodicHash (seed query : List Bool) :
    (aperiodicHash seed query).length = 256 := by
  unfold aperiodicHash
  split_ifs <;> exact List.length_replicate

/-- `aperiodicHash` is computable. -/
theorem computable₂_aperiodicHash : Computable₂ aperiodicHash := by
  have hsqrt : Primrec Nat.sqrt := Primrec.nat_sqrt
  have hlen : Primrec fun p : List Bool × List Bool => p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hsq : Primrec fun p : List Bool × List Bool =>
      Nat.sqrt p.2.length * Nat.sqrt p.2.length :=
    Primrec.nat_mul.comp (hsqrt.comp hlen) (hsqrt.comp hlen)
  have hpred : PrimrecPred fun p : List Bool × List Bool =>
      Nat.sqrt p.2.length * Nat.sqrt p.2.length = p.2.length :=
    Primrec.eq.comp hsq hlen
  exact Computable₂.mk <| (Primrec.ite hpred
    (Primrec.const (List.replicate 256 true))
    (Primrec.const (List.replicate 256 false))).to_comp

/-- **Counterexample to counter-mode periodicity in `Observation` (`main.tex:219-221`)**:
there exist a computable 256-bit hash function `h` (`aperiodicHash`) and computable injective
index encoding `encIdx` (`i ↦ List.replicate i true`) such that for every seed `s`, the
counter-mode `lazyDigestStream h encIdx s` is **not** eventually periodic — even though its
output bytes repeat immediately (e.g. at indices `2` and `3`). -/
theorem not_eventuallyPeriodic_counterMode_lazyDigest (seed : List Bool) :
    ¬ EventuallyPeriodic
        (lazyDigestStream aperiodicHash (fun i => List.replicate i true) seed) := by
  rintro ⟨μ, p, hp, hper⟩
  set k : ℕ := μ + p + 1 with hk_def
  have hk_ge : μ ≤ k * k := by nlinarith
  have heq := hper (k * k) hk_ge
  have hsq_kk : Nat.sqrt (k * k) * Nat.sqrt (k * k) = k * k := by
    rw [Nat.sqrt_eq]
  have hnot_sq : Nat.sqrt (k * k + p) * Nat.sqrt (k * k + p) ≠ k * k + p := by
    intro h
    have hlt1 : k * k < k * k + p := by omega
    have hlt2 : k * k + p < (k + 1) * (k + 1) := by nlinarith
    have h1 : k < Nat.sqrt (k * k + p) := by
      by_contra hle
      push Not at hle
      have : Nat.sqrt (k * k + p) * Nat.sqrt (k * k + p) ≤ k * k :=
        Nat.mul_le_mul hle hle
      omega
    have h2 : Nat.sqrt (k * k + p) < k + 1 := by
      by_contra hge
      push Not at hge
      have : (k + 1) * (k + 1) ≤ Nat.sqrt (k * k + p) * Nat.sqrt (k * k + p) :=
        Nat.mul_le_mul hge hge
      omega
    omega
  simp only [lazyDigestStream_apply, aperiodicHash, List.length_replicate, hsq_kk, hnot_sq,
    ↓reduceIte, List.take_replicate] at heq
  have hhead := congrArg List.head? heq
  simp at hhead

/-- **Off-by-one witness for `Observation` (`main.tex:219-221`)**: `2 ^ b` distinct queries to a
`b`-bit digest space need not produce any repeat (pigeonhole requires `2 ^ b + 1` queries). -/
theorem exists_no_repeat_two_pow_queries (b : ℕ) :
    ∃ g : Fin (2 ^ b) → BitString b, Function.Injective g :=
  ⟨(BitString.equivFin b).symm, (BitString.equivFin b).symm.injective⟩

/-- **Sharp pigeonhole repeat bound for `b`-bit digests (`main.tex:219-221`)**: any sequence of
`2 ^ b + 1` queries into a `b`-bit digest space must produce two distinct indices with the same
digest. -/
theorem exists_repeat_two_pow_succ_queries (b : ℕ) (g : ℕ → BitString b) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 ^ b ∧ g i = g j := by
  have hlt : Fintype.card (BitString b) < Fintype.card (Fin (2 ^ b + 1)) := by
    simp [BitString]
  obtain ⟨a, c, hac, hgc⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (2 ^ b + 1) => g i.1) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h | h
  · exact ⟨a.1, c.1, h, by omega, hgc⟩
  · exact ⟨c.1, a.1, h, by omega, hgc.symm⟩

/-- **Sharp pigeonhole repeat bound for 1-byte `LazyDigest` outputs (`main.tex:185, 219-221`)**:
after `257` queries (`0 .. 256`), any byte-valued stream `ℕ → BitVec 8` must repeat a byte value. -/
theorem exists_byte_repeat_257 (g : DigestStream (BitVec 8)) :
    ∃ i j : ℕ, i < j ∧ j ≤ 256 ∧ g i = g j := by
  let e : BitVec 8 ≃ Fin (2 ^ 8) :=
    { toFun := BitVec.toFin
      invFun := BitVec.ofFin
      left_inv := BitVec.ofFin_toFin
      right_inv := BitVec.toFin_ofFin }
  have hcard : Fintype.card (BitVec 8) = 256 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
    norm_num
  have hlt : Fintype.card (BitVec 8) < Fintype.card (Fin 257) := by
    rw [hcard, Fintype.card_fin]
    omega
  obtain ⟨a, c, hac, hgc⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 257 => g i.1) hlt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h | h
  · exact ⟨a.1, c.1, h, by omega, hgc⟩
  · exact ⟨c.1, a.1, h, by omega, hgc.symm⟩

end Papers.arxiv_2510_12802
