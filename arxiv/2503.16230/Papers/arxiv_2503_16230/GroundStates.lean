module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.OptimalPeriod
public import Papers.arxiv_2503_16230.ReflectionPositivity
public import Papers.arxiv_2503_16230.DefectLocalization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Ground-State Energy Asymptotics, Uniqueness Gap, and Positivity of Renormalized Energies

This module formalizes the ground-state energy `E_N*` (`groundStateEnergy`), the renormalized
energy functional `F_N(σ) = E_N(σ) - N e(h*)` (`renormalizedEnergy`), minimal block-array and
periodic ground-state predicates (`IsMinimalBlockArray`, `IsPeriodicGroundState`), Theorem 2.2
(`\label{thm:asympt-1}`, parts (a)–(d)), Lemma 3.1, the
concrete unique-minimizer witness at `(p, J, h*) = (2, 2, 2)`, and the counterexample to the
introduction claim (`\label{energy-1}`, line 189) when `N` is an odd multiple of `h*`.

## Main declarations

* `groundStateEnergy`, `renormalizedEnergy`, `minRenormalizedEnergy`: minimum periodic energy
  `E_N*`, renormalized functional `F_N(σ) = E_N(σ) - N e(h*)`, and minimum renormalized energy.
* `IsMinimalBlockArray`, `IsPeriodicGroundState`: block-array decomposition up to translation and
  spin flip, and periodic ground-state predicate for alternating `h*`-blocks.
* `groundState_general_lower_bound`: Theorem 2.2(a) lower bound `∑ h_μ e(h_μ) - c N^(-p) ≤ E_N`.
* `energy_ge_mul_periodicEnergyPerSite`, `exists_minRenormalizedEnergy_upper_bound`: global
  `N e(h*)` lower bound and uniform `O(1)` upper bound on `min F_N`.
* `tendsto_groundStateEnergy_div`: Theorem 2.2(b) convergence `E_N* / N → e(h*)`.
* `nonoptimal_blocks_sum_le`, `groundState_nonoptimal_blocks_sum_le`: Theorem 2.2(c) and
  equation `(11)` uniform bound on non-optimal block lengths.
* `groundState_unique_and_gap`: Theorem 2.2(d) exact ground-state energy, uniqueness of periodic
  ground states on `2 k h*`, and uniform energy gap `Δ > 0`.
* `renormalizedEnergy_ge_of_not_periodic`, `renormalizedEnergy_ge_of_not_dvd`: Lemma 3.1 uniform
  strict positivity `Δ / (2 h*) ≤ F_N(σ)` for non-ground-state spins and non-multiples of `2 h*`.
* `groundState_witness_p2_J2`, `intro_odd_multiple_counterexample`: intended-domain witness at
  `(p, J, h*) = (2, 2, 2)` and line 189 odd-multiple counterexample at `N = 2`.

## Source correspondence

* Compiled lines 186–194, 262–295, and 304–340 of `BraCar.tex`
  (`arXiv:2503.16230v1`): equation `(2)`, equation `(3)`,
  Theorem 2.2, equation `(11)` (line 314), and Lemma 3.1.

## Formalization Notes

* In `arXiv:2503.16230v1`, Section 1 (line 189, following `\label{energy-1}`) asserts that the
  remainder `min E_N - N e(h*)` vanishes when `N` is a multiple of `h*`; in fact vanishing holds
  only when `N` is a multiple of `2 h*`, and at `(p, J, h*, N) = (2, 2, 2, 2)`
  (`intro_odd_multiple_counterexample`) we have `2 ∣ 2` yet
  `0 < minRenormalizedEnergy 2 2 2 2`.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory Set

/-! ### Ground-state energy and renormalized energy functionals -/

/-- Minimum periodic Ising energy `E_N*` over all spin configurations on `ZMod N`, returning `0`
for `N = 0`. -/
noncomputable def groundStateEnergy (N : ℕ) (p J : ℝ) : ℝ :=
  if h : N = 0 then 0
  else
    have : NeZero N := ⟨h⟩
    (Finset.univ.image (energy N p J)).min'
      (Finset.image_nonempty.mpr ⟨fun _ ↦ true, Finset.mem_univ _⟩)

/-- Unfolding lemma for `groundStateEnergy`. -/
theorem groundStateEnergy_def (N : ℕ) (p J : ℝ) :
    groundStateEnergy N p J =
      if h : N = 0 then 0
      else
        have : NeZero N := ⟨h⟩
        (Finset.univ.image (energy N p J)).min'
          (Finset.image_nonempty.mpr ⟨fun _ ↦ true, Finset.mem_univ _⟩) := by
  rfl

/-- Zero-length simplification for `groundStateEnergy`. -/
@[simp] theorem groundStateEnergy_zero (p J : ℝ) : groundStateEnergy 0 p J = 0 := by
  simp [groundStateEnergy_def]

/-- Every spin configuration on `ZMod N` has energy at least `groundStateEnergy N p J`. -/
theorem groundStateEnergy_le (N : ℕ) (p J : ℝ) (σ : ZMod N → Bool) :
    groundStateEnergy N p J ≤ energy N p J σ := by
  by_cases h0 : N = 0
  · subst h0; simp
  · have : NeZero N := ⟨h0⟩
    rw [groundStateEnergy_def, dite_eq_right h0]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))

/-- Attainment of `groundStateEnergy N p J` by some spin configuration on `ZMod N`. -/
theorem exists_groundState (N : ℕ) (p J : ℝ) :
    ∃ σ : ZMod N → Bool, energy N p J σ = groundStateEnergy N p J := by
  by_cases h0 : N = 0
  · subst h0; exact ⟨fun _ ↦ true, by simp⟩
  · have : NeZero N := ⟨h0⟩
    rw [groundStateEnergy_def, dite_eq_right h0]
    have hmem := Finset.min'_mem (Finset.univ.image (energy N p J))
      (Finset.image_nonempty.mpr ⟨fun _ ↦ true, Finset.mem_univ _⟩)
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ⟨σ, hσ⟩

/-- Characterization of `groundStateEnergy N p J` as the infimum of the range of `energy N p J`. -/
theorem groundStateEnergy_eq_sInf (N : ℕ) (p J : ℝ) :
    groundStateEnergy N p J = sInf (Set.range (energy N p J)) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_groundState N p J
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨energy N p J σ₀, σ₀, rfl⟩ ?_
    rintro y ⟨σ, rfl⟩
    exact groundStateEnergy_le N p J σ
  · refine csInf_le ⟨groundStateEnergy N p J, ?_⟩ ⟨σ₀, hσ₀⟩
    rintro y ⟨σ, rfl⟩
    exact groundStateEnergy_le N p J σ

/-- Renormalized energy functional `F_N(σ) = E_N(σ) - N * e(h*)`. -/
noncomputable def renormalizedEnergy (N : ℕ) (p J : ℝ) (hStar : ℕ) (σ : ZMod N → Bool) : ℝ :=
  energy N p J σ - (N : ℝ) * periodicEnergyPerSite p J hStar

/-- Unapplied unfolding lemma for `renormalizedEnergy`. -/
theorem renormalizedEnergy_def (N : ℕ) (p J : ℝ) (hStar : ℕ) :
    renormalizedEnergy N p J hStar =
      fun σ : ZMod N → Bool ↦ energy N p J σ - (N : ℝ) * periodicEnergyPerSite p J hStar := by
  rfl

/-- Applied unfolding lemma for `renormalizedEnergy`. -/
@[simp] theorem renormalizedEnergy_apply (N : ℕ) (p J : ℝ) (hStar : ℕ) (σ : ZMod N → Bool) :
    renormalizedEnergy N p J hStar σ =
      energy N p J σ - (N : ℝ) * periodicEnergyPerSite p J hStar := by
  rfl

/-- Minimum renormalized energy `E_N* - N * e(h*)` on `ZMod N`. -/
noncomputable def minRenormalizedEnergy (N : ℕ) (p J : ℝ) (hStar : ℕ) : ℝ :=
  groundStateEnergy N p J - (N : ℝ) * periodicEnergyPerSite p J hStar

/-- Unfolding lemma for `minRenormalizedEnergy`. -/
theorem minRenormalizedEnergy_def (N : ℕ) (p J : ℝ) (hStar : ℕ) :
    minRenormalizedEnergy N p J hStar =
      groundStateEnergy N p J - (N : ℝ) * periodicEnergyPerSite p J hStar := by
  rfl

/-- Every spin configuration has renormalized energy at least
`minRenormalizedEnergy N p J hStar`. -/
theorem minRenormalizedEnergy_le (N : ℕ) (p J : ℝ) (hStar : ℕ) (σ : ZMod N → Bool) :
    minRenormalizedEnergy N p J hStar ≤ renormalizedEnergy N p J hStar σ := by
  rw [minRenormalizedEnergy_def, renormalizedEnergy_apply]
  linarith [groundStateEnergy_le N p J σ]

/-- Attainment of `minRenormalizedEnergy N p J hStar` by a ground state on `ZMod N`. -/
theorem exists_minRenormalizedEnergy (N : ℕ) (p J : ℝ) (hStar : ℕ) :
    ∃ σ : ZMod N → Bool, renormalizedEnergy N p J hStar σ = minRenormalizedEnergy N p J hStar := by
  obtain ⟨σ, hσ⟩ := exists_groundState N p J
  exact ⟨σ, by rw [renormalizedEnergy_apply, minRenormalizedEnergy_def, hσ]⟩

/-! ### Minimal block arrays and periodic ground states -/

/-- Predicate asserting that `h` is a minimal alternating block-length array representing `σ`
on `ZMod N` up to discrete translation and optional global spin flip. -/
def IsMinimalBlockArray (N : ℕ) (σ : ZMod N → Bool) (h : List ℕ) : Prop :=
  (∀ b ∈ h, 0 < b) ∧ h.sum = N ∧ (h.length = 1 ∨ (Even h.length ∧ 2 ≤ h.length)) ∧
    ∃ (τ : ZMod N) (s : Bool), ∀ i : ZMod N, σ (i + τ) = Bool.xor s (stateOfBlocks h (ZMod.cast i))

/-- Unfolding lemma for `IsMinimalBlockArray`. -/
theorem isMinimalBlockArray_def (N : ℕ) (σ : ZMod N → Bool) (h : List ℕ) :
    IsMinimalBlockArray N σ h =
      ((∀ b ∈ h, 0 < b) ∧ h.sum = N ∧ (h.length = 1 ∨ (Even h.length ∧ 2 ≤ h.length)) ∧
        ∃ (τ : ZMod N) (s : Bool),
          ∀ i : ZMod N, σ (i + τ) = Bool.xor s (stateOfBlocks h (ZMod.cast i))) := by
  rfl

/-- Logical characterization of `IsMinimalBlockArray`. -/
theorem isMinimalBlockArray_iff (N : ℕ) (σ : ZMod N → Bool) (h : List ℕ) :
    IsMinimalBlockArray N σ h ↔
      (∀ b ∈ h, 0 < b) ∧ h.sum = N ∧ (h.length = 1 ∨ (Even h.length ∧ 2 ≤ h.length)) ∧
        ∃ (τ : ZMod N) (s : Bool),
          ∀ i : ZMod N, σ (i + τ) = Bool.xor s (stateOfBlocks h (ZMod.cast i)) :=
  Iff.rfl

/-- Every spin configuration on `ZMod N` (`0 < N`) admits a minimal block-array representation. -/
theorem exists_isMinimalBlockArray {N : ℕ} (hN : 0 < N) (σ : ZMod N → Bool) :
    ∃ h : List ℕ, IsMinimalBlockArray N σ h := by
  rcases exists_minimalBlocks_of_state hN σ with hconst | ⟨τ, s, h, hev, h2, hpos, hsum, hrep⟩
  · refine ⟨[N], fun b hb ↦ by simp only [List.mem_singleton] at hb; exact hb ▸ hN,
      by simp, Or.inl rfl, 0, !(σ 0), fun i ↦ ?_⟩
    have : NeZero N := ⟨hN.ne'⟩
    have : NeZero [N].sum := ⟨by simp [hN.ne']⟩
    have hst : stateOfBlocks [N] (ZMod.cast i) = true := by
      rw [stateOfBlocks_apply]
      have hB : blocksBools true [N] = List.replicate N true := by simp
      simp [hB]
    rw [add_zero, hconst i 0, hst]
    cases σ 0 <;> rfl
  · exact ⟨h, hpos, hsum, Or.inr ⟨hev, h2⟩, τ, s, hrep⟩

/-- Total energy of `σ` equals the block-array energy of any representing minimal array `h`. -/
theorem energy_eq_of_isMinimalBlockArray {N : ℕ} {σ : ZMod N → Bool} {h : List ℕ}
    (hm : IsMinimalBlockArray N σ h) (p J : ℝ) :
    energy N p J σ = energy h.sum p J (stateOfBlocks h) := by
  obtain ⟨_, hsum, _, τ, s, hrep⟩ := hm
  rw [← energy_translate N p J σ τ, funext hrep, energy_xor, energy_cast_eq hsum.symm]

/-- Predicate asserting that `σ` is a discrete translate of the `2h*`-periodic alternating ground
state of block size `h*` on `ZMod N` (`N = 2 k h*`). -/
def IsPeriodicGroundState (N hStar : ℕ) (σ : ZMod N → Bool) : Prop :=
  ∃ (k : ℕ) (τ : ZMod N), N = 2 * k * hStar ∧
    ∀ i : ZMod N, σ (i + τ) = stateOfBlocks (List.replicate (2 * k) hStar) (ZMod.cast i)

/-- Unfolding lemma for `IsPeriodicGroundState`. -/
theorem isPeriodicGroundState_def (N hStar : ℕ) (σ : ZMod N → Bool) :
    IsPeriodicGroundState N hStar σ =
      (∃ (k : ℕ) (τ : ZMod N), N = 2 * k * hStar ∧
        ∀ i : ZMod N, σ (i + τ) = stateOfBlocks (List.replicate (2 * k) hStar) (ZMod.cast i)) := by
  rfl

private theorem zmod_cast_congr_val {m n : ℕ} (h : m = n) (i : ZMod m) :
    ((ZMod.cast i : ZMod n)).val = i.val := by
  subst h; simp

private theorem zmod_cast_cast_eq {a b c : ℕ} (hab : a = b) (x : ZMod a) :
    (ZMod.cast (ZMod.cast x : ZMod b) : ZMod c) = ZMod.cast x := by
  subst hab; simp

private theorem zmod_cast_symm_cancel {a b : ℕ} (hab : a = b) (x : ZMod a) :
    (ZMod.cast (ZMod.cast x : ZMod b) : ZMod a) = x := by
  subst hab; simp

private theorem stateOfBlocks_replicate_zmod {N k h : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hN : N = 2 * k * h) (i : ZMod N) :
    stateOfBlocks (List.replicate (2 * k) h) (ZMod.cast i) = decide (i.val % (2 * h) < h) := by
  have hsum : (List.replicate (2 * k) h).sum = 2 * k * h := by simp
  have hNpos : 0 < N := by rw [hN]; positivity
  have hsum_pos : 0 < (List.replicate (2 * k) h).sum := by rw [hsum]; positivity
  have : NeZero N := ⟨hNpos.ne'⟩
  have : NeZero (List.replicate (2 * k) h).sum := ⟨hsum_pos.ne'⟩
  have hrep := stateOfBlocks_replicate_eq (M := 2 * k) (h := h) hh ⟨k, by ring⟩ (by omega)
    ⟨i.val, by rw [← hN]; exact ZMod.val_lt i⟩
  have hcast : (ZMod.cast i : ZMod (List.replicate (2 * k) h).sum) =
      ((i.val : ℕ) : ZMod (List.replicate (2 * k) h).sum) := by
    apply ZMod.val_injective
    have hi : i.val < (List.replicate (2 * k) h).sum := by rw [hsum, ← hN]; exact ZMod.val_lt i
    rw [ZMod.val_natCast_of_lt hi]
    exact zmod_cast_congr_val (hN.trans hsum.symm) i
  rwa [hcast]

private theorem decide_add_half_mod (n h : ℕ) (hh : 0 < h) :
    decide ((n + h) % (2 * h) < h) = !(decide (n % (2 * h) < h)) := by
  have hadd : (n + h) % (2 * h) = (n % (2 * h) + h) % (2 * h) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : h < 2 * h)]
  rw [hadd]
  have hr : n % (2 * h) < 2 * h := Nat.mod_lt n (by omega)
  by_cases hlt : n % (2 * h) < h
  · have hsum : n % (2 * h) + h < 2 * h := by omega
    rw [Nat.mod_eq_of_lt hsum, decide_eq_true hlt, decide_eq_false (by omega), Bool.not_true]
  · have hsub : n % (2 * h) + h = (n % (2 * h) - h) + 2 * h := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n % (2 * h) - h < 2 * h),
      decide_eq_false hlt, decide_eq_true (by omega : n % (2 * h) - h < h), Bool.not_false]

/-- Equivalence between `IsPeriodicGroundState` and admitting a minimal alternating block array
consisting of an even positive number of blocks of size `h*`. -/
theorem isPeriodicGroundState_iff_minimalArray {N hStar : ℕ} (hN : 0 < N) (hhStar : 0 < hStar)
    (σ : ZMod N → Bool) :
    IsPeriodicGroundState N hStar σ ↔
      ∃ k : ℕ, 0 < k ∧ IsMinimalBlockArray N σ (List.replicate (2 * k) hStar) := by
  constructor
  · rintro ⟨k, τ, hNk, hrep⟩
    have hk : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, mul_zero, zero_mul] at hNk
      omega
    refine ⟨k, hk, fun b hb ↦ ?_, by simp [hNk], Or.inr ⟨⟨k, by simp; ring⟩, by simp; omega⟩,
      τ, false, fun i ↦ by simpa using hrep i⟩
    rw [List.mem_replicate] at hb
    exact hb.2 ▸ hhStar
  · rintro ⟨k, hk, _, hsum, _, τ, s, hrep⟩
    have hNk : N = 2 * k * hStar := by simpa using hsum.symm
    cases s
    · exact ⟨k, τ, hNk, fun i ↦ by simpa using hrep i⟩
    · have : NeZero N := ⟨hN.ne'⟩
      refine ⟨k, τ + (hStar : ZMod N), hNk, fun i ↦ ?_⟩
      have hshift := hrep (i + (hStar : ZMod N))
      rw [← add_assoc, add_right_comm i τ (hStar : ZMod N), hshift,
        stateOfBlocks_replicate_zmod hhStar hk hNk (i + (hStar : ZMod N)),
        stateOfBlocks_replicate_zmod hhStar hk hNk i]
      have hval_add : (i + (hStar : ZMod N)).val % (2 * hStar) = (i.val + hStar) % (2 * hStar) := by
        have hlt_h : hStar < N := by rw [hNk]; nlinarith
        have hv : (i + (hStar : ZMod N)).val = (i.val + hStar) % N := by
          have : i + (hStar : ZMod N) = ((i.val + hStar : ℕ) : ZMod N) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, ZMod.val_natCast]
        rw [hv, Nat.mod_mod_of_dvd _ (by rw [hNk]; exact ⟨k, by ring⟩)]
      rw [hval_add, decide_add_half_mod i.val hStar hhStar]
      cases decide (i.val % (2 * hStar) < hStar) <;> rfl

/-- Characterization of `IsPeriodicGroundState` as admitting a minimal block array of even length
at least `2` whose blocks all have length `h*`. -/
theorem isPeriodicGroundState_iff_all_eq {N hStar : ℕ} (hN : 0 < N) (hhStar : 0 < hStar)
    (σ : ZMod N → Bool) :
    IsPeriodicGroundState N hStar σ ↔
      ∃ h : List ℕ, IsMinimalBlockArray N σ h ∧ 2 ≤ h.length ∧ ∀ b ∈ h, b = hStar := by
  rw [isPeriodicGroundState_iff_minimalArray hN hhStar σ]
  constructor
  · rintro ⟨k, hk, hm⟩
    exact ⟨List.replicate (2 * k) hStar, hm, by simp; omega,
      fun b hb ↦ (List.mem_replicate.mp hb).2⟩
  · rintro ⟨h, hm, hlen2, hall⟩
    have hev : Even h.length := hm.2.2.1.elim (fun h1 ↦ by omega) And.left
    obtain ⟨k, hk_eq⟩ := hev
    have hk2 : h.length = 2 * k := by omega
    have hk : 0 < k := by omega
    have hrep : h = List.replicate (2 * k) hStar := List.eq_replicate_iff.mpr ⟨hk2, hall⟩
    exact ⟨k, hk, hrep ▸ hm⟩

/-! ### Theorem 2.2(a): General lower bound, global `N e(h*)` bound, and `O(1)` upper bound -/

private theorem periodicEnergyPerSite_lt_const_ge {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) :
    ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ N : ℕ, h₀ ≤ N →
      periodicEnergyPerSite p J N < constantStateEnergyPerSite p J := by
  obtain ⟨h₀, hh₀, hlt₀⟩ := periodicEnergyPerSite_exists_lt_const hp hregime
  refine ⟨h₀, hh₀, fun N hN0 ↦ ?_⟩
  have hN : 0 < N := hh₀.trans_le hN0
  let w : ℝ → ℝ := fun α ↦ α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2
  let I : ℕ → ℝ := fun h ↦ ∫ α : ℝ in Ioi 0, w α * Real.tanh (α * (h : ℝ) / 2)
  have hG : 0 < 2 / Real.Gamma p := div_pos zero_lt_two (Real.Gamma_pos_of_pos (by linarith))
  have heq0 := periodicEnergyPerSite_eq_integral hp J hh₀
  rw [← constantStateEnergyPerSite_def] at heq0
  have hJ_lt : J < (2 / Real.Gamma p) * I h₀ := by
    have hpos : (0 : ℝ) < 2 / (h₀ : ℝ) := by positivity
    nlinarith
  have hw_nonneg : ∀ α : ℝ, 0 < α → 0 ≤ w α := fun α hα ↦ by
    have hden : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.exp_pos _).le) (sq_nonneg _)
  have hI_le : I h₀ ≤ I N := by
    refine setIntegral_mono_on (integrableOn_periodic_tanh_kernel hp hh₀)
      (integrableOn_periodic_tanh_kernel hp hN) measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
    have harg : α * (h₀ : ℝ) / 2 ≤ α * (N : ℝ) / 2 := by
      have : (h₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN0
      nlinarith
    exact mul_le_mul_of_nonneg_left (StrictMono.monotone Real.tanh_strictMono harg)
      (hw_nonneg α hα)
  have heqN := periodicEnergyPerSite_eq_integral hp J hN
  rw [← constantStateEnergyPerSite_def] at heqN
  have hJN : J < (2 / Real.Gamma p) * I N := hJ_lt.trans_le (mul_le_mul_of_nonneg_left hI_le hG.le)
  have hposN : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  nlinarith

private theorem minimalBlockArray_eq_singleton {N : ℕ} {σ : ZMod N → Bool} {h : List ℕ}
    (hm : IsMinimalBlockArray N σ h) (h1 : h.length = 1) : h = [N] := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
  have haN : a = N := by simpa using hm.2.1
  subst a
  rfl

private theorem energy_stateOfBlocks_singleton {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    (J : ℝ) :
    energy [N].sum p J (stateOfBlocks [N]) = (N : ℝ) * constantStateEnergyPerSite p J := by
  have : NeZero [N].sum := ⟨by simpa using hN.ne'⟩
  have hst : stateOfBlocks [N] = fun _ ↦ true := by
    ext i
    rw [stateOfBlocks_apply]
    have hB : blocksBools true [N] = List.replicate N true := by simp
    simp [hB]
  rw [hst, show [N].sum = N by simp, energy_const_eq hN hp J true]

/-- Uniform lower bound comparing the energy of any spin state against the multiplicity-counted
sum of `b * e(b)` over its minimal block array, up to `-c * N ^ (-p)`. -/
theorem groundState_general_lower_bound {p J : ℝ} (hp : 1 < p) (_hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : ℕ, 0 < N → ∀ (σ : ZMod N → Bool) (h : List ℕ),
      IsMinimalBlockArray N σ h →
        (h.map fun b : ℕ ↦ (b : ℝ) * periodicEnergyPerSite p J b).sum - c * (N : ℝ) ^ (-p) ≤
          energy N p J σ := by
  obtain ⟨h₀, hh₀, hlt_ge⟩ := periodicEnergyPerSite_lt_const_ge hp hregime
  let S : Finset ℕ := Finset.Icc 1 h₀
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hh₀⟩⟩
  let f : ℕ → ℝ := fun n ↦
    max 0 ((n : ℝ) ^ (p + 1) *
      (periodicEnergyPerSite p J n - constantStateEnergyPerSite p J))
  let c : ℝ := S.sup' hS_ne f
  have hc0 : 0 ≤ c := (le_max_left 0 _).trans (Finset.le_sup' f (Finset.mem_Icc.mpr ⟨le_rfl, hh₀⟩))
  refine ⟨c, hc0, fun N hN σ h hm ↦ ?_⟩
  rw [energy_eq_of_isMinimalBlockArray hm p J]
  rcases hm.2.2.1 with h1 | ⟨hev, h2⟩
  · obtain rfl := minimalBlockArray_eq_singleton hm h1
    rw [energy_stateOfBlocks_singleton hN hp J]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hNp0 : 0 ≤ (N : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    by_cases hN_ge : h₀ ≤ N
    · have hlt := (hlt_ge N hN_ge).le
      have hmul : (N : ℝ) * periodicEnergyPerSite p J N ≤
          (N : ℝ) * constantStateEnergyPerSite p J :=
        mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg N)
      linarith [mul_nonneg hc0 hNp0]
    · have hmem : N ∈ S := Finset.mem_Icc.mpr ⟨hN, by omega⟩
      have hfc : (N : ℝ) ^ (p + 1) *
          (periodicEnergyPerSite p J N - constantStateEnergyPerSite p J) ≤ c :=
        (le_max_right 0 _).trans (Finset.le_sup' f hmem)
      have hmul := mul_le_mul_of_nonneg_right hfc hNp0
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hrpow : (N : ℝ) ^ (p + 1) * (N : ℝ) ^ (-p) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos, show p + 1 + -p = 1 by ring, Real.rpow_one]
      have hlhs : (N : ℝ) ^ (p + 1) *
          (periodicEnergyPerSite p J N - constantStateEnergyPerSite p J) * (N : ℝ) ^ (-p) =
          (N : ℝ) * periodicEnergyPerSite p J N - (N : ℝ) * constantStateEnergyPerSite p J := by
        calc _ = ((N : ℝ) ^ (p + 1) * (N : ℝ) ^ (-p)) *
              (periodicEnergyPerSite p J N - constantStateEnergyPerSite p J) := by ring
          _ = _ := by rw [hrpow]; ring
      linarith
  · have hne : h ≠ [] := by intro h0; subst h0; simp at h2
    have hlb := energy_ge_sum_blocks_periodicEnergyPerSite hne hev hm.1 hp J
    have hNp0 : 0 ≤ (N : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith [mul_nonneg hc0 hNp0]

private theorem sum_map_mul_le_of_min {h : List ℕ} (hpos : ∀ b ∈ h, 0 < b) {f : ℕ → ℝ}
    {m : ℝ} (hm : ∀ b : ℕ, 0 < b → m ≤ f b) :
    (h.sum : ℝ) * m ≤ (h.map fun b : ℕ ↦ (b : ℝ) * f b).sum := by
  induction h with
  | nil => simp
  | cons b bs ih =>
    have hb : 0 < b := hpos b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, Nat.cast_add, List.map_cons]
    linarith [mul_le_mul_of_nonneg_left (hm b hb) (Nat.cast_nonneg b), ih hbs]

/-- Global `N * e(h*)` energy lower bound for any minimizer `h*` of `periodicEnergyPerSite`. -/
theorem energy_ge_mul_periodicEnergyPerSite {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ}
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (N : ℕ) (σ : ZMod N → Bool) :
    (N : ℝ) * periodicEnergyPerSite p J hStar ≤ energy N p J σ := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    obtain ⟨h, hm⟩ := exists_isMinimalBlockArray hN σ
    rw [energy_eq_of_isMinimalBlockArray hm p J]
    rcases hm.2.2.1 with h1 | ⟨hev, h2⟩
    · obtain rfl := minimalBlockArray_eq_singleton hm h1
      rw [energy_stateOfBlocks_singleton hN hp J]
      obtain ⟨h₀, hh₀, hlt₀⟩ := periodicEnergyPerSite_exists_lt_const hp hregime
      exact mul_le_mul_of_nonneg_left ((hmin h₀ hh₀).trans hlt₀.le) (Nat.cast_nonneg N)
    · have hne : h ≠ [] := by intro h0; subst h0; simp at h2
      have hlb := energy_ge_sum_blocks_periodicEnergyPerSite hne hev hm.1 hp J
      have hsum_le := sum_map_mul_le_of_min hm.1 hmin
      rw [hm.2.1] at hsum_le
      exact hsum_le.trans hlb

/-- Nonnegativity of `renormalizedEnergy N p J hStar σ` for any minimizer `h*` of `e`. -/
theorem renormalizedEnergy_nonneg {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ}
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (N : ℕ) (σ : ZMod N → Bool) :
    0 ≤ renormalizedEnergy N p J hStar σ := by
  rw [renormalizedEnergy_apply, sub_nonneg]
  exact energy_ge_mul_periodicEnergyPerSite hp hregime hmin N σ

/-- Nonnegativity of `minRenormalizedEnergy N p J hStar` for any minimizer `h*` of `e`. -/
theorem minRenormalizedEnergy_nonneg {p J : ℝ} (hp : 1 < p)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ}
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h)
    (N : ℕ) :
    0 ≤ minRenormalizedEnergy N p J hStar := by
  obtain ⟨σ, hσ⟩ := exists_minRenormalizedEnergy N p J hStar
  rw [← hσ]
  exact renormalizedEnergy_nonneg hp hregime hmin N σ

/-- Uniform `O(1)` upper bound on `minRenormalizedEnergy N p J hStar` across all `N > 0`, obtained
by single-defect localization on `D_r = [h* + r, h*]`. -/
theorem exists_minRenormalizedEnergy_upper_bound {p : ℝ} (hp : 1 < p) (J : ℝ) {hStar : ℕ}
    (hhStar : 0 < hStar) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, 0 < N → minRenormalizedEnergy N p J hStar ≤ C₁ := by
  obtain ⟨C, hC0, hloc⟩ := singleDefect_localization_renormalized_sharp hp J hhStar (4 * hStar)
  let S_small : Finset ℕ := Finset.Ico 1 (4 * hStar)
  have hS_small_ne : S_small.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let M_small : ℝ := S_small.sup' hS_small_ne (fun N ↦ minRenormalizedEnergy N p J hStar)
  let S_rem : Finset ℕ := Finset.range (2 * hStar)
  have hS_rem_ne : S_rem.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let baseEnergy : ℕ → ℝ := fun r ↦
    let B₀ := singleDefectBlocks hStar [hStar + r, hStar] 2
    energy B₀.sum p J (stateOfBlocks B₀) - (B₀.sum : ℝ) * periodicEnergyPerSite p J hStar
  let M_base : ℝ := S_rem.sup' hS_rem_ne baseEnergy
  let C₁ : ℝ := max 1 (max M_small (M_base + C * (2 : ℝ) ^ (-p)))
  refine ⟨C₁, by positivity, fun N hN ↦ ?_⟩
  by_cases hlt : N < 4 * hStar
  · have hmem : N ∈ S_small := Finset.mem_Ico.mpr ⟨hN, hlt⟩
    exact (Finset.le_sup' (fun k ↦ minRenormalizedEnergy k p J hStar) hmem).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · let q := N / (2 * hStar)
    let r := N % (2 * hStar)
    have hq2 : 2 ≤ q := by
      have : 4 * hStar = 2 * (2 * hStar) := by ring
      dsimp only [q]; exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * hStar)).mpr (by omega)
    have hr_lt : r < 2 * hStar := Nat.mod_lt N (by omega)
    let D : List ℕ := [hStar + r, hStar]
    let M : ℕ := 2 * (q - 1)
    have hD_even : Even D.length := ⟨1, rfl⟩
    have hD_pos : ∀ b ∈ D, 0 < b := fun b hb ↦ by
      simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> omega
    have hD_sum_le : D.sum ≤ 4 * hStar := by simp [D]; omega
    have hM2 : 2 ≤ M := by omega
    have hloc_r := hloc D 2 M hD_even hD_pos hD_sum_le ⟨1, rfl⟩ ⟨q - 1, by ring⟩
      (by omega) hM2
    dsimp only at hloc_r
    let B := singleDefectBlocks hStar D M
    have hB_sum : B.sum = N := by
      have hdiv := Nat.div_add_mod N (2 * hStar)
      simp only [B, singleDefectBlocks_sum, D, List.sum_cons, List.sum_nil, add_zero, M]
      calc (hStar + r + hStar) + 2 * (q - 1) * hStar
          = (2 * hStar) * q + r := by
            have h1 : 1 ≤ q := by omega
            zify [h1]; ring
        _ = N := hdiv
    let σ : ZMod N → Bool := fun i ↦ stateOfBlocks B (ZMod.cast i)
    have hE_eq : energy N p J σ = energy B.sum p J (stateOfBlocks B) :=
      energy_cast_eq hB_sum.symm p J (stateOfBlocks B)
    have hmin_le : minRenormalizedEnergy N p J hStar ≤
        energy B.sum p J (stateOfBlocks B) - (B.sum : ℝ) * periodicEnergyPerSite p J hStar := by
      calc minRenormalizedEnergy N p J hStar
          ≤ renormalizedEnergy N p J hStar σ := minRenormalizedEnergy_le N p J hStar σ
        _ = energy B.sum p J (stateOfBlocks B) - (B.sum : ℝ) * periodicEnergyPerSite p J hStar := by
            rw [renormalizedEnergy_apply, hE_eq, ← hB_sum]
    have hB_le : energy B.sum p J (stateOfBlocks B) -
        (B.sum : ℝ) * periodicEnergyPerSite p J hStar ≤
        baseEnergy r + C * (2 : ℝ) ^ (-p) := by
      have habs := (abs_sub_le_iff.mp hloc_r).2
      rw [Nat.cast_ofNat] at habs
      dsimp only [B, D, baseEnergy] at habs ⊢
      linarith
    have hbase_le : baseEnergy r ≤ M_base := Finset.le_sup' baseEnergy (Finset.mem_range.mpr hr_lt)
    exact hmin_le.trans (hB_le.trans (by
      linarith [le_max_right M_small (M_base + C * (2 : ℝ) ^ (-p)),
        le_max_right (1 : ℝ) (max M_small (M_base + C * (2 : ℝ) ^ (-p)))]))

/-! ### Theorem 2.2(b): Ground-state energy per site asymptotics -/

/-- Convergence of the ground-state energy per site `groundStateEnergy N p J / N` to
`periodicEnergyPerSite p J h*` as `N → ∞`. -/
theorem tendsto_groundStateEnergy_div {p J : ℝ} (hp : 1 < p) (_hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ} (hhStar : 0 < hStar)
    (hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h) :
    Tendsto (fun N : ℕ ↦ groundStateEnergy N p J / (N : ℝ)) atTop
      (nhds (periodicEnergyPerSite p J hStar)) := by
  obtain ⟨C₁, _, hC₁⟩ := exists_minRenormalizedEnergy_upper_bound hp J hhStar
  have hlo : ∀ᶠ N : ℕ in atTop,
      periodicEnergyPerSite p J hStar ≤ groundStateEnergy N p J / (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    obtain ⟨σ, hσ⟩ := exists_groundState N p J
    have hge := energy_ge_mul_periodicEnergyPerSite hp hregime hmin N σ
    rw [hσ] at hge
    exact (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr (by linarith)
  have hhi : ∀ᶠ N : ℕ in atTop,
      groundStateEnergy N p J / (N : ℝ) ≤ periodicEnergyPerSite p J hStar + C₁ / (N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hle := hC₁ N hN
    rw [minRenormalizedEnergy_def] at hle
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hNpos, add_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith
  have htend_hi : Tendsto (fun N : ℕ ↦ periodicEnergyPerSite p J hStar + C₁ / (N : ℝ)) atTop
      (nhds (periodicEnergyPerSite p J hStar)) := by
    have hdiv0 : Tendsto (fun N : ℕ ↦ C₁ / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hdiv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlo hhi

/-! ### Theorem 2.2(c) and equation (11): Uniform bound on non-optimal blocks -/

private theorem sum_filter_le_sum {p : ℕ → Bool} (h : List ℕ) : (h.filter p).sum ≤ h.sum := by
  induction h with
  | nil => simp
  | cons b bs ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp [List.sum_cons] <;> omega

private theorem sum_filter_ne_mul_le (h : List ℕ) (hpos : ∀ b ∈ h, 0 < b) {f : ℕ → ℝ}
    {hStar : ℕ} {δ : ℝ} (hgap : ∀ b : ℕ, 0 < b → b ≠ hStar → δ ≤ f b)
    (hzero : f hStar = 0) :
    ((h.filter (· ≠ hStar)).sum : ℝ) * δ ≤ (h.map fun b : ℕ ↦ (b : ℝ) * f b).sum := by
  induction h with
  | nil => simp
  | cons b bs ih =>
    have hb : 0 < b := hpos b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hbe : b = hStar
    · subst hbe
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hzero,
        mul_zero, zero_add]
      exact ih hbs
    · have hdec : decide (b ≠ hStar) = true := decide_eq_true hbe
      simp only [hdec, ↓reduceIte, List.sum_cons, Nat.cast_add]
      have hterm : (b : ℝ) * δ ≤ (b : ℝ) * f b :=
        mul_le_mul_of_nonneg_left (hgap b hb hbe) (Nat.cast_nonneg b)
      linarith [ih hbs]

private theorem sum_map_mul_sub (h : List ℕ) (g : ℕ → ℝ) (c : ℝ) :
    (h.map fun b : ℕ ↦ (b : ℝ) * (g b - c)).sum =
      (h.map fun b : ℕ ↦ (b : ℝ) * g b).sum - (h.sum : ℝ) * c := by
  induction h with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    ring

private theorem sum_filter_ne_mul_delta_le_renormalized {p J : ℝ} (hp : 1 < p)
    {hStar : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_inf : periodicEnergyPerSite p J hStar + δ ≤
      constantStateEnergyPerSite p J)
    (hδ_min : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar + δ ≤ periodicEnergyPerSite p J h)
    {N : ℕ} (hN : 0 < N) {σ : ZMod N → Bool} {h : List ℕ} (hm : IsMinimalBlockArray N σ h) :
    ((h.filter (· ≠ hStar)).sum : ℝ) * δ ≤ renormalizedEnergy N p J hStar σ := by
  rw [renormalizedEnergy_apply, energy_eq_of_isMinimalBlockArray hm p J]
  rcases hm.2.2.1 with h1 | ⟨hev, h2⟩
  · obtain rfl := minimalBlockArray_eq_singleton hm h1
    rw [energy_stateOfBlocks_singleton hN hp J]
    have hflt : ([N].filter (· ≠ hStar)).sum ≤ N := (sum_filter_le_sum [N]).trans_eq (by simp)
    have hmul1 : (([N].filter (· ≠ hStar)).sum : ℝ) * δ ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hflt) hδ0
    have hmul2 : (N : ℝ) * δ ≤ (N : ℝ) * (constantStateEnergyPerSite p J -
        periodicEnergyPerSite p J hStar) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
    linarith
  · have hne : h ≠ [] := by intro h0; subst h0; simp at h2
    have hlb := energy_ge_sum_blocks_periodicEnergyPerSite hne hev hm.1 hp J
    let f : ℕ → ℝ := fun b ↦ periodicEnergyPerSite p J b - periodicEnergyPerSite p J hStar
    have hgap : ((h.filter (· ≠ hStar)).sum : ℝ) * δ ≤
        (h.map fun b : ℕ ↦ (b : ℝ) * f b).sum :=
      sum_filter_ne_mul_le h hm.1 (fun b hb hne_b ↦ by dsimp [f]; linarith [hδ_min b hb hne_b])
        (by simp [f])
    have hmap_eq : (h.map fun b : ℕ ↦ (b : ℝ) * f b).sum =
        (h.map fun b : ℕ ↦ (b : ℝ) * periodicEnergyPerSite p J b).sum -
          (N : ℝ) * periodicEnergyPerSite p J hStar := by
      rw [← hm.2.1]
      exact sum_map_mul_sub h (periodicEnergyPerSite p J) (periodicEnergyPerSite p J hStar)
    linarith

/-- Equibounded-energy localization: any spin configuration with renormalized energy at most `C`
has total non-`h*` block length bounded by `K₀` independent of `N`. -/
theorem nonoptimal_blocks_sum_le {p J : ℝ} (hp : 1 < p) (_hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ} (hhStar : 0 < hStar)
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h) (C : ℝ) :
    ∃ K₀ : ℕ, ∀ N : ℕ, 0 < N → ∀ (σ : ZMod N → Bool) (h : List ℕ),
      IsMinimalBlockArray N σ h → renormalizedEnergy N p J hStar σ ≤ C →
        (h.filter (· ≠ hStar)).sum ≤ K₀ := by
  obtain ⟨δ, hδ_pos, hδ_inf, hδ_min⟩ := exists_periodicEnergyPerSite_gap hp hregime hhStar huniq
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (C / δ)
  refine ⟨K₀, fun N hN σ h hm hC ↦ ?_⟩
  have hle := sum_filter_ne_mul_delta_le_renormalized hp hδ_pos.le hδ_inf hδ_min hN hm
  have hdiv : ((h.filter (· ≠ hStar)).sum : ℝ) ≤ C / δ :=
    (le_div_iff₀ hδ_pos).mpr (hle.trans hC)
  exact Nat.cast_le.mp (hdiv.trans hK₀)

/-- Uniform bound on non-optimal block lengths of ground states: for any ground state `σ` on
`ZMod N`, the total length of blocks of size different from `h*` is bounded by `K₀` independent
of `N`. -/
theorem groundState_nonoptimal_blocks_sum_le {p J : ℝ} (hp : 1 < p) (hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ} (hhStar : 0 < hStar)
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h) :
    ∃ K₀ : ℕ, ∀ N : ℕ, 0 < N → ∀ (σ : ZMod N → Bool) (h : List ℕ),
      IsMinimalBlockArray N σ h → energy N p J σ = groundStateEnergy N p J →
        (h.filter (· ≠ hStar)).sum ≤ K₀ := by
  obtain ⟨C₁, _, hC₁⟩ := exists_minRenormalizedEnergy_upper_bound hp J hhStar
  obtain ⟨K₀, hK₀⟩ := nonoptimal_blocks_sum_le hp hJ hregime hhStar huniq C₁
  refine ⟨K₀, fun N hN σ h hm hgs ↦ hK₀ N hN σ h hm ?_⟩
  rw [renormalizedEnergy_apply, hgs]
  exact hC₁ N hN

/-! ### Theorem 2.2(d) and Lemma 3.1: Ground-state uniqueness and energy gap -/

private theorem energy_periodicGroundState {p : ℝ} (hp : 1 < p) (J : ℝ) {N hStar : ℕ}
    (hhStar : 0 < hStar) {σ : ZMod N → Bool} (hper : IsPeriodicGroundState N hStar σ) :
    energy N p J σ = (N : ℝ) * periodicEnergyPerSite p J hStar := by
  obtain ⟨k, τ, hNk, hrep⟩ := hper
  by_cases hk0 : k = 0
  · subst hk0
    have hN0 : N = 0 := by simpa using hNk
    subst hN0; simp
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    have hsum : N = (List.replicate (2 * k) hStar).sum := by simp [hNk]
    rw [← energy_translate N p J σ τ, funext hrep,
      energy_cast_eq hsum p J (stateOfBlocks (List.replicate (2 * k) hStar)),
      energy_periodic_blocks_eq hhStar ⟨k, by ring⟩ (by omega) hp J, ← hsum]

/-- Exact ground-state energy, periodic ground-state uniqueness, and uniform energy gap `Δ > 0`
on lattice sizes `N = 2 * k * h*` (`0 < k`). -/
theorem groundState_unique_and_gap {p J : ℝ} (hp : 1 < p) (_hJ : 0 < J)
    (hregime : p ≤ 2 ∨ (2 < p ∧ J < 2 * criticalFerroCoupling p)) {hStar : ℕ} (hhStar : 0 < hStar)
    (huniq : ∀ h : ℕ, 0 < h → h ≠ hStar →
      periodicEnergyPerSite p J hStar < periodicEnergyPerSite p J h) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ k : ℕ, 0 < k →
      let N := 2 * k * hStar
      groundStateEnergy N p J = (N : ℝ) * periodicEnergyPerSite p J hStar ∧
      (∀ σ : ZMod N → Bool, energy N p J σ = groundStateEnergy N p J ↔
        IsPeriodicGroundState N hStar σ) ∧
      (∀ σ : ZMod N → Bool, ¬ IsPeriodicGroundState N hStar σ →
        Δ < energy N p J σ - groundStateEnergy N p J) := by
  obtain ⟨δ, hδ_pos, hδ_inf, hδ_min⟩ := exists_periodicEnergyPerSite_gap hp hregime hhStar huniq
  have hmin : ∀ h : ℕ, 0 < h → periodicEnergyPerSite p J hStar ≤ periodicEnergyPerSite p J h :=
    fun h hh ↦ if heq : h = hStar then heq ▸ le_rfl else (huniq h hh heq).le
  refine ⟨δ / 2, half_pos hδ_pos, fun k hk ↦ ?_⟩
  dsimp only
  let N := 2 * k * hStar
  have hN : 0 < N := by positivity
  let σ₀ : ZMod N → Bool := fun i ↦ stateOfBlocks (List.replicate (2 * k) hStar) (ZMod.cast i)
  have hσ₀_per : IsPeriodicGroundState N hStar σ₀ :=
    ⟨k, 0, rfl, fun i ↦ by simp [σ₀]⟩
  have hσ₀_E : energy N p J σ₀ = (N : ℝ) * periodicEnergyPerSite p J hStar :=
    energy_periodicGroundState hp J hhStar hσ₀_per
  have hgs_eq : groundStateEnergy N p J = (N : ℝ) * periodicEnergyPerSite p J hStar := by
    obtain ⟨σg, hσg⟩ := exists_groundState N p J
    have h1 := energy_ge_mul_periodicEnergyPerSite hp hregime hmin N σg
    have h2 := groundStateEnergy_le N p J σ₀
    linarith
  have hgap : ∀ σ : ZMod N → Bool, ¬ IsPeriodicGroundState N hStar σ →
      δ / 2 < energy N p J σ - groundStateEnergy N p J := by
    intro σ hnot
    rw [hgs_eq, ← renormalizedEnergy_apply]
    obtain ⟨h, hm⟩ := exists_isMinimalBlockArray hN σ
    have hle := sum_filter_ne_mul_delta_le_renormalized hp hδ_pos.le hδ_inf hδ_min hN hm
    rcases hm.2.2.1 with h1 | ⟨_, h2⟩
    · have heq_const : (h.filter (· ≠ hStar)).sum = N := by
        obtain rfl := minimalBlockArray_eq_singleton hm h1
        have hne : N ≠ hStar := by
          have : hStar < N := by dsimp only [N]; nlinarith
          omega
        simp [hne]
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      rw [heq_const] at hle
      nlinarith
    · have hne_flt : h.filter (· ≠ hStar) ≠ [] := by
        intro h_empty
        apply hnot
        refine (isPeriodicGroundState_iff_all_eq hN hhStar σ).mpr ⟨h, hm, h2, fun b hb ↦ ?_⟩
        by_contra hne_b
        have hmem : b ∈ h.filter (· ≠ hStar) :=
          List.mem_filter.mpr ⟨hb, decide_eq_true hne_b⟩
        rw [h_empty] at hmem
        simp at hmem
      obtain ⟨b, hb_flt⟩ := List.exists_mem_of_ne_nil _ hne_flt
      have hb_mem : b ∈ h := (List.mem_filter.mp hb_flt).1
      have hb_pos : 1 ≤ b := hm.1 b hb_mem
      have hsum_pos : (1 : ℝ) ≤ (h.filter (· ≠ hStar)).sum := by
        exact_mod_cast hb_pos.trans (List.le_sum_of_mem hb_flt)
      nlinarith
  refine ⟨hgs_eq, fun σ ↦ ⟨fun hE ↦ ?_, fun hper ↦ ?_⟩, hgap⟩
  · by_contra hnot
    linarith [hgap σ hnot]
  · rw [hgs_eq]
    exact energy_periodicGroundState hp J hhStar hper

private theorem dvd_two_mul_of_shift_eq {N hStar : ℕ} (hhStar : 0 < hStar)
    (heq : ∀ n : ℕ, decide ((n + N) % (2 * hStar) < hStar) = decide (n % (2 * hStar) < hStar)) :
    2 * hStar ∣ N := by
  by_contra hndvd
  let r := N % (2 * hStar)
  have hr_ne : r ≠ 0 := fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
  have hr_lt : r < 2 * hStar := Nat.mod_lt N (by omega)
  by_cases hge : hStar ≤ r
  · have h0 := heq 0
    have h0_l : decide ((0 + N) % (2 * hStar) < hStar) = false :=
      decide_eq_false (by simpa [r] using (not_lt.mpr hge))
    have h0_r : decide (0 % (2 * hStar) < hStar) = true := decide_eq_true (by simpa using hhStar)
    rw [h0_l, h0_r] at h0
    exact Bool.false_ne_true h0
  · let n := hStar - r
    have hn := heq n
    have hadd : (n + N) % (2 * hStar) = hStar := by
      have hdiv : 2 * hStar * (N / (2 * hStar)) + r = N := Nat.div_add_mod N (2 * hStar)
      rw [Nat.mul_comm (2 * hStar)] at hdiv
      have h1 : n + N = hStar + (N / (2 * hStar)) * (2 * hStar) := by
        dsimp only [n, r] at *; omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hn_l : decide ((n + N) % (2 * hStar) < hStar) = false := by
      rw [hadd]; exact decide_eq_false (lt_irrefl hStar)
    have hn_r : decide (n % (2 * hStar) < hStar) = true := by
      rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (by omega)
    rw [hn_l, hn_r] at hn
    exact Bool.false_ne_true hn

/-- Uniform strict positivity of the renormalized energy on any spin configuration not equal to
a translate of the `2h*`-periodic ground state: `Δ / (2 * h*) ≤ renormalizedEnergy N p J h* σ`.
-/
theorem renormalizedEnergy_ge_of_not_periodic {p J : ℝ} (hp : 1 < p) {hStar : ℕ}
    (hhStar : 0 < hStar) {Δ : ℝ}
    (hgap : ∀ k : ℕ, 0 < k → ∀ τ : ZMod (2 * k * hStar) → Bool,
      ¬ IsPeriodicGroundState (2 * k * hStar) hStar τ →
        Δ ≤ renormalizedEnergy (2 * k * hStar) p J hStar τ)
    {N : ℕ} (hN : 0 < N) {σ : ZMod N → Bool} (hnot : ¬ IsPeriodicGroundState N hStar σ) :
    Δ / (2 * (hStar : ℝ)) ≤ renormalizedEnergy N p J hStar σ := by
  let M := 2 * hStar
  let N' := 2 * N * hStar
  have hM : 0 < M := by omega
  have hN'_eq : N' = M * N := by dsimp only [N', M]; ring
  let σ' : ZMod N' → Bool := fun j ↦ periodicExtend N M σ (ZMod.cast j)
  have hE_mul : energy N' p J σ' = (M : ℝ) * energy N p J σ := by
    rw [← energy_cast_eq hN'_eq.symm p J σ']
    have hfun : (fun i : ZMod (M * N) ↦ σ' (ZMod.cast i)) = periodicExtend N M σ := by
      ext i
      dsimp only [σ']
      congr 1
      exact zmod_cast_symm_cancel hN'_eq.symm i
    rw [hfun, energy_mul hN hM hp J σ]
  have hF_mul : renormalizedEnergy N' p J hStar σ' =
      (2 * (hStar : ℝ)) * renormalizedEnergy N p J hStar σ := by
    rw [renormalizedEnergy_apply, renormalizedEnergy_apply, hE_mul]
    simp only [M, N', Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hnot' : ¬ IsPeriodicGroundState N' hStar σ' := by
    intro hper'
    obtain ⟨k', τ', hN'k', hrep'⟩ := hper'
    have hk' : 0 < k' := by
      have : 0 < N' := by positivity
      by_contra hk0
      have : k' = 0 := by omega
      rw [this, mul_zero, zero_mul] at hN'k'
      omega
    have hper_eq : ∀ n : ℕ,
        decide ((n + N) % (2 * hStar) < hStar) = decide (n % (2 * hStar) < hStar) := by
      intro n
      have hl : σ' (((n + N : ℕ) : ZMod N') + τ') =
          decide ((n + N) % (2 * hStar) < hStar) := by
        rw [hrep', stateOfBlocks_replicate_zmod hhStar hk' hN'k']
        have hval : (((n + N : ℕ) : ZMod N')).val % (2 * hStar) = (n + N) % (2 * hStar) := by
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by dsimp only [N']; exact ⟨N, by ring⟩)]
        rw [hval]
      have hr : σ' ((n : ZMod N') + τ') = decide (n % (2 * hStar) < hStar) := by
        rw [hrep', stateOfBlocks_replicate_zmod hhStar hk' hN'k']
        have hval : ((n : ZMod N')).val % (2 * hStar) = n % (2 * hStar) := by
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by dsimp only [N']; exact ⟨N, by ring⟩)]
        rw [hval]
      have hσ'_per : σ' (((n + N : ℕ) : ZMod N') + τ') = σ' ((n : ZMod N') + τ') := by
        dsimp only [σ']
        rw [periodicExtend_def, periodicExtend_def]
        congr 1
        rw [zmod_cast_cast_eq hN'_eq (((n + N : ℕ) : ZMod N') + τ'),
          zmod_cast_cast_eq hN'_eq ((n : ZMod N') + τ')]
        have hdvd : N ∣ N' := by rw [hN'_eq]; exact dvd_mul_left N M
        simp only [Nat.cast_add, add_right_comm, ZMod.cast_add hdvd, ZMod.cast_natCast hdvd,
          ZMod.natCast_self, add_zero]
      rw [← hl, ← hr, hσ'_per]
    obtain ⟨k, hNk_mul⟩ := dvd_two_mul_of_shift_eq hhStar hper_eq
    have hNk : N = 2 * k * hStar := by linarith
    have hk : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero, zero_mul] at hNk
      omega
    have hdvd : N ∣ N' := by rw [hN'_eq]; exact dvd_mul_left N M
    have : NeZero N := ⟨hN.ne'⟩
    apply hnot
    refine ⟨k, ZMod.cast τ', hNk, fun i ↦ ?_⟩
    have heq_l : σ (i + ZMod.cast τ') = σ' ((i.val : ZMod N') + τ') := by
      dsimp only [σ']
      rw [periodicExtend_def]
      congr 1
      rw [zmod_cast_cast_eq hN'_eq ((i.val : ZMod N') + τ'), ZMod.cast_add hdvd,
        ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
    have hrep_raw := hrep' (i.val : ZMod N')
    rw [heq_l, hrep_raw, stateOfBlocks_replicate_zmod hhStar hk' hN'k',
      stateOfBlocks_replicate_zmod hhStar hk hNk]
    have hval_i : ((i.val : ZMod N')).val = i.val := by
      have hiN' : i.val < N' := by
        have : i.val < N := ZMod.val_lt i
        dsimp only [N']; nlinarith
      exact ZMod.val_natCast_of_lt hiN'
    rw [hval_i]
  have hge := hgap N hN σ' hnot'
  rw [hF_mul] at hge
  exact (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * (hStar : ℝ))).mpr hge

/-- Uniform strict positivity of the renormalized energy for all spin configurations on `ZMod N`
when `2 * h*` does not divide `N`. -/
theorem renormalizedEnergy_ge_of_not_dvd {p J : ℝ} (hp : 1 < p) {hStar : ℕ}
    (hhStar : 0 < hStar) {Δ : ℝ}
    (hgap : ∀ k : ℕ, 0 < k → ∀ τ : ZMod (2 * k * hStar) → Bool,
      ¬ IsPeriodicGroundState (2 * k * hStar) hStar τ →
        Δ ≤ renormalizedEnergy (2 * k * hStar) p J hStar τ)
    {N : ℕ} (hN : 0 < N) (hndvd : ¬ (2 * hStar ∣ N)) (σ : ZMod N → Bool) :
    Δ / (2 * (hStar : ℝ)) ≤ renormalizedEnergy N p J hStar σ := by
  refine renormalizedEnergy_ge_of_not_periodic hp hhStar hgap hN (fun hper ↦ hndvd ?_)
  obtain ⟨k, _, hNk, _⟩ := hper
  exact ⟨k, by linarith⟩

/-! ### Intended-domain witness and odd-multiple counterexample -/

/-- Intended-domain witness at `(p, J, h*) = (2, 2, 2)`: `h* = 2` is the unique minimizer of
`periodicEnergyPerSite 2 2` and the periodic ground-state uniqueness and energy-gap theorem holds
with a strictly positive gap `Δ > 0`. -/
theorem groundState_witness_p2_J2 :
    (∀ h : ℕ, 0 < h → h ≠ 2 → periodicEnergyPerSite 2 2 2 < periodicEnergyPerSite 2 2 h) ∧
    (∃ Δ : ℝ, 0 < Δ ∧ ∀ k : ℕ, 0 < k →
      let N := 2 * k * 2
      groundStateEnergy N 2 2 = (N : ℝ) * periodicEnergyPerSite 2 2 2 ∧
      (∀ σ : ZMod N → Bool, energy N 2 2 σ = groundStateEnergy N 2 2 ↔
        IsPeriodicGroundState N 2 σ) ∧
      (∀ σ : ZMod N → Bool, ¬ IsPeriodicGroundState N 2 σ →
        Δ < energy N 2 2 σ - groundStateEnergy N 2 2)) :=
  ⟨unique_minimizer_p2_J2,
    groundState_unique_and_gap (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (Or.inl le_rfl) (by norm_num : 0 < (2 : ℕ)) unique_minimizer_p2_J2⟩

/-- Counterexample showing that at `(p, J, h*, N) = (2, 2, 2, 2)`, `2 ∣ 2` holds yet
`0 < minRenormalizedEnergy 2 2 2 2`. -/
theorem intro_odd_multiple_counterexample :
    (2 : ℕ) ∣ 2 ∧ (0 : ℝ) < minRenormalizedEnergy 2 2 2 2 := by
  refine ⟨dvd_refl 2, ?_⟩
  obtain ⟨Δ, hΔ_pos, hΔ⟩ := groundState_unique_and_gap (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (Or.inl le_rfl) (by norm_num : 0 < (2 : ℕ))
    unique_minimizer_p2_J2
  obtain ⟨σ, hσ⟩ := exists_minRenormalizedEnergy 2 2 2 2
  have hge := renormalizedEnergy_ge_of_not_dvd (by norm_num : (1 : ℝ) < 2)
    (by norm_num : 0 < (2 : ℕ)) (fun k hk τ hnot ↦ by
      rw [renormalizedEnergy_apply, ← (hΔ k hk).1]
      exact ((hΔ k hk).2.2 τ hnot).le)
    (by norm_num : 0 < (2 : ℕ)) (by norm_num : ¬ (2 * 2 ∣ 2)) σ
  rw [hσ] at hge
  norm_num at hge
  linarith

end Papers.arxiv_2503_16230

end
