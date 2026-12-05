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

public import Papers.arxiv_2503_16230.PhaseConvergence
public import Papers.arxiv_2503_16230.Localization

/-!
# Canonical Spin Phase Profiles and Definition 3.2 Convergence

This module constructs the canonical phase profile `phaseProfile` mapping a periodic spin state
`σ : ZMod N → Bool` to `TwistedStepProfile (2 * h*) (N : ZMod (2 * h*))`, evaluates it on
periodic runs of `modulatedBlocks`, and defines Definition 3.2 compact-subinterval convergence
(`ConvergesToPhaseProfile`) together with its bridge to `L^1((0, 1])` / `L^p((0, 1])` convergence.

## Main declarations

* `isGroundCell`, `groundCellOffset?`, `sitePhase`: ground-state `2 * h*`-cell detection and
  local phase extraction on `ℤ`.
* `phaseProfile`, `phaseProfile_eq_on_modulatedBlocks_segment`: canonical phase profile of `σ` and
  its exact phase evaluation on periodic runs of `modulatedBlocks`.
* `ConvergesToPhaseProfile`, `tendsto_of_convergesToPhaseProfile`: Definition 3.2 convergence on
  compact subintervals and bridge to `TwistedStepProfile` / `L^q((0, 1])` metric convergence.

## Source correspondence

* Compiled lines 342–356 of `BraCar.tex`
  (`arXiv:2503.16230v1`): Definition 3.2 (phase profiles and compact-subinterval convergence and
  `L^p(0, 1)` topology).

## Formalization Notes

* Follows the Erratum #3 twisted `1`-periodicity `r(x + 1) = r(x) + (N : ZMod (2 * h*))` in
  `TwistedStepProfile`.
-/

public section

namespace Papers.arxiv_2503_16230

open Filter MeasureTheory Set
open scoped Topology

/-! ### Ground-state `2 * h*`-cell detection and local site phase -/

/-- Boolean indicator that the `2 * hStar` consecutive spins starting at `c : ℤ` agree with the
canonical alternating ground-state pattern `[true^h*, false^h*]`. -/
def isGroundCell (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (c : ℤ) : Bool :=
  decide (∀ t : Fin (2 * hStar), σ ((c + t.val : ℤ) : ZMod N) = decide (t.val < hStar))

/-- Unfolding lemma for `isGroundCell`. -/
theorem isGroundCell_def (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (c : ℤ) :
    isGroundCell hStar σ c =
      decide (∀ t : Fin (2 * hStar), σ ((c + t.val : ℤ) : ZMod N) = decide (t.val < hStar)) := by
  rfl

/-- Equivalence characterization for `isGroundCell hStar σ c = true`. -/
theorem isGroundCell_eq_true_iff (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (c : ℤ) :
    isGroundCell hStar σ c = true ↔
      ∀ t : Fin (2 * hStar), σ ((c + t.val : ℤ) : ZMod N) = decide (t.val < hStar) := by
  simp [isGroundCell_def]

/-- Ground-state `2 * hStar`-cells are `N`-periodic in the starting coordinate `c`. -/
@[simp] theorem isGroundCell_add_period (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (c : ℤ) :
    isGroundCell hStar σ (c + N) = isGroundCell hStar σ c := by
  simp only [isGroundCell_def]
  congr 1
  refine propext (forall_congr' fun t ↦ ?_)
  have hcast : ((c + (N : ℤ) + (t.val : ℤ) : ℤ) : ZMod N) = ((c + t.val : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_self]
    ring
  rw [hcast]

/-- Distinct ground-state `2 * hStar`-cells are disjoint: if both `c₁` and `c₂` start ground
cells and `c₁ < c₂`, then `c₁ + 2 * hStar ≤ c₂`. -/
theorem isGroundCell_disjoint {hStar N : ℕ} {σ : ZMod N → Bool} {c₁ c₂ : ℤ}
    (hc₁ : isGroundCell hStar σ c₁ = true) (hc₂ : isGroundCell hStar σ c₂ = true)
    (hlt : c₁ < c₂) :
    c₁ + (2 * hStar : ℤ) ≤ c₂ := by
  by_contra hnot
  have hlt2 : c₂ < c₁ + (2 * hStar : ℤ) := lt_of_not_ge hnot
  have hd_pos : 0 < c₂ - c₁ := sub_pos.mpr hlt
  have hd_lt : c₂ - c₁ < (2 * hStar : ℤ) := by omega
  let d : ℕ := (c₂ - c₁).toNat
  have hd_eq : (d : ℤ) = c₂ - c₁ := Int.toNat_of_nonneg hd_pos.le
  have hd_bounds : 0 < d ∧ d < 2 * hStar := by omega
  have h1 := (isGroundCell_eq_true_iff hStar σ c₁).mp hc₁
  have h2 := (isGroundCell_eq_true_iff hStar σ c₂).mp hc₂
  by_cases hdh : d ≤ hStar
  · have hL := h1 ⟨hStar, by omega⟩
    have hR := h2 ⟨hStar - d, by omega⟩
    dsimp only at hL hR
    have hidx : c₂ + ((hStar - d : ℕ) : ℤ) = c₁ + (hStar : ℤ) := by omega
    rw [hidx, decide_eq_true (by omega : hStar - d < hStar)] at hR
    rw [hL, decide_eq_false (lt_irrefl hStar)] at hR
    exact Bool.false_ne_true hR
  · have hL := h1 ⟨d, hd_bounds.2⟩
    have hR := h2 ⟨0, by omega⟩
    dsimp only at hL hR
    have hidx : c₂ + ((0 : ℕ) : ℤ) = c₁ + (d : ℤ) := by omega
    rw [hidx, decide_eq_true (by omega : (0 : ℕ) < hStar)] at hR
    rw [hL, decide_eq_false (by omega : ¬ d < hStar)] at hR
    exact Bool.false_ne_true hR

/-- Unique offset `t < 2 * hStar` such that `i - t` starts a ground-state `2 * hStar`-cell
containing `i`, if one exists. -/
def groundCellOffset? (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (i : ℤ) : Option ℕ :=
  (List.range (2 * hStar)).find? fun t : ℕ ↦ isGroundCell hStar σ (i - t)

/-- Unfolding lemma for `groundCellOffset?`. -/
theorem groundCellOffset?_def (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (i : ℤ) :
    groundCellOffset? hStar σ i =
      (List.range (2 * hStar)).find? fun t : ℕ ↦ isGroundCell hStar σ (i - t) := by
  rfl

/-- Periodicity of `groundCellOffset?` under shifts by `N`. -/
@[simp] theorem groundCellOffset?_add_period (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (i : ℤ) :
    groundCellOffset? hStar σ (i + N) = groundCellOffset? hStar σ i := by
  simp only [groundCellOffset?_def]
  congr 1
  ext t
  rw [show (i + (N : ℤ) - (t : ℤ)) = (i - t) + N by ring, isGroundCell_add_period]

/-- Integer-multiple periodicity of `groundCellOffset?` under shifts by `m * N`. -/
theorem groundCellOffset?_add_int_mul_period (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool)
    (i m : ℤ) :
    groundCellOffset? hStar σ (i + m * N) = groundCellOffset? hStar σ i := by
  have hnat : ∀ (j : ℤ) (k : ℕ),
      groundCellOffset? hStar σ (j + (k : ℕ) * N) = groundCellOffset? hStar σ j := fun j k ↦ by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, groundCellOffset?_add_period,
        ih]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using hnat i k
  · have h := hnat (i + -((k : ℕ) : ℤ) * (N : ℤ)) k
    have heq : (i + -((k : ℕ) : ℤ) * (N : ℤ)) + ((k : ℕ) : ℤ) * (N : ℤ) = i := by ring
    rw [heq] at h
    exact h.symm

/-- Exact value of `groundCellOffset?` inside any ground cell `[c, c + 2 * hStar)`. -/
theorem groundCellOffset?_eq_some {hStar N : ℕ} {σ : ZMod N → Bool} {c i : ℤ}
    (hc : isGroundCell hStar σ c = true) (hlo : c ≤ i) (hhi : i < c + (2 * hStar : ℤ)) :
    groundCellOffset? hStar σ i = some (i - c).toNat := by
  let t₀ : ℕ := (i - c).toNat
  have ht₀_eq : (t₀ : ℤ) = i - c := Int.toNat_of_nonneg (sub_nonneg.mpr hlo)
  have ht₀_lt : t₀ < 2 * hStar := by omega
  have hmem : t₀ ∈ List.range (2 * hStar) := List.mem_range.mpr ht₀_lt
  have hpred : isGroundCell hStar σ (i - t₀) = true := by
    rw [show i - (t₀ : ℤ) = c by omega]
    exact hc
  have huniq : ∀ t ∈ List.range (2 * hStar),
      isGroundCell hStar σ (i - t) = true → t = t₀ := by
    intro t ht_mem ht_cell
    rw [List.mem_range] at ht_mem
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdisj := isGroundCell_disjoint hc ht_cell (by omega : c < i - (t : ℤ))
      omega
    · have hdisj := isGroundCell_disjoint ht_cell hc (by omega : i - (t : ℤ) < c)
      omega
  rw [groundCellOffset?_def]
  cases hres : (List.range (2 * hStar)).find? (fun t : ℕ ↦ isGroundCell hStar σ (i - t)) with
  | none =>
    exfalso
    have hf := List.find?_eq_none.mp hres t₀ hmem
    simp [hpred] at hf
  | some t =>
    have ht_mem := List.mem_of_find?_eq_some hres
    have ht_pred := List.find?_some hres
    exact congrArg some (huniq t ht_mem (by simpa using ht_pred))

/-- Canonical local phase in `ZMod (2 * hStar)` at integer site `i`: returns the starting index
`(c : ZMod (2 * hStar))` of the unique ground cell `[c, c + 2 * hStar)` covering `i`, or `0`
if `i` is not inside any ground cell. -/
def sitePhase (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (i : ℤ) : ZMod (2 * hStar) :=
  match groundCellOffset? hStar σ i with
  | some t => ((i - t : ℤ) : ZMod (2 * hStar))
  | none => 0

/-- Unfolding lemma for `sitePhase`. -/
theorem sitePhase_def (hStar : ℕ) {N : ℕ} (σ : ZMod N → Bool) (i : ℤ) :
    sitePhase hStar σ i =
      match groundCellOffset? hStar σ i with
      | some t => ((i - t : ℤ) : ZMod (2 * hStar))
      | none => 0 := by
  rfl

/-- Exact evaluation of `sitePhase` inside any ground cell `[c, c + 2 * hStar)`. -/
theorem sitePhase_eq_of_isGroundCell {hStar N : ℕ} {σ : ZMod N → Bool} {c i : ℤ}
    (hc : isGroundCell hStar σ c = true) (hlo : c ≤ i) (hhi : i < c + (2 * hStar : ℤ)) :
    sitePhase hStar σ i = (c : ZMod (2 * hStar)) := by
  rw [sitePhase_def, groundCellOffset?_eq_some hc hlo hhi]
  dsimp only
  have ht : i - ((i - c).toNat : ℤ) = c := by omega
  rw [ht]

/-- Twisted periodicity of `sitePhase` under shifts by multiples of `N` whenever `i` lies in a
ground cell. -/
theorem sitePhase_add_int_mul_period {hStar N : ℕ} {σ : ZMod N → Bool} {i : ℤ}
    (hoff : groundCellOffset? hStar σ i ≠ none) (m : ℤ) :
    sitePhase hStar σ (i + m * N) =
      sitePhase hStar σ i + (m : ZMod (2 * hStar)) * (N : ZMod (2 * hStar)) := by
  cases h : groundCellOffset? hStar σ i with
  | none => exact (hoff h).elim
  | some t =>
    rw [sitePhase_def, groundCellOffset?_add_int_mul_period, h, sitePhase_def, h]
    dsimp only
    push_cast
    ring

/-! ### Canonical lattice step list and `phaseProfile` -/

/-- Subinterval step list `((k + 1) / N, f k)` for `a ≤ k < a + len`. -/
noncomputable def latticeStepsFrom (N : ℕ) {m : ℕ} (f : ℕ → ZMod m) :
    ℕ → ℕ → List (ℝ × ZMod m)
  | _, 0 => []
  | a, k + 1 => ((((a + 1 : ℕ) : ℝ) / (N : ℝ)), f a) :: latticeStepsFrom N f (a + 1) k

/-- Unfolding lemma for `latticeStepsFrom` of length `0`. -/
@[simp] theorem latticeStepsFrom_zero (N : ℕ) {m : ℕ} (f : ℕ → ZMod m) (a : ℕ) :
    latticeStepsFrom N f a 0 = [] := by rfl

/-- Step unfolding lemma for `latticeStepsFrom`. -/
@[simp] theorem latticeStepsFrom_succ (N : ℕ) {m : ℕ} (f : ℕ → ZMod m) (a k : ℕ) :
    latticeStepsFrom N f a (k + 1) =
      ((((a + 1 : ℕ) : ℝ) / (N : ℝ)), f a) :: latticeStepsFrom N f (a + 1) k := by
  rfl

/-- Length of `latticeStepsFrom N f a k` equals `k`. -/
@[simp] theorem latticeStepsFrom_length (N : ℕ) {m : ℕ} (f : ℕ → ZMod m) (a k : ℕ) :
    (latticeStepsFrom N f a k).length = k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => simp [ih]

/-- Uniform partition step list on `(0, 1]` of size `N`. -/
noncomputable def latticeSteps (N : ℕ) {m : ℕ} (f : ℕ → ZMod m) : List (ℝ × ZMod m) :=
  latticeStepsFrom N f 0 N

/-- Unfolding lemma for `latticeSteps`. -/
theorem latticeSteps_def (N : ℕ) {m : ℕ} (f : ℕ → ZMod m) :
    latticeSteps N f = latticeStepsFrom N f 0 N := by rfl

private theorem isValidStepsFrom_latticeStepsFrom (N : ℕ) [NeZero N] {m : ℕ} (f : ℕ → ZMod m) :
    ∀ (k a : ℕ) (lo : ℝ), 0 < k → a + k = N → lo < ((a + 1 : ℕ) : ℝ) / (N : ℝ) →
      IsValidStepsFrom lo (latticeStepsFrom N f a k) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro a lo _ hak hlo
    cases k with
    | zero =>
      simp only [latticeStepsFrom_succ, latticeStepsFrom_zero, isValidStepsFrom_singleton]
      refine ⟨hlo, ?_⟩
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [show a + 1 = N by omega, div_self hN_ne]
    | succ k' =>
      rw [latticeStepsFrom_succ, latticeStepsFrom_succ, isValidStepsFrom_cons_cons]
      refine ⟨hlo, ih (a + 1) (((a + 1 : ℕ) : ℝ) / (N : ℝ)) (Nat.succ_pos _) (by omega) ?_⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : a + 1 < a + 1 + 1)) hN_pos

/-- Validity of `latticeSteps N f` on `(0, 1]` whenever `N ≠ 0`. -/
theorem isValidSteps_latticeSteps (N : ℕ) [NeZero N] {m : ℕ} (f : ℕ → ZMod m) :
    IsValidSteps (latticeSteps N f) := by
  rw [isValidSteps_def, latticeSteps_def]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  exact isValidStepsFrom_latticeStepsFrom N f N 0 0 hN_pos (zero_add N)
    (div_pos (by norm_num) (Nat.cast_pos.mpr hN_pos))

private theorem evalSteps_latticeStepsFrom (N : ℕ) [NeZero N] {m : ℕ} (f : ℕ → ZMod m) :
    ∀ (k a c : ℕ) {x : ℝ}, a ≤ c → c < a + k →
      ((c : ℝ) / (N : ℝ)) < x → x ≤ ((c + 1 : ℕ) : ℝ) / (N : ℝ) →
      evalSteps (latticeStepsFrom N f a k) x = f c := by
  intro k
  induction k with
  | zero => intro a c _ hac hlt; omega
  | succ k ih =>
    intro a c x hac hlt hlo hhi
    rw [latticeStepsFrom_succ, evalSteps_cons]
    by_cases hca : c = a
    · subst hca
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hhi)
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      have hle_c : ((a + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (c : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : a + 1 ≤ c)) hN_pos.le
      have hnot : ¬ x ≤ ((a + 1 : ℕ) : ℝ) / (N : ℝ) := not_le.mpr (hle_c.trans_lt hlo)
      rw [ite_eq_right_iff.mpr fun hx ↦ False.elim (hnot hx)]
      exact ih (a + 1) c (by omega) (by omega) hlo hhi

/-- Canonical twisted phase profile associated with a periodic spin configuration
`σ : ZMod N → Bool`, taking value `sitePhase hStar σ k` on `((k : ℝ) / N, (k + 1) / N]`. -/
noncomputable def phaseProfile (hStar : ℕ) [NeZero hStar] {N : ℕ} [NeZero N]
    (σ : ZMod N → Bool) : TwistedStepProfile (2 * hStar) (N : ZMod (2 * hStar)) :=
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  TwistedStepProfile.ofSteps (2 * hStar) (N : ZMod (2 * hStar))
    (latticeSteps N fun k ↦ sitePhase hStar σ k) (isValidSteps_latticeSteps N _)

/-- Unfolding lemma for `phaseProfile`. -/
theorem phaseProfile_def (hStar : ℕ) [NeZero hStar] {N : ℕ} [NeZero N]
    (σ : ZMod N → Bool) :
    phaseProfile hStar σ =
      have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
      TwistedStepProfile.ofSteps (2 * hStar) (N : ZMod (2 * hStar))
        (latticeSteps N fun k ↦ sitePhase hStar σ k) (isValidSteps_latticeSteps N _) := by
  rfl

/-- Exact evaluation of `phaseProfile` on `(k / N, (k + 1) / N]` for `k < N`. -/
theorem phaseProfile_apply_nat {hStar N : ℕ} [NeZero hStar] [NeZero N]
    (σ : ZMod N → Bool) {k : ℕ} (hk : k < N) {x : ℝ}
    (hlo : (k : ℝ) / (N : ℝ) < x) (hhi : x ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)) :
    (phaseProfile hStar σ).toFun x = sitePhase hStar σ k := by
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hx_pos : 0 < x := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) hN_pos.le) hlo
  have hx_le1 : x ≤ 1 := hhi.trans ((div_le_one hN_pos).mpr (by exact_mod_cast hk))
  rw [phaseProfile_def, TwistedStepProfile.ofSteps_apply_Ioc _ ⟨hx_pos, hx_le1⟩, latticeSteps_def]
  exact evalSteps_latticeStepsFrom N _ N 0 k (Nat.zero_le k) (by omega) hlo hhi

/-- Exact integer-lattice evaluation of `phaseProfile` at any `x ∈ (i / N, (i + 1) / N]` whenever
`i : ℤ` lies inside a ground cell of `σ`. -/
theorem phaseProfile_apply_int {hStar N : ℕ} [NeZero hStar] [NeZero N]
    (σ : ZMod N → Bool) {i : ℤ} (hoff : groundCellOffset? hStar σ i ≠ none) {x : ℝ}
    (hlo : (i : ℝ) / (N : ℝ) < x) (hhi : x ≤ ((i + 1 : ℤ) : ℝ) / (N : ℝ)) :
    (phaseProfile hStar σ).toFun x = sitePhase hStar σ i := by
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let q : ℤ := i / (N : ℤ)
  let r_int : ℤ := i % (N : ℤ)
  have hr_nn : 0 ≤ r_int := Int.emod_nonneg i (Int.natCast_ne_zero.mpr hN_pos.ne')
  have hr_lt : r_int < N := Int.emod_lt_of_pos i (Int.natCast_pos.mpr hN_pos)
  let k : ℕ := r_int.toNat
  have hk_eq : (k : ℤ) = r_int := Int.toNat_of_nonneg hr_nn
  have hk_lt : k < N := by omega
  have hi_eq : i = (k : ℤ) + q * (N : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv i (N : ℤ)
    dsimp only [r_int, q] at *
    linarith
  have hx_lo : (k : ℝ) / (N : ℝ) < x - (q : ℝ) := by
    have : (k : ℝ) / (N : ℝ) = (i : ℝ) / (N : ℝ) - (q : ℝ) := by
      rw [hi_eq]; push_cast; field_simp [hN_r.ne']; ring
    linarith
  have hx_hi : x - (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
    have : ((k + 1 : ℕ) : ℝ) / (N : ℝ) = ((i + 1 : ℤ) : ℝ) / (N : ℝ) - (q : ℝ) := by
      rw [hi_eq]; push_cast; field_simp [hN_r.ne']; ring
    linarith
  have hprof := phaseProfile_apply_nat (hStar := hStar) σ hk_lt hx_lo hx_hi
  have hx_eq : x = (x - (q : ℝ)) + (q : ℝ) := by ring
  have hk_off : groundCellOffset? hStar σ (k : ℤ) ≠ none := by
    have h1 := groundCellOffset?_add_int_mul_period hStar σ (k : ℤ) q
    rw [← hi_eq] at h1
    rwa [← h1]
  have hsite := sitePhase_add_int_mul_period hk_off q
  rw [← hi_eq] at hsite
  rw [hx_eq, (phaseProfile hStar σ).twist_add_int (x - (q : ℝ)) q, hprof, hsite]

/-- Exact evaluation of `phaseProfile` across the entire `idx`-th periodic run of a
modulated-block representation `σ (i + τ) = stateOfBlocks (modulatedBlocks hStar defects counts) i`.
-/
theorem phaseProfile_eq_on_modulatedBlocks_segment {hStar N : ℕ} [NeZero hStar] [NeZero N]
    {σ : ZMod N → Bool} {τ : ZMod N} {defects : List (List ℕ)} {periodicCounts : List ℕ}
    (hlen : defects.length = periodicCounts.length)
    (hD : ∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b)
    (hM : ∀ M ∈ periodicCounts, Even M ∧ 0 < M)
    (hsum : (modulatedBlocks hStar defects periodicCounts).sum = N)
    (hrep : ∀ i : ZMod N,
      σ (i + τ) = stateOfBlocks (modulatedBlocks hStar defects periodicCounts) (ZMod.cast i))
    {idx : ℕ} (hidx : idx < defects.length) {x : ℝ}
    (hx : x ∈ Set.Ioc
      ((((τ.val : ℤ) + (segmentOffset hStar defects periodicCounts idx : ℤ) +
        ((defects[idx]'hidx).sum : ℤ) : ℤ) : ℝ) / (N : ℝ))
      ((((τ.val : ℤ) + (segmentOffset hStar defects periodicCounts idx : ℤ) +
        ((defects[idx]'hidx).sum : ℤ) +
        ((periodicCounts[idx]'(hlen ▸ hidx) * hStar : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ))) :
    (phaseProfile hStar σ).toFun x =
      (((τ.val : ℤ) + (segmentOffset hStar defects periodicCounts idx : ℤ) +
        ((defects[idx]'hidx).sum : ℤ) : ℤ) : ZMod (2 * hStar)) := by
  let p : ℤ := (τ.val : ℤ) + (segmentOffset hStar defects periodicCounts idx : ℤ) +
    ((defects[idx]'hidx).sum : ℤ)
  let len : ℕ := periodicCounts[idx]'(hlen ▸ hidx) * hStar
  change x ∈ Set.Ioc ((p : ℝ) / (N : ℝ)) (((p + (len : ℤ) : ℤ) : ℝ) / (N : ℝ)) at hx
  change (phaseProfile hStar σ).toFun x = (p : ZMod (2 * hStar))
  have hhStar : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let i : ℤ := Int.ceil (x * (N : ℝ)) - 1
  have hi_lo : (i : ℝ) / (N : ℝ) < x := by
    have hc : (Int.ceil (x * (N : ℝ)) : ℝ) - 1 < x * (N : ℝ) := sub_lt_iff_lt_add.mpr
      (Int.ceil_lt_add_one _)
    rw [div_lt_iff₀ hN_r]
    exact_mod_cast hc
  have hi_hi : x ≤ ((i + 1 : ℤ) : ℝ) / (N : ℝ) := by
    have hc : x * (N : ℝ) ≤ (Int.ceil (x * (N : ℝ)) : ℝ) := Int.le_ceil _
    rw [le_div_iff₀ hN_r]
    have : ((i + 1 : ℤ) : ℝ) = (Int.ceil (x * (N : ℝ)) : ℝ) := by
      dsimp only [i]; push_cast; ring
    exact this ▸ hc
  have hp_lt_xN : (p : ℝ) < x * (N : ℝ) := (div_lt_iff₀ hN_r).mp hx.1
  have hxN_le_q : x * (N : ℝ) ≤ ((p + (len : ℤ) : ℤ) : ℝ) := (le_div_iff₀ hN_r).mp hx.2
  have hp_le_i : p ≤ i := by
    have hlt_ceil : p < Int.ceil (x * (N : ℝ)) := Int.lt_ceil.mpr hp_lt_xN
    dsimp only [i]; omega
  have hi_lt_q : i < p + (len : ℤ) := by
    have hceil_le : Int.ceil (x * (N : ℝ)) ≤ p + (len : ℤ) := Int.ceil_le.mpr hxN_le_q
    dsimp only [i]; omega
  let s : ℕ := (i - p).toNat
  have hs_eq : (s : ℤ) = i - p := Int.toNat_of_nonneg (sub_nonneg.mpr hp_le_i)
  have hs_lt : s < len := by omega
  let q : ℕ := s / (2 * hStar)
  let rem : ℕ := s % (2 * hStar)
  have hs_decomp : s = 2 * hStar * q + rem :=
    (Nat.div_add_mod s (2 * hStar)).symm
  let c₀ : ℤ := p + ((2 * hStar * q : ℕ) : ℤ)
  have hc₀_lo : c₀ ≤ i := by omega
  have hc₀_hi : i < c₀ + (2 * hStar : ℤ) := by
    have hrem_lt : rem < 2 * hStar := Nat.mod_lt s (by omega)
    omega
  have hM_ev : Even (periodicCounts[idx]'(hlen ▸ hidx)) :=
    (hM _ (List.getElem_mem (hlen ▸ hidx))).1
  obtain ⟨m_half, hm_half⟩ := hM_ev
  have hcell : isGroundCell hStar σ c₀ = true := by
    rw [isGroundCell_eq_true_iff]
    intro t
    let t_tot : ℕ := 2 * hStar * q + t.val
    have ht_tot_lt : t_tot < len := by
      have hq_lt : q < m_half := by
        have hlen_eq : len = m_half * (2 * hStar) := by dsimp [len]; rw [hm_half]; ring
        have hs_lt' : 2 * hStar * q ≤ s := by omega
        have : q * (2 * hStar) < m_half * (2 * hStar) := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      have hq1_le : q + 1 ≤ m_half := hq_lt
      have h1 : t_tot < (q + 1) * (2 * hStar) := by
        have := t.isLt
        dsimp only [t_tot]; linarith
      have h2 : (q + 1) * (2 * hStar) ≤ len := by
        have hlen_eq : len = m_half * (2 * hStar) := by dsimp [len]; rw [hm_half]; ring
        rw [hlen_eq]
        exact Nat.mul_le_mul_right (2 * hStar) hq1_le
      exact h1.trans_le h2
    let pos : ℕ := segmentOffset hStar defects periodicCounts idx + (defects[idx]'hidx).sum + t_tot
    have hcast_idx : ((c₀ + (t.val : ℤ) : ℤ) : ZMod N) = (pos : ZMod N) + τ := by
      have hint : c₀ + (t.val : ℤ) = (pos : ℤ) + (τ.val : ℤ) := by
        dsimp only [c₀, p, pos, t_tot]; omega
      rw [hint, Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hseg := stateOfBlocks_modulatedBlocks_periodic_segment hhStar hlen hD hM hidx ht_tot_lt
    have hcast_pos : (ZMod.cast (pos : ZMod N) :
        ZMod (modulatedBlocks hStar defects periodicCounts).sum) =
        (pos : ZMod (modulatedBlocks hStar defects periodicCounts).sum) := by
      subst hsum
      simp
    rw [hcast_idx, hrep (pos : ZMod N), hcast_pos, hseg]
    have hmod_t : t_tot % (2 * hStar) = t.val := by
      dsimp only [t_tot]
      rw [Nat.add_comm, Nat.mul_comm (2 * hStar) q, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt t.isLt]
    rw [hmod_t]
  have hoff : groundCellOffset? hStar σ i ≠ none := by
    rw [groundCellOffset?_eq_some hcell hc₀_lo hc₀_hi]
    simp
  rw [phaseProfile_apply_int σ hoff hi_lo hi_hi, sitePhase_eq_of_isGroundCell hcell hc₀_lo hc₀_hi]
  dsimp only [c₀]
  push_cast
  have hzero : (2 : ZMod (2 * hStar)) * (hStar : ZMod (2 * hStar)) = 0 := by
    have hz : ((2 * hStar : ℕ) : ZMod (2 * hStar)) = 0 := ZMod.natCast_self (2 * hStar)
    rwa [Nat.cast_mul, Nat.cast_ofNat] at hz
  rw [hzero, zero_mul, add_zero]

/-! ### Definition 3.2 convergence and bridge to `L^1`/`L^p` metric convergence -/

/-- Compact-subinterval convergence of spin states `σ m : ZMod (N m) → Bool` to a twisted step
profile `r : TwistedStepProfile (2 * hStar) j`: there exist finitely many points `x_1 < ... < x_S`
in `(0, 1]` such that, with `x_0 = x_S - 1`, `phaseProfile hStar (σ m)` eventually equals `r`
identically on every compact subinterval `[a, b] ⊂ (x_{k-1}, x_k)`. -/
def ConvergesToPhaseProfile {hStar : ℕ} [NeZero hStar] {j : ZMod (2 * hStar)}
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) (r : TwistedStepProfile (2 * hStar) j) : Prop :=
  ∃ (xs : List ℝ) (hne : xs ≠ []), xs.Pairwise (· < ·) ∧ (∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1) ∧
    ∀ (k : Fin xs.length) (a b : ℝ),
      (if hk : k.val = 0 then xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
          Nat.one_pos) - 1
        else xs[k.val - 1]'(by omega)) < a →
      a ≤ b → b < xs[k.val] →
      ∀ᶠ m in atTop, ∀ x ∈ Set.Icc a b,
        ((phaseProfile hStar (σ m)).castTwist (hN m)).toFun x = r.toFun x

/-- Unfolding lemma for `ConvergesToPhaseProfile`. -/
theorem convergesToPhaseProfile_def {hStar : ℕ} [NeZero hStar] {j : ZMod (2 * hStar)}
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : ∀ m, (N m : ZMod (2 * hStar)) = j)
    (σ : ∀ m, ZMod (N m) → Bool) (r : TwistedStepProfile (2 * hStar) j) :
    ConvergesToPhaseProfile hN σ r ↔
      ∃ (xs : List ℝ) (hne : xs ≠ []), xs.Pairwise (· < ·) ∧
        (∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1) ∧
        ∀ (k : Fin xs.length) (a b : ℝ),
          (if hk : k.val = 0 then xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
              Nat.one_pos) - 1
            else xs[k.val - 1]'(by omega)) < a →
          a ≤ b → b < xs[k.val] →
          ∀ᶠ m in atTop, ∀ x ∈ Set.Icc a b,
            ((phaseProfile hStar (σ m)).castTwist (hN m)).toFun x = r.toFun x := by
  rfl

private theorem list_pairwise_lt_getElem_lt {xs : List ℝ} (hpw : xs.Pairwise (· < ·))
    {i j : ℕ} (hij : i < j) (hj : j < xs.length) : xs[i] < xs[j] :=
  List.pairwise_iff_getElem.mp hpw i j (hij.trans hj) hj hij

private theorem list_find_first_ge {xs : List ℝ} (hne : xs ≠ [])
    {x : ℝ} (hx_le : x ≤ xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos)) :
    ∃ k : Fin xs.length, x ≤ xs[k.val] ∧
      (∀ (_ : 0 < k.val), xs[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) < x) := by
  have hlen : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hind : ∀ (m : ℕ), (hm : m < xs.length) → x ≤ xs[m]'hm →
      ∃ k : Fin xs.length, x ≤ xs[k.val] ∧
        (∀ (_ : 0 < k.val),
          xs[k.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt) < x) := by
    intro m
    induction m with
    | zero =>
      intro hm hxm
      exact ⟨⟨0, hm⟩, hxm, fun hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
    | succ m ih =>
      intro hm hxm
      by_cases hprev : x ≤ xs[m]'(Nat.lt_of_succ_lt hm)
      · exact ih (Nat.lt_of_succ_lt hm) hprev
      · exact ⟨⟨m + 1, hm⟩, hxm, fun _ ↦ lt_of_not_ge hprev⟩
  exact hind (xs.length - 1) (Nat.sub_lt hlen Nat.one_pos) hx_le

private theorem list_exists_interval_cover {xs : List ℝ} (hne : xs ≠ [])
    (hmem : ∀ x ∈ xs, x ∈ Set.Ioc (0 : ℝ) 1) {δ : ℝ}
    (hδ : 0 < δ) (hδ0 : δ < xs[0]'(List.length_pos_of_ne_nil hne) / 2)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hx_not : ∀ p ∈ ({0, 1} : Finset ℝ) ∪ xs.toFinset, x ∉ Set.Ioo (p - δ) (p + δ)) :
    (∃ (k : Fin xs.length),
      let prev := if hk : k.val = 0 then xs[xs.length - 1]'(Nat.sub_lt
          (List.length_pos_of_ne_nil hne) Nat.one_pos) - 1
        else xs[k.val - 1]'(by omega)
      x ∈ Set.Icc (prev + δ) (xs[k.val] - δ)) ∨
    (x - 1 ∈ Set.Icc
      (xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) - 1 + δ)
      (xs[0]'(List.length_pos_of_ne_nil hne) - δ)) := by
  have hlen : 0 < xs.length := List.length_pos_of_ne_nil hne
  let last := xs[xs.length - 1]'(Nat.sub_lt hlen Nat.one_pos)
  have hlast_mem : last ∈ xs := List.getElem_mem (Nat.sub_lt hlen Nat.one_pos)
  have hlast_le1 : last ≤ 1 := (hmem last hlast_mem).2
  have hx0_not : x ∉ Set.Ioo (0 - δ) (0 + δ) :=
    hx_not 0 (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hx0_ge : δ ≤ x := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx0_not
    rcases hx0_not with h1 | h2
    · linarith [hx.1]
    · linarith
  by_cases hx_last : x ≤ last
  · left
    obtain ⟨k, hxk, hk_prev⟩ := list_find_first_ge hne hx_last
    refine ⟨k, ?_⟩
    dsimp only
    have hx_k_not : x ∉ Set.Ioo (xs[k.val] - δ) (xs[k.val] + δ) :=
      hx_not xs[k.val] (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem k.isLt)))
    have hhi : x ≤ xs[k.val] - δ := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx_k_not
      rcases hx_k_not with h1 | h2
      · exact h1
      · linarith
    refine ⟨?_, hhi⟩
    split_ifs with hk0
    · linarith
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hp_lt := hk_prev hkpos
      have hx_p_not : x ∉ Set.Ioo (xs[k.val - 1] - δ) (xs[k.val - 1] + δ) :=
        hx_not xs[k.val - 1] (Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.getElem_mem (by omega : k.val - 1 < xs.length))))
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx_p_not
      rcases hx_p_not with h1 | h2
      · linarith
      · exact h2
  · right
    have hlast_lt : last < x := lt_of_not_ge hx_last
    have hx_l_not : x ∉ Set.Ioo (last - δ) (last + δ) :=
      hx_not last (Finset.mem_union_right _ (List.mem_toFinset.mpr hlast_mem))
    have hge_last : last + δ ≤ x := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx_l_not
      rcases hx_l_not with h1 | h2
      · linarith
      · exact h2
    exact ⟨by linarith, by linarith [hx.2]⟩

/-- Bridge from compact-subinterval convergence (`ConvergesToPhaseProfile`) to metric convergence
in `TwistedStepProfile (2 * hStar) j` (`L^1((0, 1])` metric) and `L^q((0, 1])` (`1 ≤ q`). -/
theorem tendsto_of_convergesToPhaseProfile {hStar : ℕ} [NeZero hStar] {j : ZMod (2 * hStar)}
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] {hN : ∀ m, (N m : ZMod (2 * hStar)) = j}
    {σ : ∀ m, ZMod (N m) → Bool} {r : TwistedStepProfile (2 * hStar) j}
    (hconv : ConvergesToPhaseProfile hN σ r) :
    Tendsto (fun m ↦ (phaseProfile hStar (σ m)).castTwist (hN m)) atTop (𝓝 r) ∧
    ∀ q : ℝ, 1 ≤ q →
      Tendsto (fun m ↦ ∫ x : ℝ in Set.Ioc 0 1,
        |((((phaseProfile hStar (σ m)).castTwist (hN m)).toFun x).val : ℝ) -
          ((r.toFun x).val : ℝ)| ^ q) atTop (𝓝 0) := by
  have : NeZero (2 * hStar) := ⟨by have := NeZero.ne hStar; omega⟩
  obtain ⟨xs, hne, hpw, hmem, hsub⟩ := hconv
  have hlen : 0 < xs.length := List.length_pos_of_ne_nil hne
  let last := xs[xs.length - 1]'(Nat.sub_lt hlen Nat.one_pos)
  have hlast_mem : last ∈ xs := List.getElem_mem (Nat.sub_lt hlen Nat.one_pos)
  have hlast_le1 : last ≤ 1 := (hmem last hlast_mem).2
  have hx0_pos : (0 : ℝ) < xs[0]'hlen := (hmem _ (List.getElem_mem hlen)).1
  have hgap_pos : ∀ k : Fin xs.length,
      (if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)) < xs[k.val] := fun k ↦ by
    split_ifs with hk0
    · have hkx : xs[k.val] = xs[0]'hlen := by congr 1
      rw [hkx]
      linarith
    · exact list_pairwise_lt_getElem_lt hpw (by omega : k.val - 1 < k.val) k.isLt
  have htend1 : Tendsto (fun m ↦ (phaseProfile hStar (σ m)).castTwist (hN m)) atTop (𝓝 r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let pts : Finset ℝ := ({0, 1} : Finset ℝ) ∪ xs.toFinset
    have hpts_card : (pts.card : ℝ) ≤ (xs.length : ℝ) + 2 := by
      have h1 : pts.card ≤ ({0, 1} : Finset ℝ).card + xs.toFinset.card := Finset.card_union_le _ _
      have h2 : ({0, 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
      have h3 : xs.toFinset.card ≤ xs.length := List.toFinset_card_le xs
      have h4 : pts.card ≤ xs.length + 2 := h1.trans (by omega)
      exact_mod_cast h4
    let minGap : ℝ := (List.finRange xs.length).foldr
      (fun k acc ↦ min acc (xs[k.val] -
        (if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)))) 1
    have hminGap_pos : 0 < minGap := by
      dsimp only [minGap]
      have hfold : ∀ L : List (Fin xs.length),
          (0 : ℝ) < L.foldr (fun k acc ↦ min acc (xs[k.val] -
            (if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)))) 1 := fun L ↦ by
        induction L with
        | nil => norm_num
        | cons k rest ih =>
          dsimp only [List.foldr_cons]
          exact lt_min ih (sub_pos.mpr (hgap_pos k))
      exact hfold _
    have hminGap_le : ∀ k : Fin xs.length,
        minGap ≤ xs[k.val] -
          (if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)) := by
      have hfold_le : ∀ (L : List (Fin xs.length)) (k : Fin xs.length), k ∈ L →
          L.foldr (fun k' acc ↦ min acc (xs[k'.val] -
            (if hk : k'.val = 0 then last - 1 else xs[k'.val - 1]'(by omega)))) 1 ≤
          xs[k.val] - (if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)) := by
        intro L k hkL
        induction L with
        | nil => simp at hkL
        | cons a rest ih =>
          dsimp only [List.foldr_cons]
          rcases List.mem_cons.mp hkL with rfl | hk_rest
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (ih hk_rest)
      intro k
      exact hfold_le _ k (List.mem_finRange k)
    let M₂ : ℝ := (2 * (hStar : ℕ) : ℝ)
    have hM₂_pos : 0 < M₂ := by
      dsimp only [M₂]
      have : 0 < hStar := Nat.pos_of_ne_zero (NeZero.ne hStar)
      positivity
    let δ : ℝ := min (xs[0]'hlen / 4) (min (minGap / 4) (ε / (4 * M₂ * ((xs.length : ℝ) + 2))))
    have hδ_pos : 0 < δ :=
      lt_min (div_pos hx0_pos (by norm_num))
        (lt_min (div_pos hminGap_pos (by norm_num))
          (div_pos hε (mul_pos (mul_pos (by norm_num) hM₂_pos) (by positivity))))
    have hδ0 : δ < xs[0]'hlen / 2 :=
      (min_le_left _ _).trans_lt (by linarith)
    have hδ_gap : ∀ k : Fin xs.length,
        (if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)) + δ ≤ xs[k.val] - δ := by
      intro k
      have h1 := hminGap_le k
      have h2 : δ ≤ minGap / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hev_all : ∀ᶠ m in atTop, ∀ k : Fin xs.length, ∀ x ∈ Set.Icc
        ((if hk : k.val = 0 then last - 1 else xs[k.val - 1]'(by omega)) + δ)
        (xs[k.val] - δ),
        ((phaseProfile hStar (σ m)).castTwist (hN m)).toFun x = r.toFun x := by
      rw [eventually_all]
      intro k
      exact hsub k _ _ (by linarith) (hδ_gap k) (by linarith)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_all
    refine ⟨m₀, fun m hm ↦ ?_⟩
    let rm := (phaseProfile hStar (σ m)).castTwist (hN m)
    have hm_k := hm₀ m hm
    let badSet : Set ℝ := ⋃ p ∈ pts, Set.Ioo (p - δ) (p + δ)
    have hbad_meas : MeasurableSet badSet :=
      Finset.measurableSet_biUnion pts fun _ _ ↦ measurableSet_Ioo
    have hagree : ∀ x ∈ Set.Ioc (0 : ℝ) 1, x ∉ badSet → rm.toFun x = r.toFun x := by
      intro x hx hx_not
      have hx_not' : ∀ p ∈ pts, x ∉ Set.Ioo (p - δ) (p + δ) := fun p hp hmem_p ↦
        hx_not (Set.mem_biUnion hp hmem_p)
      rcases list_exists_interval_cover hne hmem hδ_pos hδ0 hx hx_not' with
        ⟨k, hxk⟩ | hx_sub
      · exact hm_k k x hxk
      · have hsub_eq := hm_k ⟨0, hlen⟩ (x - 1) hx_sub
        have hx_add : x = (x - 1) + 1 := by ring
        rw [hx_add, rm.twist_add_one, r.twist_add_one, hsub_eq]
    have hdist_le := rm.dist_le_mul_integral_indicator r
    have hind_le : (∫ x : ℝ in Set.Ioc 0 1, if rm.toFun x = r.toFun x then (0 : ℝ) else 1) ≤
        ∫ x : ℝ in Set.Ioc 0 1, badSet.indicator (fun _ ↦ (1 : ℝ)) x := by
      refine setIntegral_mono_on (rm.integrableOn_indicator r) ?_ measurableSet_Ioc
        fun x hx ↦ ?_
      · have hIoc_fin : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
        exact (integrableOn_const hIoc_fin).indicator hbad_meas
      · by_cases hxb : x ∈ badSet
        · simp only [Set.indicator_of_mem hxb]
          split_ifs <;> norm_num
        · simp only [Set.indicator_of_notMem hxb, hagree x hx hxb, ↓reduceIte, le_rfl]
    have hint_bad : (∫ x : ℝ in Set.Ioc 0 1, badSet.indicator (fun _ ↦ (1 : ℝ)) x) ≤
        (volume badSet).toReal := by
      rw [setIntegral_indicator hbad_meas, setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.Measure.real_def, Set.inter_comm]
      have hsub_meas : volume (badSet ∩ Set.Ioc (0 : ℝ) 1) ≤ volume badSet :=
        measure_mono Set.inter_subset_left
      have hbad_fin : volume badSet < ⊤ := by
        calc volume badSet ≤ ∑ p ∈ pts, volume (Set.Ioo (p - δ) (p + δ)) :=
              measure_biUnion_finset_le _ _
          _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ ↦ by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hsub_meas hbad_fin).ne hbad_fin.ne).mpr
        hsub_meas
    have hvol_bad : (volume badSet).toReal ≤ (pts.card : ℝ) * (2 * δ) := by
      have hmu : volume badSet ≤ ∑ p ∈ pts, ENNReal.ofReal (2 * δ) := by
        refine (measure_biUnion_finset_le pts fun p ↦ Set.Ioo (p - δ) (p + δ)).trans_eq ?_
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Real.volume_Ioo]
        congr 1; ring
      have hfin : ∑ p ∈ pts, ENNReal.ofReal (2 * δ) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
      have htoReal : (volume badSet).toReal ≤
          (∑ p ∈ pts, ENNReal.ofReal (2 * δ)).toReal :=
        ENNReal.toReal_mono hfin hmu
      rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), Finset.sum_const, nsmul_eq_mul,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * δ)] at htoReal
      exact htoReal
    have hδ_eps : δ ≤ ε / (4 * M₂ * ((xs.length : ℝ) + 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hbd1 : (pts.card : ℝ) * (2 * δ) ≤ ((xs.length : ℝ) + 2) * (2 * δ) :=
      mul_le_mul_of_nonneg_right hpts_card (by linarith)
    have hbd2 : ((xs.length : ℝ) + 2) * (2 * δ) ≤ ε / (2 * M₂) := by
      calc ((xs.length : ℝ) + 2) * (2 * δ)
          ≤ ((xs.length : ℝ) + 2) * (2 * (ε / (4 * M₂ * ((xs.length : ℝ) + 2)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / (2 * M₂) := by
            have hxs_pos : (xs.length : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hM₂_pos.ne', hxs_pos]
            ring
    have hdist_final : dist rm r ≤ ε / 2 := by
      calc dist rm r
          ≤ M₂ * ∫ x : ℝ in Set.Ioc 0 1, if rm.toFun x = r.toFun x then (0 : ℝ) else 1 := by
            simpa [M₂] using hdist_le
        _ ≤ M₂ * (ε / (2 * M₂)) :=
            mul_le_mul_of_nonneg_left (hind_le.trans (hint_bad.trans (hvol_bad.trans (hbd1.trans
              hbd2)))) hM₂_pos.le
        _ = ε / 2 := by field_simp [hM₂_pos.ne']
    exact hdist_final.trans_lt (half_lt_self hε)
  refine ⟨htend1, fun q hq ↦ ?_⟩
  have hlo : ∀ m : ℕ, (0 : ℝ) ≤ ∫ x : ℝ in Set.Ioc 0 1,
      |((((phaseProfile hStar (σ m)).castTwist (hN m)).toFun x).val : ℝ) -
        ((r.toFun x).val : ℝ)| ^ q := fun m ↦
    setIntegral_nonneg measurableSet_Ioc fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hhi : ∀ m : ℕ, (∫ x : ℝ in Set.Ioc 0 1,
      |((((phaseProfile hStar (σ m)).castTwist (hN m)).toFun x).val : ℝ) -
        ((r.toFun x).val : ℝ)| ^ q) ≤
      ((2 * hStar : ℕ) : ℝ) ^ q * dist ((phaseProfile hStar (σ m)).castTwist (hN m)) r := fun m ↦
    ((phaseProfile hStar (σ m)).castTwist (hN m)).integral_rpow_le_mul_dist r hq
  have htend_dist : Tendsto (fun m ↦ dist ((phaseProfile hStar (σ m)).castTwist (hN m)) r)
      atTop (nhds 0) := tendsto_iff_dist_tendsto_zero.mp htend1
  have htend_rhs : Tendsto (fun m ↦ ((2 * hStar : ℕ) : ℝ) ^ q *
      dist ((phaseProfile hStar (σ m)).castTwist (hN m)) r) atTop (nhds 0) := by
    simpa using htend_dist.const_mul (((2 * hStar : ℕ) : ℝ) ^ q)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs hlo hhi

end Papers.arxiv_2503_16230

end
