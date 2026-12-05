module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.PoincareBridge
public import Papers.arxiv_2503_09004.RiccatiZeros
public import Papers.arxiv_2503_09004.ErrataCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Card

/-!
# Main Theorem 1.1: Bifurcation of Limit Cycles from a Cubic Reversible Isochrone

This module exports the top-level formalization of Theorem 1.1 of Jihua Yang and Qipeng Zhang
(`arXiv:2503.09004`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Upper bound (`theorem_1_1_upper_bound`)**: whenever the Abelian integral `abelianIntegral a n`
   is not identically zero on `(0, ∞)` and `n ≥ 1`, on every compact energy strip
   `annulusStrip h₁ h₂` (`0 < h₁ ≤ h₂`), for all sufficiently small nonzero `|ε|` the perturbed
   system `(1.6)_ε` has finitely many periodic orbits `P` and limit cycles `L`, satisfying
   `L.ncard ≤ P.ncard ≤ 10 * n + 5 ≤ 22 * n + 6` (and sharply `≤ 1` for `n ≤ 2` via
   `theorem_1_1_upper_bound_le_two`, `≤ 10 * n + 1` for odd `n ≥ 3` via
   `theorem_1_1_upper_bound_odd`).
2. **Lower bounds (`theorem_1_1_lower_bound_n1`, `theorem_1_1_lower_bound_n2`,
   `theorem_1_1_lower_bound_n3`)**: genuine degree-`n` coefficient sequences (`a n ≠ 0`) yield
   exactly `1` limit cycle on a compact energy strip for `n = 1, 2` and at least `2` disjoint
   limit cycles for `n = 3`.
3. **Full Theorem 1.1 (`theorem_1_1`)**: packages both the general upper bound and the `n = 1, 2, 3`
   lower bounds into a single statement.

## Main declarations

* `theorem_1_1_upper_bound`
* `theorem_1_1_upper_bound_le_two`
* `theorem_1_1_upper_bound_odd`
* `theorem_1_1_lower_bound_n1`
* `theorem_1_1_lower_bound_n2`
* `theorem_1_1_lower_bound_n3`
* `theorem_1_1`

## Source correspondence

* `main.tex`: Section 1, Theorem 1.1 (`L109`), Section 3.1
  (`L369–382`), and Section 3.2 (`L384–428`).

## Formalization Notes

* The Section 3.1 proof replaces the false `n + m + 1` elliptic zero bound of Proposition 3.1
  (refuted in `ErrataCounterexamples`) with the Riccati–Rolle bound (`riccati_elliptic_zero_bound`)
  and closes the omitted `n = 1, 2` cases via Landen monotonicity (`EllipticEval`), obtaining
  `≤ 10 * n + 5` (which implies `≤ 22 * n + 6`).
* The Section 3.2 `n = 1, 2, 3` lower-bound tuples printed in the source fail to vanish at the
  claimed points (`counterexample_sec32_n1`, `counterexample_sec32_n2`, `counterexample_sec32_n3`);
  verified degree-`n` witnesses are constructed via `witness_n1_simple_zero`,
  `witness_n2_simple_zero`, and `witness_n3_two_simple_zeros`.
-/

public section

noncomputable section

open Filter Real Set

namespace Papers.arxiv_2503_09004

section MainTheorem

private lemma abelianIntegral_ne_zero_of_deriv_ne_zero {a : ℕ → ℝ} {n : ℕ} {z₀ : ℝ}
    (hz₀ : z₀ ∈ Ioi (0 : ℝ)) (hd : deriv (abelianIntegral a n) z₀ ≠ 0) :
    ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0 := by
  by_contra hvan
  push Not at hvan
  have hconst : HasDerivAt (abelianIntegral a n) 0 z₀ :=
    (hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioi.mem_nhds hz₀) hvan)
  exact hd hconst.deriv

/-- **Theorem 1.1 (Upper bound)**: if `abelianIntegral a n` is not identically zero on `(0, ∞)` and
`n ≥ 1`, then on every compact energy strip `annulusStrip h₁ h₂` (`0 < h₁ ≤ h₂`) of the period
annulus, for all sufficiently small nonzero `ε`, the sets `P` of periodic orbits and `L` of limit
cycles of system `(1.6)_ε` in `annulusStrip h₁ h₂` are finite and satisfy
`L.ncard ≤ P.ncard ≤ 10 * n + 5` (and `L.ncard ≤ P.ncard ≤ 22 * n + 6`). -/
theorem theorem_1_1_upper_bound (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 10 * n + 5 ∧
        L.ncard ≤ 22 * n + 6 ∧ P.ncard ≤ 22 * n + 6 := by
  obtain ⟨ε₀, hε₀, hbd⟩ := limitCycles_upper_bound a hn hne hh₁ hh₁₂
  refine ⟨ε₀, hε₀, fun ε hε_pos hε ↦ ?_⟩
  obtain ⟨hP, hL, hLP, h10, h22⟩ := hbd ε hε_pos hε
  exact ⟨hP, hL, hLP, h10, hLP.trans h22, h22⟩

/-- Sharp `n ≤ 2` specialization of the Theorem 1.1 upper bound: at most `1` periodic orbit (and
hence at most `1` limit cycle) in `annulusStrip h₁ h₂` for sufficiently small nonzero `ε`. -/
theorem theorem_1_1_upper_bound_le_two (a : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 1 :=
  limitCycles_upper_bound_le_two a hn hne hh₁ hh₁₂

/-- Sharp odd-degree (`n ≥ 3`) specialization of the Theorem 1.1 upper bound: at most `10 * n + 1`
periodic orbits (and hence limit cycles) in `annulusStrip h₁ h₂` for sufficiently small nonzero
`ε`. -/
theorem theorem_1_1_upper_bound_odd (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) (hnOdd : Odd n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁)
    (hh₁₂ : h₁ ≤ h₂) :
    ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
      let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
        (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
      let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
      P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 10 * n + 1 :=
  limitCycles_upper_bound_odd a hn hnOdd hne hh₁ hh₁₂

private lemma lower_bound_deg_le_two (n : ℕ) (hn : n ≤ 2)
    (hw : ∃ a : ℕ → ℝ, a n ≠ 0 ∧ ∃ h₀ ∈ Ioi (0 : ℝ),
      abelianIntegral a n h₀ = 0 ∧ deriv (abelianIntegral a n) h₀ ≠ 0) :
    ∃ a : ℕ → ℝ, a n ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ L.ncard = 1 ∧
          ∃ Γ : Set (ℝ × ℝ), Γ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a n) ε Γ := by
  obtain ⟨a, han, h₀, hh₀, hz₀, hd₀⟩ := hw
  have hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0 :=
    abelianIntegral_ne_zero_of_deriv_ne_zero hh₀ hd₀
  obtain ⟨h₁, h₂, hh₁, hh₁₂, _, ε₁, hε₁, hLC⟩ :=
    exists_limitCycles_of_simple_zeros a n 1 (fun _ ↦ h₀)
      (fun i j hij ↦ absurd hij (by omega)) (fun _ ↦ ⟨hh₀, hz₀, hd₀⟩)
  obtain ⟨ε₂, hε₂, hUP⟩ := limitCycles_upper_bound_le_two a hn hne hh₁ hh₁₂.le
  refine ⟨a, han, h₁, h₂, hh₁, hh₁₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε_pos hε ↦ ?_⟩
  obtain ⟨Γfn, _, hΓfn⟩ := hLC ε hε_pos (hε.trans_le (min_le_left _ _))
  obtain ⟨_, hL_fin, hLP, hP1⟩ := hUP ε hε_pos (hε.trans_le (min_le_right _ _))
  have hΓ₀ := hΓfn 0
  have hpos : 1 ≤ {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧
      Γ ⊆ annulusStrip h₁ h₂}.ncard :=
    (Set.ncard_pos hL_fin).mpr ⟨Γfn 0, hΓ₀.2, hΓ₀.1⟩
  exact ⟨hL_fin, Nat.le_antisymm (hLP.trans hP1) hpos, Γfn 0, hΓ₀⟩

/-- **Theorem 1.1 (Lower bound, `n = 1`)**: there exist perturbation coefficients with `a 1 ≠ 0`
and a compact energy strip `annulusStrip h₁ h₂` such that for all sufficiently small nonzero `ε`,
system `(1.6)_ε` has a unique limit cycle (hence exactly `1` limit cycle) in
`annulusStrip h₁ h₂`. -/
theorem theorem_1_1_lower_bound_n1 :
    ∃ a : ℕ → ℝ, a 1 ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 1) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ L.ncard = 1 ∧
          ∃ Γ : Set (ℝ × ℝ), Γ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 1) ε Γ :=
  lower_bound_deg_le_two 1 (by omega) witness_n1_simple_zero

/-- **Theorem 1.1 (Lower bound, `n = 2`)**: there exist perturbation coefficients with `a 2 ≠ 0`
and a compact energy strip `annulusStrip h₁ h₂` such that for all sufficiently small nonzero `ε`,
system `(1.6)_ε` has a unique limit cycle (hence exactly `1` limit cycle) in
`annulusStrip h₁ h₂`. -/
theorem theorem_1_1_lower_bound_n2 :
    ∃ a : ℕ → ℝ, a 2 ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 2) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ L.ncard = 1 ∧
          ∃ Γ : Set (ℝ × ℝ), Γ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 2) ε Γ :=
  lower_bound_deg_le_two 2 le_rfl witness_n2_simple_zero

/-- **Theorem 1.1 (Lower bound, `n = 3`)**: there exist perturbation coefficients with `a 3 ≠ 0`
and a compact energy strip `annulusStrip h₁ h₂` such that for all sufficiently small nonzero `ε`,
system `(1.6)_ε` has at least `2` disjoint limit cycles in `annulusStrip h₁ h₂`. -/
theorem theorem_1_1_lower_bound_n3 :
    ∃ a : ℕ → ℝ, a 3 ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 3) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ 2 ≤ L.ncard ∧
          ∃ Γ₁ Γ₂ : Set (ℝ × ℝ), Disjoint Γ₁ Γ₂ ∧ Γ₁ ≠ Γ₂ ∧
            Γ₁ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 3) ε Γ₁ ∧
            Γ₂ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 3) ε Γ₂ := by
  obtain ⟨a, ha3, z₁, z₂, hz₁, hz₂, hz₁₂, hIz₁, hd₁, hIz₂, hd₂⟩ := witness_n3_two_simple_zeros
  have hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a 3 h ≠ 0 :=
    abelianIntegral_ne_zero_of_deriv_ne_zero hz₁ hd₁
  let z : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then z₁ else z₂
  have hz_mono : StrictMono z := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have hij' : i < j := hij
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; simpa [z] using hz₁₂
  have hz : ∀ i : Fin 2, 0 < z i ∧ abelianIntegral a 3 (z i) = 0 ∧
      deriv (abelianIntegral a 3) (z i) ≠ 0 := fun ⟨i, hi⟩ ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨hz₁, hIz₁, hd₁⟩
    · have hi1 : i = 1 := by omega
      subst hi1; exact ⟨hz₂, hIz₂, hd₂⟩
  obtain ⟨h₁, h₂, hh₁, hh₁₂, _, ε₁, hε₁, hLC⟩ :=
    exists_limitCycles_of_simple_zeros a 3 2 z hz_mono hz
  obtain ⟨ε₂, hε₂, hUP⟩ := limitCycles_upper_bound a (by omega) hne hh₁ hh₁₂.le
  refine ⟨a, ha3, h₁, h₂, hh₁, hh₁₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε_pos hε ↦ ?_⟩
  obtain ⟨Γfn, hdisj, hΓfn⟩ := hLC ε hε_pos (hε.trans_le (min_le_left _ _))
  obtain ⟨_, hL_fin, _, _, _⟩ := hUP ε hε_pos (hε.trans_le (min_le_right _ _))
  have hΓ₀ := hΓfn 0; have hΓ₁ := hΓfn 1
  have hdisj01 : Disjoint (Γfn 0) (Γfn 1) := hdisj (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨T, γ, _, hrange⟩ := ((isLimitCycle_def _ _ _).mp hΓ₀.2).1
  have hmem0 : γ 0 ∈ Γfn 0 := hrange ▸ Set.mem_range_self 0
  have hne01 : Γfn 0 ≠ Γfn 1 := fun heq ↦
    Set.disjoint_left.mp hdisj01 hmem0 (heq ▸ hmem0)
  have hsub : {Γfn 0, Γfn 1} ⊆
      {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 3) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂} := by
    rintro X (rfl | rfl)
    · exact ⟨hΓ₀.2, hΓ₀.1⟩
    · exact ⟨hΓ₁.2, hΓ₁.1⟩
  have hcard : 2 ≤ {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 3) ε Γ ∧
      Γ ⊆ annulusStrip h₁ h₂}.ncard := by
    rw [← Set.ncard_pair hne01]
    exact Set.ncard_le_ncard hsub hL_fin
  exact ⟨hL_fin, hcard, Γfn 0, Γfn 1, hdisj01, hne01, hΓ₀.1, hΓ₀.2, hΓ₁.1, hΓ₁.2⟩

/-- **Theorem 1.1** (`arXiv:2503.09004`): complete upper bound on periodic orbits and limit cycles
for all `n ≥ 1` (`≤ 10 * n + 5 ≤ 22 * n + 6`) together with lower-bound realizations of `1` limit
cycle for `n = 1, 2` and `2` disjoint limit cycles for `n = 3`. -/
theorem theorem_1_1 :
    (∀ (a : ℕ → ℝ) {n : ℕ}, 1 ≤ n → (∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) →
      ∀ {h₁ h₂ : ℝ}, 0 < h₁ → h₁ ≤ h₂ →
        ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
          let P := {Γ : Set (ℝ × ℝ) | ∃ T γ, IsPlanarPeriodicOrbit (fPoly a n) ε T γ ∧
            (∀ t : ℝ, γ t ∈ annulusStrip h₁ h₂) ∧ Set.range γ = Γ}
          let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a n) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
          P.Finite ∧ L.Finite ∧ L.ncard ≤ P.ncard ∧ P.ncard ≤ 10 * n + 5 ∧
            L.ncard ≤ 22 * n + 6 ∧ P.ncard ≤ 22 * n + 6) ∧
    (∃ a : ℕ → ℝ, a 1 ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 1) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ L.ncard = 1 ∧
          ∃ Γ : Set (ℝ × ℝ), Γ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 1) ε Γ) ∧
    (∃ a : ℕ → ℝ, a 2 ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 2) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ L.ncard = 1 ∧
          ∃ Γ : Set (ℝ × ℝ), Γ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 2) ε Γ) ∧
    (∃ a : ℕ → ℝ, a 3 ≠ 0 ∧ ∃ h₁ h₂ : ℝ, 0 < h₁ ∧ h₁ < h₂ ∧
      ∃ ε₀ > 0, ∀ ε, 0 < |ε| → |ε| < ε₀ →
        let L := {Γ : Set (ℝ × ℝ) | IsLimitCycle (fPoly a 3) ε Γ ∧ Γ ⊆ annulusStrip h₁ h₂}
        L.Finite ∧ 2 ≤ L.ncard ∧
          ∃ Γ₁ Γ₂ : Set (ℝ × ℝ), Disjoint Γ₁ Γ₂ ∧ Γ₁ ≠ Γ₂ ∧
            Γ₁ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 3) ε Γ₁ ∧
            Γ₂ ⊆ annulusStrip h₁ h₂ ∧ IsLimitCycle (fPoly a 3) ε Γ₂) :=
  ⟨fun a _ hn hne _ _ hh₁ hh₁₂ ↦ theorem_1_1_upper_bound a hn hne hh₁ hh₁₂,
    theorem_1_1_lower_bound_n1, theorem_1_1_lower_bound_n2, theorem_1_1_lower_bound_n3⟩

end MainTheorem

end Papers.arxiv_2503_09004
