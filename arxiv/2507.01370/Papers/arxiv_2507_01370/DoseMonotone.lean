module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Norris, "Dose-Escalation Trial
   Protocols that Extend Naturally to Admit Titration", arXiv:2507.01370,
   https://arxiv.org/abs/2507.01370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2507_01370.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dose-Intensity Characterization and Lattice Structure on `Q₀`

This module formalizes Section 3.1 of David C. Norris,
*Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*
(`arXiv:2507.01370`, `escatology.tex`):

1. **Dose intensity and toxicity profile**: upper-tail `doseIntensity`, `toleratedDoseIntensity`
(`U_d`),
   `netDoseIntensity` (`N_d`), and lower-tail `toxicityProfile` (`T_d`), together with the
   explicit characterization `leZero_iff`:
   `q₁ ⪯₀ q₂ ↔ U(q₁) ≤ U(q₂) ∧ T(q₂) ≤ T(q₁)`.
2. **Order embedding `σ` and lattice structure on `Q₀`**: the order-embedding
   `sigmaEmbedding : TallyZero D ↪o (Fin D → ℕ)ᵒᵈ × (Fin D → ℕ)`, the resulting `PartialOrder`
   on `TallyZero D`, and explicit `Lattice (TallyZero D)` operations preserving `σ`.

## Main declarations

- `Papers.arxiv_2507_01370.doseIntensity`,
  `Papers.arxiv_2507_01370.toleratedDoseIntensity`,
  `Papers.arxiv_2507_01370.netDoseIntensity`,
  `Papers.arxiv_2507_01370.toxicityProfile`.
- `Papers.arxiv_2507_01370.leZero_iff`, `Papers.arxiv_2507_01370.sigmaEmbedding`,
  `Papers.arxiv_2507_01370.sigmaHom`, `Papers.arxiv_2507_01370.TallyZero.instPartialOrder`,
  `Papers.arxiv_2507_01370.TallyZero.instLattice`,
  `Papers.arxiv_2507_01370.sigmaEmbedding_map_sup`,
  `Papers.arxiv_2507_01370.sigmaEmbedding_map_inf`,
  `Papers.arxiv_2507_01370.tallyZero_lattice_witness`.

## Source correspondence

- `escatology.tex`:
  - Section 3.1:
    `doseIntensity`, `toleratedDoseIntensity`, `netDoseIntensity`, `toxicityProfile`,
    `leZero_iff`, `sigmaEmbedding`, `TallyZero.instPartialOrder`, `TallyZero.instLattice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_01370

/-! ### 1. Dose Intensity and Toxicity Profile -/

section Profiles

variable {D : ℕ}

/-- Upper-tail dose intensity `C_d = ∑_{j ≥ d} c_j` of a dosewise count vector `c : Fin D → ℕ`. -/
def doseIntensity (c : Fin D → ℕ) (d : Fin D) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ d ≤ j), c j

theorem doseIntensity_def (c : Fin D → ℕ) (d : Fin D) :
    doseIntensity c d = ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ d ≤ j), c j :=
  rfl

/-- `doseIntensity c` is antitone in the dose index `d`. -/
theorem doseIntensity_antitone (c : Fin D → ℕ) : Antitone (doseIntensity c) := by
  intro d₁ d₂ hd
  rw [doseIntensity_def, doseIntensity_def]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hd.trans hj.2⟩

@[simp, grind =]
theorem doseIntensity_zero (d : Fin D) : doseIntensity (0 : Fin D → ℕ) d = 0 := by
  simp [doseIntensity_def]

@[simp, grind =]
theorem doseIntensity_add (c₁ c₂ : Fin D → ℕ) (d : Fin D) :
    doseIntensity (c₁ + c₂) d = doseIntensity c₁ d + doseIntensity c₂ d := by
  simp [doseIntensity_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem doseIntensity_single (j : Fin D) (a : ℕ) (d : Fin D) :
    doseIntensity (Pi.single j a) d = if d ≤ j then a else 0 := by
  classical
  rw [doseIntensity_def]
  by_cases h : d ≤ j
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hmem; exact absurd (by simp [h]) hmem
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_filter] at hk
    have hkj : k ≠ j := fun hEq ↦ h (hEq ▸ hk.2)
    simp [Pi.single_eq_of_ne hkj]

/-- At the highest dose `D - 1`, `doseIntensity c` equals `c (D - 1)`. -/
theorem doseIntensity_last [NeZero D] (c : Fin D → ℕ) :
    doseIntensity c ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ =
      c ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := by
  rw [doseIntensity_def, Finset.sum_eq_single ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩]
  · intro k hk hne
    exfalso
    rw [Finset.mem_filter] at hk
    apply hne; ext
    exact Nat.le_antisymm (Nat.le_pred_of_lt k.2) hk.2
  · intro hmem; exact absurd (by simp) hmem

/-- Recurrence splitting off dose `d` from `doseIntensity c d` when `d.1 + 1 < D`. -/
theorem doseIntensity_eq_add_succ (c : Fin D → ℕ) {d : Fin D} (hd : d.1 + 1 < D) :
    doseIntensity c d = c d + doseIntensity c ⟨d.1 + 1, hd⟩ := by
  classical
  rw [doseIntensity_def, doseIntensity_def]
  let s₁ := Finset.univ.filter (fun j : Fin D ↦ d ≤ j)
  let s₂ := Finset.univ.filter (fun j : Fin D ↦ (⟨d.1 + 1, hd⟩ : Fin D) ≤ j)
  have hdisj : d ∉ s₂ := by simp [s₂, Fin.le_def]
  have hins : s₁ = insert d s₂ := by
    ext j
    simp only [s₁, s₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.le_def]
    omega
  change (∑ j ∈ s₁, c j) = c d + ∑ j ∈ s₂, c j
  rw [hins, Finset.sum_insert hdisj]

/-- Recover `c d` from `doseIntensity c` by differencing. -/
theorem sub_doseIntensity_succ (c : Fin D → ℕ) {d : Fin D} (hd : d.1 + 1 < D) :
    c d = doseIntensity c d - doseIntensity c ⟨d.1 + 1, hd⟩ := by
  rw [doseIntensity_eq_add_succ c hd, Nat.add_sub_cancel]

/-- Equality of dose intensities recovers equality of underlying dosewise counts. -/
theorem eq_of_doseIntensity_eq {c₁ c₂ : Fin D → ℕ}
    (h : doseIntensity c₁ = doseIntensity c₂) : c₁ = c₂ := by
  funext d
  by_cases hd : d.1 + 1 < D
  · rw [sub_doseIntensity_succ c₁ hd, sub_doseIntensity_succ c₂ hd, h]
  · have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
    have hval : d.1 = D - 1 := by omega
    have hlast : d = ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ := Fin.ext hval
    have : NeZero D := ⟨Nat.ne_of_gt hD⟩
    rw [hlast, ← doseIntensity_last c₁, ← doseIntensity_last c₂, h]

/-- Tolerated dose intensity `U_d = ∑_{j ≥ d} u_j` of a dosewise tally vector `q`. -/
def toleratedDoseIntensity (q : Fin D → Tally) (d : Fin D) : ℕ :=
  doseIntensity (fun j ↦ (q j).tolerated) d

theorem toleratedDoseIntensity_def (q : Fin D → Tally) (d : Fin D) :
    toleratedDoseIntensity q d = doseIntensity (fun j ↦ (q j).tolerated) d :=
  rfl

/-- `toleratedDoseIntensity q` is antitone in the dose index `d`. -/
theorem toleratedDoseIntensity_antitone (q : Fin D → Tally) :
    Antitone (toleratedDoseIntensity q) :=
  doseIntensity_antitone (fun j ↦ (q j).tolerated)

@[simp, grind =]
theorem toleratedDoseIntensity_zero (d : Fin D) :
    toleratedDoseIntensity (0 : Fin D → Tally) d = 0 := by
  rw [toleratedDoseIntensity_def]
  have hfun : (fun j : Fin D ↦ ((0 : Fin D → Tally) j).tolerated) = 0 := by funext j; simp
  rw [hfun, doseIntensity_zero]

@[simp, grind =]
theorem toleratedDoseIntensity_add (q₁ q₂ : Fin D → Tally) (d : Fin D) :
    toleratedDoseIntensity (q₁ + q₂) d =
      toleratedDoseIntensity q₁ d + toleratedDoseIntensity q₂ d := by
  have hfun : (fun j ↦ ((q₁ + q₂) j).tolerated) =
      (fun j ↦ (q₁ j).tolerated) + (fun j ↦ (q₂ j).tolerated) := by funext j; simp
  rw [toleratedDoseIntensity_def, toleratedDoseIntensity_def, toleratedDoseIntensity_def,
    hfun, doseIntensity_add]

@[simp, grind =]
theorem toleratedDoseIntensity_singleTally (k : Fin D) (q₀ : Tally) (d : Fin D) :
    toleratedDoseIntensity (singleTally k q₀) d = if d ≤ k then q₀.tolerated else 0 := by
  have hfun : (fun j ↦ (singleTally k q₀ j).tolerated) = Pi.single k q₀.tolerated := by
    funext j; by_cases h : j = k
    · subst h; simp
    · simp [singleTally_apply_ne q₀ h, Pi.single_eq_of_ne h]
  rw [toleratedDoseIntensity_def, hfun, doseIntensity_single]

@[simp, grind =]
theorem toleratedDoseIntensity_pairTally (j k : Fin D) (q₁ q₂ : Tally) (d : Fin D) :
    toleratedDoseIntensity (pairTally j k q₁ q₂) d =
      (if d ≤ j then q₁.tolerated else 0) + (if d ≤ k then q₂.tolerated else 0) := by
  rw [pairTally_def, toleratedDoseIntensity_add, toleratedDoseIntensity_singleTally,
    toleratedDoseIntensity_singleTally]

/-- Recurrence splitting off dose `d` from `toleratedDoseIntensity q d` when `d.1 + 1 < D`. -/
theorem toleratedDoseIntensity_eq_add_succ (q : Fin D → Tally) {d : Fin D} (hd : d.1 + 1 < D) :
    toleratedDoseIntensity q d =
      (q d).tolerated + toleratedDoseIntensity q ⟨d.1 + 1, hd⟩ :=
  doseIntensity_eq_add_succ (fun j ↦ (q j).tolerated) hd

/-- Equality of tolerated dose intensities recovers equality of dosewise tolerated counts. -/
theorem eq_tolerated_of_toleratedDoseIntensity_eq {q₁ q₂ : Fin D → Tally}
    (h : toleratedDoseIntensity q₁ = toleratedDoseIntensity q₂) (d : Fin D) :
    (q₁ d).tolerated = (q₂ d).tolerated :=
  congrFun (eq_of_doseIntensity_eq h) d

/-- Net dose intensity `N_d = ∑_{j ≥ d} n_j` of a dosewise tally vector `q`. -/
def netDoseIntensity (q : Fin D → Tally) (d : Fin D) : ℕ :=
  doseIntensity (fun j ↦ (q j).total) d

theorem netDoseIntensity_def (q : Fin D → Tally) (d : Fin D) :
    netDoseIntensity q d = doseIntensity (fun j ↦ (q j).total) d := rfl

/-- `netDoseIntensity q` is antitone in the dose index `d`. -/
theorem netDoseIntensity_antitone (q : Fin D → Tally) : Antitone (netDoseIntensity q) :=
  doseIntensity_antitone (fun j ↦ (q j).total)

@[simp, grind =]
theorem netDoseIntensity_zero (d : Fin D) : netDoseIntensity (0 : Fin D → Tally) d = 0 := by
  rw [netDoseIntensity_def]
  have hfun : (fun j : Fin D ↦ ((0 : Fin D → Tally) j).total) = 0 := by funext j; simp
  rw [hfun, doseIntensity_zero]

@[simp, grind =]
theorem netDoseIntensity_add (q₁ q₂ : Fin D → Tally) (d : Fin D) :
    netDoseIntensity (q₁ + q₂) d = netDoseIntensity q₁ d + netDoseIntensity q₂ d := by
  have hfun : (fun j ↦ ((q₁ + q₂) j).total) =
      (fun j ↦ (q₁ j).total) + (fun j ↦ (q₂ j).total) := by funext j; simp
  rw [netDoseIntensity_def, netDoseIntensity_def, netDoseIntensity_def, hfun, doseIntensity_add]

@[simp, grind =]
theorem netDoseIntensity_singleTally (k : Fin D) (q₀ : Tally) (d : Fin D) :
    netDoseIntensity (singleTally k q₀) d = if d ≤ k then q₀.total else 0 := by
  have hfun : (fun j ↦ (singleTally k q₀ j).total) = Pi.single k q₀.total := by
    funext j; by_cases h : j = k
    · subst h; simp
    · simp [singleTally_apply_ne q₀ h, Pi.single_eq_of_ne h]
  rw [netDoseIntensity_def, hfun, doseIntensity_single]

/-- Decomposition of net dose intensity into toxicity and tolerated dose intensities. -/
theorem netDoseIntensity_eq_tox_add_tolerated (q : Fin D → Tally) (d : Fin D) :
    netDoseIntensity q d =
      doseIntensity (fun j ↦ (q j).tox) d + toleratedDoseIntensity q d := by
  have hfun : (fun j ↦ (q j).total) =
      (fun j ↦ (q j).tox) + (fun j ↦ (q j).tolerated) := by funext j; simp
  rw [netDoseIntensity_def, toleratedDoseIntensity_def, hfun, doseIntensity_add]

/-- Lower-tail toxicity profile `T_d = ∑_{j ≤ d} t_j` of a dosewise tally vector `q`. -/
def toxicityProfile (q : Fin D → Tally) (d : Fin D) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j ≤ d), (q j).tox

theorem toxicityProfile_def (q : Fin D → Tally) (d : Fin D) :
    toxicityProfile q d = ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j ≤ d), (q j).tox :=
  rfl

/-- `toxicityProfile q` is monotone in the dose index `d`. -/
theorem toxicityProfile_monotone (q : Fin D → Tally) : Monotone (toxicityProfile q) := by
  intro d₁ d₂ hd
  rw [toxicityProfile_def, toxicityProfile_def]
  apply Finset.sum_le_sum_of_subset
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.trans hd⟩

@[simp, grind =]
theorem toxicityProfile_zero (d : Fin D) :
    toxicityProfile (0 : Fin D → Tally) d = 0 := by
  simp [toxicityProfile_def]

@[simp, grind =]
theorem toxicityProfile_add (q₁ q₂ : Fin D → Tally) (d : Fin D) :
    toxicityProfile (q₁ + q₂) d = toxicityProfile q₁ d + toxicityProfile q₂ d := by
  simp [toxicityProfile_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem toxicityProfile_singleTally (k : Fin D) (q₀ : Tally) (d : Fin D) :
    toxicityProfile (singleTally k q₀) d = if k ≤ d then q₀.tox else 0 := by
  classical
  rw [toxicityProfile_def]
  by_cases h : k ≤ d
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [singleTally_apply_ne q₀ hjk]
    · intro hmem; exact absurd (by simp [h]) hmem
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_filter] at hj
    have hjk : j ≠ k := fun hEq ↦ h (hEq ▸ hj.2)
    simp [singleTally_apply_ne q₀ hjk]

@[simp, grind =]
theorem toxicityProfile_pairTally (j k : Fin D) (q₁ q₂ : Tally) (d : Fin D) :
    toxicityProfile (pairTally j k q₁ q₂) d =
      (if j ≤ d then q₁.tox else 0) + (if k ≤ d then q₂.tox else 0) := by
  rw [pairTally_def, toxicityProfile_add, toxicityProfile_singleTally,
    toxicityProfile_singleTally]

/-- At the lowest dose `0`, `toxicityProfile q 0 = (q 0).tox`. -/
theorem toxicityProfile_zero_apply [NeZero D] (q : Fin D → Tally) :
    toxicityProfile q 0 = (q 0).tox := by
  rw [toxicityProfile_def, Finset.sum_eq_single 0]
  · intro j hj hne
    exfalso
    rw [Finset.mem_filter] at hj
    apply hne; ext
    exact Nat.le_zero.mp hj.2
  · intro hmem; exact absurd (by simp) hmem

/-- Recurrence splitting off dose `d` from `toxicityProfile q d` when `0 < d.1`. -/
theorem toxicityProfile_eq_add_pred (q : Fin D → Tally) {d : Fin D} (hd : 0 < d.1) :
    toxicityProfile q d =
      toxicityProfile q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ + (q d).tox := by
  classical
  rw [toxicityProfile_def, toxicityProfile_def]
  let dPrev : Fin D := ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩
  let s₁ := Finset.univ.filter (fun j : Fin D ↦ j ≤ d)
  let s₂ := Finset.univ.filter (fun j : Fin D ↦ j ≤ dPrev)
  have hdisj : d ∉ s₂ := by
    simp only [s₂, dPrev, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  have hins : s₁ = insert d s₂ := by
    ext j
    simp only [s₁, s₂, dPrev, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.le_def]
    omega
  change (∑ j ∈ s₁, (q j).tox) = (∑ j ∈ s₂, (q j).tox) + (q d).tox
  rw [hins, Finset.sum_insert hdisj, Nat.add_comm]

/-- Recover `(q d).tox` from `toxicityProfile q` by differencing. -/
theorem sub_toxicityProfile_pred (q : Fin D → Tally) {d : Fin D} (hd : 0 < d.1) :
    (q d).tox =
      toxicityProfile q d -
        toxicityProfile q ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩ := by
  rw [toxicityProfile_eq_add_pred q hd, Nat.add_sub_cancel_left]

/-- Equality of toxicity profiles recovers equality of dosewise toxicity counts. -/
theorem eq_tox_of_toxicityProfile_eq {q₁ q₂ : Fin D → Tally}
    (h : toxicityProfile q₁ = toxicityProfile q₂) (d : Fin D) :
    (q₁ d).tox = (q₂ d).tox := by
  by_cases hd : 0 < d.1
  · rw [sub_toxicityProfile_pred q₁ hd, sub_toxicityProfile_pred q₂ hd, h]
  · have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) d.2
    have hval : d.1 = 0 := by omega
    have hzero : d = ⟨0, hD⟩ := Fin.ext hval
    have : NeZero D := ⟨Nat.ne_of_gt hD⟩
    have hz : d = 0 := hzero
    rw [hz, ← toxicityProfile_zero_apply q₁, ← toxicityProfile_zero_apply q₂, h]

end Profiles

/-! ### 2. Explicit Characterization `enst0` of `⪯₀` -/

section CharLeZeroHelpers

variable {D : ℕ}

private noncomputable def decTolAt (x : Fin D → Tally) (d : Fin D)
    (h : 1 ≤ (x d).tolerated) : Fin D → Tally :=
  fun j ↦ if j = d then Tally.mk (x d).tox ((x d).total - 1) (by
    have h1 := (x d).tox_le_total; have h2 := (x d).tox_add_tolerated; omega) else x j

private theorem eq_decTolAt_add {x : Fin D → Tally} {d : Fin D} (h : 1 ≤ (x d).tolerated) :
    x = decTolAt x d h + singleTally d Tally.tol := by
  funext j
  by_cases hj : j = d
  · rw [hj]; apply Tally.ext
    · simp [decTolAt]
    · have h1 := (x d).tox_le_total; have h2 := (x d).tox_add_tolerated; simp [decTolAt]; omega
  · simp [decTolAt, hj]

private noncomputable def decToxAt (x : Fin D → Tally) (d : Fin D)
    (h : 1 ≤ (x d).tox) : Fin D → Tally :=
  fun j ↦ if j = d then Tally.mk ((x d).tox - 1) ((x d).total - 1) (by
    have h1 := (x d).tox_le_total; omega) else x j

private theorem eq_decToxAt_add {x : Fin D → Tally} {d : Fin D} (h : 1 ≤ (x d).tox) :
    x = decToxAt x d h + singleTally d Tally.toxOne := by
  funext j
  by_cases hj : j = d
  · rw [hj]; apply Tally.ext
    · simp only [Pi.add_apply, singleTally_apply_same, Tally.add_tox, decToxAt, ↓reduceIte,
        Tally.mk_tox, Tally.toxOne_tox]; omega
    · have h1 := (x d).tox_le_total
      simp only [Pi.add_apply, singleTally_apply_same, Tally.add_total, decToxAt, ↓reduceIte,
        Tally.mk_total, Tally.toxOne_total]; omega
  · simp [decToxAt, hj]

private theorem tolerated_decToxAt {x : Fin D → Tally} {d j : Fin D} (h : 1 ≤ (x d).tox) :
    (decToxAt x d h j).tolerated = (x j).tolerated := by
  by_cases hj : j = d
  · rw [hj]
    have h1 := (x d).tox_le_total
    simp only [decToxAt, ↓reduceIte, Tally.mk_tolerated]
    change ((x d).total - 1) - ((x d).tox - 1) = (x d).total - (x d).tox
    omega
  · simp [decToxAt, hj]

private theorem toxProfile_step_drop {x x' b : Fin D → Tally} {d : Fin D}
    (hxT : toxicityProfile b ≤ toxicityProfile x)
    (hlt : toxicityProfile b d < toxicityProfile x d)
    (hdiff : ∀ e, toxicityProfile x' e + (if e = d then 1 else 0) = toxicityProfile x e) :
    toxicityProfile b ≤ toxicityProfile x' ∧
      (∑ e : Fin D, (toxicityProfile x' e - toxicityProfile b e)) <
        ∑ e : Fin D, (toxicityProfile x e - toxicityProfile b e) := by
  refine ⟨fun e ↦ ?_, ?_⟩
  · have he := hdiff e
    by_cases hed : e = d
    · have hd := hdiff d
      have hid : (if d = d then 1 else 0) = 1 := by simp
      rw [hid] at hd
      rw [hed]
      rw [← hd] at hlt
      exact Nat.lt_succ_iff.mp hlt
    · simp only [hed, ↓reduceIte, add_zero] at he; rw [he]; exact hxT e
  · apply Finset.sum_lt_sum
    · intro e _; have he := hdiff e; omega
    · refine ⟨d, Finset.mem_univ d, ?_⟩
      have hd := hdiff d
      have hid : (if d = d then 1 else 0) = 1 := by simp
      rw [hid] at hd; omega

private theorem exists_min_index {P : Fin D → Prop} (h : ∃ d, P d) :
    ∃ d : Fin D, P d ∧ ∀ d' : Fin D, d' < d → ¬ P d' := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < D, P ⟨k, hk⟩ := by
    rcases h with ⟨d, hd⟩; exact ⟨d.1, d.2, hd⟩
  let k := Nat.find hex
  obtain ⟨hk, hPk⟩ := Nat.find_spec hex
  refine ⟨⟨k, hk⟩, hPk, fun d' hd' hPd' ↦ ?_⟩
  exact Nat.find_min hex hd' ⟨d'.2, hPd'⟩

end CharLeZeroHelpers

section CharLeZero

variable {D : ℕ} [NeZero D]

private theorem leZero_of_stepZero_imp {q₁ q₂ : Fin D → Tally} (h : StepZero D q₁ q₂) :
    toleratedDoseIntensity q₁ ≤ toleratedDoseIntensity q₂ ∧
      toxicityProfile q₂ ≤ toxicityProfile q₁ := by
  cases h with
  | tol₁ => exact ⟨fun d ↦ by simp, fun d ↦ by simp⟩
  | titro b j hj =>
    refine ⟨fun d ↦ ?_, fun d ↦ by simp⟩
    simp only [toleratedDoseIntensity_add, toleratedDoseIntensity_singleTally,
      Tally.tol_tolerated]
    apply Nat.add_le_add_left
    by_cases h1 : d ≤ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
    · have h2 : d ≤ j := h1.trans (Fin.le_def.mpr (Nat.sub_le _ _))
      simp [h1, h2]
    · simp [h1]
  | titrx b j hj =>
    refine ⟨fun d ↦ by simp, fun d ↦ ?_⟩
    simp only [toxicityProfile_add, toxicityProfile_singleTally, Tally.toxOne_tox]
    apply Nat.add_le_add_left
    by_cases h1 : ⟨j.1 + 1, hj⟩ ≤ d
    · have h2 : j ≤ d := (Fin.le_def.mpr (Nat.le_succ _)).trans h1
      simp [h1, h2]
    · simp [h1]
  | det => exact ⟨fun d ↦ by simp, fun d ↦ by simp⟩

private theorem leZero_of_tox_eq_step {a b : Fin D → Tally}
    (htox : ∀ j, (a j).tox = (b j).tox)
    (hU : toleratedDoseIntensity a ≤ toleratedDoseIntensity b) (hne : a ≠ b) :
    ∃ a', StepZero D a a' ∧ (∀ j, (a' j).tox = (b j).tox) ∧
      toleratedDoseIntensity a' ≤ toleratedDoseIntensity b ∧
      (∑ e : Fin D, (toleratedDoseIntensity b e - toleratedDoseIntensity a' e)) <
        ∑ e : Fin D, (toleratedDoseIntensity b e - toleratedDoseIntensity a e) := by
  classical
  have hex : ∃ d : Fin D, toleratedDoseIntensity a d < toleratedDoseIntensity b d := by
    by_contra hnone; push Not at hnone; apply hne; funext j
    refine Tally.ext_tolerated (htox j) (eq_tolerated_of_toleratedDoseIntensity_eq ?_ j)
    funext d; exact Nat.le_antisymm (hU d) (hnone d)
  obtain ⟨d, hlt, hmin⟩ := exists_min_index hex
  rcases Nat.eq_zero_or_pos d.1 with hd0 | hdpos
  · have hdZero : d = 0 := Fin.ext hd0
    rw [hdZero] at hlt
    refine ⟨a + singleTally 0 Tally.tol, StepZero.tol₁ a, fun j ↦ ?_, fun e ↦ ?_, ?_⟩
    · by_cases hj : j = 0
      · rw [hj]; simp [htox 0]
      · simp [hj, htox j]
    · by_cases he : e ≤ 0
      · have he0 : e = 0 := Fin.ext (Nat.le_zero.mp (Fin.le_def.mp he))
        rw [he0]; simpa using Nat.succ_le_of_lt hlt
      · simp [he, hU e]
    · apply Finset.sum_lt_sum
      · intro e _; apply Nat.sub_le_sub_left; simp
      · refine ⟨0, Finset.mem_univ 0, ?_⟩
        have h0 : toleratedDoseIntensity (a + singleTally 0 Tally.tol) 0 =
            toleratedDoseIntensity a 0 + 1 := by simp
        rw [h0]; omega
  · let d' : Fin D := ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩
    have hd'lt : d' < d := Fin.lt_def.mpr (Nat.sub_lt hdpos Nat.one_pos)
    have heq' : toleratedDoseIntensity a d' = toleratedDoseIntensity b d' :=
      Nat.le_antisymm (hU d') (Nat.le_of_not_lt (hmin d' hd'lt))
    have hdSucc : d'.1 + 1 < D := by simp only [d']; omega
    have hdEq : d = ⟨d'.1 + 1, hdSucc⟩ := by ext; simp only [d']; omega
    have htolPos : 1 ≤ (a d').tolerated := by
      have ha' := toleratedDoseIntensity_eq_add_succ a (d := d') hdSucc
      have hb' := toleratedDoseIntensity_eq_add_succ b (d := d') hdSucc
      rw [← hdEq] at ha' hb'; omega
    have hbase := eq_decTolAt_add htolPos
    let base := decTolAt a d' htolPos
    let a' := base + singleTally d Tally.tol
    have hstep : StepZero D a a' := by rw [hbase]; exact StepZero.titro base d hdpos
    have hUdiff : ∀ e, toleratedDoseIntensity a' e =
        if e = d then toleratedDoseIntensity a d + 1 else toleratedDoseIntensity a e := by
      intro e
      have hb1 : ∀ u, toleratedDoseIntensity a u =
          toleratedDoseIntensity base u + if u ≤ d' then 1 else 0 := fun u ↦ by
        calc toleratedDoseIntensity a u
            = toleratedDoseIntensity (base + singleTally d' Tally.tol) u := by rw [hbase]
          _ = toleratedDoseIntensity base u + if u ≤ d' then 1 else 0 := by simp
      have ha1 : ∀ u, toleratedDoseIntensity a' u =
          toleratedDoseIntensity base u + if u ≤ d then 1 else 0 := fun u ↦ by simp [a']
      by_cases hed : e = d
      · rw [hed, ha1 d, hb1 d]
        have hnot : ¬ (d ≤ d') := not_le_of_gt hd'lt
        simp [hnot]
      · rw [ha1 e, hb1 e]
        have hiff : e ≤ d ↔ e ≤ d' := by
          simp only [Fin.le_def, d']; have hene : e.1 ≠ d.1 := fun hEq ↦ hed (Fin.ext hEq); omega
        by_cases hed' : e ≤ d'
        · simp [hed, hed', hiff.mpr hed']
        · simp [hed, hed', mt hiff.mp hed']
    refine ⟨a', hstep, fun j ↦ ?_, fun e ↦ ?_, ?_⟩
    · by_cases hj : j = d'
      · rw [hj]; simp [a', base, decTolAt, singleTally_apply_ne _ (Fin.ne_of_lt hd'lt), htox d']
      · by_cases hjd : j = d
        · rw [hjd]; simp [a', base, decTolAt, Ne.symm (Fin.ne_of_lt hd'lt), htox d]
        · simp [a', base, decTolAt, hj, hjd, htox j]
    · rw [hUdiff e]
      by_cases hed : e = d
      · rw [hed]; simpa using Nat.succ_le_of_lt hlt
      · simp [hed, hU e]
    · apply Finset.sum_lt_sum
      · intro e _; rw [hUdiff e]
        split_ifs with hed
        · rw [hed]; exact Nat.sub_le_sub_left (Nat.le_succ _) _
        · exact le_rfl
      · refine ⟨d, Finset.mem_univ d, ?_⟩; simp only [hUdiff d, ↓reduceIte]; omega

private theorem leZero_of_tox_eq_of_toleratedDoseIntensity_le
    {a b : Fin D → Tally} (htox : ∀ j, (a j).tox = (b j).tox)
    (hU : toleratedDoseIntensity a ≤ toleratedDoseIntensity b) : leZero a b := by
  classical
  have hmain : ∀ n : ℕ, ∀ x : Fin D → Tally,
      (∀ j, (x j).tox = (b j).tox) →
      toleratedDoseIntensity x ≤ toleratedDoseIntensity b →
      (∑ d : Fin D, (toleratedDoseIntensity b d - toleratedDoseIntensity x d)) = n →
      leZero x b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxtox hxU hgap
      by_cases hEq : x = b
      · rw [hEq]; exact leZero_refl b
      · obtain ⟨x', hstep, hx'tox, hx'U, hdrop⟩ := leZero_of_tox_eq_step hxtox hxU hEq
        rw [hgap] at hdrop
        exact leZero_trans (leZero_of_step hstep) (ih _ hdrop x' hx'tox hx'U rfl)
  exact hmain _ a htox hU rfl

private theorem leZero_of_tolerated_eq_step {a b : Fin D → Tally}
    (htol : ∀ j, (a j).tolerated = (b j).tolerated)
    (hT : toxicityProfile b ≤ toxicityProfile a) (hne : a ≠ b) :
    ∃ a', StepZero D a a' ∧ (∀ j, (a' j).tolerated = (b j).tolerated) ∧
      toxicityProfile b ≤ toxicityProfile a' ∧
      (∑ e : Fin D, (toxicityProfile a' e - toxicityProfile b e)) <
        ∑ e : Fin D, (toxicityProfile a e - toxicityProfile b e) := by
  classical
  have hex : ∃ d : Fin D, toxicityProfile b d < toxicityProfile a d := by
    by_contra hnone; push Not at hnone; apply hne; funext j
    refine Tally.ext_tolerated (eq_tox_of_toxicityProfile_eq ?_ j) (htol j)
    funext d; exact Nat.le_antisymm (hnone d) (hT d)
  obtain ⟨d, hlt, hmin⟩ := exists_min_index hex
  have htoxPos : 1 ≤ (a d).tox := by
    rcases Nat.eq_zero_or_pos d.1 with hd0 | hdpos
    · have hdZero : d = 0 := Fin.ext hd0
      rw [hdZero] at hlt ⊢
      rw [toxicityProfile_zero_apply, toxicityProfile_zero_apply] at hlt
      omega
    · let d' : Fin D := ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩
      have hd'lt : d' < d := Fin.lt_def.mpr (Nat.sub_lt hdpos Nat.one_pos)
      have heq' : toxicityProfile b d' = toxicityProfile a d' :=
        Nat.le_antisymm (hT d') (Nat.le_of_not_lt (hmin d' hd'lt))
      have ha' := toxicityProfile_eq_add_pred a hdpos
      have hb' := toxicityProfile_eq_add_pred b hdpos
      change toxicityProfile a d = toxicityProfile a d' + (a d).tox at ha'
      change toxicityProfile b d = toxicityProfile b d' + (b d).tox at hb'
      omega
  have hbase := eq_decToxAt_add htoxPos
  let base := decToxAt a d htoxPos
  by_cases hkNext : d.1 + 1 < D
  · let dNext : Fin D := ⟨d.1 + 1, hkNext⟩
    let a' := base + singleTally dNext Tally.toxOne
    have hstep : StepZero D a a' := by rw [hbase]; exact StepZero.titrx base d hkNext
    have hdiff : ∀ e, toxicityProfile a' e + (if e = d then 1 else 0) = toxicityProfile a e := by
      intro e
      have hb1 : toxicityProfile a e = toxicityProfile base e + if d ≤ e then 1 else 0 := by
        calc toxicityProfile a e
            = toxicityProfile (base + singleTally d Tally.toxOne) e := by rw [hbase]
          _ = toxicityProfile base e + if d ≤ e then 1 else 0 := by simp
      have ha1 : toxicityProfile a' e = toxicityProfile base e + if dNext ≤ e then 1 else 0 := by
        simp [a']
      rw [ha1, hb1]
      by_cases hed : e = d
      · rw [hed]; have hnot : ¬ (dNext ≤ d) := by simp [Fin.le_def, dNext]
        simp [hnot]
      · have hiff : d ≤ e ↔ dNext ≤ e := by
          simp only [Fin.le_def, dNext]; have hene : e.1 ≠ d.1 := fun hEq ↦ hed (Fin.ext hEq); omega
        by_cases hde : d ≤ e
        · simp [hed, hde, hiff.mp hde]
        · simp [hed, hde, mt hiff.mpr hde]
    obtain ⟨ha'T, hdrop⟩ := toxProfile_step_drop hT hlt hdiff
    refine ⟨a', hstep, fun j ↦ ?_, ha'T, hdrop⟩
    rw [← htol j]
    by_cases hjn : j = dNext
    · rw [hjn]
      have hne' : dNext ≠ d := (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self d.1))).symm
      simp [a', base, decToxAt, hne']
    · simp [a', base, singleTally_apply_ne _ hjn, tolerated_decToxAt]
  · have hkLast : d.1 = D - 1 := by omega
    have hdLast : d = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := Fin.ext hkLast
    have hstep : StepZero D a base := by
      rw [hbase]
      convert StepZero.det base using 2
      exact congrArg (fun x ↦ singleTally x Tally.toxOne) hdLast
    have hdiff : ∀ e, toxicityProfile base e + (if e = d then 1 else 0) =
        toxicityProfile a e := by
      intro e
      have hb1 : toxicityProfile a e = toxicityProfile base e + if d ≤ e then 1 else 0 := by
        calc toxicityProfile a e
            = toxicityProfile (base + singleTally d Tally.toxOne) e := by rw [hbase]
          _ = toxicityProfile base e + if d ≤ e then 1 else 0 := by simp
      rw [hb1]
      have hiff : e = d ↔ d ≤ e := by simp only [Fin.ext_iff, Fin.le_def]; omega
      by_cases hed : e = d
      · simp [hed]
      · simp [hed, mt hiff.mpr hed]
    obtain ⟨ha'T, hdrop⟩ := toxProfile_step_drop hT hlt hdiff
    exact ⟨base, hstep, fun j ↦ (tolerated_decToxAt htoxPos).trans (htol j), ha'T, hdrop⟩

private theorem leZero_of_tolerated_eq_of_toxicityProfile_le
    {a b : Fin D → Tally} (htol : ∀ j, (a j).tolerated = (b j).tolerated)
    (hT : toxicityProfile b ≤ toxicityProfile a) : leZero a b := by
  classical
  have hmain : ∀ n : ℕ, ∀ x : Fin D → Tally,
      (∀ j, (x j).tolerated = (b j).tolerated) →
      toxicityProfile b ≤ toxicityProfile x →
      (∑ d : Fin D, (toxicityProfile x d - toxicityProfile b d)) = n →
      leZero x b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxtol hxT hgap
      by_cases hEq : x = b
      · rw [hEq]; exact leZero_refl b
      · obtain ⟨x', hstep, hx'tol, hx'T, hdrop⟩ := leZero_of_tolerated_eq_step hxtol hxT hEq
        rw [hgap] at hdrop
        exact leZero_trans (leZero_of_step hstep) (ih _ hdrop x' hx'tol hx'T rfl)
  exact hmain _ a htol hT rfl

/-- Explicit characterization of `⪯₀`: `q₁ ⪯₀ q₂` if and only if
`toleratedDoseIntensity q₁ ≤ toleratedDoseIntensity q₂` and
`toxicityProfile q₂ ≤ toxicityProfile q₁`. -/
theorem leZero_iff {q₁ q₂ : Fin D → Tally} :
    leZero q₁ q₂ ↔
      toleratedDoseIntensity q₁ ≤ toleratedDoseIntensity q₂ ∧
        toxicityProfile q₂ ≤ toxicityProfile q₁ := by
  constructor
  · intro h
    rw [leZero_def] at h
    induction h with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | tail _ hstep ih =>
      have hs := leZero_of_stepZero_imp hstep
      exact ⟨ih.1.trans hs.1, hs.2.trans ih.2⟩
  · rintro ⟨hU, hT⟩
    let qMid : Fin D → Tally := fun j ↦
      Tally.mk (q₁ j).tox ((q₁ j).tox + (q₂ j).tolerated) (Nat.le_add_right _ _)
    have h1 : leZero q₁ qMid := by
      apply leZero_of_tox_eq_of_toleratedDoseIntensity_le
      · intro j; simp [qMid]
      · intro d
        have hfun : (fun j ↦ (qMid j).tolerated) = (fun j ↦ (q₂ j).tolerated) := by
          funext j; simp [qMid]
        change doseIntensity (fun j ↦ (q₁ j).tolerated) d ≤
          doseIntensity (fun j ↦ (qMid j).tolerated) d
        rw [hfun]
        exact hU d
    have h2 : leZero qMid q₂ := by
      apply leZero_of_tolerated_eq_of_toxicityProfile_le
      · intro j; simp [qMid]
      · intro d
        have hEq : toxicityProfile qMid d = toxicityProfile q₁ d := by
          simp [toxicityProfile_def, qMid]
        rw [hEq]
        exact hT d
    exact leZero_trans h1 h2

end CharLeZero

/-! ### 3. Order Embedding `σ`, Partial Order, and Lattice Structure on `Q₀` -/

section LatticeZero

variable (D : ℕ) [NeZero D]

/-- Order-embedding `σ : Q₀ ↪o (ℕ^D)ᵒᵈ × ℕ^D` sending `q` to `(toDual (T q), U q)`. -/
def sigmaEmbedding : TallyZero D ↪o (Fin D → ℕ)ᵒᵈ × (Fin D → ℕ) where
  toFun q := (OrderDual.toDual (toxicityProfile q.toFun), toleratedDoseIntensity q.toFun)
  inj' q₁ q₂ h := by
    have hT : toxicityProfile q₁.toFun = toxicityProfile q₂.toFun :=
      congrArg (OrderDual.ofDual ∘ Prod.fst) h
    have hU : toleratedDoseIntensity q₁.toFun = toleratedDoseIntensity q₂.toFun :=
      congrArg Prod.snd h
    exact TallyZero.ext_apply fun j ↦
      Tally.ext_tolerated (eq_tox_of_toxicityProfile_eq hT j)
        (eq_tolerated_of_toleratedDoseIntensity_eq hU j)
  map_rel_iff' {q₁ q₂} := by
    change (OrderDual.toDual (toxicityProfile q₁.toFun), toleratedDoseIntensity q₁.toFun) ≤
      (OrderDual.toDual (toxicityProfile q₂.toFun), toleratedDoseIntensity q₂.toFun) ↔ q₁ ≤ q₂
    simp only [Prod.mk_le_mk, OrderDual.toDual_le_toDual]
    rw [TallyZero.le_iff_leZero, leZero_iff, and_comm]

@[simp, grind =]
theorem sigmaEmbedding_apply (q : TallyZero D) :
    sigmaEmbedding D q =
      (OrderDual.toDual (toxicityProfile q.toFun), toleratedDoseIntensity q.toFun) :=
  rfl

/-- Ordered additive monoid homomorphism `σ : Q₀ →+o (ℕ^D)ᵒᵈ × ℕ^D`. -/
def sigmaHom : TallyZero D →+o (Fin D → ℕ)ᵒᵈ × (Fin D → ℕ) where
  toFun q := sigmaEmbedding D q
  map_zero' := by ext d <;> simp
  map_add' q₁ q₂ := by ext d <;> simp
  monotone' _ _ h := (sigmaEmbedding D).monotone h

/-- `Q₀ = (TallyZero D, ⪯₀)` is a partial order. -/
instance TallyZero.instPartialOrder : PartialOrder (TallyZero D) :=
  { TallyZero.instPreorder D with
    le_antisymm := fun _ _ h₁₂ h₂₁ ↦
      (sigmaEmbedding D).injective
        (le_antisymm ((sigmaEmbedding D).monotone h₁₂) ((sigmaEmbedding D).monotone h₂₁)) }

end LatticeZero

section Reconstruction

variable {D : ℕ}

/-- Reconstruct toxicity counts `t_d` from a toxicity profile `T` via `t_0 = T_0` and
`t_d = T_d - T_{d-1}`. -/
def fromToxicityProfile (T : Fin D → ℕ) (d : Fin D) : ℕ :=
  if 0 < d.1 then
    T d - T ⟨d.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.2⟩
  else
    T d

/-- Reconstruct tolerated counts `u_d` from a dose intensity `U` via `u_{D-1} = U_{D-1}` and
`u_d = U_d - U_{d+1}`. -/
def fromDoseIntensity (U : Fin D → ℕ) (d : Fin D) : ℕ :=
  if h : d.1 + 1 < D then
    U d - U ⟨d.1 + 1, h⟩
  else
    U d

private theorem sum_fromToxicityProfile_aux (T : Fin D → ℕ) (hT : Monotone T) :
    ∀ k : ℕ, ∀ hk : k < D,
      (∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j ≤ ⟨k, hk⟩), fromToxicityProfile T j) =
        T ⟨k, hk⟩ := by
  classical
  intro k
  induction k with
  | zero =>
    intro hk
    have hsub : Finset.univ.filter (fun j : Fin D ↦ j ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    rw [hsub, Finset.sum_singleton]
    simp [fromToxicityProfile]
  | succ k ih =>
    intro hk
    let d : Fin D := ⟨k + 1, hk⟩
    let dPrev : Fin D := ⟨k, Nat.lt_of_succ_lt hk⟩
    let s₁ := Finset.univ.filter (fun j : Fin D ↦ j ≤ d)
    let s₂ := Finset.univ.filter (fun j : Fin D ↦ j ≤ dPrev)
    have hdisj : d ∉ s₂ := by simp [s₂, d, dPrev, Fin.le_def]
    have hins : s₁ = insert d s₂ := by
      ext j
      simp only [s₁, s₂, d, dPrev, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.ext_iff, Fin.le_def]
      omega
    have hprev : T dPrev ≤ T d := hT (by simp [Fin.le_def, d, dPrev])
    have ih' : (∑ j ∈ s₂, fromToxicityProfile T j) = T dPrev := ih (Nat.lt_of_succ_lt hk)
    change (∑ j ∈ s₁, fromToxicityProfile T j) = T d
    rw [hins, Finset.sum_insert hdisj, ih']
    have hfrom : fromToxicityProfile T d = T d - T dPrev := by
      simp [fromToxicityProfile, d, dPrev]
    rw [hfrom]
    omega

private theorem doseIntensity_fromDoseIntensity_aux (U : Fin D → ℕ) (hU : Antitone U) :
    ∀ gap k : ℕ, D - 1 - k = gap → ∀ hk : k < D,
      doseIntensity (fromDoseIntensity U) ⟨k, hk⟩ = U ⟨k, hk⟩ := by
  intro gap
  induction gap with
  | zero =>
    intro k hgap hk
    have hkLast : k = D - 1 := by omega
    have : NeZero D := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)⟩
    have hEq : (⟨k, hk⟩ : Fin D) = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ :=
      Fin.ext hkLast
    rw [hEq, doseIntensity_last, fromDoseIntensity]
    split_ifs with h
    · dsimp only at h; omega
    · rfl
  | succ gap ih =>
    intro k hgap hk
    have hkSucc : k + 1 < D := by omega
    let d : Fin D := ⟨k, hk⟩
    let dNext : Fin D := ⟨k + 1, hkSucc⟩
    have hrec := doseIntensity_eq_add_succ (fromDoseIntensity U) (d := d) hkSucc
    have ih' := ih (k + 1) (by omega) hkSucc
    have hle : U dNext ≤ U d := hU (by simp [Fin.le_def, d, dNext])
    have hfrom : fromDoseIntensity U d = U d - U dNext := by
      simp [fromDoseIntensity, d, dNext, hkSucc]
    change doseIntensity (fromDoseIntensity U) d = U d
    change doseIntensity (fromDoseIntensity U) dNext = U dNext at ih'
    rw [hrec, ih', hfrom]
    omega

/-- Reconstruct a `TallyZero D` element from candidate toxicity profile `T` and tolerated
intensity `U`. -/
def TallyZero.ofProfileIntensity (T U : Fin D → ℕ) : TallyZero D :=
  ⟨fun d ↦ Tally.mk (fromToxicityProfile T d)
    (fromToxicityProfile T d + fromDoseIntensity U d) (Nat.le_add_right _ _)⟩

/-- Reconstructing from a monotone `T` recovers `toxicityProfile = T`. -/
theorem toxicityProfile_ofProfileIntensity {T U : Fin D → ℕ} (hT : Monotone T) :
    toxicityProfile (TallyZero.ofProfileIntensity T U).toFun = T := by
  funext d
  simp only [toxicityProfile_def, TallyZero.ofProfileIntensity, TallyZero.mk_toFun]
  exact sum_fromToxicityProfile_aux T hT d.1 d.2

/-- Reconstructing from an antitone `U` recovers `toleratedDoseIntensity = U`. -/
theorem toleratedDoseIntensity_ofProfileIntensity {T U : Fin D → ℕ} (hU : Antitone U) :
    toleratedDoseIntensity (TallyZero.ofProfileIntensity T U).toFun = U := by
  funext d
  simp only [toleratedDoseIntensity_def, TallyZero.ofProfileIntensity, TallyZero.mk_toFun,
    Tally.mk_tolerated, Nat.add_sub_cancel_left]
  exact doseIntensity_fromDoseIntensity_aux U hU (D - 1 - d.1) d.1 rfl d.2

end Reconstruction

section LatticeInstance

variable (D : ℕ) [NeZero D]

private theorem sigmaEmbedding_ofProfileIntensity {T U : Fin D → ℕ}
    (hT : Monotone T) (hU : Antitone U) :
    sigmaEmbedding D (TallyZero.ofProfileIntensity T U) = (OrderDual.toDual T, U) := by
  rw [sigmaEmbedding_apply, toxicityProfile_ofProfileIntensity hT,
    toleratedDoseIntensity_ofProfileIntensity hU]

private theorem sigmaEmbedding_sup_aux (q₁ q₂ : TallyZero D) :
    sigmaEmbedding D (TallyZero.ofProfileIntensity
        (toxicityProfile q₁.toFun ⊓ toxicityProfile q₂.toFun)
        (toleratedDoseIntensity q₁.toFun ⊔ toleratedDoseIntensity q₂.toFun)) =
      sigmaEmbedding D q₁ ⊔ sigmaEmbedding D q₂ :=
  sigmaEmbedding_ofProfileIntensity D
    ((toxicityProfile_monotone q₁.toFun).inf (toxicityProfile_monotone q₂.toFun))
    ((toleratedDoseIntensity_antitone q₁.toFun).sup (toleratedDoseIntensity_antitone q₂.toFun))

private theorem sigmaEmbedding_inf_aux (q₁ q₂ : TallyZero D) :
    sigmaEmbedding D (TallyZero.ofProfileIntensity
        (toxicityProfile q₁.toFun ⊔ toxicityProfile q₂.toFun)
        (toleratedDoseIntensity q₁.toFun ⊓ toleratedDoseIntensity q₂.toFun)) =
      sigmaEmbedding D q₁ ⊓ sigmaEmbedding D q₂ :=
  sigmaEmbedding_ofProfileIntensity D
    ((toxicityProfile_monotone q₁.toFun).sup (toxicityProfile_monotone q₂.toFun))
    ((toleratedDoseIntensity_antitone q₁.toFun).inf (toleratedDoseIntensity_antitone q₂.toFun))

/-- Lattice structure on `Q₀ = (TallyZero D, ⪯₀)`, induced by pointwise lattice operations
in `(ℕ^D)ᵒᵈ × ℕ^D` under the embedding `σ`. -/
instance TallyZero.instLattice : Lattice (TallyZero D) :=
  { TallyZero.instPartialOrder D with
    sup := fun q₁ q₂ ↦ TallyZero.ofProfileIntensity
      (toxicityProfile q₁.toFun ⊓ toxicityProfile q₂.toFun)
      (toleratedDoseIntensity q₁.toFun ⊔ toleratedDoseIntensity q₂.toFun)
    inf := fun q₁ q₂ ↦ TallyZero.ofProfileIntensity
      (toxicityProfile q₁.toFun ⊔ toxicityProfile q₂.toFun)
      (toleratedDoseIntensity q₁.toFun ⊓ toleratedDoseIntensity q₂.toFun)
    le_sup_left := fun q₁ q₂ ↦ by
      rw [← (sigmaEmbedding D).le_iff_le, sigmaEmbedding_sup_aux D q₁ q₂]; exact le_sup_left
    le_sup_right := fun q₁ q₂ ↦ by
      rw [← (sigmaEmbedding D).le_iff_le, sigmaEmbedding_sup_aux D q₁ q₂]; exact le_sup_right
    sup_le := fun q₁ q₂ q₃ h₁ h₂ ↦ by
      rw [← (sigmaEmbedding D).le_iff_le] at h₁ h₂ ⊢
      rw [sigmaEmbedding_sup_aux D q₁ q₂]; exact sup_le h₁ h₂
    inf_le_left := fun q₁ q₂ ↦ by
      rw [← (sigmaEmbedding D).le_iff_le, sigmaEmbedding_inf_aux D q₁ q₂]; exact inf_le_left
    inf_le_right := fun q₁ q₂ ↦ by
      rw [← (sigmaEmbedding D).le_iff_le, sigmaEmbedding_inf_aux D q₁ q₂]; exact inf_le_right
    le_inf := fun q₁ q₂ q₃ h₁ h₂ ↦ by
      rw [← (sigmaEmbedding D).le_iff_le] at h₁ h₂ ⊢
      rw [sigmaEmbedding_inf_aux D q₂ q₃]; exact le_inf h₁ h₂ }

/-- `sigmaEmbedding D` preserves binary joins (`⊔`). -/
theorem sigmaEmbedding_map_sup (q₁ q₂ : TallyZero D) :
    sigmaEmbedding D (q₁ ⊔ q₂) = sigmaEmbedding D q₁ ⊔ sigmaEmbedding D q₂ :=
  sigmaEmbedding_sup_aux D q₁ q₂

/-- `sigmaEmbedding D` preserves binary meets (`⊓`). -/
theorem sigmaEmbedding_map_inf (q₁ q₂ : TallyZero D) :
    sigmaEmbedding D (q₁ ⊓ q₂) = sigmaEmbedding D q₁ ⊓ sigmaEmbedding D q₂ :=
  sigmaEmbedding_inf_aux D q₁ q₂

end LatticeInstance

section LatticeWitness

/-- Positive witness of a nontrivial join and meet in the lattice `TallyZero 2`. -/
theorem tallyZero_lattice_witness :
    (⟨singleTally (0 : Fin 2) Tally.tol⟩ : TallyZero 2) ⊔
        ⟨singleTally (1 : Fin 2) Tally.toxOne⟩ ≤
      ⟨singleTally (0 : Fin 2) Tally.tol⟩ ⊔ 0 := by
  apply sup_le le_sup_left
  refine le_trans ?_ le_sup_right
  rw [TallyZero.le_iff_leZero, leZero_iff]
  exact ⟨fun d ↦ by simp, fun d ↦ by fin_cases d <;> simp⟩


end LatticeWitness

end Papers.arxiv_2507_01370
