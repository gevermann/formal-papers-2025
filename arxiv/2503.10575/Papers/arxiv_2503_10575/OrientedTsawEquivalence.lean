module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brune Massoulié, Clément Erignoux, Cristina
   Toninelli, Werner Krauth, "Velocity trapping in the lifted TASEP and the true self-avoiding
   random walk", arXiv:2503.10575 (v1), https://arxiv.org/abs/2503.10575v1, DOI:
   https://doi.org/10.1103/mqdr-x95j. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10575.TsawCorrespondence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oriented `TSAW(d)` and Step-Initialized `VLT` Markov Equivalence

Formalization of the Tóth–Vetó (2008) zero-temperature oriented true self-avoiding random walk
`TSAW(d)` started from all-zero directional local times and its exact Markov equivalence with the
full-line nearest-neighbor lifted TASEP `TSAW(e)` started from a step initial configuration
(`HydroPhys.tex` lines 490–505 and Fig. 2(d)–(e) in `TSARW_mapping_a_b.png`):

1. **Tóth–Vetó (2008) oriented `TSAW(d)`**:
   `OrientedTsawConfig`, `IsValidOrientedTsaw`, `orientedTsawStepProb`, `orientedTsawZeroInit`,
   `orientedTsawZeroInit_isValid`, `isValidOrientedTsaw_stepLeft`, `isValidOrientedTsaw_stepRight`.
2. **Active-bond quotient `fullLineNNNorm` on full-line `VLT`**:
   `fullLineNNNorm`, `fullLineNNNormStepProb`, `fullLineNNStepProb_congr_norm`, and
   `fullLineNNStepProb_pushforward_norm` showing `fullLineNNNormStepProb` is the exact pushforward
   of `fullLineNNStepProb (1 / 2)` onto canonical active-bond representatives.
3. **Exact Markov equivalence (`TSAW(d)` ↦ `TSAW(e)`)**:
   `orientedToVLT`, `orientedToVLT_zeroInit` (`orientedTsawZeroInit` ↦ `fullLineStepInitConfig`),
   `orientedToVLT_stepLeft_of_eq`, `orientedToVLT_stepRight_of_eq`, `orientedToVLT_stepLeft_of_lt`,
   and `orientedTsaw_equiv_stepVLT`.

## Source correspondence

* `HydroPhys.tex` lines 490–505, Fig. 2(d)–(e): `OrientedTsawConfig`, `IsValidOrientedTsaw`,
  `orientedTsawStepProb`, `orientedToVLT`, `orientedTsawZeroInit`, `fullLineStepInitConfig`,
  `orientedToVLT_zeroInit`, `isValidOrientedTsaw_stepLeft`, `isValidOrientedTsaw_stepRight`,
  `fullLineNNNorm`, `fullLineNNNormStepProb`, `fullLineNNStepProb_pushforward_norm`,
  `orientedTsaw_equiv_stepVLT`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_10575

/-! ### 1. Tóth–Vetó (2008) Oriented `TSAW(d)` and Step-Initialized `VLT` (Fig. 2(d)–(e)) -/

section OrientedTsawEquivalence

/-- Configuration of the Tóth–Vetó (2008) zero-temperature oriented `TSAW(d)` (`HydroPhys.tex`
lines 490–505, Fig. 2(d)): walker site `walker : ℤ` and outgoing directional edge local times
`leftTime x` (edge `x → x - 1`) and `rightTime x` (edge `x → x + 1`). -/
structure OrientedTsawConfig where
  /-- Current walker site on `ℤ`. -/
  walker : ℤ
  /-- Number of jumps along directed edge `x → x - 1`. -/
  leftTime : ℤ → ℕ
  /-- Number of jumps along directed edge `x → x + 1`. -/
  rightTime : ℤ → ℕ

/-- Extensionality for `OrientedTsawConfig`. -/
@[ext] theorem OrientedTsawConfig.ext {s₁ s₂ : OrientedTsawConfig}
    (hw : s₁.walker = s₂.walker) (hl : s₁.leftTime = s₂.leftTime)
    (hr : s₁.rightTime = s₂.rightTime) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hw; cases hl; cases hr; rfl

/-- Left-jump outcome in oriented `TSAW(d)`: walker moves to `s.walker - 1` and increments
`leftTime s.walker` by `1`. -/
def orientedTsawStepLeft (s : OrientedTsawConfig) : OrientedTsawConfig where
  walker := s.walker - 1
  leftTime x := if x = s.walker then s.leftTime x + 1 else s.leftTime x
  rightTime := s.rightTime

/-- Right-jump outcome in oriented `TSAW(d)`: walker moves to `s.walker + 1` and increments
`rightTime s.walker` by `1`. -/
def orientedTsawStepRight (s : OrientedTsawConfig) : OrientedTsawConfig where
  walker := s.walker + 1
  leftTime := s.leftTime
  rightTime x := if x = s.walker then s.rightTime x + 1 else s.rightTime x

/-- One-step transition probability `K_ori(s, s')` of zero-temperature oriented `TSAW(d)`
(`HydroPhys.tex` lines 493–494): compare outgoing local times `leftTime walker` and
`rightTime walker`, jumping across the smaller one (or each with probability `1 / 2` on ties). -/
noncomputable def orientedTsawStepProb (s s' : OrientedTsawConfig) : ℝ :=
  if s.leftTime s.walker < s.rightTime s.walker then
    indicatorEq s' (orientedTsawStepLeft s) 1
  else if s.rightTime s.walker < s.leftTime s.walker then
    indicatorEq s' (orientedTsawStepRight s) 1
  else
    indicatorEq s' (orientedTsawStepLeft s) (1 / 2 : ℝ) +
      indicatorEq s' (orientedTsawStepRight s) (1 / 2 : ℝ)

/-- Reachability invariant for oriented `TSAW(d)` started from all-zero directional local times:
sites `y < walker` satisfy `leftTime y ≤ rightTime y ≤ leftTime y + 1`, sites `y > walker` satisfy
`rightTime y ≤ leftTime y ≤ rightTime y + 1`, and at `walker` both differences are at most `1`. -/
def IsValidOrientedTsaw (s : OrientedTsawConfig) : Prop :=
  (∀ y < s.walker, s.leftTime y ≤ s.rightTime y ∧ s.rightTime y ≤ s.leftTime y + 1) ∧
    (∀ y, s.walker < y → s.rightTime y ≤ s.leftTime y ∧ s.leftTime y ≤ s.rightTime y + 1) ∧
    (s.rightTime s.walker ≤ s.leftTime s.walker + 1 ∧
      s.leftTime s.walker ≤ s.rightTime s.walker + 1)

/-- All-zero initial configuration of oriented `TSAW(d)` at `walker = 0` (`HydroPhys.tex` line
494, Fig. 2(d) at `t = 0`). -/
def orientedTsawZeroInit : OrientedTsawConfig where
  walker := 0
  leftTime _ := 0
  rightTime _ := 0

/-- Step initial configuration of the full-line nearest-neighbor lifted TASEP (`occ x = true` iff
`x ≤ 0`, pointer at `0`, Fig. 2(e) at `t = 0`). -/
def fullLineStepInitConfig : FullLineNNConfig where
  occ x := decide (x ≤ 0)
  ptr := 0

/-- `orientedTsawZeroInit` satisfies `IsValidOrientedTsaw`. -/
theorem orientedTsawZeroInit_isValid : IsValidOrientedTsaw orientedTsawZeroInit := by
  refine ⟨fun y _ ↦ by simp [orientedTsawZeroInit], fun y _ ↦ by simp [orientedTsawZeroInit], ?_⟩
  simp [orientedTsawZeroInit]

/-- Mapping from oriented `TSAW(d)` configurations to full-line nearest-neighbor lifted TASEP
configurations (`TSAW(e)`). -/
def orientedToVLT (s : OrientedTsawConfig) : FullLineNNConfig where
  occ y :=
    if y ≤ s.walker then decide (s.rightTime y ≤ s.leftTime y)
    else decide (s.rightTime (y - 1) < s.leftTime (y - 1))
  ptr := if decide (s.rightTime s.walker ≤ s.leftTime s.walker) then s.walker else s.walker + 1

/-- Started from all-zero local times (`orientedTsawZeroInit`), `orientedToVLT` yields the exact
step initial configuration `fullLineStepInitConfig` (Fig. 2(d)–(e) at `t = 0`). -/
theorem orientedToVLT_zeroInit : orientedToVLT orientedTsawZeroInit = fullLineStepInitConfig := by
  ext y
  · simp only [orientedToVLT, orientedTsawZeroInit, fullLineStepInitConfig]
    split_ifs <;> simp
  · simp [orientedToVLT, orientedTsawZeroInit, fullLineStepInitConfig]

/-- Left step of oriented `TSAW(d)` preserves `IsValidOrientedTsaw` whenever
`leftTime walker ≤ rightTime walker`. -/
theorem isValidOrientedTsaw_stepLeft {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (hle : s.leftTime s.walker ≤ s.rightTime s.walker) :
    IsValidOrientedTsaw (orientedTsawStepLeft s) := by
  rcases hs with ⟨hL, hR, _hW⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · simp only [orientedTsawStepLeft] at hy ⊢
    have hne : y ≠ s.walker := by omega
    simp only [hne, ↓reduceIte]
    exact hL y (by omega)
  · simp only [orientedTsawStepLeft] at hy ⊢
    by_cases hyw : y = s.walker
    · subst hyw; simp; omega
    · simp only [hyw, ↓reduceIte]
      exact hR y (by omega)
  · simp only [orientedTsawStepLeft]
    have hne : s.walker - 1 ≠ s.walker := by omega
    simp only [hne, ↓reduceIte]
    have h := hL (s.walker - 1) (by omega)
    omega

/-- Right step of oriented `TSAW(d)` preserves `IsValidOrientedTsaw` whenever
`rightTime walker ≤ leftTime walker`. -/
theorem isValidOrientedTsaw_stepRight {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (hle : s.rightTime s.walker ≤ s.leftTime s.walker) :
    IsValidOrientedTsaw (orientedTsawStepRight s) := by
  rcases hs with ⟨hL, hR, _hW⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · simp only [orientedTsawStepRight] at hy ⊢
    by_cases hyw : y = s.walker
    · subst hyw; simp; omega
    · simp only [hyw, ↓reduceIte]
      exact hL y (by omega)
  · simp only [orientedTsawStepRight] at hy ⊢
    have hne : y ≠ s.walker := by omega
    simp only [hne, ↓reduceIte]
    exact hR y (by omega)
  · simp only [orientedTsawStepRight]
    have hne : s.walker + 1 ≠ s.walker := by omega
    simp only [hne, ↓reduceIte]
    have h := hR (s.walker + 1) (by omega)
    omega

/-- Canonical active-bond representative on `FullLineNNConfig`: identifies `• ←◦` (`occ ptr =
false`, `occ (ptr - 1) = true`) with `→• ◦` (`ptr' = ptr - 1`) on the same active bond, which
have the identical `α = 1 / 2` transition kernel by Eq. (10). -/
def fullLineNNNorm (c : FullLineNNConfig) : FullLineNNConfig :=
  if c.occ c.ptr = false ∧ c.occ (c.ptr - 1) = true then ⟨c.occ, c.ptr - 1⟩ else c

/-- Active-bond-normalized one-step transition probability of the full-line nearest-neighbor
lifted TASEP at `α = 1 / 2`. -/
noncomputable def fullLineNNNormStepProb (c c' : FullLineNNConfig) : ℝ :=
  if c.occ c.ptr = true then
    if c.occ (c.ptr + 1) = true then
      indicatorEq (fullLineNNNorm (fullLineNNMovePtr c (c.ptr + 1))) c' 1
    else
      indicatorEq (fullLineNNNorm (fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr)) c' (1 / 2 : ℝ) +
        indicatorEq (fullLineNNNorm (fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1))) c'
          (1 / 2 : ℝ)
  else
    if c.occ (c.ptr - 1) = false then
      indicatorEq (fullLineNNNorm (fullLineNNMovePtr c (c.ptr - 1))) c' 1
    else
      indicatorEq (fullLineNNNorm (fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1))) c'
          (1 / 2 : ℝ) +
        indicatorEq (fullLineNNNorm (fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr)) c' (1 / 2 : ℝ)

lemma fullLineNNNormStepProb_def (c c' : FullLineNNConfig) :
    fullLineNNNormStepProb c c' =
      if c.occ c.ptr = true then
        if c.occ (c.ptr + 1) = true then
          indicatorEq (fullLineNNNorm (fullLineNNMovePtr c (c.ptr + 1))) c' 1
        else
          indicatorEq (fullLineNNNorm (fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr)) c' (1 / 2 : ℝ) +
            indicatorEq (fullLineNNNorm (fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1))) c'
              (1 / 2 : ℝ)
      else
        if c.occ (c.ptr - 1) = false then
          indicatorEq (fullLineNNNorm (fullLineNNMovePtr c (c.ptr - 1))) c' 1
        else
          indicatorEq (fullLineNNNorm (fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1))) c'
              (1 / 2 : ℝ) +
            indicatorEq (fullLineNNNorm (fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr)) c'
              (1 / 2 : ℝ) := by
  rfl

/-- Active-bond equivalence `fullLineNNNorm c₁ = fullLineNNNorm c₂` preserves the `α = 1 / 2`
one-step transition probabilities `fullLineNNStepProb (1 / 2)` (Eq. (10)). -/
theorem fullLineNNStepProb_congr_norm {c₁ c₂ : FullLineNNConfig}
    (h : fullLineNNNorm c₁ = fullLineNNNorm c₂) (c' : FullLineNNConfig) :
    fullLineNNStepProb (1 / 2) c₁ c' = fullLineNNStepProb (1 / 2) c₂ c' := by
  classical
  have hnorm (c : FullLineNNConfig) :
      fullLineNNStepProb (1 / 2) (fullLineNNNorm c) c' = fullLineNNStepProb (1 / 2) c c' := by
    dsimp only [fullLineNNNorm]
    split_ifs with hp
    · rcases hp with ⟨hp0, hpm1⟩
      rw [fullLineNNStepProb_eq_ten_right (1 / 2) hpm1 (by simpa [sub_add_cancel] using hp0),
        fullLineNNStepProb_eq_ten_left (1 / 2) hp0 hpm1]
      simp only [sub_add_cancel]
      have hs1 :
          fullLineNNSwap { occ := c.occ, ptr := c.ptr - 1 } (c.ptr - 1) c.ptr (c.ptr - 1) =
            fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1) := by
        ext x <;> simp [fullLineNNSwap_occ_apply]
      have hs2 :
          fullLineNNSwap { occ := c.occ, ptr := c.ptr - 1 } (c.ptr - 1) c.ptr c.ptr =
            fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr := by
        ext x <;> simp [fullLineNNSwap_occ_apply]
      rw [hs1, hs2]
    · rfl
  rw [← hnorm c₁, h, hnorm c₂]

private lemma fullLineNNNorm_occ (c : FullLineNNConfig) :
    (fullLineNNNorm c).occ = c.occ := by
  dsimp only [fullLineNNNorm]
  split_ifs <;> rfl

private lemma fullLineNNNorm_eq_iff (d c' : FullLineNNConfig) (hc' : fullLineNNNorm c' = c') :
    fullLineNNNorm d = c' ↔
      d = c' ∨ (c'.occ c'.ptr = true ∧ c'.occ (c'.ptr + 1) = false ∧
        d = fullLineNNMovePtr c' (c'.ptr + 1)) := by
  constructor
  · intro h
    dsimp only [fullLineNNNorm] at h
    split_ifs at h with hcond
    · right
      have hocc := congrArg FullLineNNConfig.occ h
      have hptr := congrArg FullLineNNConfig.ptr h
      dsimp only at hocc hptr
      have hdptr : d.ptr = c'.ptr + 1 := by omega
      refine ⟨hocc ▸ hptr ▸ hcond.2, ?_, ?_⟩
      · simpa [hocc, hdptr] using hcond.1
      · ext x
        · simp [hocc]
        · simp [hdptr]
    · left; exact h
  · rintro (rfl | ⟨h1, h2, rfl⟩)
    · exact hc'
    · dsimp only [fullLineNNNorm]
      simp [h1, h2]

private lemma indicatorEq_pushforward_norm (u c' : FullLineNNConfig)
    (hc' : fullLineNNNorm c' = c') (v : ℝ) :
    indicatorEq c' u v +
        (if c'.occ c'.ptr = true ∧ c'.occ (c'.ptr + 1) = false then
          indicatorEq (fullLineNNMovePtr c' (c'.ptr + 1)) u v else 0) =
      indicatorEq (fullLineNNNorm u) c' v := by
  classical
  simp only [indicatorEq_eq_ite]
  have hiff := fullLineNNNorm_eq_iff u c' hc'
  have hne : c' ≠ fullLineNNMovePtr c' (c'.ptr + 1) := by
    intro h; have hp := congrArg FullLineNNConfig.ptr h; simp at hp
  by_cases huc : u = c'
  · subst huc
    simp only [hc', ↓reduceIte, hne.symm]
    by_cases hpair : u.occ u.ptr = true ∧ u.occ (u.ptr + 1) = false <;> simp [hpair]
  · by_cases hpair : c'.occ c'.ptr = true ∧ c'.occ (c'.ptr + 1) = false
    · by_cases hum : u = fullLineNNMovePtr c' (c'.ptr + 1)
      · have hnorm_u : fullLineNNNorm u = c' := hiff.mpr (Or.inr ⟨hpair.1, hpair.2, hum⟩)
        simp [Ne.symm huc, hpair.1, hpair.2, hum.symm, hnorm_u]
      · have hnot : fullLineNNNorm u ≠ c' := fun h ↦ by
          rcases hiff.mp h with rfl | ⟨_, _, hm⟩
          · exact huc rfl
          · exact hum hm
        simp [Ne.symm huc, hpair.1, hpair.2, Ne.symm hum, hnot]
    · have hnot : fullLineNNNorm u ≠ c' := fun h ↦ by
        rcases hiff.mp h with rfl | ⟨h1, h2, _⟩
        · exact huc rfl
        · exact hpair ⟨h1, h2⟩
      simp [Ne.symm huc, hpair, hnot]

/-- Pushforward of `fullLineNNStepProb (1 / 2)` onto canonical active-bond representatives `c'`
(`fullLineNNNorm c' = c'`) equals `fullLineNNNormStepProb c c'`. -/
theorem fullLineNNStepProb_pushforward_norm (c c' : FullLineNNConfig)
    (hc' : fullLineNNNorm c' = c') :
    fullLineNNStepProb (1 / 2) c c' +
        (if c'.occ c'.ptr = true ∧ c'.occ (c'.ptr + 1) = false then
          fullLineNNStepProb (1 / 2) c (fullLineNNMovePtr c' (c'.ptr + 1)) else 0) =
      fullLineNNNormStepProb c c' := by
  cases h1 : c.occ c.ptr
  · cases h2 : c.occ (c.ptr - 1)
    · simp only [fullLineNNStepProb_def, fullLineNNNormStepProb_def, h1, h2,
        Bool.false_eq_true, ↓reduceIte]
      exact indicatorEq_pushforward_norm _ c' hc' 1
    · simp only [fullLineNNStepProb_def, fullLineNNNormStepProb_def, h1, h2,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      have ha := indicatorEq_pushforward_norm (fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1)) c'
        hc' (1 / 2 : ℝ)
      have hb := indicatorEq_pushforward_norm (fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr) c' hc'
        (1 / 2 : ℝ)
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub]
      by_cases hcond : c'.occ c'.ptr = true ∧ c'.occ (c'.ptr + 1) = false
      · simp only [hcond, and_self, ↓reduceIte] at ha hb ⊢; linarith
      · simp only [hcond, ↓reduceIte, add_zero] at ha hb ⊢; linarith
  · cases h2 : c.occ (c.ptr + 1)
    · simp only [fullLineNNStepProb_def, fullLineNNNormStepProb_def, h1, h2,
        Bool.false_eq_true, ↓reduceIte]
      have ha := indicatorEq_pushforward_norm (fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr) c' hc'
        (1 / 2 : ℝ)
      have hb := indicatorEq_pushforward_norm (fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1)) c'
        hc' (1 / 2 : ℝ)
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub]
      by_cases hcond : c'.occ c'.ptr = true ∧ c'.occ (c'.ptr + 1) = false
      · simp only [hcond, and_self, ↓reduceIte] at ha hb ⊢; linarith
      · simp only [hcond, ↓reduceIte, add_zero] at ha hb ⊢; linarith
    · simp only [fullLineNNStepProb_def, fullLineNNNormStepProb_def, h1, h2, ↓reduceIte]
      exact indicatorEq_pushforward_norm _ c' hc' 1

/-- Left step of oriented `TSAW(d)` from a tied state (`rightTime walker = leftTime walker`)
corresponds (up to active-bond normalization `fullLineNNNorm`) to the pullback transition
`→• ◦ → ←◦ •` of Eq. (10). -/
theorem orientedToVLT_stepLeft_of_eq {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (heq : s.rightTime s.walker = s.leftTime s.walker) :
    fullLineNNNorm (orientedToVLT (orientedTsawStepLeft s)) =
      fullLineNNNorm (fullLineNNSwap (orientedToVLT s) (orientedToVLT s).ptr
        ((orientedToVLT s).ptr + 1) (orientedToVLT s).ptr) := by
  have hptr : (orientedToVLT s).ptr = s.walker := by simp [orientedToVLT, heq]
  rcases hs with ⟨hL, _, _⟩
  have hp := hL (s.walker - 1) (by omega)
  have hocc : (orientedToVLT (orientedTsawStepLeft s)).occ =
      (fullLineNNSwap (orientedToVLT s) (orientedToVLT s).ptr
        ((orientedToVLT s).ptr + 1) (orientedToVLT s).ptr).occ := by
    ext y
    rw [fullLineNNSwap_occ_apply, hptr]
    simp only [orientedToVLT, orientedTsawStepLeft]
    by_cases hyw : y = s.walker
    · subst hyw
      have h1 : ¬ s.walker ≤ s.walker - 1 := by omega
      simp [h1, heq, hp.1]
    · by_cases hyw1 : y = s.walker + 1
      · subst hyw1
        have h1 : ¬ s.walker + 1 ≤ s.walker - 1 := by omega
        simp [h1, heq]
      · have hne1 : y - 1 ≠ s.walker := by omega
        by_cases hle : y ≤ s.walker - 1
        · have hle' : y ≤ s.walker := by omega
          simp [hle, hle', hyw, hyw1]
        · have hle' : ¬ y ≤ s.walker := by omega
          simp [hle, hle', hyw, hyw1, hne1]
  have hne : s.walker - 1 ≠ s.walker := by omega
  have hnotle : ¬ s.walker ≤ s.walker - 1 := by omega
  have hnotlt : ¬ s.rightTime (s.walker - 1) < s.leftTime (s.walker - 1) := by omega
  ext y
  · rw [fullLineNNNorm_occ, fullLineNNNorm_occ, hocc]
  · dsimp only [fullLineNNNorm]
    rw [← hocc, fullLineNNSwap_ptr, hptr]
    simp only [orientedToVLT, orientedTsawStepLeft, hne, hnotle, hnotlt, le_rfl, ↓reduceIte, heq,
      decide_true, decide_false, sub_add_cancel]
    by_cases htie : s.rightTime (s.walker - 1) ≤ s.leftTime (s.walker - 1) <;> simp [htie]

/-- Right step of oriented `TSAW(d)` from a tied state (`rightTime walker = leftTime walker`)
corresponds to the forward transition `→• ◦ → ◦ →•` of Eq. (10). -/
theorem orientedToVLT_stepRight_of_eq {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (heq : s.rightTime s.walker = s.leftTime s.walker) :
    orientedToVLT (orientedTsawStepRight s) =
      fullLineNNSwap (orientedToVLT s) (orientedToVLT s).ptr ((orientedToVLT s).ptr + 1)
        ((orientedToVLT s).ptr + 1) := by
  have hptr : (orientedToVLT s).ptr = s.walker := by simp [orientedToVLT, heq]
  rcases hs with ⟨_, hR, _⟩
  have hn := hR (s.walker + 1) (by omega)
  ext y
  · rw [fullLineNNSwap_occ_apply, hptr]
    simp only [orientedToVLT, orientedTsawStepRight]
    by_cases hyw : y = s.walker
    · subst hyw
      have h1 : s.walker ≤ s.walker + 1 := by omega
      have h2 : ¬ s.walker + 1 ≤ s.walker := by omega
      simp [h1, h2, heq]
    · by_cases hyw1 : y = s.walker + 1
      · subst hyw1
        simp [heq, hn.1]
      · have hne1 : y - 1 ≠ s.walker := by omega
        by_cases hle : y ≤ s.walker
        · have hle' : y ≤ s.walker + 1 := by omega
          simp [hle, hle', hyw, hyw1]
        · have hle' : ¬ y ≤ s.walker + 1 := by omega
          simp [hle, hle', hyw, hyw1, hne1]
  · rw [fullLineNNSwap_ptr, hptr]
    simp only [orientedToVLT, orientedTsawStepRight]
    have hne : s.walker + 1 ≠ s.walker := by omega
    simp [hne, hn.1]

/-- Deterministic left step of oriented `TSAW(d)` when `leftTime walker < rightTime walker`
corresponds (up to active-bond normalization `fullLineNNNorm`) to Eq. (9) (`◦ ←◦ → ←◦ ◦`). -/
theorem orientedToVLT_stepLeft_of_lt {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (hlt : s.leftTime s.walker < s.rightTime s.walker) :
    fullLineNNNorm (orientedToVLT (orientedTsawStepLeft s)) =
      fullLineNNNorm (fullLineNNMovePtr (orientedToVLT s) ((orientedToVLT s).ptr - 1)) := by
  have hnotle : ¬ s.rightTime s.walker ≤ s.leftTime s.walker := by omega
  have hptr : (orientedToVLT s).ptr = s.walker + 1 := by simp [orientedToVLT, hnotle]
  have hsub1 : s.walker + 1 - 1 = s.walker := by omega
  rcases hs with ⟨hL, _, _⟩
  have hp := hL (s.walker - 1) (by omega)
  have hocc : (orientedToVLT (orientedTsawStepLeft s)).occ =
      (fullLineNNMovePtr (orientedToVLT s) ((orientedToVLT s).ptr - 1)).occ := by
    ext y
    rw [fullLineNNMovePtr_occ]
    simp only [orientedToVLT, orientedTsawStepLeft]
    by_cases hyw : y = s.walker
    · subst hyw
      have h1 : ¬ s.walker ≤ s.walker - 1 := by omega
      simp [h1, hnotle, hp.1]
    · by_cases hyw1 : y = s.walker + 1
      · subst hyw1
        have h1 : ¬ s.walker + 1 ≤ s.walker - 1 := by omega
        have h2 : ¬ s.walker + 1 ≤ s.walker := by omega
        simp [h1, h2]; omega
      · have hne1 : y - 1 ≠ s.walker := by omega
        by_cases hle : y ≤ s.walker - 1
        · have hle' : y ≤ s.walker := by omega
          simp [hle, hle', hyw]
        · have hle' : ¬ y ≤ s.walker := by omega
          simp [hle, hle', hne1]
  have hne : s.walker - 1 ≠ s.walker := by omega
  have hnotle' : ¬ s.walker ≤ s.walker - 1 := by omega
  have hnotlt : ¬ s.rightTime (s.walker - 1) < s.leftTime (s.walker - 1) := by omega
  ext y
  · rw [fullLineNNNorm_occ, fullLineNNNorm_occ, hocc]
  · dsimp only [fullLineNNNorm]
    rw [← hocc, fullLineNNMovePtr_ptr, hptr, hsub1]
    simp only [orientedToVLT, orientedTsawStepLeft, hne, hnotle', hnotlt, le_rfl, ↓reduceIte,
      hnotle, decide_false, sub_add_cancel]
    by_cases htie : s.rightTime (s.walker - 1) ≤ s.leftTime (s.walker - 1) <;> simp [htie]

private theorem orientedToVLT_stepRight_of_lt {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (hlt : s.rightTime s.walker < s.leftTime s.walker) :
    orientedToVLT (orientedTsawStepRight s) =
      fullLineNNMovePtr (orientedToVLT s) ((orientedToVLT s).ptr + 1) := by
  have hle : s.rightTime s.walker ≤ s.leftTime s.walker := le_of_lt hlt
  have hptr : (orientedToVLT s).ptr = s.walker := by simp [orientedToVLT, hle]
  rcases hs with ⟨_, hR, _⟩
  have hn := hR (s.walker + 1) (by omega)
  ext y
  · rw [fullLineNNMovePtr_occ]
    simp only [orientedToVLT, orientedTsawStepRight]
    by_cases hyw : y = s.walker
    · subst hyw
      have h1 : s.walker ≤ s.walker + 1 := by omega
      have h2 : s.rightTime s.walker + 1 ≤ s.leftTime s.walker := by omega
      simp [h1, h2, hle]
    · by_cases hyw1 : y = s.walker + 1
      · subst hyw1
        have h1 : ¬ s.walker + 1 ≤ s.walker := by omega
        simp [h1, hlt, hn.1]
      · have hne1 : y - 1 ≠ s.walker := by omega
        by_cases hle' : y ≤ s.walker
        · have hle'' : y ≤ s.walker + 1 := by omega
          simp [hle', hle'', hyw]
        · have hle'' : ¬ y ≤ s.walker + 1 := by omega
          simp [hle', hle'', hne1]
  · rw [fullLineNNMovePtr_ptr, hptr]
    simp only [orientedToVLT, orientedTsawStepRight]
    have hne : s.walker + 1 ≠ s.walker := by omega
    simp [hne, hn.1]

/-- **Exact Markov Equivalence (`TSAW(d)` ↦ `TSAW(e)`)** (`HydroPhys.tex` lines 490–505,
Fig. 2(d)–(e)): on every reachable oriented-`TSAW(d)` state `s` (`IsValidOrientedTsaw s`), the
pushforward of `orientedTsawStepProb s` under `fullLineNNNorm ∘ orientedToVLT` equals
`fullLineNNNormStepProb (orientedToVLT s)`. -/
theorem orientedTsaw_equiv_stepVLT {s : OrientedTsawConfig} (hs : IsValidOrientedTsaw s)
    (c' : FullLineNNConfig) :
    indicatorEq (fullLineNNNorm (orientedToVLT (orientedTsawStepLeft s))) c'
        (orientedTsawStepProb s (orientedTsawStepLeft s)) +
      indicatorEq (fullLineNNNorm (orientedToVLT (orientedTsawStepRight s))) c'
        (orientedTsawStepProb s (orientedTsawStepRight s)) =
      fullLineNNNormStepProb (orientedToVLT s) c' := by
  classical
  have hneLR : orientedTsawStepLeft s ≠ orientedTsawStepRight s := by
    intro h
    have hw := congrArg OrientedTsawConfig.walker h
    simp [orientedTsawStepLeft, orientedTsawStepRight] at hw; omega
  obtain ⟨hW1, hW2⟩ := hs.2.2
  by_cases hltL : s.leftTime s.walker < s.rightTime s.walker
  · have hnotle : ¬ s.rightTime s.walker ≤ s.leftTime s.walker := by omega
    have hocc_p : (orientedToVLT s).occ (orientedToVLT s).ptr = false := by
      simp [orientedToVLT, hnotle, add_sub_cancel_right, le_of_lt hltL]
    have hocc_m1 : (orientedToVLT s).occ ((orientedToVLT s).ptr - 1) = false := by
      simp [orientedToVLT, hnotle]
    rw [fullLineNNNormStepProb_def, orientedToVLT_stepLeft_of_lt hs hltL]
    dsimp only [orientedTsawStepProb]
    simp only [indicatorEq_eq_ite, hltL, hocc_p, hocc_m1, Bool.false_eq_true, ↓reduceIte,
      hneLR.symm]
    by_cases hc1 : fullLineNNNorm (orientedToVLT (orientedTsawStepRight s)) = c' <;>
      by_cases hc2 :
        fullLineNNNorm (fullLineNNMovePtr (orientedToVLT s) ((orientedToVLT s).ptr - 1)) = c' <;>
      simp [hc1, hc2]
  · by_cases hltR : s.rightTime s.walker < s.leftTime s.walker
    · have hleR : s.rightTime s.walker ≤ s.leftTime s.walker := le_of_lt hltR
      have hocc_p : (orientedToVLT s).occ (orientedToVLT s).ptr = true := by
        simp [orientedToVLT, hleR]
      have hocc_p1 : (orientedToVLT s).occ ((orientedToVLT s).ptr + 1) = true := by
        simp [orientedToVLT, hleR, hltR]
      rw [fullLineNNNormStepProb_def, orientedToVLT_stepRight_of_lt hs hltR]
      dsimp only [orientedTsawStepProb]
      simp only [indicatorEq_eq_ite, hltL, hltR, hocc_p, hocc_p1, ↓reduceIte, hneLR]
      by_cases hc1 : fullLineNNNorm (orientedToVLT (orientedTsawStepLeft s)) = c' <;>
        by_cases hc2 :
          fullLineNNNorm (fullLineNNMovePtr (orientedToVLT s) ((orientedToVLT s).ptr + 1)) = c' <;>
        simp [hc1, hc2]
    · have heq : s.rightTime s.walker = s.leftTime s.walker := by omega
      have hocc_p : (orientedToVLT s).occ (orientedToVLT s).ptr = true := by
        simp [orientedToVLT, heq]
      have hocc_p1 : (orientedToVLT s).occ ((orientedToVLT s).ptr + 1) = false := by
        simp [orientedToVLT, heq]
      rw [fullLineNNNormStepProb_def, orientedToVLT_stepLeft_of_eq hs heq,
        ← orientedToVLT_stepRight_of_eq hs heq]
      dsimp only [orientedTsawStepProb]
      simp only [indicatorEq_eq_ite, hltL, hltR, hocc_p, hocc_p1, Bool.false_eq_true,
        ↓reduceIte, hneLR, hneLR.symm, add_zero, zero_add]

/-- Concrete Fig. 2(d)–(e) `t = 0 → t = 1` check: one right step from `orientedTsawZeroInit`
preserves `IsValidOrientedTsaw` and maps under `orientedToVLT` to `• • • • ◦ →• ◦ ◦ ◦ ◦`. -/
theorem orientedToVLT_fig2de_step1 :
    IsValidOrientedTsaw (orientedTsawStepRight orientedTsawZeroInit) ∧
      (orientedToVLT (orientedTsawStepRight orientedTsawZeroInit)).ptr = 1 ∧
      ∀ y : ℤ, (orientedToVLT (orientedTsawStepRight orientedTsawZeroInit)).occ y =
        decide (y ≤ -1 ∨ y = 1) := by
  refine ⟨isValidOrientedTsaw_stepRight orientedTsawZeroInit_isValid
      (by simp [orientedTsawZeroInit]),
    by simp [orientedToVLT, orientedTsawStepRight, orientedTsawZeroInit], fun y ↦ ?_⟩
  simp only [orientedToVLT, orientedTsawStepRight, orientedTsawZeroInit]
  by_cases hy0 : y = 0
  · subst hy0; decide
  · by_cases hy1 : y = 1
    · subst hy1; decide
    · split_ifs <;> simp_all <;> omega

end OrientedTsawEquivalence

end Papers.arxiv_2503_10575
