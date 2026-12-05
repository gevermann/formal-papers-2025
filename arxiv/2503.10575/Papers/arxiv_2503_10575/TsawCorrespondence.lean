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

public import Papers.arxiv_2503_10575.DomeScaling
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Line Nearest-Neighbor Lifted TASEP and Particle–Hole `TSAW(b)` Equivalence

Formalization of the full-line (`ℤ`) nearest-neighbor lifted TASEP (`VLT`) and its exact Markov
lumpability onto the Tóth–Werner (1998) particle–hole model `TSAW(b)` (`HydroPhys.tex` lines
426–488, 505–509 and Fig. 2(b)–(c) in `TSARW_mapping_a_b.png`; see
`Papers.arxiv_2503_10575.EdgeTsawEquivalence` for `TSAW(a)` and
`Papers.arxiv_2503_10575.OrientedTsawEquivalence` for `TSAW(d)`/`(e)`):

1. **Superdiffusive scaling exponent relation (lines 426–443, 505–509)**:
   `tsawExploreRadius t = t ^ (2 / 3 : ℝ)` and inverse equivalence with `eqRelaxationTime L = L ^
   (3 / 2 : ℝ)` (`tsawExploreRadius_rpow_three_halves`, `eqRelaxationTime_rpow_two_thirds`).
2. **Full-line `ℤ` nearest-neighbor lifted TASEP (Eqs. (8)–(10), lines 455–488, Fig. 2(c))**:
   `FullLineNNConfig`, `fullLineNNActiveBond`, and one-step transition probabilities
   `fullLineNNStepProb α c c'` (`fullLineNNStepProb_nonneg`, `fullLineNNStepProb_eq_eight`,
   `fullLineNNStepProb_eq_nine`, `fullLineNNStepProb_eq_ten_right`,
   `fullLineNNStepProb_eq_ten_left`).
3. **Tóth–Werner (1998) particle–hole pair model `TSAW(b)` (lines 443–488, Fig. 2(b)–(c))**:
   `ParticleHoleConfig`, `particleHoleStepProb`, projection `vltToParticleHole`, fiber lifts
   `particleHoleLeftLift` / `particleHoleRightLift`, and exact Markov lumpability
   `fullLineNN_pushforward_particleHole` at `α = 1 / 2`.

## Source correspondence

* `HydroPhys.tex` lines 426–443, 505–509: `tsawExploreRadius`,
  `tsawExploreRadius_rpow_three_halves`, `eqRelaxationTime_rpow_two_thirds`.
* `HydroPhys.tex` lines 455–488, Eqs. (8)–(10), Fig. 2(c): `FullLineNNConfig`,
  `fullLineNNActiveBond`, `fullLineNNMovePtr`, `fullLineNNSwap`, `fullLineNNStepProb`,
  `fullLineNNStepProb_nonneg`, `fullLineNNStepProb_eq_eight`, `fullLineNNStepProb_eq_nine`,
  `fullLineNNStepProb_eq_ten_right`, `fullLineNNStepProb_eq_ten_left`.
* `HydroPhys.tex` lines 443–488, Fig. 2(b)–(c): `ParticleHoleConfig`, `particleHoleStepProb`,
  `vltToParticleHole`, `particleHoleLeftLift`, `particleHoleRightLift`,
  `vltToParticleHole_eq_iff`, `fullLineNN_pushforward_particleHole`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_10575

/-! ### 1. Superdiffusive Scaling Exponent Relation (`t^{2/3}` vs `L^{3/2}`) -/

section SuperdiffusiveExponent

/-- Superdiffusive exploration scale `R(t) = t^{2/3}` of the 1D true self-avoiding random walk
(lines 428, 437, 442, 505). -/
noncomputable def tsawExploreRadius (t : ℝ) : ℝ := t ^ (2 / 3 : ℝ)

lemma tsawExploreRadius_def (t : ℝ) : tsawExploreRadius t = t ^ (2 / 3 : ℝ) := by rfl

/-- Solving `t^{2/3} = L` yields `t = L^{3/2}`: `(t^{2/3})^{3/2} = t` for `0 ≤ t`
(lines 442–443). -/
theorem tsawExploreRadius_rpow_three_halves {t : ℝ} (ht : 0 ≤ t) :
    (tsawExploreRadius t) ^ (3 / 2 : ℝ) = t := by
  rw [tsawExploreRadius_def, ← Real.rpow_mul ht]
  norm_num

/-- Evaluating `tsawExploreRadius` at the equilibrium relaxation time `t_eq = L^{3/2}` gives `L`
for `0 ≤ L` (lines 442–443). -/
theorem eqRelaxationTime_rpow_two_thirds {L : ℝ} (hL : 0 ≤ L) :
    tsawExploreRadius (eqRelaxationTime L) = L := by
  rw [tsawExploreRadius_def, eqRelaxationTime_def, ← Real.rpow_mul hL]
  norm_num

end SuperdiffusiveExponent

/-! ### 2. Full-Line `ℤ` Nearest-Neighbor Lifted TASEP (`TSAW(c)`, Eqs. (8)–(10)) -/

section FullLineNNLiftedTasep

/-- A configuration of the nearest-neighbor lifted TASEP on the infinite 1D lattice `ℤ`,
consisting of a particle occupancy `occ : ℤ → Bool` and an active pointer site `ptr : ℤ`. -/
structure FullLineNNConfig where
  /-- Particle occupancy indicator on `ℤ` (`true` = particle `•`, `false` = hole `◦`). -/
  occ : ℤ → Bool
  /-- Active pointer site on `ℤ`. -/
  ptr : ℤ

/-- Extensionality for `FullLineNNConfig`. -/
@[ext] theorem FullLineNNConfig.ext {c₁ c₂ : FullLineNNConfig}
    (hocc : c₁.occ = c₂.occ) (hptr : c₁.ptr = c₂.ptr) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hocc; cases hptr; rfl

/-- The active bond `(b, b + 1)` carrying the pointer: `(ptr, ptr + 1)` when `→•` (`occ ptr =
true`), and `(ptr - 1, ptr)` when `←◦` (`occ ptr = false`). -/
def fullLineNNActiveBond (c : FullLineNNConfig) : ℤ :=
  if c.occ c.ptr then c.ptr else c.ptr - 1

lemma fullLineNNActiveBond_def (c : FullLineNNConfig) :
    fullLineNNActiveBond c = if c.occ c.ptr then c.ptr else c.ptr - 1 := by rfl

/-- Move the active pointer to `p'` without changing site occupancies. -/
def fullLineNNMovePtr (c : FullLineNNConfig) (p' : ℤ) : FullLineNNConfig :=
  ⟨c.occ, p'⟩

@[simp, grind =]
lemma fullLineNNMovePtr_occ (c : FullLineNNConfig) (p' : ℤ) :
    (fullLineNNMovePtr c p').occ = c.occ := by rfl

@[simp, grind =]
lemma fullLineNNMovePtr_ptr (c : FullLineNNConfig) (p' : ℤ) :
    (fullLineNNMovePtr c p').ptr = p' := by rfl

/-- Swap occupancies at sites `i` and `j` on `ℤ` and place the pointer at `p'`. -/
def fullLineNNSwap (c : FullLineNNConfig) (i j p' : ℤ) : FullLineNNConfig where
  occ x := if x = i then c.occ j else if x = j then c.occ i else c.occ x
  ptr := p'

@[simp, grind =]
lemma fullLineNNSwap_ptr (c : FullLineNNConfig) (i j p' : ℤ) :
    (fullLineNNSwap c i j p').ptr = p' := by rfl

lemma fullLineNNSwap_occ_apply (c : FullLineNNConfig) (i j p' x : ℤ) :
    (fullLineNNSwap c i j p').occ x =
      if x = i then c.occ j else if x = j then c.occ i else c.occ x := by rfl

/-- Point-mass indicator returning `v` when `x = y` and `0` otherwise. -/
noncomputable def indicatorEq {α : Type*} (x y : α) (v : ℝ) : ℝ := by
  classical
  exact if x = y then v else 0

lemma indicatorEq_eq_ite {α : Type*} [DecidableEq α] (x y : α) (v : ℝ) :
    indicatorEq x y v = if x = y then v else 0 := by
  classical
  dsimp [indicatorEq]
  split_ifs <;> rfl

/-- One-step transition probability `P_α(c, c')` of the full-line nearest-neighbor lifted TASEP on
`ℤ` (Eqs. (8)–(10), `HydroPhys.tex` lines 459–475). -/
noncomputable def fullLineNNStepProb (α : ℝ) (c c' : FullLineNNConfig) : ℝ :=
  if c.occ c.ptr = true then
    if c.occ (c.ptr + 1) = true then
      indicatorEq c' (fullLineNNMovePtr c (c.ptr + 1)) 1
    else
      indicatorEq c' (fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr) α +
        indicatorEq c' (fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1)) (1 - α)
  else
    if c.occ (c.ptr - 1) = false then
      indicatorEq c' (fullLineNNMovePtr c (c.ptr - 1)) 1
    else
      indicatorEq c' (fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1)) α +
        indicatorEq c' (fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr) (1 - α)

lemma fullLineNNStepProb_def (α : ℝ) (c c' : FullLineNNConfig) :
    fullLineNNStepProb α c c' =
      if c.occ c.ptr = true then
        if c.occ (c.ptr + 1) = true then
          indicatorEq c' (fullLineNNMovePtr c (c.ptr + 1)) 1
        else
          indicatorEq c' (fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr) α +
            indicatorEq c' (fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1)) (1 - α)
      else
        if c.occ (c.ptr - 1) = false then
          indicatorEq c' (fullLineNNMovePtr c (c.ptr - 1)) 1
        else
          indicatorEq c' (fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1)) α +
            indicatorEq c' (fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr) (1 - α) := by
  rfl

/-- Nonnegativity of `fullLineNNStepProb α c c'` for every `0 ≤ α ≤ 1`. -/
theorem fullLineNNStepProb_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c c' : FullLineNNConfig) : 0 ≤ fullLineNNStepProb α c c' := by
  classical
  rw [fullLineNNStepProb_def]
  simp only [indicatorEq_eq_ite]
  split_ifs <;> linarith

/-- Eq. (8): `→• • → • →•` with probability `1`. -/
theorem fullLineNNStepProb_eq_eight (α : ℝ) {c : FullLineNNConfig}
    (hp : c.occ c.ptr = true) (hp1 : c.occ (c.ptr + 1) = true) (c' : FullLineNNConfig) :
    fullLineNNStepProb α c c' = indicatorEq c' (fullLineNNMovePtr c (c.ptr + 1)) 1 := by
  simp [fullLineNNStepProb_def, hp, hp1]

/-- Eq. (9): `◦ ←◦ → ←◦ ◦` with probability `1`. -/
theorem fullLineNNStepProb_eq_nine (α : ℝ) {c : FullLineNNConfig}
    (hp : c.occ c.ptr = false) (hm1 : c.occ (c.ptr - 1) = false) (c' : FullLineNNConfig) :
    fullLineNNStepProb α c c' = indicatorEq c' (fullLineNNMovePtr c (c.ptr - 1)) 1 := by
  simp [fullLineNNStepProb_def, hp, hm1]

/-- Eq. (10), right-facing branch: `→• ◦ → ←◦ •` (`p = α`) and `◦ →•` (`p = 1 - α`). -/
theorem fullLineNNStepProb_eq_ten_right (α : ℝ) {c : FullLineNNConfig}
    (hp : c.occ c.ptr = true) (hp1 : c.occ (c.ptr + 1) = false) (c' : FullLineNNConfig) :
    fullLineNNStepProb α c c' =
      indicatorEq c' (fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr) α +
        indicatorEq c' (fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1)) (1 - α) := by
  simp [fullLineNNStepProb_def, hp, hp1]

/-- Eq. (10), left-facing branch: `• ←◦ → ←◦ •` (`p = α`) and `◦ →•` (`p = 1 - α`). -/
theorem fullLineNNStepProb_eq_ten_left (α : ℝ) {c : FullLineNNConfig}
    (hp : c.occ c.ptr = false) (hm1 : c.occ (c.ptr - 1) = true) (c' : FullLineNNConfig) :
    fullLineNNStepProb α c c' =
      indicatorEq c' (fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1)) α +
        indicatorEq c' (fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr) (1 - α) := by
  simp [fullLineNNStepProb_def, hp, hm1]

end FullLineNNLiftedTasep

/-! ### 3. Tóth–Werner (1998) Particle–Hole Model `TSAW(b)` Equivalence (Fig. 2(b)–(c)) -/

section ParticleHoleEquivalence

/-- Configuration of the Tóth–Werner (1998) particle–hole model `TSAW(b)` (`HydroPhys.tex` lines
443–451, Fig. 2(b)): a doubly occupied bond `doubleBond` carrying a pair of items `(left, right)`
(`true` = particle `•`, `false` = hole `◦`), while every other bond `k ≠ doubleBond` holds a
single item `site k`. -/
structure ParticleHoleConfig where
  /-- Single item (`•` or `◦`) at every bond `k ≠ doubleBond`. -/
  site : ℤ → Bool
  /-- Position of the unique doubly occupied bond. -/
  doubleBond : ℤ
  /-- Two items `(left, right)` at `doubleBond`. -/
  pair : Bool × Bool

/-- Extensionality for `ParticleHoleConfig`. -/
@[ext] theorem ParticleHoleConfig.ext {w₁ w₂ : ParticleHoleConfig}
    (hsite : w₁.site = w₂.site) (hb : w₁.doubleBond = w₂.doubleBond)
    (hpair : w₁.pair = w₂.pair) : w₁ = w₂ := by
  cases w₁; cases w₂; cases hsite; cases hb; cases hpair; rfl

/-- Update `site` at bond `b` while preserving all other bonds. -/
def particleHoleSetSite (s : ℤ → Bool) (b : ℤ) (v : Bool) : ℤ → Bool :=
  fun k ↦ if k = b then v else s k

@[simp, grind =]
lemma particleHoleSetSite_apply (s : ℤ → Bool) (b : ℤ) (v : Bool) (k : ℤ) :
    particleHoleSetSite s b v k = if k = b then v else s k := by rfl

/-- Left-jump outcome in `TSAW(b)` when a hole `◦` jumps left from `w.doubleBond` to
`w.doubleBond - 1`, leaving `rem` (`•` or `◦`) at `w.doubleBond` (and canonicalizing the unused
slot at `w.doubleBond - 1` to `false = pair.2`). -/
def particleHoleJumpLeft (w : ParticleHoleConfig) (rem : Bool) : ParticleHoleConfig where
  site := particleHoleSetSite (particleHoleSetSite w.site w.doubleBond rem) (w.doubleBond - 1) false
  doubleBond := w.doubleBond - 1
  pair := (w.site (w.doubleBond - 1), false)

@[simp, grind =]
lemma particleHoleJumpLeft_site (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpLeft w rem).site =
      particleHoleSetSite (particleHoleSetSite w.site w.doubleBond rem) (w.doubleBond - 1)
        false := by rfl

@[simp, grind =]
lemma particleHoleJumpLeft_doubleBond (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpLeft w rem).doubleBond = w.doubleBond - 1 := by rfl

@[simp, grind =]
lemma particleHoleJumpLeft_pair (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpLeft w rem).pair = (w.site (w.doubleBond - 1), false) := by rfl

/-- Right-jump outcome in `TSAW(b)` when a particle `•` jumps right from `w.doubleBond` to
`w.doubleBond + 1`, leaving `rem` (`•` or `◦`) at `w.doubleBond`. -/
def particleHoleJumpRight (w : ParticleHoleConfig) (rem : Bool) : ParticleHoleConfig where
  site := particleHoleSetSite w.site w.doubleBond rem
  doubleBond := w.doubleBond + 1
  pair := (true, w.site (w.doubleBond + 1))

@[simp, grind =]
lemma particleHoleJumpRight_site (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpRight w rem).site = particleHoleSetSite w.site w.doubleBond rem := by rfl

@[simp, grind =]
lemma particleHoleJumpRight_doubleBond (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpRight w rem).doubleBond = w.doubleBond + 1 := by rfl

@[simp, grind =]
lemma particleHoleJumpRight_pair (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpRight w rem).pair = (true, w.site (w.doubleBond + 1)) := by rfl

/-- One-step transition probability `Q(w, w')` of the Tóth–Werner particle–hole model `TSAW(b)`:
one of the two items at `w.doubleBond` is chosen with probability `1 / 2` each; a hole `◦` moves
to `w.doubleBond - 1` and a particle `•` moves to `w.doubleBond + 1`. -/
noncomputable def particleHoleStepProb (w w' : ParticleHoleConfig) : ℝ :=
  match w.pair with
  | (true, true) => indicatorEq w' (particleHoleJumpRight w true) 1
  | (false, false) => indicatorEq w' (particleHoleJumpLeft w false) 1
  | (true, false) =>
      indicatorEq w' (particleHoleJumpLeft w true) (1 / 2 : ℝ) +
        indicatorEq w' (particleHoleJumpRight w false) (1 / 2 : ℝ)
  | (false, true) =>
      indicatorEq w' (particleHoleJumpLeft w true) (1 / 2 : ℝ) +
        indicatorEq w' (particleHoleJumpRight w false) (1 / 2 : ℝ)

lemma particleHoleStepProb_def (w w' : ParticleHoleConfig) :
    particleHoleStepProb w w' =
      match w.pair with
      | (true, true) => indicatorEq w' (particleHoleJumpRight w true) 1
      | (false, false) => indicatorEq w' (particleHoleJumpLeft w false) 1
      | (true, false) =>
          indicatorEq w' (particleHoleJumpLeft w true) (1 / 2 : ℝ) +
            indicatorEq w' (particleHoleJumpRight w false) (1 / 2 : ℝ)
      | (false, true) =>
          indicatorEq w' (particleHoleJumpLeft w true) (1 / 2 : ℝ) +
            indicatorEq w' (particleHoleJumpRight w false) (1 / 2 : ℝ) := by
  rfl

/-- Projection from full-line nearest-neighbor lifted TASEP `FullLineNNConfig` (`TSAW(c)`) to the
Tóth–Werner particle–hole model `ParticleHoleConfig` (`TSAW(b)`). -/
def vltToParticleHole (c : FullLineNNConfig) : ParticleHoleConfig where
  site k := if k < fullLineNNActiveBond c then c.occ k else c.occ (k + 1)
  doubleBond := fullLineNNActiveBond c
  pair := (c.occ (fullLineNNActiveBond c), c.occ (fullLineNNActiveBond c + 1))

lemma vltToParticleHole_site (c : FullLineNNConfig) (k : ℤ) :
    (vltToParticleHole c).site k =
      if k < fullLineNNActiveBond c then c.occ k else c.occ (k + 1) := by rfl

@[simp, grind =]
lemma vltToParticleHole_doubleBond (c : FullLineNNConfig) :
    (vltToParticleHole c).doubleBond = fullLineNNActiveBond c := by rfl

@[simp, grind =]
lemma vltToParticleHole_pair (c : FullLineNNConfig) :
    (vltToParticleHole c).pair =
      (c.occ (fullLineNNActiveBond c), c.occ (fullLineNNActiveBond c + 1)) := by rfl

private def reconstructOccFromBond (w : ParticleHoleConfig) (x : ℤ) : Bool :=
  if x < w.doubleBond then w.site x
  else if x = w.doubleBond then w.pair.1
  else if x = w.doubleBond + 1 then w.pair.2
  else w.site (x - 1)

/-- Left-pointed preimage of `w : ParticleHoleConfig` (`→•` at `w.doubleBond` when `w.pair.1 =
true`). -/
def particleHoleLeftLift (w : ParticleHoleConfig) : FullLineNNConfig where
  occ := reconstructOccFromBond w
  ptr := w.doubleBond

@[simp, grind =]
lemma particleHoleLeftLift_ptr (w : ParticleHoleConfig) :
    (particleHoleLeftLift w).ptr = w.doubleBond := by rfl

lemma particleHoleLeftLift_occ (w : ParticleHoleConfig) (x : ℤ) :
    (particleHoleLeftLift w).occ x =
      if x < w.doubleBond then w.site x
      else if x = w.doubleBond then w.pair.1
      else if x = w.doubleBond + 1 then w.pair.2
      else w.site (x - 1) := by rfl

/-- Right-pointed preimage of `w : ParticleHoleConfig` (`←◦` at `w.doubleBond + 1` when
`w.pair.2 = false`). -/
def particleHoleRightLift (w : ParticleHoleConfig) : FullLineNNConfig where
  occ := reconstructOccFromBond w
  ptr := w.doubleBond + 1

@[simp, grind =]
lemma particleHoleRightLift_ptr (w : ParticleHoleConfig) :
    (particleHoleRightLift w).ptr = w.doubleBond + 1 := by rfl

lemma particleHoleRightLift_occ (w : ParticleHoleConfig) (x : ℤ) :
    (particleHoleRightLift w).occ x =
      if x < w.doubleBond then w.site x
      else if x = w.doubleBond then w.pair.1
      else if x = w.doubleBond + 1 then w.pair.2
      else w.site (x - 1) := by rfl

private lemma reconstructOcc_leftLift (w : ParticleHoleConfig) (hw : w.pair.1 = true)
    (hsite : w.site w.doubleBond = w.pair.2) :
    vltToParticleHole (particleHoleLeftLift w) = w := by
  have hb : fullLineNNActiveBond (particleHoleLeftLift w) = w.doubleBond := by
    simp only [fullLineNNActiveBond, particleHoleLeftLift, reconstructOccFromBond, lt_irrefl,
      ↓reduceIte, hw]
  ext k
  · dsimp only [vltToParticleHole]
    rw [hb]
    dsimp only [particleHoleLeftLift, reconstructOccFromBond]
    by_cases hk : k = w.doubleBond
    · subst hk; split_ifs <;> first | exact hsite.symm | omega
    · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · exact hb
  · dsimp only [vltToParticleHole]
    rw [hb]
    dsimp only [particleHoleLeftLift, reconstructOccFromBond]
    simp only [lt_irrefl, ↓reduceIte]
  · dsimp only [vltToParticleHole]
    rw [hb]
    dsimp only [particleHoleLeftLift, reconstructOccFromBond]
    split_ifs <;> first | rfl | omega

private lemma reconstructOcc_rightLift (w : ParticleHoleConfig) (hw : w.pair.2 = false)
    (hsite : w.site w.doubleBond = w.pair.2) :
    vltToParticleHole (particleHoleRightLift w) = w := by
  have hb : fullLineNNActiveBond (particleHoleRightLift w) = w.doubleBond := by
    dsimp only [fullLineNNActiveBond, particleHoleRightLift, reconstructOccFromBond]
    split_ifs <;> simp_all
  ext k
  · dsimp only [vltToParticleHole]
    rw [hb]
    dsimp only [particleHoleRightLift, reconstructOccFromBond]
    by_cases hk : k = w.doubleBond
    · subst hk; split_ifs <;> first | exact hsite.symm | omega
    · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · exact hb
  · dsimp only [vltToParticleHole]
    rw [hb]
    dsimp only [particleHoleRightLift, reconstructOccFromBond]
    simp only [lt_irrefl, ↓reduceIte]
  · dsimp only [vltToParticleHole]
    rw [hb]
    dsimp only [particleHoleRightLift, reconstructOccFromBond]
    split_ifs <;> first | rfl | omega

private lemma reconstructOcc_vltToParticleHole (c : FullLineNNConfig) (x : ℤ) :
    reconstructOccFromBond (vltToParticleHole c) x = c.occ x := by
  dsimp only [reconstructOccFromBond, vltToParticleHole]
  set b := fullLineNNActiveBond c
  by_cases h1 : x < b
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : x = b
    · subst h2; simp only [h1, ↓reduceIte]
    · by_cases h3 : x = b + 1
      · subst h3; simp only [h1, h2, ↓reduceIte]
      · have h4 : ¬ x - 1 < b := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        congr 1; omega

/-- Exact fiber characterization for `vltToParticleHole`: a `ParticleHoleConfig` `w` with
canonical unused bond slot `w.site w.doubleBond = w.pair.2` and `w.pair ≠ (false, true)` has
preimages given precisely by `particleHoleLeftLift w` (when `w.pair.1 = true`) and
`particleHoleRightLift w` (when `w.pair.2 = false`). -/
theorem vltToParticleHole_eq_iff (c : FullLineNNConfig) (w : ParticleHoleConfig) :
    vltToParticleHole c = w ↔
      w.site w.doubleBond = w.pair.2 ∧
        ((w.pair.1 = true ∧ c = particleHoleLeftLift w) ∨
          (w.pair.2 = false ∧ c = particleHoleRightLift w)) := by
  constructor
  · rintro rfl
    refine ⟨by simp [vltToParticleHole], ?_⟩
    by_cases hp : c.occ c.ptr = true
    · left
      have hb : fullLineNNActiveBond c = c.ptr := by simp [fullLineNNActiveBond_def, hp]
      refine ⟨by dsimp only [vltToParticleHole]; rw [hb]; exact hp, ?_⟩
      ext x
      · exact (reconstructOcc_vltToParticleHole c x).symm
      · dsimp only [particleHoleLeftLift, vltToParticleHole]; exact hb.symm
    · right
      have hpf : c.occ c.ptr = false := Bool.eq_false_iff.mpr hp
      have hb : fullLineNNActiveBond c = c.ptr - 1 := by simp [fullLineNNActiveBond_def, hpf]
      have hb1 : fullLineNNActiveBond c + 1 = c.ptr := by omega
      refine ⟨by dsimp only [vltToParticleHole]; rw [hb1]; exact hpf, ?_⟩
      ext x
      · exact (reconstructOcc_vltToParticleHole c x).symm
      · dsimp only [particleHoleRightLift, vltToParticleHole]; omega
  · rintro ⟨hsite, (⟨hw1, rfl⟩ | ⟨hw2, rfl⟩)⟩
    · exact reconstructOcc_leftLift w hw1 hsite
    · exact reconstructOcc_rightLift w hw2 hsite

private lemma reconstructOcc_jumpRight (w : ParticleHoleConfig) (rem : Bool) (x : ℤ) :
    reconstructOccFromBond (particleHoleJumpRight w rem) x =
      if x = w.doubleBond then rem
      else if x = w.doubleBond + 1 then true
      else if x = w.doubleBond + 2 then w.site (w.doubleBond + 1)
      else if x < w.doubleBond then w.site x
      else w.site (x - 1) := by
  dsimp only [reconstructOccFromBond, particleHoleJumpRight, particleHoleSetSite]
  by_cases h0 : x = w.doubleBond
  · subst h0; split_ifs <;> first | rfl | omega
  · by_cases h1 : x = w.doubleBond + 1
    · subst h1; split_ifs <;> first | rfl | omega
    · by_cases h2 : x = w.doubleBond + 2
      · subst h2; split_ifs <;> first | rfl | omega
      · split_ifs <;> first | rfl | omega

private lemma reconstructOcc_jumpLeft (w : ParticleHoleConfig) (rem : Bool) (x : ℤ) :
    reconstructOccFromBond (particleHoleJumpLeft w rem) x =
      if x = w.doubleBond - 1 then w.site (w.doubleBond - 1)
      else if x = w.doubleBond then false
      else if x = w.doubleBond + 1 then rem
      else if x < w.doubleBond - 1 then w.site x
      else w.site (x - 1) := by
  dsimp only [reconstructOccFromBond, particleHoleJumpLeft, particleHoleSetSite]
  by_cases hm1 : x = w.doubleBond - 1
  · subst hm1; split_ifs <;> first | rfl | omega
  · by_cases h0 : x = w.doubleBond
    · subst h0; split_ifs <;> first | rfl | omega
    · by_cases h1 : x = w.doubleBond + 1
      · subst h1; split_ifs <;> first | rfl | omega
      · split_ifs <;> first | rfl | omega

private lemma vlt_movePtr_right_eq_leftLift {c : FullLineNNConfig}
    (hp : c.occ c.ptr = true) (hp1 : c.occ (c.ptr + 1) = true) :
    fullLineNNMovePtr c (c.ptr + 1) =
      particleHoleLeftLift (particleHoleJumpRight (vltToParticleHole c) true) := by
  have hb : fullLineNNActiveBond c = c.ptr := by simp [fullLineNNActiveBond_def, hp]
  ext x
  · dsimp only [fullLineNNMovePtr, particleHoleLeftLift]
    rw [reconstructOcc_jumpRight]
    simp only [vltToParticleHole, hb]
    by_cases h0 : x = c.ptr
    · subst h0; simp only [hp, ↓reduceIte]
    · by_cases h1 : x = c.ptr + 1
      · subst h1; simp only [h0, hp1, ↓reduceIte]
      · by_cases h2 : x = c.ptr + 2
        · subst h2; split_ifs <;> first | rfl | omega | (congr 1; omega)
        · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · dsimp only [fullLineNNMovePtr, particleHoleLeftLift, particleHoleJumpRight, vltToParticleHole]
    rw [hb]

private lemma vlt_movePtr_left_eq_rightLift {c : FullLineNNConfig}
    (hp : c.occ c.ptr = false) (hm1 : c.occ (c.ptr - 1) = false) :
    fullLineNNMovePtr c (c.ptr - 1) =
      particleHoleRightLift (particleHoleJumpLeft (vltToParticleHole c) false) := by
  have hb : fullLineNNActiveBond c = c.ptr - 1 := by simp [fullLineNNActiveBond_def, hp]
  ext x
  · dsimp only [fullLineNNMovePtr, particleHoleRightLift]
    rw [reconstructOcc_jumpLeft]
    simp only [vltToParticleHole, hb]
    by_cases hm2 : x = c.ptr - 1 - 1
    · subst hm2; split_ifs <;> first | rfl | omega
    · by_cases hm1' : x = c.ptr - 1
      · subst hm1'; split_ifs <;> first | rfl | omega
      · by_cases h0 : x = c.ptr
        · subst h0; split_ifs <;> first | rfl | omega
        · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · dsimp only [fullLineNNMovePtr, particleHoleRightLift, particleHoleJumpLeft, vltToParticleHole]
    rw [hb]; omega

private lemma vlt_swap_right_left_eq_rightLift {c : FullLineNNConfig}
    (hp : c.occ c.ptr = true) (hp1 : c.occ (c.ptr + 1) = false) :
    fullLineNNSwap c c.ptr (c.ptr + 1) c.ptr =
      particleHoleRightLift (particleHoleJumpLeft (vltToParticleHole c) true) := by
  have hb : fullLineNNActiveBond c = c.ptr := by simp [fullLineNNActiveBond_def, hp]
  ext x
  · dsimp only [fullLineNNSwap, particleHoleRightLift]
    rw [reconstructOcc_jumpLeft]
    simp only [vltToParticleHole, hb]
    by_cases hm1 : x = c.ptr - 1
    · subst hm1; split_ifs <;> first | rfl | omega
    · by_cases h0 : x = c.ptr
      · subst h0; simp only [hm1, hp1, ↓reduceIte]
      · by_cases h1 : x = c.ptr + 1
        · subst h1; simp only [hm1, h0, hp, ↓reduceIte]
        · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · dsimp only [fullLineNNSwap, particleHoleRightLift, particleHoleJumpLeft, vltToParticleHole]
    rw [hb]; omega

private lemma vlt_swap_right_right_eq_leftLift {c : FullLineNNConfig}
    (hp : c.occ c.ptr = true) (hp1 : c.occ (c.ptr + 1) = false) :
    fullLineNNSwap c c.ptr (c.ptr + 1) (c.ptr + 1) =
      particleHoleLeftLift (particleHoleJumpRight (vltToParticleHole c) false) := by
  have hb : fullLineNNActiveBond c = c.ptr := by simp [fullLineNNActiveBond_def, hp]
  ext x
  · dsimp only [fullLineNNSwap, particleHoleLeftLift]
    rw [reconstructOcc_jumpRight]
    simp only [vltToParticleHole, hb]
    by_cases h0 : x = c.ptr
    · subst h0; simp only [hp1, ↓reduceIte]
    · by_cases h1 : x = c.ptr + 1
      · subst h1; simp only [h0, hp, ↓reduceIte]
      · by_cases h2 : x = c.ptr + 2
        · subst h2; split_ifs <;> first | rfl | omega | (congr 1; omega)
        · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · dsimp only [fullLineNNSwap, particleHoleLeftLift, particleHoleJumpRight, vltToParticleHole]
    rw [hb]

private lemma vlt_swap_left_left_eq_rightLift {c : FullLineNNConfig}
    (hp : c.occ c.ptr = false) (hm1 : c.occ (c.ptr - 1) = true) :
    fullLineNNSwap c (c.ptr - 1) c.ptr (c.ptr - 1) =
      particleHoleRightLift (particleHoleJumpLeft (vltToParticleHole c) true) := by
  have hb : fullLineNNActiveBond c = c.ptr - 1 := by simp [fullLineNNActiveBond_def, hp]
  ext x
  · dsimp only [fullLineNNSwap, particleHoleRightLift]
    rw [reconstructOcc_jumpLeft]
    simp only [vltToParticleHole, hb]
    by_cases hm2 : x = c.ptr - 1 - 1
    · subst hm2; split_ifs <;> first | rfl | omega
    · by_cases hm1' : x = c.ptr - 1
      · subst hm1'; split_ifs <;> first | rfl | omega
      · by_cases h0 : x = c.ptr
        · subst h0; split_ifs <;> first | rfl | omega
        · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · dsimp only [fullLineNNSwap, particleHoleRightLift, particleHoleJumpLeft, vltToParticleHole]
    rw [hb]; omega

private lemma vlt_swap_left_right_eq_leftLift {c : FullLineNNConfig}
    (hp : c.occ c.ptr = false) (hm1 : c.occ (c.ptr - 1) = true) :
    fullLineNNSwap c (c.ptr - 1) c.ptr c.ptr =
      particleHoleLeftLift (particleHoleJumpRight (vltToParticleHole c) false) := by
  have hb : fullLineNNActiveBond c = c.ptr - 1 := by simp [fullLineNNActiveBond_def, hp]
  ext x
  · dsimp only [fullLineNNSwap, particleHoleLeftLift]
    rw [reconstructOcc_jumpRight]
    simp only [vltToParticleHole, hb]
    by_cases hm1' : x = c.ptr - 1
    · subst hm1'; simp only [hp, ↓reduceIte]
    · by_cases h0 : x = c.ptr
      · subst h0; split_ifs <;> first | rfl | omega
      · by_cases h1 : x = c.ptr + 1
        · subst h1; split_ifs <;> first | rfl | omega | (congr 1; omega)
        · split_ifs <;> first | rfl | omega | (congr 1; omega)
  · dsimp only [fullLineNNSwap, particleHoleLeftLift, particleHoleJumpRight, vltToParticleHole]
    rw [hb]; omega

private lemma leftLift_ne_rightLift {u w : ParticleHoleConfig} (hu : u.pair.1 = true)
    (hu_site : u.site u.doubleBond = u.pair.2) (hw : w.pair.2 = false)
    (hw_site : w.site w.doubleBond = w.pair.2) :
    particleHoleLeftLift u ≠ particleHoleRightLift w := by
  intro heq
  have hproj : u = w := by
    have hv := congrArg vltToParticleHole heq
    rwa [reconstructOcc_leftLift u hu hu_site, reconstructOcc_rightLift w hw hw_site] at hv
  subst hproj
  have hptr := congrArg FullLineNNConfig.ptr heq
  simp [particleHoleLeftLift, particleHoleRightLift] at hptr

private lemma fiber_sum_of_leftLift {u w' : ParticleHoleConfig} (hu : u.pair.1 = true)
    (hu_site : u.site u.doubleBond = u.pair.2) (hw'_site : w'.site w'.doubleBond = w'.pair.2) :
    (if w'.pair.1 = true then
        indicatorEq (particleHoleLeftLift w') (particleHoleLeftLift u) 1 else 0) +
      (if w'.pair.2 = false then
        indicatorEq (particleHoleRightLift w') (particleHoleLeftLift u) 1 else 0) =
      indicatorEq w' u 1 := by
  classical
  simp only [indicatorEq_eq_ite]
  have hR : (if w'.pair.2 = false then
      (if particleHoleRightLift w' = particleHoleLeftLift u then (1 : ℝ) else 0) else 0) = 0 := by
    split_ifs with h2 heq
    · exact absurd heq.symm (leftLift_ne_rightLift hu hu_site h2 hw'_site)
    · rfl
    · rfl
  rw [hR, add_zero]
  by_cases h1 : w'.pair.1 = true
  · simp only [h1, ↓reduceIte]
    have hiff : particleHoleLeftLift w' = particleHoleLeftLift u ↔ w' = u := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
      have hv := congrArg vltToParticleHole heq
      rw [reconstructOcc_leftLift w' h1 hw'_site, reconstructOcc_leftLift u hu hu_site] at hv
      exact hv
    by_cases hwu : w' = u
    · simp [hwu]
    · simp [hwu, mt hiff.mp hwu]
  · simp only [h1]
    have hne : w' ≠ u := fun heq ↦ h1 (by rw [heq]; exact hu)
    simp [hne]

private lemma fiber_sum_of_rightLift {v w' : ParticleHoleConfig} (hv : v.pair.2 = false)
    (hv_site : v.site v.doubleBond = v.pair.2) (hw'_site : w'.site w'.doubleBond = w'.pair.2) :
    (if w'.pair.1 = true then
        indicatorEq (particleHoleLeftLift w') (particleHoleRightLift v) 1 else 0) +
      (if w'.pair.2 = false then
        indicatorEq (particleHoleRightLift w') (particleHoleRightLift v) 1 else 0) =
      indicatorEq w' v 1 := by
  classical
  simp only [indicatorEq_eq_ite]
  have hL : (if w'.pair.1 = true then
      (if particleHoleLeftLift w' = particleHoleRightLift v then (1 : ℝ) else 0) else 0) = 0 := by
    split_ifs with h1 heq
    · exact absurd heq (leftLift_ne_rightLift h1 hw'_site hv hv_site)
    · rfl
    · rfl
  rw [hL, zero_add]
  by_cases h2 : w'.pair.2 = false
  · simp only [h2, ↓reduceIte]
    have hiff : particleHoleRightLift w' = particleHoleRightLift v ↔ w' = v := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
      have hv' := congrArg vltToParticleHole heq
      rw [reconstructOcc_rightLift w' h2 hw'_site, reconstructOcc_rightLift v hv hv_site] at hv'
      exact hv'
    by_cases hwv : w' = v
    · simp [hwv]
    · simp [hwv, mt hiff.mp hwv]
  · simp only [h2]
    have hne : w' ≠ v := fun heq ↦ h2 (by rw [heq]; exact hv)
    simp [hne]

private lemma fiber_sum_of_swap {v u w' : ParticleHoleConfig} (hv : v.pair.2 = false)
    (hv_site : v.site v.doubleBond = v.pair.2) (hu : u.pair.1 = true)
    (hu_site : u.site u.doubleBond = u.pair.2) (hw'_site : w'.site w'.doubleBond = w'.pair.2) :
    (if w'.pair.1 = true then
        indicatorEq (particleHoleLeftLift w') (particleHoleRightLift v) (1 / 2 : ℝ) +
          indicatorEq (particleHoleLeftLift w') (particleHoleLeftLift u) (1 - (1 / 2 : ℝ))
      else 0) +
    (if w'.pair.2 = false then
        indicatorEq (particleHoleRightLift w') (particleHoleRightLift v) (1 / 2 : ℝ) +
          indicatorEq (particleHoleRightLift w') (particleHoleLeftLift u) (1 - (1 / 2 : ℝ))
      else 0) =
      indicatorEq w' v (1 / 2 : ℝ) + indicatorEq w' u (1 / 2 : ℝ) := by
  classical
  have hR := fiber_sum_of_rightLift (w' := w') hv hv_site hw'_site
  have hL := fiber_sum_of_leftLift (w' := w') hu hu_site hw'_site
  simp only [indicatorEq_eq_ite] at hR hL ⊢
  calc
    (if w'.pair.1 = true then
        (if particleHoleLeftLift w' = particleHoleRightLift v then (1 / 2 : ℝ) else 0) +
          (if particleHoleLeftLift w' = particleHoleLeftLift u then 1 - (1 / 2 : ℝ) else 0)
      else 0) +
    (if w'.pair.2 = false then
        (if particleHoleRightLift w' = particleHoleRightLift v then (1 / 2 : ℝ) else 0) +
          (if particleHoleRightLift w' = particleHoleLeftLift u then 1 - (1 / 2 : ℝ) else 0)
      else 0)
        = (1 / 2 : ℝ) *
            ((if w'.pair.1 = true then
                (if particleHoleLeftLift w' = particleHoleRightLift v then (1 : ℝ) else 0)
              else 0) +
              (if w'.pair.2 = false then
                (if particleHoleRightLift w' = particleHoleRightLift v then (1 : ℝ) else 0)
              else 0)) +
          (1 / 2 : ℝ) *
            ((if w'.pair.1 = true then
                (if particleHoleLeftLift w' = particleHoleLeftLift u then (1 : ℝ) else 0)
              else 0) +
              (if w'.pair.2 = false then
                (if particleHoleRightLift w' = particleHoleLeftLift u then (1 : ℝ) else 0)
              else 0)) := by
          split_ifs <;> ring
    _ = (1 / 2 : ℝ) * (if w' = v then 1 else 0) +
          (1 / 2 : ℝ) * (if w' = u then 1 else 0) := by rw [hR, hL]
    _ = (if w' = v then (1 / 2 : ℝ) else 0) + (if w' = u then (1 / 2 : ℝ) else 0) := by
          split_ifs <;> ring

private lemma particleHoleJumpRight_site_doubleBond (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpRight w rem).site (particleHoleJumpRight w rem).doubleBond =
      (particleHoleJumpRight w rem).pair.2 := by
  simp [particleHoleJumpRight, particleHoleSetSite]

private lemma particleHoleJumpLeft_site_doubleBond (w : ParticleHoleConfig) (rem : Bool) :
    (particleHoleJumpLeft w rem).site (particleHoleJumpLeft w rem).doubleBond =
      (particleHoleJumpLeft w rem).pair.2 := by
  simp [particleHoleJumpLeft, particleHoleSetSite]

/-- **Exact Markov Lumpability (`VLT` at `α = 1 / 2` ↦ `TSAW(b)`)** (`HydroPhys.tex` lines
455–488, Fig. 2(b)–(c)): summing the one-step transition probabilities of the full-line
nearest-neighbor lifted TASEP at `α = 1 / 2` over the preimage fiber `{c' | vltToParticleHole c' =
w'}` yields `particleHoleStepProb (vltToParticleHole c) w'` for every `c` and canonical `w'`
(`w'.site w'.doubleBond = w'.pair.2`). -/
theorem fullLineNN_pushforward_particleHole (c : FullLineNNConfig) (w' : ParticleHoleConfig)
    (hw' : w'.site w'.doubleBond = w'.pair.2) :
    (if w'.pair.1 = true then fullLineNNStepProb (1 / 2) c (particleHoleLeftLift w') else 0) +
      (if w'.pair.2 = false then fullLineNNStepProb (1 / 2) c (particleHoleRightLift w') else 0) =
      particleHoleStepProb (vltToParticleHole c) w' := by
  by_cases hp : c.occ c.ptr = true
  · have hb : fullLineNNActiveBond c = c.ptr := by simp [fullLineNNActiveBond_def, hp]
    by_cases hp1 : c.occ (c.ptr + 1) = true
    · have hw : (vltToParticleHole c).pair = (true, true) := by
        simp [vltToParticleHole, hb, hp, hp1]
      rw [particleHoleStepProb_def, hw]
      simp only [fullLineNNStepProb_eq_eight (1 / 2) hp hp1,
        vlt_movePtr_right_eq_leftLift hp hp1]
      exact fiber_sum_of_leftLift (u := particleHoleJumpRight (vltToParticleHole c) true)
        (w' := w') rfl (particleHoleJumpRight_site_doubleBond _ true) hw'
    · have hp1f : c.occ (c.ptr + 1) = false := by cases h : c.occ (c.ptr + 1) <;> simp_all
      have hw : (vltToParticleHole c).pair = (true, false) := by
        simp [vltToParticleHole, hb, hp, hp1f]
      rw [particleHoleStepProb_def, hw]
      simp only [fullLineNNStepProb_eq_ten_right (1 / 2) hp hp1f,
        vlt_swap_right_left_eq_rightLift hp hp1f, vlt_swap_right_right_eq_leftLift hp hp1f]
      exact fiber_sum_of_swap (v := particleHoleJumpLeft (vltToParticleHole c) true)
        (u := particleHoleJumpRight (vltToParticleHole c) false) (w' := w')
        rfl (particleHoleJumpLeft_site_doubleBond _ true)
        rfl (particleHoleJumpRight_site_doubleBond _ false) hw'
  · have hpf : c.occ c.ptr = false := by cases h : c.occ c.ptr <;> simp_all
    have hb : fullLineNNActiveBond c = c.ptr - 1 := by simp [fullLineNNActiveBond_def, hpf]
    by_cases hm1 : c.occ (c.ptr - 1) = false
    · have hw : (vltToParticleHole c).pair = (false, false) := by
        simp [vltToParticleHole, hb, hpf, hm1]
      rw [particleHoleStepProb_def, hw]
      simp only [fullLineNNStepProb_eq_nine (1 / 2) hpf hm1,
        vlt_movePtr_left_eq_rightLift hpf hm1]
      exact fiber_sum_of_rightLift (v := particleHoleJumpLeft (vltToParticleHole c) false)
        (w' := w') rfl (particleHoleJumpLeft_site_doubleBond _ false) hw'
    · have hm1t : c.occ (c.ptr - 1) = true := by cases h : c.occ (c.ptr - 1) <;> simp_all
      have hw : (vltToParticleHole c).pair = (true, false) := by
        simp [vltToParticleHole, hb, hpf, hm1t]
      rw [particleHoleStepProb_def, hw]
      simp only [fullLineNNStepProb_eq_ten_left (1 / 2) hpf hm1t,
        vlt_swap_left_left_eq_rightLift hpf hm1t, vlt_swap_left_right_eq_leftLift hpf hm1t]
      exact fiber_sum_of_swap (v := particleHoleJumpLeft (vltToParticleHole c) true)
        (u := particleHoleJumpRight (vltToParticleHole c) false) (w' := w')
        rfl (particleHoleJumpLeft_site_doubleBond _ true)
        rfl (particleHoleJumpRight_site_doubleBond _ false) hw'

end ParticleHoleEquivalence

end Papers.arxiv_2503_10575
