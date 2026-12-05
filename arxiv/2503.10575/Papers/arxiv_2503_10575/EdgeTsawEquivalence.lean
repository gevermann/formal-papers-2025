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
# Edge-Local-Time `TSAW(a)` and Normalized `TSAW(b)` Markov Equivalence

Formalization of the Tóth (1995) zero-temperature edge-local-time true self-avoiding random walk
`TSAW(a)` and its exact Markov equivalence with the Tóth–Werner (1998) particle–hole model `TSAW(b)`
and full-line nearest-neighbor lifted TASEP `TSAW(c)` (`HydroPhys.tex` lines 428–488 and Fig.
2(a)–(c) in `TSARW_mapping_a_b.png`):

1. **Canonical `TSAW(b)` normalization (`particleHoleNorm`, `particleHoleNormStepProb`)**:
   normalizes the unused `site doubleBond` slot to `false` and lifts
   `fullLineNN_pushforward_particleHole` to `fullLineNN_pushforward_particleHoleNorm`, unifying
   the target kernel for `TSAW(c)` and `TSAW(a)`.
2. **Tóth (1995) zero-temperature edge-local-time `TSAW(a)`**:
   `EdgeTsawConfig`, `IsValidEdgeTsaw`, `edgeTsawStepProb`, height-difference map
   `edgeTsawToParticleHole`, invariant preservation (`isValidEdgeTsaw_stepLeft`,
   `isValidEdgeTsaw_stepRight`), and exact Markov pushforward `edgeTsaw_pushforward_particleHole`.
3. **Fig. 2(a)–(c) initial-state agreement (`t = 0`)**:
   `fig2aInitConfig_isValid`, `fig2cFullLineShifted`, and `fig2a_matches_fig2c_init`.

## Source correspondence

* `HydroPhys.tex` lines 428–454, Fig. 2(a)–(b): `EdgeTsawConfig`, `IsValidEdgeTsaw`,
  `edgeTsawStepProb`, `fig2aInitConfig`, `fig2aInitConfig_isValid`, `edgeTsawToParticleHole`,
  `isValidEdgeTsaw_stepLeft`, `isValidEdgeTsaw_stepRight`, `edgeTsaw_pushforward_particleHole`.
* `HydroPhys.tex` lines 443–488, Fig. 2(a)–(c) (`TSARW_mapping_a_b.png`): `particleHoleNorm`,
  `particleHoleNormStepProb`, `fullLineNN_pushforward_particleHoleNorm`, `fig2cFullLineShifted`,
  `fig2a_matches_fig2c_init`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_10575

/-! ### 1. Canonical `TSAW(b)` Normalization and `VLT` Pushforward Bridge -/

section ParticleHoleNormalized

/-- Canonical `TSAW(b)` representative normalizing the totalized `site doubleBond` slot to
`false` (since `doubleBond` holds `pair` rather than a single item). -/
def particleHoleNorm (w : ParticleHoleConfig) : ParticleHoleConfig where
  site k := if k = w.doubleBond then false else w.site k
  doubleBond := w.doubleBond
  pair := w.pair

@[simp, grind =]
lemma particleHoleNorm_doubleBond (w : ParticleHoleConfig) :
    (particleHoleNorm w).doubleBond = w.doubleBond := by rfl

@[simp, grind =]
lemma particleHoleNorm_pair (w : ParticleHoleConfig) :
    (particleHoleNorm w).pair = w.pair := by rfl

lemma particleHoleNorm_site_apply (w : ParticleHoleConfig) (k : ℤ) :
    (particleHoleNorm w).site k = if k = w.doubleBond then false else w.site k := by rfl

/-- Normalized one-step transition probability of `TSAW(b)` on canonical representatives. -/
noncomputable def particleHoleNormStepProb (w w' : ParticleHoleConfig) : ℝ :=
  match w.pair with
  | (true, true) => indicatorEq (particleHoleNorm (particleHoleJumpRight w true)) w' 1
  | (false, false) => indicatorEq (particleHoleNorm (particleHoleJumpLeft w false)) w' 1
  | (true, false) =>
      indicatorEq (particleHoleNorm (particleHoleJumpLeft w true)) w' (1 / 2 : ℝ) +
        indicatorEq (particleHoleNorm (particleHoleJumpRight w false)) w' (1 / 2 : ℝ)
  | (false, true) =>
      indicatorEq (particleHoleNorm (particleHoleJumpLeft w true)) w' (1 / 2 : ℝ) +
        indicatorEq (particleHoleNorm (particleHoleJumpRight w false)) w' (1 / 2 : ℝ)

lemma particleHoleNormStepProb_def (w w' : ParticleHoleConfig) :
    particleHoleNormStepProb w w' =
      match w.pair with
      | (true, true) => indicatorEq (particleHoleNorm (particleHoleJumpRight w true)) w' 1
      | (false, false) => indicatorEq (particleHoleNorm (particleHoleJumpLeft w false)) w' 1
      | (true, false) =>
          indicatorEq (particleHoleNorm (particleHoleJumpLeft w true)) w' (1 / 2 : ℝ) +
            indicatorEq (particleHoleNorm (particleHoleJumpRight w false)) w' (1 / 2 : ℝ)
      | (false, true) =>
          indicatorEq (particleHoleNorm (particleHoleJumpLeft w true)) w' (1 / 2 : ℝ) +
            indicatorEq (particleHoleNorm (particleHoleJumpRight w false)) w' (1 / 2 : ℝ) := by
  rfl

private def particleHoleUnnormSlot (w : ParticleHoleConfig) : ParticleHoleConfig where
  site k := if k = w.doubleBond then w.pair.2 else w.site k
  doubleBond := w.doubleBond
  pair := w.pair

@[simp] private lemma particleHoleUnnormSlot_doubleBond (w : ParticleHoleConfig) :
    (particleHoleUnnormSlot w).doubleBond = w.doubleBond := by rfl

@[simp] private lemma particleHoleUnnormSlot_pair (w : ParticleHoleConfig) :
    (particleHoleUnnormSlot w).pair = w.pair := by rfl

private lemma particleHoleJumpLeft_norm (w : ParticleHoleConfig) (rem : Bool) :
    particleHoleJumpLeft (particleHoleNorm w) rem = particleHoleJumpLeft w rem := by
  ext k
  · simp only [particleHoleJumpLeft_site, particleHoleNorm_doubleBond, particleHoleNorm_site_apply,
      particleHoleSetSite_apply]
    by_cases h1 : k = w.doubleBond - 1 <;> by_cases h2 : k = w.doubleBond <;> simp [h1, h2]
  · simp
  · simp only [particleHoleJumpLeft_pair, particleHoleNorm_doubleBond, particleHoleNorm_site_apply]
    have hne : w.doubleBond - 1 ≠ w.doubleBond := by omega
    simp [hne]
  · simp [particleHoleJumpLeft_pair]

private lemma particleHoleJumpRight_norm (w : ParticleHoleConfig) (rem : Bool) :
    particleHoleJumpRight (particleHoleNorm w) rem = particleHoleJumpRight w rem := by
  ext k
  · simp only [particleHoleJumpRight_site, particleHoleNorm_doubleBond, particleHoleNorm_site_apply,
      particleHoleSetSite_apply]
    by_cases h1 : k = w.doubleBond <;> simp [h1]
  · simp
  · simp [particleHoleJumpRight_pair]
  · simp only [particleHoleJumpRight_pair, particleHoleNorm_doubleBond, particleHoleNorm_site_apply]
    have hne : w.doubleBond + 1 ≠ w.doubleBond := by omega
    simp [hne]

/-- `particleHoleNormStepProb` depends only on the normalized class `particleHoleNorm w`. -/
theorem particleHoleNormStepProb_norm_left (w w' : ParticleHoleConfig) :
    particleHoleNormStepProb (particleHoleNorm w) w' = particleHoleNormStepProb w w' := by
  rw [particleHoleNormStepProb_def, particleHoleNormStepProb_def, particleHoleNorm_pair]
  cases w.pair with
  | mk a b =>
    cases a <;> cases b <;>
      simp only [particleHoleJumpLeft_norm, particleHoleJumpRight_norm]

private lemma indicatorEq_jumpLeft_unnorm {u w' : ParticleHoleConfig} (rem : Bool)
    (hw' : w'.site w'.doubleBond = false) (v : ℝ) :
    indicatorEq (particleHoleUnnormSlot w') (particleHoleJumpLeft u rem) v =
      indicatorEq (particleHoleNorm (particleHoleJumpLeft u rem)) w' v := by
  classical
  simp only [indicatorEq_eq_ite]
  have hiff : particleHoleUnnormSlot w' = particleHoleJumpLeft u rem ↔
      particleHoleNorm (particleHoleJumpLeft u rem) = w' := by
    constructor
    · intro h
      have hs := congrArg ParticleHoleConfig.site h
      have hb := congrArg ParticleHoleConfig.doubleBond h
      have hp1 := congrArg (fun z ↦ z.pair.1) h
      have hp2 := congrArg (fun z ↦ z.pair.2) h
      simp only [particleHoleUnnormSlot_doubleBond] at hb
      simp only [particleHoleUnnormSlot_pair] at hp1 hp2
      ext k
      · by_cases hk : k = w'.doubleBond
        · rw [particleHoleNorm_site_apply, ← hb]
          simp only [hk, ↓reduceIte, hw']
        · have hsk := congrFun hs k
          rw [particleHoleNorm_site_apply, ← hb]
          simp only [hk, ↓reduceIte]
          simpa [particleHoleUnnormSlot, hk] using hsk.symm
      · exact hb.symm
      · exact hp1.symm
      · exact hp2.symm
    · intro h
      have hs := congrArg ParticleHoleConfig.site h
      have hb := congrArg ParticleHoleConfig.doubleBond h
      have hp1 := congrArg (fun z ↦ z.pair.1) h
      have hp2 := congrArg (fun z ↦ z.pair.2) h
      rw [particleHoleNorm_doubleBond] at hb
      rw [particleHoleNorm_pair] at hp1 hp2
      ext k
      · by_cases hk : k = w'.doubleBond
        · subst hk
          have hslot : (particleHoleJumpLeft u rem).site w'.doubleBond = w'.pair.2 := by
            rw [← hb]
            calc (particleHoleJumpLeft u rem).site (particleHoleJumpLeft u rem).doubleBond
                = (particleHoleJumpLeft u rem).pair.2 := by
                  simp [particleHoleJumpLeft_site, particleHoleJumpLeft_doubleBond,
                    particleHoleJumpLeft_pair, particleHoleSetSite_apply]
              _ = w'.pair.2 := hp2
          rw [hslot]
          simp [particleHoleUnnormSlot]
        · have hsk := congrFun hs k
          simp only [particleHoleNorm_site_apply, hb, hk, ↓reduceIte] at hsk
          simpa [particleHoleUnnormSlot, hk] using hsk.symm
      · exact hb.symm
      · exact hp1.symm
      · exact hp2.symm
  by_cases h1 : particleHoleUnnormSlot w' = particleHoleJumpLeft u rem
  · simp [h1, hiff.mp h1]
  · have h2 : particleHoleNorm (particleHoleJumpLeft u rem) ≠ w' := fun heq ↦ h1 (hiff.mpr heq)
    simp [h1, h2]

private lemma indicatorEq_jumpRight_unnorm {u w' : ParticleHoleConfig} (rem : Bool)
    (hw' : w'.site w'.doubleBond = false) (v : ℝ) :
    indicatorEq (particleHoleUnnormSlot w') (particleHoleJumpRight u rem) v =
      indicatorEq (particleHoleNorm (particleHoleJumpRight u rem)) w' v := by
  classical
  simp only [indicatorEq_eq_ite]
  have hiff : particleHoleUnnormSlot w' = particleHoleJumpRight u rem ↔
      particleHoleNorm (particleHoleJumpRight u rem) = w' := by
    constructor
    · intro h
      have hs := congrArg ParticleHoleConfig.site h
      have hb := congrArg ParticleHoleConfig.doubleBond h
      have hp1 := congrArg (fun z ↦ z.pair.1) h
      have hp2 := congrArg (fun z ↦ z.pair.2) h
      simp only [particleHoleUnnormSlot_doubleBond] at hb
      simp only [particleHoleUnnormSlot_pair] at hp1 hp2
      ext k
      · by_cases hk : k = w'.doubleBond
        · rw [particleHoleNorm_site_apply, ← hb]
          simp only [hk, ↓reduceIte, hw']
        · have hsk := congrFun hs k
          rw [particleHoleNorm_site_apply, ← hb]
          simp only [hk, ↓reduceIte]
          simpa [particleHoleUnnormSlot, hk] using hsk.symm
      · exact hb.symm
      · exact hp1.symm
      · exact hp2.symm
    · intro h
      have hs := congrArg ParticleHoleConfig.site h
      have hb := congrArg ParticleHoleConfig.doubleBond h
      have hp1 := congrArg (fun z ↦ z.pair.1) h
      have hp2 := congrArg (fun z ↦ z.pair.2) h
      rw [particleHoleNorm_doubleBond] at hb
      rw [particleHoleNorm_pair] at hp1 hp2
      ext k
      · by_cases hk : k = w'.doubleBond
        · subst hk
          have hne : u.doubleBond + 1 ≠ u.doubleBond := by omega
          have hslot : (particleHoleJumpRight u rem).site w'.doubleBond = w'.pair.2 := by
            rw [← hb]
            calc (particleHoleJumpRight u rem).site (particleHoleJumpRight u rem).doubleBond
                = (particleHoleJumpRight u rem).pair.2 := by
                  simp [particleHoleJumpRight_site, particleHoleJumpRight_doubleBond,
                    particleHoleJumpRight_pair, particleHoleSetSite_apply, hne]
              _ = w'.pair.2 := hp2
          rw [hslot]
          simp [particleHoleUnnormSlot]
        · have hsk := congrFun hs k
          simp only [particleHoleNorm_site_apply, hb, hk, ↓reduceIte] at hsk
          simpa [particleHoleUnnormSlot, hk] using hsk.symm
      · exact hb.symm
      · exact hp1.symm
      · exact hp2.symm
  by_cases h1 : particleHoleUnnormSlot w' = particleHoleJumpRight u rem
  · simp [h1, hiff.mp h1]
  · have h2 : particleHoleNorm (particleHoleJumpRight u rem) ≠ w' := fun heq ↦ h1 (hiff.mpr heq)
    simp [h1, h2]

private lemma lift_unnormSlot_left (w : ParticleHoleConfig) :
    particleHoleLeftLift (particleHoleUnnormSlot w) = particleHoleLeftLift w := by
  ext x
  · simp only [particleHoleLeftLift_occ, particleHoleUnnormSlot_doubleBond,
      particleHoleUnnormSlot_pair]
    split_ifs with h1 h2 h3
    · have hne : x ≠ w.doubleBond := by omega
      simp [particleHoleUnnormSlot, hne]
    · rfl
    · rfl
    · have hne : x - 1 ≠ w.doubleBond := by omega
      simp [particleHoleUnnormSlot, hne]
  · simp

private lemma lift_unnormSlot_right (w : ParticleHoleConfig) :
    particleHoleRightLift (particleHoleUnnormSlot w) = particleHoleRightLift w := by
  ext x
  · simp only [particleHoleRightLift_occ, particleHoleUnnormSlot_doubleBond,
      particleHoleUnnormSlot_pair]
    split_ifs with h1 h2 h3
    · have hne : x ≠ w.doubleBond := by omega
      simp [particleHoleUnnormSlot, hne]
    · rfl
    · rfl
    · have hne : x - 1 ≠ w.doubleBond := by omega
      simp [particleHoleUnnormSlot, hne]
  · simp

/-- Normalized Markov pushforward (`VLT` at `α = 1 / 2` ↦ normalized `TSAW(b)`), landing in the
exact same `particleHoleNormStepProb` kernel as `edgeTsaw_pushforward_particleHole`. -/
theorem fullLineNN_pushforward_particleHoleNorm (c : FullLineNNConfig) (w' : ParticleHoleConfig)
    (hw' : w'.site w'.doubleBond = false) :
    (if w'.pair.1 = true then fullLineNNStepProb (1 / 2) c (particleHoleLeftLift w') else 0) +
      (if w'.pair.2 = false then fullLineNNStepProb (1 / 2) c (particleHoleRightLift w') else 0) =
      particleHoleNormStepProb (particleHoleNorm (vltToParticleHole c)) w' := by
  have hun : (particleHoleUnnormSlot w').site (particleHoleUnnormSlot w').doubleBond =
      (particleHoleUnnormSlot w').pair.2 := by simp [particleHoleUnnormSlot]
  have hpush := fullLineNN_pushforward_particleHole c (particleHoleUnnormSlot w') hun
  simp only [particleHoleUnnormSlot_pair, lift_unnormSlot_left, lift_unnormSlot_right] at hpush
  rw [hpush, particleHoleNormStepProb_norm_left]
  rw [particleHoleStepProb_def, particleHoleNormStepProb_def]
  cases hpair : (vltToParticleHole c).pair with
  | mk a b =>
    cases a <;> cases b
    · simp only [indicatorEq_jumpLeft_unnorm _ hw']
    · simp only [indicatorEq_jumpLeft_unnorm _ hw', indicatorEq_jumpRight_unnorm _ hw']
    · simp only [indicatorEq_jumpLeft_unnorm _ hw', indicatorEq_jumpRight_unnorm _ hw']
    · simp only [indicatorEq_jumpRight_unnorm _ hw']

end ParticleHoleNormalized

/-! ### 2. Tóth (1995) Zero-Temperature Edge-Local-Time `TSAW(a)` (Fig. 2(a)–(b)) -/

section EdgeTsawEquivalence

/-- Configuration of the Tóth (1995) zero-temperature edge-local-time `TSAW(a)` on `ℤ`
(`HydroPhys.tex` lines 428–445, Fig. 2(a)): a walker at site `walker : ℤ` and edge crossing
counts `localTime : ℤ → ℕ`. -/
structure EdgeTsawConfig where
  /-- Current walker site on `ℤ`. -/
  walker : ℤ
  /-- Number of crossings recorded on each edge `{e, e + 1}`. -/
  localTime : ℤ → ℕ

/-- Extensionality for `EdgeTsawConfig`. -/
@[ext] theorem EdgeTsawConfig.ext {s₁ s₂ : EdgeTsawConfig}
    (hw : s₁.walker = s₂.walker) (hl : s₁.localTime = s₂.localTime) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hw; cases hl; rfl

/-- Left-step outcome in `TSAW(a)`: walker moves from `s.walker` to `s.walker - 1` and
increments `localTime (s.walker - 1)` by `1`. -/
def edgeTsawStepLeft (s : EdgeTsawConfig) : EdgeTsawConfig where
  walker := s.walker - 1
  localTime e := if e = s.walker - 1 then s.localTime e + 1 else s.localTime e

/-- Right-step outcome in `TSAW(a)`: walker moves from `s.walker` to `s.walker + 1` and
increments `localTime s.walker` by `1`. -/
def edgeTsawStepRight (s : EdgeTsawConfig) : EdgeTsawConfig where
  walker := s.walker + 1
  localTime e := if e = s.walker then s.localTime e + 1 else s.localTime e

/-- One-step transition probability `K_edge(s, s')` of zero-temperature `TSAW(a)` (`HydroPhys.tex`
lines 431–435): jump across the neighboring edge with smaller local time, or choose left/right
with probability `1 / 2` each when `localTime (walker - 1) = localTime walker`. -/
noncomputable def edgeTsawStepProb (s s' : EdgeTsawConfig) : ℝ :=
  if s.localTime (s.walker - 1) < s.localTime s.walker then
    indicatorEq s' (edgeTsawStepLeft s) 1
  else if s.localTime s.walker < s.localTime (s.walker - 1) then
    indicatorEq s' (edgeTsawStepRight s) 1
  else
    indicatorEq s' (edgeTsawStepLeft s) (1 / 2 : ℝ) +
      indicatorEq s' (edgeTsawStepRight s) (1 / 2 : ℝ)

/-- Tóth–Werner (1998, Sec. 11) local-time slope invariant for `TSAW(a)`: adjacent edge local
times differ by `±1` away from `s.walker`, while `(localTime walker : ℤ) - localTime (walker - 1)`
lies in `{-2, 0, 2}`. -/
def IsValidEdgeTsaw (s : EdgeTsawConfig) : Prop :=
  (∀ e < s.walker - 1, Int.natAbs ((s.localTime (e + 1) : ℤ) - (s.localTime e : ℤ)) = 1) ∧
    (∀ e, s.walker ≤ e → Int.natAbs ((s.localTime (e + 1) : ℤ) - (s.localTime e : ℤ)) = 1) ∧
    ((s.localTime s.walker : ℤ) - (s.localTime (s.walker - 1) : ℤ) = -2 ∨
      (s.localTime s.walker : ℤ) - (s.localTime (s.walker - 1) : ℤ) = 0 ∨
      (s.localTime s.walker : ℤ) - (s.localTime (s.walker - 1) : ℤ) = 2)

/-- Tóth–Werner initial configuration of `TSAW(a)` at `t = 0` in Fig. 2(a): walker at `0`,
alternating local times `(2, 1, 2, 1)` on `e < 0` and `(1, 2, 1, 2)` on `e ≥ 0`. -/
def fig2aInitConfig : EdgeTsawConfig where
  walker := 0
  localTime e :=
    if e < 0 then (if Even e then 2 else 1) else (if Even e then 1 else 2)

/-- The Fig. 2(a) initial state satisfies `IsValidEdgeTsaw`. -/
theorem fig2aInitConfig_isValid : IsValidEdgeTsaw fig2aInitConfig := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · simp only [fig2aInitConfig] at he ⊢
    have he0 : e < 0 := by omega
    have he1 : e + 1 < 0 := by omega
    simp only [he0, he1, ↓reduceIte, Int.even_add_one]
    by_cases hev : Even e <;> simp [hev]
  · simp only [fig2aInitConfig] at he ⊢
    have he0 : ¬ e < 0 := by omega
    have he1 : ¬ e + 1 < 0 := by omega
    simp only [he0, he1, ↓reduceIte, Int.even_add_one]
    by_cases hev : Even e <;> simp [hev]
  · simp [fig2aInitConfig]

/-- Tóth–Werner (1998, Sec. 11) height-difference mapping from `TSAW(a)` to `TSAW(b)`: every
single-item site `k ≠ s.walker` carries a particle `•` iff `localTime k < localTime (k - 1)`, while
the walker site `s.walker` carries `(true, false)` on ties, `(false, false)` when
`localTime (walker - 1) < localTime walker`, and `(true, true)` otherwise (Fig. 2(a)–(b)). -/
def edgeTsawToParticleHole (s : EdgeTsawConfig) : ParticleHoleConfig where
  site k := if k = s.walker then false else decide ((s.localTime k : ℤ) < (s.localTime (k - 1) : ℤ))
  doubleBond := s.walker
  pair :=
    if s.localTime (s.walker - 1) = s.localTime s.walker then (true, false)
    else if s.localTime (s.walker - 1) < s.localTime s.walker then (false, false)
    else (true, true)

/-- Left step of `TSAW(a)` preserves `IsValidEdgeTsaw` whenever `localTime (walker - 1) ≤
localTime walker`. -/
theorem isValidEdgeTsaw_stepLeft {s : EdgeTsawConfig} (hs : IsValidEdgeTsaw s)
    (hle : s.localTime (s.walker - 1) ≤ s.localTime s.walker) :
    IsValidEdgeTsaw (edgeTsawStepLeft s) := by
  rcases hs with ⟨hL, hR, hC⟩
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · simp only [edgeTsawStepLeft] at he ⊢
    have hne1 : e + 1 ≠ s.walker - 1 := by omega
    have hne0 : e ≠ s.walker - 1 := by omega
    simp only [hne1, hne0, ↓reduceIte]
    exact hL e (by omega)
  · simp only [edgeTsawStepLeft] at he ⊢
    by_cases he0 : e = s.walker - 1
    · subst he0
      have hne_w : s.walker ≠ s.walker - 1 := by omega
      simp only [sub_add_cancel, hne_w, ↓reduceIte]
      omega
    · have hge : s.walker ≤ e := by omega
      have hne1 : e + 1 ≠ s.walker - 1 := by omega
      simp only [he0, hne1, ↓reduceIte]
      exact hR e hge
  · simp only [edgeTsawStepLeft]
    have hne : s.walker - 1 - 1 ≠ s.walker - 1 := by omega
    simp only [hne, ↓reduceIte]
    have h1 := hL (s.walker - 1 - 1) (by omega)
    have hsub : s.walker - 1 - 1 + 1 = s.walker - 1 := by omega
    rw [hsub] at h1
    omega

/-- Right step of `TSAW(a)` preserves `IsValidEdgeTsaw` whenever `localTime walker ≤
localTime (walker - 1)`. -/
theorem isValidEdgeTsaw_stepRight {s : EdgeTsawConfig} (hs : IsValidEdgeTsaw s)
    (hle : s.localTime s.walker ≤ s.localTime (s.walker - 1)) :
    IsValidEdgeTsaw (edgeTsawStepRight s) := by
  rcases hs with ⟨hL, hR, hC⟩
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, ?_⟩
  · simp only [edgeTsawStepRight, add_sub_cancel_right] at he ⊢
    by_cases he1 : e + 1 = s.walker
    · have hne0 : e ≠ s.walker := by omega
      have he0 : e = s.walker - 1 := by omega
      simp only [he1, hne0, ↓reduceIte]
      rw [he0]
      omega
    · have hlt : e < s.walker - 1 := by omega
      have hne0 : e ≠ s.walker := by omega
      simp only [he1, hne0, ↓reduceIte]
      exact hL e hlt
  · simp only [edgeTsawStepRight] at he ⊢
    have hne1 : e + 1 ≠ s.walker := by omega
    have hne0 : e ≠ s.walker := by omega
    simp only [hne1, hne0, ↓reduceIte]
    exact hR e (by omega)
  · simp only [edgeTsawStepRight, add_sub_cancel_right]
    have hne : s.walker + 1 ≠ s.walker := by omega
    simp only [hne, ↓reduceIte]
    have h1 := hR s.walker le_rfl
    omega

/-- Left step of `TSAW(a)` projects under `edgeTsawToParticleHole` to `particleHoleJumpLeft`. -/
theorem edgeTsawToParticleHole_stepLeft {s : EdgeTsawConfig} (hs : IsValidEdgeTsaw s)
    (hle : s.localTime (s.walker - 1) ≤ s.localTime s.walker) :
    edgeTsawToParticleHole (edgeTsawStepLeft s) =
      particleHoleNorm (particleHoleJumpLeft (edgeTsawToParticleHole s)
        (if s.localTime (s.walker - 1) = s.localTime s.walker then true else false)) := by
  rcases hs with ⟨hL, _hR, hC⟩
  have h1 := hL (s.walker - 1 - 1) (by omega)
  have hsub : s.walker - 1 - 1 + 1 = s.walker - 1 := by omega
  rw [hsub] at h1
  ext k
  · simp only [edgeTsawToParticleHole, edgeTsawStepLeft, particleHoleNorm,
      particleHoleJumpLeft_site, particleHoleJumpLeft_doubleBond, particleHoleSetSite_apply]
    by_cases hkw1 : k = s.walker - 1
    · subst hkw1; simp
    · by_cases hkw : k = s.walker
      · subst hkw
        simp only [hkw1, ↓reduceIte]
        split_ifs <;> simp_all; omega
      · have hne1 : k - 1 ≠ s.walker - 1 := by omega
        simp only [hkw1, hkw, hne1, ↓reduceIte]
  · simp [edgeTsawToParticleHole, edgeTsawStepLeft]
  · simp only [edgeTsawToParticleHole, edgeTsawStepLeft, particleHoleNorm,
      particleHoleJumpLeft_pair]
    have hne : s.walker - 1 - 1 ≠ s.walker - 1 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp_all
  · simp only [edgeTsawToParticleHole, edgeTsawStepLeft, particleHoleNorm,
      particleHoleJumpLeft_pair]
    have hne : s.walker - 1 - 1 ≠ s.walker - 1 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp_all; omega

/-- Right step of `TSAW(a)` projects under `edgeTsawToParticleHole` to `particleHoleJumpRight`. -/
theorem edgeTsawToParticleHole_stepRight {s : EdgeTsawConfig} (hs : IsValidEdgeTsaw s)
    (hle : s.localTime s.walker ≤ s.localTime (s.walker - 1)) :
    edgeTsawToParticleHole (edgeTsawStepRight s) =
      particleHoleNorm (particleHoleJumpRight (edgeTsawToParticleHole s)
        (if s.localTime (s.walker - 1) = s.localTime s.walker then false else true)) := by
  rcases hs with ⟨_hL, hR, hC⟩
  have h1 := hR s.walker le_rfl
  have hne : s.walker + 1 ≠ s.walker := by omega
  ext k
  · simp only [edgeTsawToParticleHole, edgeTsawStepRight, particleHoleNorm,
      particleHoleJumpRight_site, particleHoleJumpRight_doubleBond, particleHoleSetSite_apply]
    by_cases hkw1 : k = s.walker + 1
    · subst hkw1; simp
    · by_cases hkw : k = s.walker
      · subst hkw
        have hne1 : s.walker - 1 ≠ s.walker := by omega
        simp only [hkw1, hne1, ↓reduceIte]
        split_ifs <;> (try rw [decide_eq_true_eq] at *) <;>
          (try rw [decide_eq_false_iff_not] at *) <;> omega
      · have hne1 : k - 1 ≠ s.walker := by omega
        simp only [hkw1, hkw, hne1, ↓reduceIte]
  · simp [edgeTsawToParticleHole, edgeTsawStepRight]
  · simp only [edgeTsawToParticleHole, edgeTsawStepRight, particleHoleNorm,
      particleHoleJumpRight_pair, add_sub_cancel_right, hne, ↓reduceIte]
    rcases Int.natAbs_eq_iff.mp h1 with h1' | h1' <;> split_ifs <;> simp_all <;> omega
  · simp only [edgeTsawToParticleHole, edgeTsawStepRight, particleHoleNorm,
      particleHoleJumpRight_pair, add_sub_cancel_right, hne, ↓reduceIte]
    by_cases hlt : s.localTime (s.walker + 1) < s.localTime s.walker
    · have hltz : (s.localTime (s.walker + 1) : ℤ) < (s.localTime s.walker : ℤ) := by
        exact_mod_cast hlt
      simp only [hltz, decide_true]
      rcases Int.natAbs_eq_iff.mp h1 with h1' | h1' <;> split_ifs <;> simp_all <;> omega
    · have hnotz : ¬ (s.localTime (s.walker + 1) : ℤ) < (s.localTime s.walker : ℤ) := by
        exact_mod_cast hlt
      simp only [hnotz, decide_false]
      rcases Int.natAbs_eq_iff.mp h1 with h1' | h1' <;> split_ifs <;> simp_all <;> omega

/-- **Exact Markov Equivalence (`TSAW(a)` ↦ `TSAW(b)`)** (`HydroPhys.tex` lines 443–454,
Fig. 2(a)–(b)): on every valid `TSAW(a)` configuration `s`, the pushforward of the one-step
transition probabilities `edgeTsawStepProb s` under `edgeTsawToParticleHole` equals
`particleHoleNormStepProb (edgeTsawToParticleHole s)`. -/
theorem edgeTsaw_pushforward_particleHole {s : EdgeTsawConfig} (hs : IsValidEdgeTsaw s)
    (w' : ParticleHoleConfig) :
    indicatorEq (edgeTsawToParticleHole (edgeTsawStepLeft s)) w'
        (edgeTsawStepProb s (edgeTsawStepLeft s)) +
      indicatorEq (edgeTsawToParticleHole (edgeTsawStepRight s)) w'
        (edgeTsawStepProb s (edgeTsawStepRight s)) =
      particleHoleNormStepProb (edgeTsawToParticleHole s) w' := by
  classical
  have hneLR : edgeTsawStepLeft s ≠ edgeTsawStepRight s := by
    intro h
    have hw := congrArg EdgeTsawConfig.walker h
    simp [edgeTsawStepLeft, edgeTsawStepRight] at hw; omega
  by_cases hltL : s.localTime (s.walker - 1) < s.localTime s.walker
  · have hpair : (edgeTsawToParticleHole s).pair = (false, false) := by
      simp [edgeTsawToParticleHole, hltL, Nat.ne_of_lt hltL]
    have hprojL := edgeTsawToParticleHole_stepLeft hs hltL.le
    simp only [Nat.ne_of_lt hltL, ↓reduceIte] at hprojL
    rw [particleHoleNormStepProb_def, hpair]
    dsimp only [edgeTsawStepProb]
    simp only [indicatorEq_eq_ite, hltL, ↓reduceIte, hneLR.symm, hprojL]
    by_cases hw1 : particleHoleNorm (particleHoleJumpLeft (edgeTsawToParticleHole s) false) = w' <;>
      simp [hw1]
  · by_cases hltR : s.localTime s.walker < s.localTime (s.walker - 1)
    · have hpair : (edgeTsawToParticleHole s).pair = (true, true) := by
        simp [edgeTsawToParticleHole, hltL, Nat.ne_of_gt hltR]
      have hprojR := edgeTsawToParticleHole_stepRight hs hltR.le
      simp only [Nat.ne_of_gt hltR, ↓reduceIte] at hprojR
      rw [particleHoleNormStepProb_def, hpair]
      dsimp only [edgeTsawStepProb]
      simp only [indicatorEq_eq_ite, hltL, hltR, ↓reduceIte, hneLR, hprojR]
      by_cases hw1 :
          particleHoleNorm (particleHoleJumpRight (edgeTsawToParticleHole s) true) = w' <;>
        simp [hw1]
    · have heq : s.localTime (s.walker - 1) = s.localTime s.walker := by omega
      have hpair : (edgeTsawToParticleHole s).pair = (true, false) := by
        simp [edgeTsawToParticleHole, heq]
      have hprojL := edgeTsawToParticleHole_stepLeft hs heq.le
      have hprojR := edgeTsawToParticleHole_stepRight hs heq.ge
      simp only [heq, ↓reduceIte] at hprojL hprojR
      rw [particleHoleNormStepProb_def, hpair]
      dsimp only [edgeTsawStepProb]
      simp only [indicatorEq_eq_ite, hltL, hltR, ↓reduceIte, hneLR, hneLR.symm, hprojL, hprojR,
        add_zero, zero_add]

end EdgeTsawEquivalence

/-! ### 3. Fig. 2(a)–(c) Initial-State Correspondence (`t = 0`) -/

section Fig2InitMatch

/-- Full-line `ℤ` embedding of the Fig. 2(c) `t = 0` configuration (`◦ • ◦ • →• ◦ ◦ • ◦ •`),
shifted so the active pointer `→•` sits at site `0` (particles at `-3, -1, 0, 3, 5`). -/
def fig2cFullLineShifted : FullLineNNConfig where
  occ x := decide (x ∈ ({-3, -1, 0, 3, 5} : Finset ℤ))
  ptr := 0

/-- At `t = 0` of Fig. 2(a)–(c), `edgeTsawToParticleHole fig2aInitConfig` and
`particleHoleNorm (vltToParticleHole fig2cFullLineShifted)` agree on `doubleBond`, `pair`, and
every site `k ∈ {-4, ..., 4}`. -/
theorem fig2a_matches_fig2c_init :
    (edgeTsawToParticleHole fig2aInitConfig).doubleBond =
        (particleHoleNorm (vltToParticleHole fig2cFullLineShifted)).doubleBond ∧
      (edgeTsawToParticleHole fig2aInitConfig).pair =
        (particleHoleNorm (vltToParticleHole fig2cFullLineShifted)).pair ∧
      ∀ k ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ),
        (edgeTsawToParticleHole fig2aInitConfig).site k =
          (particleHoleNorm (vltToParticleHole fig2cFullLineShifted)).site k := by
  refine ⟨?_, ?_, fun k hk ↦ ?_⟩
  · simp [edgeTsawToParticleHole, fig2aInitConfig, fullLineNNActiveBond_def, fig2cFullLineShifted]
  · simp [edgeTsawToParticleHole, fig2aInitConfig, fullLineNNActiveBond_def, fig2cFullLineShifted]
  · have hb : fullLineNNActiveBond fig2cFullLineShifted = 0 := by
      simp [fullLineNNActiveBond_def, fig2cFullLineShifted]
    fin_cases hk <;>
      · simp only [edgeTsawToParticleHole, fig2aInitConfig, particleHoleNorm_site_apply,
          vltToParticleHole_doubleBond, vltToParticleHole_site]
        rw [hb]
        dsimp only [fig2cFullLineShifted]
        decide

end Fig2InitMatch

end Papers.arxiv_2503_10575
