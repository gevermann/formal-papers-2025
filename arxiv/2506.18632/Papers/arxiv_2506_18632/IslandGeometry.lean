module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18632.BoundaryWalks

import Mathlib.Tactic.Linarith

/-!
# Two-Sided Island Geometry, Space-Time Shifts, and Deterministic Coupling

Defines temporal shifts `shiftTime` on `NoiseGrid` (`noiseGridMeasure_shiftTime`,
`graphicalEnv_le_shiftNoise_shiftTime`), proves the generic deterministic two-sided island
coupling theorem `twoSided_island_coupling` (`n ≥ 2`), and defines the planted-box survival events
`goodAllSet` and `goodFiniteSet` together with `graphicalEnv_centerIdx_ne_unknown_of_goodAll` for
`n ∈ {2, 3}`. Standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2506_18632

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Temporal and Spatial Shifts on `NoiseGrid` -/

section TimeShift

@[fun_prop] theorem measurable_shiftNoise (c : ℤ) : Measurable (shiftNoise c) := by
  have hdef : shiftNoise c = fun ω : NoiseGrid ↦ fun s i ↦ ω s (i + c) :=
    funext (shiftNoise_def c)
  rw [hdef]
  exact measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (i + c)).comp (measurable_pi_apply s)

/-- Temporal translation of a space-time noise grid by `k : ℕ`. -/
def shiftTime (k : ℕ) (ω : NoiseGrid) : NoiseGrid := fun s ↦ ω (s + k)

theorem shiftTime_def (k : ℕ) (ω : NoiseGrid) :
    shiftTime k ω = fun s ↦ ω (s + k) := by exact rfl

@[simp, grind =] theorem shiftTime_apply (k : ℕ) (ω : NoiseGrid) (s : ℕ) :
    shiftTime k ω s = ω (s + k) := by exact rfl

@[fun_prop] theorem measurable_shiftTime (k : ℕ) : Measurable (shiftTime k) := by
  have hdef : shiftTime k = fun ω : NoiseGrid ↦ fun s ↦ ω (s + k) := funext (shiftTime_def k)
  rw [hdef]
  exact measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (s + k)

/-- Time-shift invariance of `noiseGridMeasure` under `shiftTime k`. -/
theorem noiseGridMeasure_shiftTime (ε₀ ε₁ : ℝ) (h : ValidNoiseParams ε₀ ε₁) (k : ℕ) :
    (noiseGridMeasure ε₀ ε₁ h).map (shiftTime k) = noiseGridMeasure ε₀ ε₁ h := by
  rw [noiseGridMeasure_def]
  refine Measure.eq_infinitePi _ fun S E hE ↦ ?_
  rw [Measure.map_apply (measurable_shiftTime k) (.pi S.countable_toSet fun _ _ ↦ hE _)]
  let emb : ℕ ↪ ℕ := addRightEmbedding k
  have hpre : (shiftTime k ⁻¹' ((S : Set ℕ).pi E)) =
      ((S.map emb : Finset ℕ) : Set ℕ).pi (fun j ↦ E (j - k)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, emb,
      addRightEmbedding_apply, shiftTime_apply, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Nat.add_sub_cancel]
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ hE _), Finset.prod_map]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp [emb, addRightEmbedding_apply]

/-- Time-shift concatenation for `graphicalEnv`. -/
theorem graphicalEnv_shiftTime (n k : ℕ) (x₀ : ℤ → EnvelopeState) (ω : NoiseGrid) (t : ℕ) :
    graphicalEnv n (graphicalEnv n x₀ ω k) (shiftTime k ω) t = graphicalEnv n x₀ ω (k + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have heq : k + (t + 1) = (k + t) + 1 := by omega
    rw [graphicalEnv_succ, ih, shiftTime_apply, add_comm t k, heq, graphicalEnv_succ]

/-- Domination of `?^ℤ`-started evolution at `k + t` by a restarted `?^ℤ` trajectory on
`shiftTime k ω`. -/
theorem graphicalEnv_le_shiftTime (n k : ℕ) (ω : NoiseGrid) (t : ℕ) (i : ℤ) :
    graphicalEnv n (fun _ ↦ .unknown) ω (k + t) i ≼
      graphicalEnv n (fun _ ↦ .unknown) (shiftTime k ω) t i := by
  rw [← graphicalEnv_shiftTime n k (fun _ ↦ .unknown) ω t]
  exact graphicalEnv_le_allUnknown n (graphicalEnv n (fun _ ↦ .unknown) ω k) (shiftTime k ω) t i

/-- Space-time monotonicity bound relating `?^ℤ` at `(k + t, i + c)` to
`shiftNoise c (shiftTime k ω)` at `(t, i)`. -/
theorem graphicalEnv_le_shiftNoise_shiftTime (n : ℕ) (c : ℤ) (k t : ℕ) (ω : NoiseGrid) (i : ℤ) :
    graphicalEnv n (fun _ ↦ .unknown) ω (k + t) (i + c) ≼
      graphicalEnv n (fun _ ↦ .unknown) (shiftNoise c (shiftTime k ω)) t i := by
  have heq : (fun j : ℤ ↦ (fun _ : ℤ ↦ EnvelopeState.unknown) (j + c)) =
      fun _ ↦ EnvelopeState.unknown := rfl
  have hsh := graphicalEnv_shiftNoise n c (fun _ ↦ EnvelopeState.unknown) (shiftTime k ω) t i
  rw [heq] at hsh
  rw [hsh]
  exact graphicalEnv_le_shiftTime n k ω t (i + c)

end TimeShift

/-! ### Part 2: Deterministic Two-Sided Island Coupling -/

section DeterministicIsland

private lemma envelopeLocalFn_openSite_eq_of_eq {n : ℕ}
    {w₁ w₂ : Fin n → EnvelopeState} (heq : w₁ = w₂)
    (hne : ∀ k : Fin n, w₁ k ≠ .unknown) :
    envelopeLocalFn n w₁ .openSite = envelopeLocalFn n w₂ .openSite ∧
      envelopeLocalFn n w₁ .openSite ≠ .unknown := by
  subst heq
  simp only [envelopeLocalFn_openSite]
  by_cases h0 : ∀ k, w₁ k = .zero
  · simp [h0]
  · have hex1 : ∃ k : Fin n, w₁ k = .one := by
      by_contra hno
      apply h0; intro k
      cases hwk : w₁ k with
      | zero => rfl
      | one => exact absurd ⟨k, hwk⟩ hno
      | unknown => exact absurd hwk (hne k)
    simp [h0, hex1]

private lemma envelopeLocalFn_openSite_eq_zero_of_exists_one {n : ℕ}
    {w : Fin n → EnvelopeState} (h1 : ∃ k : Fin n, w k = .one) :
    envelopeLocalFn n w .openSite = .zero := by
  rcases h1 with ⟨k, hk⟩
  have hnot0 : ¬ ∀ j, w j = .zero := fun hz ↦ by
    have := hz k; rw [hk] at this; exact absurd this (by decide)
  simp only [envelopeLocalFn_openSite, ite_eq_right hnot0]
  exact ite_eq_left (α := EnvelopeState) ⟨k, hk⟩

private lemma envelopeLocalFn_openSite_exists_one_of_unknown {n : ℕ}
    {w : Fin n → EnvelopeState} {k₀ : Fin n} (hk₀ : w k₀ = .unknown)
    (hne : envelopeLocalFn n w .openSite ≠ .unknown) :
    ∃ k : Fin n, w k = .one := by
  have hnot0 : ¬ ∀ k, w k = .zero := fun hz ↦ by
    have := hz k₀; rw [hk₀] at this; exact absurd this (by decide)
  simp only [envelopeLocalFn_openSite, ite_eq_right hnot0] at hne
  by_contra hno
  rw [ite_eq_right hno] at hne
  exact hne rfl

/-- Generic two-sided island coupling lemma for any `n ≥ 2`: if `yR` (`≤ aR s`) and `yL` (`≥ aL s`)
match `graphicalStep n` inside their active half-lines, equal `.unknown` strictly outside, agree
with `x 0` (`≠ .unknown`) on `[aL 0, aR 0]`, and satisfy `aL s + (n - 2) ≤ aR s` for `s < K`,
then `x s i = yR s i = yL s i ≠ .unknown` throughout `[aL s, aR s]` for all `s ≤ K`. -/
theorem twoSided_island_coupling {n : ℕ} (hn : 2 ≤ n) (u : ℕ → NoiseLayer)
    (x yR yL : ℕ → ℤ → EnvelopeState) (aL aR : ℕ → ℤ) (K : ℕ)
    (hx : ∀ s < K, ∀ i, x (s + 1) i = graphicalStep n (x s) (u s) i)
    (h0 : ∀ i, aL 0 ≤ i → i ≤ aR 0 → x 0 i = yR 0 i ∧ x 0 i = yL 0 i ∧ x 0 i ≠ .unknown)
    (hR1 : ∀ s < K, ∀ i ≤ aR (s + 1), yR (s + 1) i = graphicalStep n (yR s) (u s) i)
    (hR2 : ∀ s ≤ K, ∀ i > aR s, yR s i = .unknown)
    (hR3 : ∀ s ≤ K, ∀ i ≤ aR s, yR s i ≠ .unknown)
    (hL1 : ∀ s < K, ∀ i, aL (s + 1) ≤ i → yL (s + 1) i = graphicalStep n (yL s) (u s) i)
    (hL2 : ∀ s ≤ K, ∀ i < aL s, yL s i = .unknown)
    (hL3 : ∀ s ≤ K, ∀ i, aL s ≤ i → yL s i ≠ .unknown)
    (hgap : ∀ s < K, aL s + ((n : ℤ) - 2) ≤ aR s) :
    ∀ s ≤ K, ∀ i, aL s ≤ i → i ≤ aR s → x s i = yR s i ∧ x s i = yL s i ∧ x s i ≠ .unknown := by
  intro s
  induction s with
  | zero => intro _ i hiL hiR; exact h0 i hiL hiR
  | succ s ih =>
    intro hs_le i hiL hiR
    have hs_lt : s < K := Nat.lt_of_succ_le hs_le
    have hs_le' : s ≤ K := hs_lt.le
    rw [hx s hs_lt i, hR1 s hs_lt i hiR, hL1 s hs_lt i hiL]
    simp only [graphicalStep_apply]
    cases hus : u s i with
    | forceZero => simp
    | forceOne => simp
    | openSite =>
      by_cases hwin : aL s ≤ i ∧ i + ((n : ℤ) - 1) ≤ aR s
      · have hih_k : ∀ k : Fin n,
            x s (i + (k.1 : ℤ)) = yR s (i + (k.1 : ℤ)) ∧
            x s (i + (k.1 : ℤ)) = yL s (i + (k.1 : ℤ)) ∧
            x s (i + (k.1 : ℤ)) ≠ .unknown := fun k ↦ by
          have hk := k.2
          exact ih hs_le' (i + (k.1 : ℤ)) (by omega) (by omega)
        have hwR : windowAt n (x s) i = windowAt n (yR s) i := by
          funext k; simp only [windowAt_apply]; exact (hih_k k).1
        have hwL : windowAt n (x s) i = windowAt n (yL s) i := by
          funext k; simp only [windowAt_apply]; exact (hih_k k).2.1
        obtain ⟨heqR, hne⟩ := envelopeLocalFn_openSite_eq_of_eq hwR fun k ↦ by
          rw [windowAt_apply]; exact (hih_k k).2.2
        have heqL := (envelopeLocalFn_openSite_eq_of_eq hwL fun k ↦ by
          rw [windowAt_apply]; exact (hih_k k).2.2).1
        exact ⟨heqR, heqL, hne⟩
      · have hleft_or_right : i < aL s ∨ aR s < i + ((n : ℤ) - 1) := by omega
        rcases hleft_or_right with hi_left | hi_right
        · let k₀ : Fin n := ⟨0, by omega⟩
          have hunkL : windowAt n (yL s) i k₀ = .unknown := by
            rw [windowAt_apply]
            exact hL2 s hs_le' (i + (k₀.1 : ℤ)) (by simp [k₀]; omega)
          have hneL : envelopeLocalFn n (windowAt n (yL s) i) .openSite ≠ .unknown := by
            rw [← hus, ← graphicalStep_apply, ← hL1 s hs_lt i hiL]
            exact hL3 (s + 1) hs_le i hiL
          obtain ⟨k₁, hk₁⟩ := envelopeLocalFn_openSite_exists_one_of_unknown hunkL hneL
          rw [windowAt_apply] at hk₁
          have hk1L : aL s ≤ i + (k₁.1 : ℤ) := by
            by_contra hlt
            have := hL2 s hs_le' (i + (k₁.1 : ℤ)) (not_le.mp hlt)
            rw [hk₁] at this; exact absurd this (by decide)
          have hk1R : i + (k₁.1 : ℤ) ≤ aR s := by
            have hk := k₁.2
            have hg := hgap s hs_lt
            omega
          obtain ⟨hxyR, hxyL, _⟩ := ih hs_le' (i + (k₁.1 : ℤ)) hk1L hk1R
          have hx1 : windowAt n (x s) i k₁ = .one := by rw [windowAt_apply, hxyL]; exact hk₁
          have hyR1 : windowAt n (yR s) i k₁ = .one := by
            rw [windowAt_apply, ← hxyR, hxyL]; exact hk₁
          have hyL1 : windowAt n (yL s) i k₁ = .one := by rw [windowAt_apply]; exact hk₁
          rw [envelopeLocalFn_openSite_eq_zero_of_exists_one ⟨k₁, hx1⟩,
            envelopeLocalFn_openSite_eq_zero_of_exists_one ⟨k₁, hyR1⟩,
            envelopeLocalFn_openSite_eq_zero_of_exists_one ⟨k₁, hyL1⟩]
          exact ⟨rfl, rfl, by decide⟩
        · let k₀ : Fin n := ⟨n - 1, by omega⟩
          have hunkR : windowAt n (yR s) i k₀ = .unknown := by
            rw [windowAt_apply]
            refine hR2 s hs_le' (i + (k₀.1 : ℤ)) ?_
            have hk0v : (k₀.1 : ℤ) = (n : ℤ) - 1 := by dsimp [k₀]; omega
            rw [hk0v]; exact hi_right
          have hneR : envelopeLocalFn n (windowAt n (yR s) i) .openSite ≠ .unknown := by
            rw [← hus, ← graphicalStep_apply, ← hR1 s hs_lt i hiR]
            exact hR3 (s + 1) hs_le i hiR
          obtain ⟨k₁, hk₁⟩ := envelopeLocalFn_openSite_exists_one_of_unknown hunkR hneR
          rw [windowAt_apply] at hk₁
          have hk1R : i + (k₁.1 : ℤ) ≤ aR s := by
            by_contra hgt
            have := hR2 s hs_le' (i + (k₁.1 : ℤ)) (not_le.mp hgt)
            rw [hk₁] at this; exact absurd this (by decide)
          have hk1L : aL s ≤ i + (k₁.1 : ℤ) := by
            have hk := k₁.2
            have hg := hgap s hs_lt
            omega
          obtain ⟨hxyR, hxyL, _⟩ := ih hs_le' (i + (k₁.1 : ℤ)) hk1L hk1R
          have hx1 : windowAt n (x s) i k₁ = .one := by rw [windowAt_apply, hxyR]; exact hk₁
          have hyR1 : windowAt n (yR s) i k₁ = .one := by rw [windowAt_apply]; exact hk₁
          have hyL1 : windowAt n (yL s) i k₁ = .one := by
            rw [windowAt_apply, ← hxyL, hxyR]; exact hk₁
          rw [envelopeLocalFn_openSite_eq_zero_of_exists_one ⟨k₁, hx1⟩,
            envelopeLocalFn_openSite_eq_zero_of_exists_one ⟨k₁, hyR1⟩,
            envelopeLocalFn_openSite_eq_zero_of_exists_one ⟨k₁, hyL1⟩]
          exact ⟨rfl, rfl, by decide⟩

end DeterministicIsland

/-! ### Part 3: Planted Box, Center Site, and All-Time vs Finite-Horizon Island Events -/

section IslandEvents

/-- Initial deterministic noise symbol needed at step `0`
(`false ↦ .forceZero`, `true ↦ .forceOne`). -/
def initNoise (b₀ : Bool) : LocalNoise := if b₀ then .forceOne else .forceZero

@[simp] theorem initNoise_false : initNoise false = .forceZero := by exact rfl
@[simp] theorem initNoise_true : initNoise true = .forceOne := by exact rfl

/-- Event that time-`0` noise fills `[-M, M]` with `initNoise b₀`. -/
def initBox (b₀ : Bool) (M : ℕ) (ω : NoiseGrid) : Prop :=
  ∀ i : ℤ, -(M : ℤ) ≤ i → i ≤ (M : ℤ) → ω 0 i = initNoise b₀

theorem initBox_iff (b₀ : Bool) (M : ℕ) (ω : NoiseGrid) :
    initBox b₀ M ω ↔ ∀ i : ℤ, -(M : ℤ) ≤ i → i ≤ (M : ℤ) → ω 0 i = initNoise b₀ := Iff.rfl

/-- Spatial center tracked after `s` walk steps (`-(((n - 1) * s) / 2)`). -/
def centerIdx (n s : ℕ) : ℤ := -((((n - 1) * s) / 2 : ℕ) : ℤ)

/-- Unified boundary walk state `(a_s, z_s)` for `n = 2` and `n = 3`. -/
noncomputable def walkState (n : ℕ) (b₀ : Bool) (M s : ℕ) (ω' : NoiseGrid) : ℤ × (ℕ → Bool) :=
  if n = 2 then rightWalk2 b₀ M s ω' else rightWalk3 b₀ M s ω'

/-- Unified drifted walk position `Z_s` for `n = 2` and `n = 3`. -/
noncomputable def walkPos (n : ℕ) (b₀ : Bool) (M s : ℕ) (ω' : NoiseGrid) : ℝ :=
  if n = 2 then rightWalk2Pos b₀ M s ω' else rightWalk3Pos b₀ M s ω'

theorem walkPos_two (b₀ : Bool) (M s : ℕ) (ω' : NoiseGrid) :
    walkPos 2 b₀ M s ω' = rightWalk2Pos b₀ M s ω' :=
  ite_eq_left rfl

theorem walkPos_ne_two {n : ℕ} (hn : n ≠ 2) (b₀ : Bool) (M s : ℕ) (ω' : NoiseGrid) :
    walkPos n b₀ M s ω' = rightWalk3Pos b₀ M s ω' :=
  ite_eq_right hn

/-- All-time two-sided survival event coupled with an initial box on `[-M, M]`. -/
def goodAllSet (n : ℕ) (b₀ : Bool) (M : ℕ) : Set NoiseGrid :=
  {ω | initBox b₀ M ω ∧ (∀ s : ℕ, 1 ≤ walkPos n b₀ M s (shiftTime 1 ω)) ∧
    (∀ s : ℕ, 1 ≤ walkPos n b₀ M s (mirrorNoise n (shiftTime 1 ω)))}

theorem mem_goodAllSet_iff (n : ℕ) (b₀ : Bool) (M : ℕ) (ω : NoiseGrid) :
    ω ∈ goodAllSet n b₀ M ↔
      initBox b₀ M ω ∧ (∀ s : ℕ, 1 ≤ walkPos n b₀ M s (shiftTime 1 ω)) ∧
        (∀ s : ℕ, 1 ≤ walkPos n b₀ M s (mirrorNoise n (shiftTime 1 ω))) := Iff.rfl

/-- Finite-horizon (`s ≤ K`) truncation of `goodAllSet`. -/
def goodFiniteSet (n : ℕ) (b₀ : Bool) (M K : ℕ) : Set NoiseGrid :=
  {ω | initBox b₀ M ω ∧ (∀ s ≤ K, 1 ≤ walkPos n b₀ M s (shiftTime 1 ω)) ∧
    (∀ s ≤ K, 1 ≤ walkPos n b₀ M s (mirrorNoise n (shiftTime 1 ω)))}

theorem mem_goodFiniteSet_iff (n : ℕ) (b₀ : Bool) (M K : ℕ) (ω : NoiseGrid) :
    ω ∈ goodFiniteSet n b₀ M K ↔
      initBox b₀ M ω ∧ (∀ s ≤ K, 1 ≤ walkPos n b₀ M s (shiftTime 1 ω)) ∧
        (∀ s ≤ K, 1 ≤ walkPos n b₀ M s (mirrorNoise n (shiftTime 1 ω))) := Iff.rfl

theorem goodAllSet_subset_goodFiniteSet (n : ℕ) (b₀ : Bool) (M K : ℕ) :
    goodAllSet n b₀ M ⊆ goodFiniteSet n b₀ M K :=
  fun _ ⟨hi, hR, hL⟩ ↦ ⟨hi, fun s _ ↦ hR s, fun s _ ↦ hL s⟩

theorem iInter_goodFiniteSet_eq_goodAllSet (n : ℕ) (b₀ : Bool) (M : ℕ) :
    (⋂ K : ℕ, goodFiniteSet n b₀ M K) = goodAllSet n b₀ M := by
  ext ω
  simp only [Set.mem_iInter, goodFiniteSet, goodAllSet, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨(h 0).1, fun s ↦ (h s).2.1 s le_rfl, fun s ↦ (h s).2.2 s le_rfl⟩,
    fun ⟨hi, hR, hL⟩ K ↦ ⟨hi, fun s _ ↦ hR s, fun s _ ↦ hL s⟩⟩

theorem antitone_goodFiniteSet (n : ℕ) (b₀ : Bool) (M : ℕ) :
    Antitone (goodFiniteSet n b₀ M) := by
  intro K₁ K₂ hle ω ⟨hi, hR, hL⟩
  exact ⟨hi, fun s hs ↦ hR s (hs.trans hle), fun s hs ↦ hL s (hs.trans hle)⟩

private lemma graphicalStep_initBox_eq (n : ℕ) (b₀ : Bool) (M : ℕ) {ω : NoiseGrid}
    (hinit : initBox b₀ M ω) {i : ℤ} (hiL : -(M : ℤ) ≤ i) (hiR : i ≤ (M : ℤ)) :
    graphicalStep n (fun _ ↦ .unknown) (ω 0) i = toEnvelope b₀ := by
  rw [graphicalStep_apply, hinit i hiL hiR]
  cases b₀ <;> simp [initNoise]

private lemma graphicalEnv_shiftTime_one (n : ℕ) (ω : NoiseGrid) (s : ℕ) :
    graphicalEnv n (graphicalStep n (fun _ ↦ .unknown) (ω 0)) (shiftTime 1 ω) s =
      graphicalEnv n (fun _ ↦ .unknown) ω (s + 1) := by
  have heq : 1 + s = s + 1 := by omega
  simpa only [graphicalEnv_succ, graphicalEnv_zero, heq] using
    graphicalEnv_shiftTime n 1 (fun _ ↦ .unknown) ω s

private lemma rightWalk2_step_eq (b₀ : Bool) (M : ℕ) (u : ℕ → NoiseLayer) (s : ℕ) {i : ℤ}
    (hi : i ≤ (rightWalk2 b₀ M (s + 1) u).1) :
    padRight (rightWalk2 b₀ M (s + 1) u).2 (rightWalk2 b₀ M (s + 1) u).1 i =
      graphicalStep 2 (padRight (rightWalk2 b₀ M s u).2 (rightWalk2 b₀ M s u).1) (u s) i := by
  rw [rightWalk2_succ, walkStep2_def] at hi ⊢
  exact padRight_nextBoundary2_eq_graphicalStep _ _ _ hi

private lemma rightWalk3_step_eq (b₀ : Bool) (M : ℕ) (u : ℕ → NoiseLayer) (s : ℕ) {i : ℤ}
    (hi : i ≤ (rightWalk3 b₀ M (s + 1) u).1) :
    padRight (rightWalk3 b₀ M (s + 1) u).2 (rightWalk3 b₀ M (s + 1) u).1 i =
      graphicalStep 3 (padRight (rightWalk3 b₀ M s u).2 (rightWalk3 b₀ M s u).1) (u s) i := by
  rw [rightWalk3_succ, walkStep3_def] at hi ⊢
  exact padRight_nextBoundary3_eq_graphicalStep _ _ _ hi

private lemma mirror_walk_step_eq (n : ℕ) (hn : n = 2 ∨ n = 3) (b₀ : Bool) (M : ℕ)
    (u : ℕ → NoiseLayer) (s : ℕ) {i : ℤ}
    (hi : mirrorIdx n (s + 1) (walkState n b₀ M (s + 1) (mirrorNoise n u)).1 ≤ i) :
    mirrorConfig n (s + 1) (padRight (walkState n b₀ M (s + 1) (mirrorNoise n u)).2
        (walkState n b₀ M (s + 1) (mirrorNoise n u)).1) i =
      graphicalStep n (mirrorConfig n s (padRight (walkState n b₀ M s (mirrorNoise n u)).2
        (walkState n b₀ M s (mirrorNoise n u)).1)) (u s) i := by
  have hmir_le : mirrorIdx n (s + 1) i ≤
      (walkState n b₀ M (s + 1) (mirrorNoise n u)).1 := by
    simp only [mirrorIdx_apply] at hi ⊢; omega
  have hstep : padRight (walkState n b₀ M (s + 1) (mirrorNoise n u)).2
      (walkState n b₀ M (s + 1) (mirrorNoise n u)).1 (mirrorIdx n (s + 1) i) =
      graphicalStep n (padRight (walkState n b₀ M s (mirrorNoise n u)).2
        (walkState n b₀ M s (mirrorNoise n u)).1) (mirrorNoise n u s) (mirrorIdx n (s + 1) i) := by
    rcases hn with rfl | rfl
    · simp only [walkState, ↓reduceIte] at hmir_le ⊢
      exact rightWalk2_step_eq b₀ M (mirrorNoise 2 u) s hmir_le
    · simp only [walkState, show ¬(3 = 2) by omega, ↓reduceIte] at hmir_le ⊢
      exact rightWalk3_step_eq b₀ M (mirrorNoise 3 u) s hmir_le
  rw [mirrorConfig_apply, hstep]
  let z := padRight (walkState n b₀ M s (mirrorNoise n u)).2
    (walkState n b₀ M s (mirrorNoise n u)).1
  have hcomm := mirrorConfig_graphicalStep n s (mirrorConfig n s z) (u s)
  rw [mirrorConfig_involutive] at hcomm
  change graphicalStep n z (mirrorNoise n u s) (mirrorIdx n (s + 1) i) =
    graphicalStep n (mirrorConfig n s z) (u s) i
  have hmn : mirrorNoise n u s = mirrorConfig n (s + 1) (u s) :=
    congrFun (mirrorNoise_def n u) s
  rw [hmn, ← hcomm, mirrorConfig_apply, mirrorIdx_mirrorIdx]

/-- On `goodAllSet n b₀ M` (`n ∈ {2, 3}`), `graphicalEnv n (?^ℤ) ω (k + 1) (centerIdx n k)` is
never `.unknown`, for every `k : ℕ`. -/
theorem graphicalEnv_centerIdx_ne_unknown_of_goodAll {n : ℕ} (hn : n = 2 ∨ n = 3)
    {b₀ : Bool} {M : ℕ} {ω : NoiseGrid} (hω : ω ∈ goodAllSet n b₀ M) (k : ℕ) :
    graphicalEnv n (fun _ ↦ .unknown) ω (k + 1) (centerIdx n k) ≠ .unknown := by
  rcases hω with ⟨hinit, hRpos, hLpos⟩
  let u : ℕ → NoiseLayer := shiftTime 1 ω
  let x : ℕ → ℤ → EnvelopeState :=
    fun s ↦ graphicalEnv n (graphicalStep n (fun _ ↦ .unknown) (ω 0)) u s
  let yR : ℕ → ℤ → EnvelopeState :=
    fun s ↦ padRight (walkState n b₀ M s u).2 (walkState n b₀ M s u).1
  let yL : ℕ → ℤ → EnvelopeState :=
    fun s ↦ mirrorConfig n s (padRight (walkState n b₀ M s (mirrorNoise n u)).2
      (walkState n b₀ M s (mirrorNoise n u)).1)
  let aR : ℕ → ℤ := fun s ↦ (walkState n b₀ M s u).1
  let aL : ℕ → ℤ := fun s ↦ mirrorIdx n s (walkState n b₀ M s (mirrorNoise n u)).1
  have haR_lb : ∀ s, aR s ≥ if n = 2 then 1 - ((s / 2 : ℕ) : ℤ) else 1 - (s : ℤ) := by
    intro s
    rcases hn with rfl | rfl
    · simp only [aR, walkState, ↓reduceIte]
      have hpos := hRpos s
      simp only [walkPos, ↓reduceIte] at hpos
      exact rightWalk2_boundary_lower_of_pos hpos
    · simp only [aR, walkState, show ¬(3 = 2) by omega, ↓reduceIte]
      have hpos := hRpos s
      simp only [walkPos, show ¬(3 = 2) by omega, ↓reduceIte] at hpos
      exact rightWalk3_boundary_lower_of_pos hpos
  have haL_ub : ∀ s, aL s ≤
      if n = 2 then ((s / 2 : ℕ) : ℤ) - 1 - (s : ℤ) else -(s : ℤ) - 1 := by
    intro s
    rcases hn with rfl | rfl
    · simp only [aL, walkState, mirrorIdx_apply, ↓reduceIte]
      have hpos := hLpos s
      simp only [walkPos, ↓reduceIte] at hpos
      have hlb : 1 - ((s / 2 : ℕ) : ℤ) ≤ (rightWalk2 b₀ M s (mirrorNoise 2 u)).1 :=
        rightWalk2_boundary_lower_of_pos hpos
      omega
    · simp only [aL, walkState, mirrorIdx_apply, show ¬(3 = 2) by omega, ↓reduceIte]
      have hpos := hLpos s
      simp only [walkPos, show ¬(3 = 2) by omega, ↓reduceIte] at hpos
      have hlb : 1 - (s : ℤ) ≤ (rightWalk3 b₀ M s (mirrorNoise 3 u)).1 :=
        rightWalk3_boundary_lower_of_pos hpos
      omega
  have hcoup := twoSided_island_coupling (n := n) (by omega) u x yR yL aL aR k
    (fun s _ i ↦ congrFun (graphicalEnv_succ n _ u s) i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hctrL : aL k ≤ centerIdx n k := by
      rcases hn with rfl | rfl
      · have h1 := haL_ub k; have hce : centerIdx 2 k = -((k / 2 : ℕ) : ℤ) := by simp [centerIdx]
        rw [hce]; simp only [↓reduceIte] at h1; omega
      · have h1 := haL_ub k
        have hce : centerIdx 3 k = -(k : ℤ) := by simp [centerIdx]
        rw [hce]; simp only [show ¬(3 = 2) by omega, ↓reduceIte] at h1; omega
    have hctrR : centerIdx n k ≤ aR k := by
      rcases hn with rfl | rfl
      · have h1 := haR_lb k; have hce : centerIdx 2 k = -((k / 2 : ℕ) : ℤ) := by simp [centerIdx]
        rw [hce]; simp only [↓reduceIte] at h1; omega
      · have h1 := haR_lb k
        have hce : centerIdx 3 k = -(k : ℤ) := by simp [centerIdx]
        rw [hce]; simp only [show ¬(3 = 2) by omega, ↓reduceIte] at h1; omega
    have hne := (hcoup k le_rfl (centerIdx n k) hctrL hctrR).2.2
    rw [← congrFun (graphicalEnv_shiftTime_one n ω k) (centerIdx n k)]
    exact hne
  · intro i hiL hiR
    have haL0 : aL 0 = -(M : ℤ) := by
      rcases hn with rfl | rfl <;>
        simp [aL, walkState, mirrorIdx_apply, rightWalk2_zero, rightWalk3_zero]
    have haR0 : aR 0 = (M : ℤ) := by
      rcases hn with rfl | rfl <;> simp [aR, walkState, rightWalk2_zero, rightWalk3_zero]
    rw [haL0] at hiL; rw [haR0] at hiR
    have hx0 : x 0 i = toEnvelope b₀ := by
      rw [show x 0 i = graphicalStep n (fun _ ↦ .unknown) (ω 0) i from
        congrFun (graphicalEnv_zero n _ u) i]
      exact graphicalStep_initBox_eq n b₀ M hinit hiL hiR
    have hyR0 : yR 0 i = toEnvelope b₀ := by
      rcases hn with rfl | rfl
      · simp only [yR, walkState, ↓reduceIte, rightWalk2_zero]
        exact padRight_of_le hiR
      · simp only [yR, walkState, show ¬(3 = 2) by omega, ↓reduceIte, rightWalk3_zero]
        exact padRight_of_le hiR
    have hyL0 : yL 0 i = toEnvelope b₀ := by
      rcases hn with rfl | rfl
      · simp only [yL, walkState, ↓reduceIte, mirrorConfig_apply, mirrorIdx_apply,
          rightWalk2_zero, Nat.cast_zero, mul_zero, sub_zero]
        exact padRight_of_le (by omega : -i ≤ (M : ℤ))
      · simp only [yL, walkState, show ¬(3 = 2) by omega, ↓reduceIte, mirrorConfig_apply,
          mirrorIdx_apply, rightWalk3_zero, Nat.cast_zero, mul_zero, sub_zero]
        exact padRight_of_le (by omega : -i ≤ (M : ℤ))
    exact ⟨hx0.trans hyR0.symm, hx0.trans hyL0.symm, by rw [hx0]; exact toEnvelope_ne_unknown b₀⟩
  · intro s _ i hi
    rcases hn with rfl | rfl
    · simp only [yR, walkState, ↓reduceIte]; exact rightWalk2_step_eq b₀ M u s hi
    · simp only [yR, walkState, show ¬(3 = 2) by omega, ↓reduceIte]
      exact rightWalk3_step_eq b₀ M u s hi
  · intro s _ i hi
    exact padRight_of_gt hi
  · intro s _ i hi
    exact (padRight_ne_unknown_iff _ _ _).mpr hi
  · intro s _ i hi
    exact mirror_walk_step_eq n hn b₀ M u s hi
  · intro s _ i hi
    simp only [yL, mirrorConfig_apply]
    refine padRight_of_gt ?_
    simp only [aL, mirrorIdx_apply] at hi ⊢; omega
  · intro s _ i hi
    simp only [yL, mirrorConfig_apply, padRight_ne_unknown_iff]
    simp only [aL, mirrorIdx_apply] at hi ⊢; omega
  · intro s _
    rcases hn with rfl | rfl
    · have h1 := haL_ub s; have h2 := haR_lb s; simp only [↓reduceIte] at h1 h2; omega
    · have h1 := haL_ub s; have h2 := haR_lb s
      simp only [show ¬(3 = 2) by omega, ↓reduceIte] at h1 h2; omega

end IslandEvents

end Papers.arxiv_2506_18632
