module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00071.Thermodynamics
public import Papers.arxiv_2507_00071.ScaleNetworks
public import Papers.arxiv_2507_00071.ScaleBalance

/-!
# Interaction Mix Console and Musical Interaction Tracks

Formalization of `arXiv:2507.00071v1` (`RFS.tex`, §3.4 L997–1162, §3.5 L1163–1482, and §3.7.1
L1807–1820) under standard Lean axioms:
- Mix console `mixConsoleInteraction` (omitting branches whose active tracks vanish identically on
  `A`), empty-sum truncation discrepancy `mixConsoleInteractionLiteral`, and equalizer track formula
  `genericTrackInteraction` (`§3.4`).
- Lattice-gas `⟦ω_s = +1⟧`-coupled single-site interval tracks (`§3.5.1`) and balance tracks
  (`§3.5.2`), `11`-bin partition `existsUnique_balanceBinPred_eq`, and uniform-Boltzmann
  discrepancies without lattice-gas `⟦ω_s = +1⟧` coupling.
- Mode-orbit regions `orbitIn`/`IsOrbitRegion`/`orbitRegions`, magnetic-field spin count
  `effectiveOnCount` (`§3.7.1`), spin-coupled `modesTrackPlus`/`Minus`, and the three literal
  discrepancies (`§3.5.3`, including the 6-mode Thue-Morse orbit `[1, 2, 3, 1, 3, 2]`).
- Interpolation regions `interpRegion`, anchor-collision discrepancy across lengths for `n = 3`,
  anchor-indexed `interpSiteInteraction`/`interpTrackInteraction`, and the `all Off` minimum
  discrepancy without `ω_s` for `n = 2`, `J⁺ = J⁻ = {1}` (`§3.5.4`).
-/

public section
namespace Papers.arxiv_2507_00071
open ProbabilityTheory

/-- Module-local classical decidability for real equality in Iverson brackets. -/
noncomputable local instance instDecidableEqReal : DecidableEq ℝ := Classical.decEq ℝ
/-- Module-local classical decidability for real `≤` in Iverson brackets. -/
noncomputable local instance instDecidableLeReal : DecidableRel (· ≤ · : ℝ → ℝ → Prop) :=
  fun _ _ ↦ Classical.propDecidable _
/-- Module-local classical decidability for real `<` in Iverson brackets. -/
noncomputable local instance instDecidableLtReal : DecidableRel (· < · : ℝ → ℝ → Prop) :=
  fun _ _ ↦ Classical.propDecidable _

/-! ### Comparison Relations, Iverson Brackets, and Active Spin Counts -/

/-- Six-way comparison metasymbol `{<, ≤, =, ≠, ≥, >}` for interval tracks. -/
inductive CompRel : Type | lt | le | eq | ne | ge | gt deriving DecidableEq, Repr

/-- Evaluate a `CompRel` metasymbol on two natural numbers. -/
def CompRel.eval : CompRel → ℕ → ℕ → Prop
  | .lt, a, b => a < b | .le, a, b => a ≤ b | .eq, a, b => a = b
  | .ne, a, b => a ≠ b | .ge, a, b => b ≤ a | .gt, a, b => b < a
@[simp] theorem CompRel.eval_lt (a b : ℕ) : CompRel.eval .lt a b ↔ a < b := by rfl
@[simp] theorem CompRel.eval_le (a b : ℕ) : CompRel.eval .le a b ↔ a ≤ b := by rfl
@[simp] theorem CompRel.eval_eq (a b : ℕ) : CompRel.eval .eq a b ↔ a = b := by rfl
@[simp] theorem CompRel.eval_ne (a b : ℕ) : CompRel.eval .ne a b ↔ a ≠ b := by rfl
@[simp] theorem CompRel.eval_ge (a b : ℕ) : CompRel.eval .ge a b ↔ b ≤ a := by rfl
@[simp] theorem CompRel.eval_gt (a b : ℕ) : CompRel.eval .gt a b ↔ b < a := by rfl

/-- Decidability of `CompRel.eval r`. -/
instance instDecidableRelCompRelEval (r : CompRel) : DecidableRel r.eval
  | a, b => match r with
    | .lt => inferInstanceAs (Decidable (a < b)) | .le => inferInstanceAs (Decidable (a ≤ b))
    | .eq => inferInstanceAs (Decidable (a = b)) | .ne => inferInstanceAs (Decidable (a ≠ b))
    | .ge => inferInstanceAs (Decidable (b ≤ a)) | .gt => inferInstanceAs (Decidable (b < a))

/-- Five-way order metasymbol `{<, ≤, =, ≥, >}` for balance and modes tracks. -/
inductive OrderRel : Type | lt | le | eq | ge | gt deriving DecidableEq, Repr

/-- Iverson bracket `⟦P⟧ ∈ {0, 1} ⊆ ℝ`. -/
def iverson (P : Prop) [Decidable P] : ℝ := if P then 1 else 0
theorem iverson_def (P : Prop) [Decidable P] : iverson P = if P then 1 else 0 := by rfl
@[simp] theorem iverson_true (P : Prop) [Decidable P] (h : P) : iverson P = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
@[simp] theorem iverson_false (P : Prop) [Decidable P] (h : ¬ P) : iverson P = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h
theorem iverson_true_prop : iverson True = 1 := iverson_true True trivial
theorem iverson_false_prop : iverson False = 0 := iverson_false False id
@[simp] theorem iverson_eq_one_iff (P : Prop) [Decidable P] : iverson P = 1 ↔ P := by
  by_cases h : P <;> simp [h]
@[simp] theorem iverson_eq_zero_iff (P : Prop) [Decidable P] : iverson P = 0 ↔ ¬ P := by
  by_cases h : P <;> simp [h]
theorem iverson_nonneg (P : Prop) [Decidable P] : 0 ≤ iverson P := by by_cases h : P <;> simp [h]
private lemma iverson_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    iverson P = iverson Q := by
  by_cases hp : P
  · rw [iverson_true P hp, iverson_true Q (h.mp hp)]
  · rw [iverson_false P hp, iverson_false Q (mt h.mpr hp)]

/-- Number `σ_A^On(ω) = ∑_{y ∈ A} ⟦ω_y = +1⟧` of active (`true`) sites in `A`. -/
def onCount {S : Type*} (A : Finset S) (ω : S → Bool) : ℝ := ∑ y ∈ A, iverson (ω y = true)
theorem onCount_def {S : Type*} (A : Finset S) (ω : S → Bool) :
    onCount A ω = ∑ y ∈ A, iverson (ω y = true) := by rfl
@[simp] theorem onCount_empty {S : Type*} (ω : S → Bool) : onCount (∅ : Finset S) ω = 0 := by
  simp [onCount_def]
@[simp] theorem onCount_singleton {S : Type*} (x : S) (ω : S → Bool) :
    onCount ({x} : Finset S) ω = iverson (ω x = true) := by rw [onCount_def, Finset.sum_singleton]
theorem onCount_eq_card_filter {S : Type*} (A : Finset S) (ω : S → Bool) :
    onCount A ω = ((A.filter fun y ↦ ω y = true).card : ℝ) := by
  rw [onCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : ω y = true <;> simp [hy]
theorem onCount_congr {S : Type*} {A : Finset S} {ω ω' : S → Bool}
    (h : ∀ y ∈ A, ω y = ω' y) : onCount A ω = onCount A ω' :=
  Finset.sum_congr rfl fun y hy ↦ by rw [h y hy]

/-- Under an external magnetic field on `ω ∈ restrictedConfigs X F`, summing `⟦ω_y = +1⟧` over
`y ∈ A ∩ F` equals `|A ∩ F|`. -/
theorem onCount_inter_eq_card {S : Type*} [DecidableEq S] {X F : Finset S}
    (A : Finset X) {ω : X → Bool} (hω : ω ∈ restrictedConfigs X F) :
    (∑ y ∈ A with y.1 ∈ F, iverson (ω y = true)) = ((A.filter fun y ↦ y.1 ∈ F).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [iverson_true _ ((mem_restrictedConfigs_iff.mp hω) y (Finset.mem_filter.mp hy).2),
      Nat.cast_one]

/-! ### Mix Console and Generic Track Formula (`§3.4`) -/

section MixConsole
variable {S : Type*} [Fintype S] {K : ℕ}

/-- Module-local classical decidability for existential quantifiers over `S → Bool`. -/
noncomputable local instance instDecidableExistsSpinConfig {S : Type*}
    (p : (S → Bool) → Prop) : Decidable (∃ ω' : S → Bool, p ω') :=
  Classical.propDecidable _

private noncomputable def mixConsoleAux (omitEmpty masterOn : Bool)
    (trackOn isAdditive : Fin K → Bool) (tracks : Fin K → LocalInteraction S) :
    LocalInteraction S where
  potential A ω :=
    let mult := Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false
    let add := Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = true
    let multAct : Prop := ∃ k ∈ mult, ∃ ω' : S → Bool, tracks k A ω' ≠ 0
    let addAct : Prop := ∃ k ∈ add, ∃ ω' : S → Bool, tracks k A ω' ≠ 0
    if masterOn = false then 0
    else match omitEmpty with
    | true =>
      if hm : mult.Nonempty ∧ multAct then
        if addAct then min (mult.inf' hm.1 fun k ↦ tracks k A ω) (∑ k ∈ add, tracks k A ω)
        else mult.inf' hm.1 fun k ↦ tracks k A ω
      else if addAct then ∑ k ∈ add, tracks k A ω
      else 0
    | false =>
      if hm : mult.Nonempty then
        min (mult.inf' hm fun k ↦ tracks k A ω) (∑ k ∈ add, tracks k A ω)
      else ∑ k ∈ add, tracks k A ω
  isLocal A ω ω' h := by simp only [fun k ↦ (tracks k).isLocal A ω ω' h]

/-- Interactions mix console `Φ_A` combining active multiplicative tracks via `min` and active
additive tracks via `∑`, omitting a branch on region `A` whenever every track in that branch
vanishes identically on `A` (returning `0` when neither branch is nonvanishing on `A`). -/
noncomputable def mixConsoleInteraction (masterOn : Bool) (trackOn isAdditive : Fin K → Bool)
    (tracks : Fin K → LocalInteraction S) : LocalInteraction S :=
  mixConsoleAux true masterOn trackOn isAdditive tracks
theorem mixConsoleInteraction_def (masterOn : Bool) (trackOn isAdditive : Fin K → Bool)
    (tracks : Fin K → LocalInteraction S) (A : Finset S) (ω : S → Bool) :
    mixConsoleInteraction masterOn trackOn isAdditive tracks A ω =
      let mult := Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false
      let add := Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = true
      let multAct : Prop := ∃ k ∈ mult, ∃ ω' : S → Bool, tracks k A ω' ≠ 0
      let addAct : Prop := ∃ k ∈ add, ∃ ω' : S → Bool, tracks k A ω' ≠ 0
      if masterOn = false then 0
      else if hm : mult.Nonempty ∧ multAct then
        if addAct then min (mult.inf' hm.1 fun k ↦ tracks k A ω) (∑ k ∈ add, tracks k A ω)
        else mult.inf' hm.1 fun k ↦ tracks k A ω
      else if addAct then ∑ k ∈ add, tracks k A ω
      else 0 := by rfl
@[simp] theorem mixConsoleInteraction_master_false (trackOn isAdditive : Fin K → Bool)
    (tracks : Fin K → LocalInteraction S) :
    mixConsoleInteraction false trackOn isAdditive tracks = 0 := by
  ext A ω; simp [mixConsoleInteraction_def]

private lemma mixConsoleAux_single_eval (omitEmpty isAdd : Bool) (k₀ : Fin K)
    (tracks : Fin K → LocalInteraction S) (A : Finset S) (ω : S → Bool) :
    mixConsoleAux omitEmpty true (fun k ↦ decide (k = k₀)) (fun _ ↦ isAdd) tracks A ω =
      if isAdd then tracks k₀ A ω
      else if omitEmpty then tracks k₀ A ω else min (tracks k₀ A ω) 0 := by
  classical
  have h : (Finset.univ.filter fun k : Fin K ↦ k = k₀) = {k₀} := by ext k; simp
  by_cases hx : ∃ x : S → Bool, tracks k₀ A x ≠ 0
  · cases isAdd <;> cases omitEmpty <;> dsimp only [mixConsoleAux] <;> simp [h, hx]
  · have h0 : ∀ x : S → Bool, tracks k₀ A x = 0 := fun x ↦ by_contra fun hne ↦ hx ⟨x, hne⟩
    cases isAdd <;> cases omitEmpty <;> dsimp only [mixConsoleAux] <;> simp [h, h0]

theorem mixConsoleInteraction_single_mult (k₀ : Fin K) (tracks : Fin K → LocalInteraction S) :
    mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ false) tracks = tracks k₀ := by
  ext A ω; exact mixConsoleAux_single_eval true false k₀ tracks A ω
theorem mixConsoleInteraction_single_add (k₀ : Fin K) (tracks : Fin K → LocalInteraction S) :
    mixConsoleInteraction true (fun k ↦ decide (k = k₀)) (fun _ ↦ true) tracks = tracks k₀ := by
  ext A ω; exact mixConsoleAux_single_eval true true k₀ tracks A ω
theorem isSingleSiteInteraction_mixConsoleInteraction (masterOn : Bool)
    (trackOn isAdditive : Fin K → Bool) {tracks : Fin K → LocalInteraction S}
    (h : ∀ k, IsSingleSiteInteraction (tracks k)) :
    IsSingleSiteInteraction (mixConsoleInteraction masterOn trackOn isAdditive tracks) := by
  rw [isSingleSiteInteraction_iff]; intro A hA ω; rw [mixConsoleInteraction_def]; dsimp only
  have h0 : ∀ k : Fin K, tracks k A ω = 0 := fun k ↦ (isSingleSiteInteraction_iff.mp (h k)) A hA ω
  split_ifs <;> simp [h0]

/-- When every active multiplicative track vanishes identically on `A`, `mixConsoleInteraction`
omits the multiplicative branch and reduces to the sum of active additive tracks on `A`. -/
theorem mixConsoleInteraction_eq_add_of_mult_zero (trackOn isAdditive : Fin K → Bool)
    (tracks : Fin K → LocalInteraction S) (A : Finset S) (ω : S → Bool)
    (hmult : ∀ k, trackOn k = true → isAdditive k = false → ∀ ω' : S → Bool, tracks k A ω' = 0) :
    mixConsoleInteraction true trackOn isAdditive tracks A ω =
      ∑ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = true),
        tracks k A ω := by
  rw [mixConsoleInteraction_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ by cases h]
  have hno : ¬ ((Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false).Nonempty ∧
      ∃ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = false),
        ∃ ω' : S → Bool, tracks k A ω' ≠ 0) := by
    rintro ⟨_, k, hk, ω', hne⟩
    obtain ⟨ht, ha⟩ := (Finset.mem_filter.mp hk).2
    exact hne (hmult k ht ha ω')
  split_ifs with h1
  · rfl
  · refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
    by_contra hne
    exact h1 ⟨k, hk, ω, hne⟩

/-- When every active additive track vanishes identically on `A`, `mixConsoleInteraction` omits
the additive branch and reduces to the `inf'` of active multiplicative tracks on `A`. -/
theorem mixConsoleInteraction_eq_mult_of_add_zero (trackOn isAdditive : Fin K → Bool)
    (tracks : Fin K → LocalInteraction S) (A : Finset S) (ω : S → Bool)
    (hm : (Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false).Nonempty)
    (hadd : ∀ k, trackOn k = true → isAdditive k = true → ∀ ω' : S → Bool, tracks k A ω' = 0) :
    mixConsoleInteraction true trackOn isAdditive tracks A ω =
      (Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false).inf' hm
        fun k ↦ tracks k A ω := by
  rw [mixConsoleInteraction_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ by cases h]
  have hno : ¬ ∃ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = true),
      ∃ ω' : S → Bool, tracks k A ω' ≠ 0 := by
    rintro ⟨k, hk, ω', hne⟩
    obtain ⟨ht, ha⟩ := (Finset.mem_filter.mp hk).2
    exact hne (hadd k ht ha ω')
  split_ifs with h1
  · rfl
  · have h0 : ∀ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = false),
        tracks k A ω = 0 := fun k hk ↦ by
      by_contra hne
      exact h1 ⟨hm, k, hk, ω, hne⟩
    refine (le_antisymm ?_ (Finset.le_inf' hm _ fun k hk ↦ (h0 k hk).ge)).symm
    exact (Finset.inf'_le (fun k ↦ tracks k A ω) hm.choose_spec).trans (h0 _ hm.choose_spec).le

/-- When both an active multiplicative track and an active additive track are nonvanishing on `A`,
`mixConsoleInteraction` takes the minimum of the multiplicative `inf'` and the additive `∑`. -/
theorem mixConsoleInteraction_eq_min (trackOn isAdditive : Fin K → Bool)
    (tracks : Fin K → LocalInteraction S) (A : Finset S) (ω : S → Bool)
    (hm : (Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false).Nonempty)
    (hmAct : ∃ k, trackOn k = true ∧ isAdditive k = false ∧
      ∃ ω' : S → Bool, tracks k A ω' ≠ 0)
    (haAct : ∃ k, trackOn k = true ∧ isAdditive k = true ∧
      ∃ ω' : S → Bool, tracks k A ω' ≠ 0) :
    mixConsoleInteraction true trackOn isAdditive tracks A ω =
      min ((Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false).inf' hm
            fun k ↦ tracks k A ω)
          (∑ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = true),
            tracks k A ω) := by
  rw [mixConsoleInteraction_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ by cases h]
  have hm' : (Finset.univ.filter fun k ↦ trackOn k = true ∧ isAdditive k = false).Nonempty ∧
      ∃ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = false),
        ∃ ω' : S → Bool, tracks k A ω' ≠ 0 := by
    rcases hmAct with ⟨k, ht, ha, ω', hne⟩
    exact ⟨hm, k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ht, ha⟩, ω', hne⟩
  have ha' : ∃ k ∈ Finset.univ.filter (fun k ↦ trackOn k = true ∧ isAdditive k = true),
      ∃ ω' : S → Bool, tracks k A ω' ≠ 0 := by
    rcases haAct with ⟨k, ht, ha, ω', hne⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ht, ha⟩, ω', hne⟩
  split_ifs
  rfl

/-- Literal `eq:mix` formula taking `min` against `∑_{j ∈ Λ_∘ ∩ Λ_On} Φ^{(j)}_A` even when
the active additive set is empty (so the sum evaluates to `0`). -/
noncomputable def mixConsoleInteractionLiteral (masterOn : Bool)
    (trackOn isAdditive : Fin K → Bool) (tracks : Fin K → LocalInteraction S) :
    LocalInteraction S :=
  mixConsoleAux false masterOn trackOn isAdditive tracks
/-- When `tracks k₀ A ω > 0` and no additive tracks are active, `mixConsoleInteractionLiteral`
truncates a positive single-track potential to `0`. -/
theorem mixConsoleInteractionLiteral_single_mult_eq_zero_of_pos (k₀ : Fin K)
    (tracks : Fin K → LocalInteraction S) (A : Finset S) (ω : S → Bool)
    (hpos : 0 < tracks k₀ A ω) :
    mixConsoleInteractionLiteral true (fun k ↦ decide (k = k₀)) (fun _ ↦ false)
      tracks A ω = 0 := by
  rw [mixConsoleInteractionLiteral, mixConsoleAux_single_eval]; exact min_eq_right hpos.le

end MixConsole

section GenericTrack
variable {n : ℕ} (X : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)

/-- Generic track interaction `eq:moduleInteraction` with track volume `βVol`, panning volumes
`βPlus, βMinus`, `n`-band equalizer `eqWeights`, and length-indexed components. -/
def genericTrackInteraction (posComp negComp : Fin n → LocalInteraction X) :
    LocalInteraction X :=
  βVol • ∑ k : Fin n, eqWeights k • (βPlus • posComp k - βMinus • negComp k)
theorem genericTrackInteraction_def (posComp negComp : Fin n → LocalInteraction X) :
    genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp =
      βVol • ∑ k : Fin n, eqWeights k • (βPlus • posComp k - βMinus • negComp k) := by rfl
@[simp] theorem genericTrackInteraction_apply (posComp negComp : Fin n → LocalInteraction X)
    (A : Finset X) (ω : X → Bool) :
    genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp A ω =
      βVol * ∑ k : Fin n, eqWeights k * (βPlus * posComp k A ω - βMinus * negComp k A ω) := by
  simp [genericTrackInteraction]
theorem isSingleSiteInteraction_genericTrackInteraction
    {posComp negComp : Fin n → LocalInteraction X}
    (hpos : ∀ k, IsSingleSiteInteraction (posComp k))
    (hneg : ∀ k, IsSingleSiteInteraction (negComp k)) :
    IsSingleSiteInteraction
      (genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp) := by
  rw [isSingleSiteInteraction_iff]; intro A hA ω
  simp [(isSingleSiteInteraction_iff.mp (hpos _)) A hA ω,
    (isSingleSiteInteraction_iff.mp (hneg _)) A hA ω]
theorem interactionHamiltonian_genericTrackInteraction
    (posComp negComp : Fin n → LocalInteraction X) (ω : X → Bool) :
    interactionHamiltonian
        (genericTrackInteraction X βVol βPlus βMinus eqWeights posComp negComp) ω =
      βVol * ∑ k : Fin n, eqWeights k *
        (βPlus * interactionHamiltonian (posComp k) ω -
          βMinus * interactionHamiltonian (negComp k) ω) := by
  simp [genericTrackInteraction]

end GenericTrack

/-! ### Private Single-Site Predicates and Constant-Hamiltonian Uniformity -/

private lemma boltzmannDist_of_const_hamiltonian {Ω : Type*} [Fintype Ω] (hne : Nonempty Ω)
    (E : Ω → ℝ) (hconst : ∀ ω : Ω, E ω = E (Classical.arbitrary Ω)) (β : ℝ) (ω : Ω) :
    boltzmannDist E β ω = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [boltzmannDist_apply, partitionFunction_def]; simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_mul_cancel_right₀ (Real.exp_pos _).ne']

private noncomputable def singleSitePredAux {n : ℕ} (withSpin isPos : Bool)
    (P : Composition n → Prop) [DecidablePred P] (X : Finset (Composition n)) (k : Fin n) :
    LocalInteraction X where
  potential A ω := if h : ∃ s : X, A = {s} then
    (if withSpin then iverson (ω h.choose = true) else 1) *
      iverson (h.choose.1.length = k.1 + 1) *
      (if isPos then iverson (P h.choose.1) else 1 - iverson (P h.choose.1))
  else 0
  isLocal A ω ω' hω := by
    by_cases h : ∃ s : X, A = {s}
    · have hc : h.choose ∈ A :=
        Eq.mpr (congrArg (h.choose ∈ ·) h.choose_spec) (Finset.mem_singleton_self h.choose)
      simp only [h, ↓reduceDIte]
      cases withSpin <;> simp [hω h.choose hc]
    · simp only [h, ↓reduceDIte]

private lemma singleSitePredAux_singleton {n : ℕ} (withSpin isPos : Bool)
    (P : Composition n → Prop) [DecidablePred P] (X : Finset (Composition n)) (k : Fin n)
    (s : X) (ω : X → Bool) :
    singleSitePredAux withSpin isPos P X k {s} ω =
      (if withSpin then iverson (ω s = true) else 1) * iverson (s.1.length = k.1 + 1) *
        (if isPos then iverson (P s.1) else 1 - iverson (P s.1)) := by
  have h : ∃ y : X, ({s} : Finset X) = {y} := ⟨s, rfl⟩
  change (if h : ∃ y : X, ({s} : Finset X) = {y} then _ else 0) = _
  simp only [h, ↓reduceDIte, (Finset.singleton_injective h.choose_spec).symm]

private lemma isSingleSiteInteraction_singleSitePredAux {n : ℕ} (withSpin isPos : Bool)
    (P : Composition n → Prop) [DecidablePred P] (X : Finset (Composition n)) (k : Fin n) :
    IsSingleSiteInteraction (singleSitePredAux withSpin isPos P X k) := by
  rw [isSingleSiteInteraction_iff]; intro A hA ω
  change (if h : ∃ s : X, A = {s} then _ else 0) = 0
  simp only [hA, ↓reduceDIte]

private lemma interactionHamiltonian_singleSitePredAux {n : ℕ} (hn : 1 ≤ n)
    (P : Composition n → Prop) [DecidablePred P] (X : Finset (Composition n))
    (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ) (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (singleSitePredAux true true P X) (singleSitePredAux true false P X)) ω =
      ∑ s : X, iverson (ω s = true) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (if P s.1 then βPlus else -βMinus)) := by
  rw [interactionHamiltonian_eq_sum_singletons (isSingleSiteInteraction_genericTrackInteraction
    X βVol βPlus βMinus eqWeights (isSingleSiteInteraction_singleSitePredAux true true P X)
    (isSingleSiteInteraction_singleSitePredAux true false P X))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs_pos : 0 < s.1.length := s.1.length_pos_iff.mpr (by omega)
  let k₀ : Fin n := ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
  rw [genericTrackInteraction_apply, Finset.sum_eq_single k₀]
  · simp only [singleSitePredAux_singleton, ↓reduceIte, k₀, Nat.sub_add_cancel hs_pos,
      iverson_true_prop, mul_one]
    by_cases hP : P s.1 <;> simp [hP] <;> ring
  · intro k _ hk; simp [singleSitePredAux_singleton,
      show s.1.length ≠ k.1 + 1 from fun h ↦ hk (Fin.ext (by dsimp [k₀]; omega))]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k₀))

private lemma boltzmannDist_singleSitePredLiteralAux_eq_uniform {n : ℕ}
    (P : Composition n → Prop) [DecidablePred P] (X : Finset (Composition n))
    (β βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ) (ω : X → Bool) :
    boltzmannDist (interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (singleSitePredAux false true P X) (singleSitePredAux false false P X))) β ω =
      (Fintype.card (X → Bool) : ℝ)⁻¹ :=
  boltzmannDist_of_const_hamiltonian ⟨fun _ ↦ false⟩ _ (fun _ ↦ by
    simp only [interactionHamiltonian_def, genericTrackInteraction_apply]
    refine Finset.sum_congr rfl fun A _ ↦ congrArg (βVol * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp [singleSitePredAux]) β ω

/-! ### Interval Tracks (`§3.5.1`) -/

section IntervalDefs
variable (n m j : ℕ) (R : CompRel) (X : Finset (Composition n)) (k : Fin n)

/-- Lattice-gas `⟦ω_s = +1⟧`-coupled positive interval track component `Φ_{k,{s}}^+`
(`eq:intervalicPlus`). -/
noncomputable def intervalTrackPlus : LocalInteraction X :=
  singleSitePredAux true true (fun s ↦ R.eval (intervalCount m s) j) X k
/-- Lattice-gas `⟦ω_s = +1⟧`-coupled negative interval track component `Φ_{k,{s}}^-`
(`eq:equalityMinus`). -/
noncomputable def intervalTrackMinus : LocalInteraction X :=
  singleSitePredAux true false (fun s ↦ R.eval (intervalCount m s) j) X k
theorem intervalTrackPlus_def (A : Finset X) (ω : X → Bool) :
    intervalTrackPlus n m j R X k A ω = if h : ∃ s : X, A = {s} then
      iverson (ω h.choose = true) * iverson (h.choose.1.length = k.1 + 1) *
        iverson (R.eval (intervalCount m h.choose.1) j) else 0 := by rfl
theorem intervalTrackMinus_def (A : Finset X) (ω : X → Bool) :
    intervalTrackMinus n m j R X k A ω = if h : ∃ s : X, A = {s} then
      iverson (ω h.choose = true) * iverson (h.choose.1.length = k.1 + 1) *
        (1 - iverson (R.eval (intervalCount m h.choose.1) j)) else 0 := by rfl
@[simp] theorem intervalTrackPlus_singleton (s : X) (ω : X → Bool) :
    intervalTrackPlus n m j R X k {s} ω =
      iverson (ω s = true) * iverson (s.1.length = k.1 + 1) *
        iverson (R.eval (intervalCount m s.1) j) :=
  singleSitePredAux_singleton true true _ X k s ω
@[simp] theorem intervalTrackMinus_singleton (s : X) (ω : X → Bool) :
    intervalTrackMinus n m j R X k {s} ω =
      iverson (ω s = true) * iverson (s.1.length = k.1 + 1) *
        (1 - iverson (R.eval (intervalCount m s.1) j)) :=
  singleSitePredAux_singleton true false _ X k s ω
theorem isSingleSiteInteraction_intervalTrackPlus :
    IsSingleSiteInteraction (intervalTrackPlus n m j R X k) :=
  isSingleSiteInteraction_singleSitePredAux true true _ X k
theorem isSingleSiteInteraction_intervalTrackMinus :
    IsSingleSiteInteraction (intervalTrackMinus n m j R X k) :=
  isSingleSiteInteraction_singleSitePredAux true false _ X k
/-- Literal `eq:intervalicPlus` without `⟦ω_s = +1⟧` lattice-gas spin coupling. -/
noncomputable def intervalTrackPlusLiteral : LocalInteraction X :=
  singleSitePredAux false true (fun s ↦ R.eval (intervalCount m s) j) X k
/-- Literal `eq:equalityMinus` without `⟦ω_s = +1⟧` lattice-gas spin coupling. -/
noncomputable def intervalTrackMinusLiteral : LocalInteraction X :=
  singleSitePredAux false false (fun s ↦ R.eval (intervalCount m s) j) X k

end IntervalDefs

/-- Total Hamiltonian induced by an interval track on `X` (`1 ≤ n`). -/
theorem interactionHamiltonian_intervalTrack {n : ℕ} (hn : 1 ≤ n) (m j : ℕ) (R : CompRel)
    (X : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (intervalTrackPlus n m j R X) (intervalTrackMinus n m j R X)) ω =
      ∑ s : X, iverson (ω s = true) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (if R.eval (intervalCount m s.1) j then βPlus else -βMinus)) :=
  interactionHamiltonian_singleSitePredAux hn _ X βVol βPlus βMinus eqWeights ω

/-- Without spin coupling, the literal interval track induces the uniform Boltzmann distribution. -/
theorem boltzmannDist_intervalTrackLiteral_eq_uniform (n m j : ℕ) (R : CompRel)
    (X : Finset (Composition n)) (β βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    boltzmannDist (interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (intervalTrackPlusLiteral n m j R X) (intervalTrackMinusLiteral n m j R X))) β ω =
      (Fintype.card (X → Bool) : ℝ)⁻¹ :=
  boltzmannDist_singleSitePredLiteralAux_eq_uniform _ X β βVol βPlus βMinus eqWeights ω

/-! ### Balance Tracks (`§3.5.2`) -/

/-- Balance-bin predicate on `scaleBalance s` for order `R` and index `j ∈ {0, ..., 10}`. -/
def balanceBinPred (R : OrderRel) (j : ℕ) {n : ℕ} (s : Composition n) : Prop :=
  match R with
  | .eq => if j = 0 then scaleBalance s = 0
           else ((j : ℝ) - 1) / 10 < scaleBalance s ∧ scaleBalance s ≤ (j : ℝ) / 10
  | .ge => if j = 0 then True else ((j : ℝ) - 1) / 10 < scaleBalance s
  | .gt => (j : ℝ) / 10 < scaleBalance s
  | .le => scaleBalance s ≤ (j : ℝ) / 10
  | .lt => scaleBalance s < (j : ℝ) / 10
/-- Module-local classical decidability for `balanceBinPred`. -/
noncomputable local instance instDecidablePredBalanceBinPred (R : OrderRel) (j : ℕ) {n : ℕ} :
    DecidablePred (balanceBinPred R j (n := n)) := Classical.decPred _
@[simp] theorem balanceBinPred_eq_zero {n : ℕ} (s : Composition n) :
    balanceBinPred .eq 0 s ↔ scaleBalance s = 0 := by simp [balanceBinPred]
@[simp] theorem balanceBinPred_eq_of_pos {j n : ℕ} (hj : 0 < j) (s : Composition n) :
    balanceBinPred .eq j s ↔
      ((j : ℝ) - 1) / 10 < scaleBalance s ∧ scaleBalance s ≤ (j : ℝ) / 10 := by
  simp [balanceBinPred, hj.ne']
@[simp] theorem balanceBinPred_ge_zero {n : ℕ} (s : Composition n) :
    balanceBinPred .ge 0 s ↔ True := by simp [balanceBinPred]
@[simp] theorem balanceBinPred_ge_of_pos {j n : ℕ} (hj : 0 < j) (s : Composition n) :
    balanceBinPred .ge j s ↔ ((j : ℝ) - 1) / 10 < scaleBalance s := by
  simp [balanceBinPred, hj.ne']
@[simp] theorem balanceBinPred_gt {j n : ℕ} (s : Composition n) :
    balanceBinPred .gt j s ↔ (j : ℝ) / 10 < scaleBalance s := by rfl
@[simp] theorem balanceBinPred_le {j n : ℕ} (s : Composition n) :
    balanceBinPred .le j s ↔ scaleBalance s ≤ (j : ℝ) / 10 := by rfl
@[simp] theorem balanceBinPred_lt {j n : ℕ} (s : Composition n) :
    balanceBinPred .lt j s ↔ scaleBalance s < (j : ℝ) / 10 := by rfl

/-- The `11` equality bins `{0} ∪ ((j - 1)/10, j/10]` (`j = 1, ..., 10`) partition `[0, 1]`. -/
theorem existsUnique_balanceBinPred_eq {n : ℕ} (s : Composition n) :
    ∃! j ∈ Finset.range 11, balanceBinPred .eq j s := by
  rcases eq_or_lt_of_le (scaleBalance_nonneg s) with h0 | hpos
  · refine ⟨0, ⟨Finset.mem_range.mpr (by omega), (balanceBinPred_eq_zero s).mpr h0.symm⟩, ?_⟩
    rintro j ⟨_, hj⟩; by_contra hj0
    have hgt := ((balanceBinPred_eq_of_pos (Nat.pos_of_ne_zero hj0) s).mp hj).1
    have h1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj0); linarith
  · let j : ℕ := ⌈10 * scaleBalance s⌉₊
    have hj_pos : 0 < j := Nat.ceil_pos.mpr (by positivity)
    have hj_le : j ≤ 10 := Nat.ceil_le.mpr (by
      have := scaleBalance_le_one s; norm_num; linarith)
    have hlow : ((j : ℝ) - 1) / 10 < scaleBalance s := by
      have hlt : ((j - 1 : ℕ) : ℝ) < 10 * scaleBalance s :=
        Nat.lt_ceil.mp (Nat.sub_lt hj_pos Nat.one_pos)
      rw [Nat.cast_sub hj_pos, Nat.cast_one] at hlt; linarith
    have hhigh : scaleBalance s ≤ (j : ℝ) / 10 := by
      have := Nat.le_ceil (10 * scaleBalance s); linarith
    refine ⟨j, ⟨Finset.mem_range.mpr (by omega), (balanceBinPred_eq_of_pos hj_pos s).mpr
      ⟨hlow, hhigh⟩⟩, ?_⟩
    rintro j' ⟨_, hj'⟩
    have hj'_pos : 0 < j' := (Nat.eq_zero_or_pos j').resolve_left
      (by rintro rfl; linarith [(balanceBinPred_eq_zero s).mp hj'])
    obtain ⟨h1', h2'⟩ := (balanceBinPred_eq_of_pos hj'_pos s).mp hj'
    have hlt1 : j < j' + 1 := by exact_mod_cast (by linarith : (j : ℝ) < (j' : ℝ) + 1)
    have hlt2 : j' < j + 1 := by exact_mod_cast (by linarith : (j' : ℝ) < (j : ℝ) + 1)
    omega

section BalanceDefs
variable (n j : ℕ) (R : OrderRel) (X : Finset (Composition n)) (k : Fin n)

/-- Lattice-gas `⟦ω_s = +1⟧`-coupled positive balance track component (`§3.5.2`). -/
noncomputable def balanceTrackPlus : LocalInteraction X :=
  singleSitePredAux true true (balanceBinPred R j) X k
/-- Lattice-gas `⟦ω_s = +1⟧`-coupled negative balance track component (`§3.5.2`). -/
noncomputable def balanceTrackMinus : LocalInteraction X :=
  singleSitePredAux true false (balanceBinPred R j) X k
theorem balanceTrackPlus_def (A : Finset X) (ω : X → Bool) :
    balanceTrackPlus n j R X k A ω = if h : ∃ s : X, A = {s} then
      iverson (ω h.choose = true) * iverson (h.choose.1.length = k.1 + 1) *
        iverson (balanceBinPred R j h.choose.1) else 0 := by rfl
theorem balanceTrackMinus_def (A : Finset X) (ω : X → Bool) :
    balanceTrackMinus n j R X k A ω = if h : ∃ s : X, A = {s} then
      iverson (ω h.choose = true) * iverson (h.choose.1.length = k.1 + 1) *
        (1 - iverson (balanceBinPred R j h.choose.1)) else 0 := by rfl
@[simp] theorem balanceTrackPlus_singleton (s : X) (ω : X → Bool) :
    balanceTrackPlus n j R X k {s} ω =
      iverson (ω s = true) * iverson (s.1.length = k.1 + 1) * iverson (balanceBinPred R j s.1) :=
  singleSitePredAux_singleton true true (balanceBinPred R j) X k s ω
@[simp] theorem balanceTrackMinus_singleton (s : X) (ω : X → Bool) :
    balanceTrackMinus n j R X k {s} ω =
      iverson (ω s = true) * iverson (s.1.length = k.1 + 1) *
        (1 - iverson (balanceBinPred R j s.1)) :=
  singleSitePredAux_singleton true false (balanceBinPred R j) X k s ω
theorem isSingleSiteInteraction_balanceTrackPlus :
    IsSingleSiteInteraction (balanceTrackPlus n j R X k) :=
  isSingleSiteInteraction_singleSitePredAux true true (balanceBinPred R j) X k
theorem isSingleSiteInteraction_balanceTrackMinus :
    IsSingleSiteInteraction (balanceTrackMinus n j R X k) :=
  isSingleSiteInteraction_singleSitePredAux true false (balanceBinPred R j) X k
/-- Literal `§3.5.2` positive balance component without `⟦ω_s = +1⟧` lattice-gas spin coupling. -/
noncomputable def balanceTrackPlusLiteral : LocalInteraction X :=
  singleSitePredAux false true (balanceBinPred R j) X k
/-- Literal `§3.5.2` negative balance component without `⟦ω_s = +1⟧` lattice-gas spin coupling. -/
noncomputable def balanceTrackMinusLiteral : LocalInteraction X :=
  singleSitePredAux false false (balanceBinPred R j) X k

end BalanceDefs

/-- Total Hamiltonian induced by a balance track on `X` (`1 ≤ n`). -/
theorem interactionHamiltonian_balanceTrack {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (R : OrderRel)
    (X : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (balanceTrackPlus n j R X) (balanceTrackMinus n j R X)) ω =
      ∑ s : X, iverson (ω s = true) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (if balanceBinPred R j s.1 then βPlus else -βMinus)) :=
  interactionHamiltonian_singleSitePredAux hn (balanceBinPred R j) X βVol βPlus βMinus eqWeights ω

/-- Without spin coupling, the literal balance track induces the uniform Boltzmann distribution. -/
theorem boltzmannDist_balanceTrackLiteral_eq_uniform (n j : ℕ) (R : OrderRel)
    (X : Finset (Composition n)) (β βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    boltzmannDist (interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (balanceTrackPlusLiteral n j R X) (balanceTrackMinusLiteral n j R X))) β ω =
      (Fintype.card (X → Bool) : ℝ)⁻¹ :=
  boltzmannDist_singleSitePredLiteralAux_eq_uniform (balanceBinPred R j) X
    β βVol βPlus βMinus eqWeights ω

/-! ### Modes Tracks (`§3.5.3` and `§3.7.1`) -/

/-- Mode orbit of `s` restricted to site subset `X ⊆ 𝒞_n`. -/
def orbitIn {n : ℕ} (X : Finset (Composition n)) (s : Composition n) : Finset X :=
  Finset.univ.filter fun y : X ↦ y.1 ∈ modeOrbit s
theorem orbitIn_def {n : ℕ} (X : Finset (Composition n)) (s : Composition n) :
    orbitIn X s = Finset.univ.filter fun y : X ↦ y.1 ∈ modeOrbit s := by rfl
@[simp] theorem mem_orbitIn_iff {n : ℕ} {X : Finset (Composition n)} {s : Composition n}
    {y : X} : y ∈ orbitIn X s ↔ y.1 ∈ modeOrbit s := by simp [orbitIn]
theorem orbitIn_length_eq {n : ℕ} (X : Finset (Composition n)) (s : Composition n) {y : X}
    (hy : y ∈ orbitIn X s) : y.1.length = s.length :=
  length_eq_of_mem_modeOrbit (mem_orbitIn_iff.mp hy)

/-- `A ⊆ X` is a mode-orbit region when `A = orbitIn X s` for some `s : X`. -/
def IsOrbitRegion {n : ℕ} (X : Finset (Composition n)) (A : Finset X) : Prop :=
  ∃ s : X, A = orbitIn X s
theorem isOrbitRegion_iff {n : ℕ} {X : Finset (Composition n)} {A : Finset X} :
    IsOrbitRegion X A ↔ ∃ s : X, A = orbitIn X s := by rfl
instance instDecidablePredIsOrbitRegion {n : ℕ} (X : Finset (Composition n)) :
    DecidablePred (IsOrbitRegion X) := fun A ↦
  decidable_of_iff (∃ s ∈ (Finset.univ : Finset X), A = orbitIn X s.1)
    ⟨fun ⟨s, _, hs⟩ ↦ isOrbitRegion_iff.mpr ⟨s, hs⟩,
     fun h ↦ let ⟨s, hs⟩ := isOrbitRegion_iff.mp h; ⟨s, Finset.mem_univ s, hs⟩⟩

/-- Finset of all mode-orbit regions `orbitIn X s` (`s : X`) in `X`. -/
def orbitRegions {n : ℕ} (X : Finset (Composition n)) : Finset (Finset X) :=
  (Finset.univ : Finset X).image fun s : X ↦ orbitIn X s.1
@[simp] theorem mem_orbitRegions_iff {n : ℕ} {X : Finset (Composition n)} {A : Finset X} :
    A ∈ orbitRegions X ↔ IsOrbitRegion X A := by simp [orbitRegions, IsOrbitRegion, eq_comm]
private lemma orbitIn_eq_of_mem {n : ℕ} {X : Finset (Composition n)} {s : Composition n} {y : X}
    (hy : y ∈ orbitIn X s) : orbitIn X y.1 = orbitIn X s := by
  ext z; simp only [mem_orbitIn_iff, modeOrbit_eq_of_mem (mem_orbitIn_iff.mp hy)]

/-- Common composition length of elements in `A` (`0` if `A` is empty). -/
noncomputable def orbitLength {n : ℕ} (X : Finset (Composition n)) (A : Finset X) : ℕ :=
  if h : A.Nonempty then h.choose.1.length else 0
theorem orbitLength_le {n : ℕ} (X : Finset (Composition n)) (A : Finset X) :
    orbitLength X A ≤ n := by
  dsimp only [orbitLength]; split_ifs with h; exacts [h.choose.1.length_le, Nat.zero_le n]
theorem orbitLength_orbitIn {n : ℕ} (X : Finset (Composition n)) (s : X) :
    orbitLength X (orbitIn X s) = s.1.length := by
  dsimp only [orbitLength]; split_ifs with h
  · exact orbitIn_length_eq X s.1 h.choose_spec
  · exact False.elim (h ⟨s, mem_orbitIn_iff.mpr (self_mem_modeOrbit s.1)⟩)

/-- Summing a function `f : X → ℝ` over `orbitRegions X` equals summing over `X`. -/
theorem sum_orbitRegions {n : ℕ} (X : Finset (Composition n)) (f : X → ℝ) :
    (∑ A ∈ orbitRegions X, ∑ y ∈ A, f y) = ∑ y : X, f y := by
  rw [← Finset.sum_biUnion (fun A₁ hA₁ A₂ hA₂ hne ↦ by
    rcases mem_orbitRegions_iff.mp (Finset.mem_coe.mp hA₁) with ⟨s₁, rfl⟩
    rcases mem_orbitRegions_iff.mp (Finset.mem_coe.mp hA₂) with ⟨s₂, rfl⟩
    exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
      hne ((orbitIn_eq_of_mem hy₁).symm.trans (orbitIn_eq_of_mem hy₂)))]
  congr 1; ext y; simp only [Finset.mem_biUnion, mem_orbitRegions_iff, Finset.mem_univ, iff_true]
  exact ⟨orbitIn X y.1, ⟨y, rfl⟩, mem_orbitIn_iff.mpr (self_mem_modeOrbit y.1)⟩

/-- Effective `On`-spin count in `A`: `|A ∩ F|` when `mag = true`, else `σ_A^On(ω)` (`§3.7.1`). -/
def effectiveOnCount {n : ℕ} (mag : Bool) (F : Finset (Composition n))
    {X : Finset (Composition n)} (A : Finset X) (ω : X → Bool) : ℝ :=
  if mag then ((A.filter fun y ↦ y.1 ∈ F).card : ℝ) else onCount A ω
theorem effectiveOnCount_def {n : ℕ} (mag : Bool) (F : Finset (Composition n))
    {X : Finset (Composition n)} (A : Finset X) (ω : X → Bool) :
    effectiveOnCount mag F A ω =
      if mag then ((A.filter fun y ↦ y.1 ∈ F).card : ℝ) else onCount A ω := by rfl
@[simp] theorem effectiveOnCount_true {n : ℕ} (F : Finset (Composition n))
    {X : Finset (Composition n)} (A : Finset X) (ω : X → Bool) :
    effectiveOnCount true F A ω = ((A.filter fun y ↦ y.1 ∈ F).card : ℝ) := by
  simp [effectiveOnCount]
@[simp] theorem effectiveOnCount_false {n : ℕ} (F : Finset (Composition n))
    {X : Finset (Composition n)} (A : Finset X) (ω : X → Bool) :
    effectiveOnCount false F A ω = onCount A ω := by simp [effectiveOnCount]
private lemma effectiveOnCount_congr {n : ℕ} (mag : Bool) (F : Finset (Composition n))
    {X : Finset (Composition n)} {A : Finset X} {ω ω' : X → Bool}
    (h : ∀ y ∈ A, ω y = ω' y) : effectiveOnCount mag F A ω = effectiveOnCount mag F A ω' := by
  cases mag <;> simp [onCount_congr h]

private noncomputable def modesBody (withSpin isPos : Bool) (j : ℕ) (R : OrderRel) (mag : Bool)
    {n : ℕ} (F : Finset (Composition n)) {X : Finset (Composition n)} (A : Finset X)
    (ω : X → Bool) : ℝ :=
  let c := effectiveOnCount mag F A ω
  let sp := ∑ y ∈ A, isingSpin (ω y)
  match withSpin, isPos, R with
  | true, true, .eq => iverson (A.card = j) * sp
  | true, true, .ge => iverson ((j : ℝ) ≤ c) * sp
  | true, true, .gt => iverson (((j + 1 : ℕ) : ℝ) ≤ c) * sp
  | true, true, .le | true, true, .lt => 0
  | true, false, .eq => iverson (A.card ≠ j) * sp
  | true, false, .ge => iverson (¬ ((j : ℝ) ≤ c)) * sp
  | true, false, .gt => iverson (¬ (((j + 1 : ℕ) : ℝ) ≤ c)) * sp
  | true, false, .le => iverson ((j : ℝ) < c)
  | true, false, .lt => iverson ((j : ℝ) ≤ c)
  | false, true, .eq => iverson (A.card = j)
  | false, true, .ge => iverson (j ≤ A.card) * iverson (c ≤ (j : ℝ))
  | false, true, .gt => iverson (j + 1 ≤ A.card) * iverson (c ≤ ((j + 1 : ℕ) : ℝ))
  | false, true, .le | false, true, .lt => 0
  | false, false, .eq => iverson (A.card ≠ j)
  | false, false, .ge => iverson (A.card < j)
  | false, false, .gt => iverson (A.card ≤ j)
  | false, false, .le => iverson ((j : ℝ) ≤ c)
  | false, false, .lt => iverson (((j - 1 : ℕ) : ℝ) ≤ c)

private noncomputable def modesRegionAux {n : ℕ} (withSpin isPos : Bool) (j : ℕ) (R : OrderRel)
    (mag : Bool) (X F : Finset (Composition n)) (k : Fin n) : LocalInteraction X where
  potential A ω := if IsOrbitRegion X A ∧ ∀ y ∈ A, y.1.length = k.1 + 1 then
    modesBody withSpin isPos j R mag F A ω else 0
  isLocal A ω ω' h := by
    split_ifs with hcond
    · have hs : (∑ y ∈ A, isingSpin (ω y)) = ∑ y ∈ A, isingSpin (ω' y) :=
        Finset.sum_congr rfl fun y hy ↦ by rw [h y hy]
      dsimp only [modesBody]; rw [hs, effectiveOnCount_congr mag F h]
    · rfl

private lemma modesRegionAux_orbitIn_cond {n : ℕ} (hn : 1 ≤ n) (X : Finset (Composition n))
    (s₀ : X) :
    IsOrbitRegion X (orbitIn X s₀.1) ∧
      ∀ y ∈ orbitIn X s₀.1, y.1.length = (s₀.1.length - 1) + 1 :=
  ⟨⟨s₀, rfl⟩, fun y hy ↦ by
    have := s₀.1.length_pos_iff.mpr (by omega)
    rw [orbitIn_length_eq X s₀.1 hy, Nat.sub_add_cancel this]⟩

private lemma interactionHamiltonian_modesRegionAux {n : ℕ} (hn : 1 ≤ n)
    (withSpin : Bool) (j : ℕ) (R : OrderRel) (mag : Bool) (X F : Finset (Composition n))
    (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ) (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesRegionAux withSpin true j R mag X F)
      (modesRegionAux withSpin false j R mag X F)) ω =
      ∑ A ∈ orbitRegions X,
        βVol * eqWeights ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ *
          (βPlus * modesBody withSpin true j R mag F A ω -
            βMinus * modesBody withSpin false j R mag F A ω) := by
  rw [interactionHamiltonian_def, (Finset.sum_subset (Finset.subset_univ _) fun A _ hnot ↦ by
    have hA : ¬ IsOrbitRegion X A := mt mem_orbitRegions_iff.mpr hnot
    rw [genericTrackInteraction_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    dsimp only [modesRegionAux]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hA,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hA]; ring).symm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rcases mem_orbitRegions_iff.mp hA with ⟨s₀, rfl⟩
  let k₀ : Fin n := ⟨s₀.1.length - 1, by have := s₀.1.length_le; omega⟩
  rw [genericTrackInteraction_apply, Finset.sum_eq_single k₀]
  · have hc := modesRegionAux_orbitIn_cond hn X s₀
    have hk : (⟨orbitLength X (orbitIn X s₀.1) - 1,
        by have := orbitLength_le X (orbitIn X s₀.1); omega⟩ : Fin n) = k₀ :=
      Fin.ext (by simp [k₀, orbitLength_orbitIn])
    dsimp only [modesRegionAux]
    rw [hk, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      ite_eq_left_iff.mpr fun h ↦ absurd hc h, mul_assoc]
  · intro k _ hk; dsimp only [modesRegionAux]
    have hnot : ¬ (IsOrbitRegion X (orbitIn X s₀.1) ∧ ∀ y ∈ orbitIn X s₀.1,
        y.1.length = k.1 + 1) := fun ⟨_, hall⟩ ↦ hk (Fin.ext (by
      have := hall s₀ (mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀.1))
      have := s₀.1.length_pos_iff.mpr (by omega); dsimp [k₀]; omega))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; ring
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k₀))

private lemma interactionHamiltonian_modes_spin_of_cond {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    (R : OrderRel) (mag : Bool) (X F : Finset (Composition n)) (βVol βPlus βMinus : ℝ)
    (eqWeights : Fin n → ℝ) (P : Finset X → Prop) [DecidablePred P]
    (hspec : ∀ (s₀ : X) (ω : X → Bool),
      βPlus * modesBody true true j R mag F (orbitIn X s₀.1) ω -
        βMinus * modesBody true false j R mag F (orbitIn X s₀.1) ω =
      (∑ y ∈ orbitIn X s₀.1, isingSpin (ω y)) * (if P (orbitIn X s₀.1) then βPlus else -βMinus))
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesRegionAux true true j R mag X F) (modesRegionAux true false j R mag X F)) ω =
      ∑ s : X, isingSpin (ω s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (if P (orbitIn X s.1) then βPlus else -βMinus)) := by
  rw [interactionHamiltonian_modesRegionAux hn, ← sum_orbitRegions X]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rcases mem_orbitRegions_iff.mp hA with ⟨s₀, rfl⟩
  rw [hspec s₀ ω, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [orbitLength_orbitIn, orbitIn_eq_of_mem hy, orbitIn_length_eq X s₀.1 hy]; ring

section ModesDefs
variable (n j : ℕ) (R : OrderRel) (mag : Bool) (X F : Finset (Composition n)) (k : Fin n)

/-- Spin-coupled positive modes track component (`§3.5.3`, corrected). -/
noncomputable def modesTrackPlus : LocalInteraction X := modesRegionAux true true j R mag X F k
/-- Spin-coupled negative modes track component (`§3.5.3`, corrected). -/
noncomputable def modesTrackMinus : LocalInteraction X := modesRegionAux true false j R mag X F k
theorem modesTrackPlus_def (A : Finset X) (ω : X → Bool) :
    modesTrackPlus n j R mag X F k A ω =
      if IsOrbitRegion X A ∧ ∀ y ∈ A, y.1.length = k.1 + 1 then
        match R with
        | .eq => iverson (A.card = j) * ∑ y ∈ A, isingSpin (ω y)
        | .ge => iverson ((j : ℝ) ≤ effectiveOnCount mag F A ω) * ∑ y ∈ A, isingSpin (ω y)
        | .gt => iverson (((j + 1 : ℕ) : ℝ) ≤ effectiveOnCount mag F A ω) *
            ∑ y ∈ A, isingSpin (ω y)
        | .le => 0 | .lt => 0
      else 0 := by cases R <;> rfl
theorem modesTrackMinus_def (A : Finset X) (ω : X → Bool) :
    modesTrackMinus n j R mag X F k A ω =
      if IsOrbitRegion X A ∧ ∀ y ∈ A, y.1.length = k.1 + 1 then
        match R with
        | .eq => iverson (A.card ≠ j) * ∑ y ∈ A, isingSpin (ω y)
        | .ge => iverson (¬ ((j : ℝ) ≤ effectiveOnCount mag F A ω)) * ∑ y ∈ A, isingSpin (ω y)
        | .gt => iverson (¬ (((j + 1 : ℕ) : ℝ) ≤ effectiveOnCount mag F A ω)) *
            ∑ y ∈ A, isingSpin (ω y)
        | .le => iverson ((j : ℝ) < effectiveOnCount mag F A ω)
        | .lt => iverson ((j : ℝ) ≤ effectiveOnCount mag F A ω)
      else 0 := by cases R <;> rfl
/-- Literal `§3.5.3` positive modes track component (`eq:modesTrackEPlus`–`eq:modesTrackGPlus`). -/
noncomputable def modesTrackPlusLiteral : LocalInteraction X :=
  modesRegionAux false true j R mag X F k
/-- Literal `§3.5.3` negative modes track component (`eq:modesTrackEMinus`–`eq:modesTrackLEMinus`).
-/
noncomputable def modesTrackMinusLiteral : LocalInteraction X :=
  modesRegionAux false false j R mag X F k

end ModesDefs

/-- Total Hamiltonian for a modes track in the `=` case (`#A = j`). -/
theorem interactionHamiltonian_modesTrack_eq {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (mag : Bool)
    (X F : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus n j .eq mag X F) (modesTrackMinus n j .eq mag X F)) ω =
      ∑ s : X, isingSpin (ω s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (if (orbitIn X s.1).card = j then βPlus else -βMinus)) := by
  refine interactionHamiltonian_modes_spin_of_cond hn j .eq mag X F βVol βPlus βMinus eqWeights
    (fun A ↦ A.card = j) (fun s₀ ω' ↦ ?_) ω
  dsimp only [modesBody]; by_cases hc : (orbitIn X s₀.1).card = j <;> simp [hc] <;> ring

private lemma interactionHamiltonian_modes_le_one_aux {n : ℕ} (hn : 1 ≤ n) (withSpin mag : Bool)
    (X F : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesRegionAux withSpin true 1 .le mag X F)
      (modesRegionAux withSpin false 1 .le mag X F)) ω =
      -(βVol * βMinus * ∑ A ∈ orbitRegions X,
        eqWeights ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ *
        if withSpin then iverson ((1 : ℝ) < effectiveOnCount mag F A ω)
        else iverson ((1 : ℝ) ≤ effectiveOnCount mag F A ω)) := by
  rw [interactionHamiltonian_modesRegionAux hn, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  cases withSpin <;> simp [modesBody] <;> ring

/-- Total Hamiltonian for a modes track in the `≤` case with `j = 1` (transversal penalty). -/
theorem interactionHamiltonian_modesTrack_le_one {n : ℕ} (hn : 1 ≤ n) (mag : Bool)
    (X F : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus n 1 .le mag X F) (modesTrackMinus n 1 .le mag X F)) ω =
      -(βVol * βMinus * ∑ A ∈ orbitRegions X,
        eqWeights ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ *
        iverson ((1 : ℝ) < effectiveOnCount mag F A ω)) :=
  interactionHamiltonian_modes_le_one_aux hn true mag X F βVol βPlus βMinus eqWeights ω

/-- Total Hamiltonian for a modes track in the `≥` case with magnetic field (`mag = true`). -/
theorem interactionHamiltonian_modesTrack_ge_mag {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    (X F : Finset (Composition n)) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlus n j .ge true X F) (modesTrackMinus n j .ge true X F)) ω =
      ∑ s : X, isingSpin (ω s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (if j ≤ ((orbitIn X s.1).filter fun y ↦ y.1 ∈ F).card then βPlus else -βMinus)) := by
  refine interactionHamiltonian_modes_spin_of_cond hn j .ge true X F βVol βPlus βMinus eqWeights
    (fun A ↦ j ≤ (A.filter fun y ↦ y.1 ∈ F).card) (fun s₀ ω' ↦ ?_) ω
  dsimp only [modesBody]; simp only [effectiveOnCount_true, Nat.cast_le]
  by_cases hc : j ≤ ((orbitIn X s₀.1).filter fun y ↦ y.1 ∈ F).card <;> simp [hc] <;> ring

/-- Modes literal discrepancy (a): `=` without spin coupling yields the uniform Boltzmann
distribution. -/
theorem boltzmannDist_modesTrackLiteral_eq_uniform (n j : ℕ) (mag : Bool)
    (X F : Finset (Composition n)) (β βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ)
    (ω : X → Bool) :
    boltzmannDist (interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlusLiteral n j .eq mag X F) (modesTrackMinusLiteral n j .eq mag X F))) β ω =
      (Fintype.card (X → Bool) : ℝ)⁻¹ :=
  boltzmannDist_of_const_hamiltonian ⟨fun _ ↦ false⟩ _ (fun _ ↦ by
    simp only [interactionHamiltonian_def, genericTrackInteraction_apply]
    refine Finset.sum_congr rfl fun A _ ↦ congrArg (βVol * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    dsimp only [modesTrackPlusLiteral, modesTrackMinusLiteral, modesRegionAux, modesBody]) β ω

/-- Modes literal discrepancy (b), general criterion: in the `≥` case at `j = 1` (`mag = true`),
`modesTrackPlusLiteral` vanishes on any mode orbit containing `≥ 2` frozen scales. -/
theorem modesTrackPlusLiteral_ge_one_eq_zero_of_two_le_frozen {n : ℕ}
    (X F : Finset (Composition n)) (s₀ : Composition n) (k : Fin n) (ω : X → Bool)
    (h2 : 2 ≤ ((orbitIn X s₀).filter fun y ↦ y.1 ∈ F).card) :
    modesTrackPlusLiteral n 1 .ge true X F k (orbitIn X s₀) ω = 0 := by
  dsimp only [modesTrackPlusLiteral, modesRegionAux, modesBody]; split_ifs
  · have h0 : iverson (effectiveOnCount true F (orbitIn X s₀) ω ≤ ((1 : ℕ) : ℝ)) = 0 := by
      rw [iverson_eq_zero_iff, effectiveOnCount_true, Nat.cast_one]
      have : (2 : ℝ) ≤ ((orbitIn X s₀).filter fun y ↦ y.1 ∈ F).card := by exact_mod_cast h2
      linarith
    rw [h0, mul_zero]
  · rfl

private lemma composition_eq_of_sizeUpTo_iff {n : ℕ} (hn : 1 ≤ n) (s t : Composition n)
    (h : ∀ k : Fin n, (∃ r : Fin s.length, s.sizeUpTo r.1 = k.1) ↔
      (∃ r : Fin t.length, t.sizeUpTo r.1 = k.1)) : s = t := by
  apply (compHypercubeEquiv n hn).injective; funext i
  rw [compHypercubeEquiv_apply, compHypercubeEquiv_apply]
  suffices hmem : i ∈ pitchClassSet s ↔ i ∈ pitchClassSet t by simp [hmem]
  have hp : ∀ u : Composition n, i ∈ pitchClassSet u ↔
      ∃ r : Fin u.length, u.sizeUpTo r.1 = i.1 + 1 := fun u ↦ by
    have hle : i ∈ pitchClassSet u ↔ ∃ r ≤ u.length, (u.blocks.take r).sum = i.1 + 1 := by
      rw [pitchClassSet_def]
      change i ∈ compositionAsSetEquiv n u.toCompositionAsSet ↔ _
      simp [compositionAsSetEquiv, CompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq,
        u.card_boundaries_eq_succ_length, u.toCompositionAsSet_blocks, Nat.add_comm]
    rw [hle]; refine ⟨fun ⟨r, hr, hs⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r.1, r.2.le, hr⟩⟩
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · have : (u.blocks.take u.length).sum = n := u.sizeUpTo_length; have := i.2; omega
    · exact ⟨⟨r, hlt⟩, hs⟩
  rw [hp s, hp t]; exact h ⟨i.1 + 1, by have := i.2; omega⟩

private lemma firstSymbolRuleFactor_tm12 (off : ℕ) (s : Composition 12)
    (h : ∀ j : Fin 12,
      (decide ((Nat.digits 2 (off + j.1)).sum % 2 = 1) =
        decide ((Nat.digits 2 (off + 0)).sum % 2 = 1)) ↔
        ∃ r : Fin s.length, s.sizeUpTo r.1 = j.1) :
    firstSymbolRuleFactor (by omega : 1 ≤ 12)
      (fun i : Fin 12 ↦ TauCeti.thueMorse (off + i.1)) = s := by
  refine composition_eq_of_sizeUpTo_iff (by omega) _ _ fun j ↦ ?_
  rw [exists_sizeUpTo_firstSymbolRuleFactor_iff,
    TauCeti.thueMorse_def (off + j.1), TauCeti.thueMorse_def (off + 0)]
  exact h j

/-- Modes literal discrepancy (b), Thue-Morse instantiation: on the 6-mode Thue-Morse orbit
`[1, 2, 3, 1, 3, 2]`, offsets `k₀ = 1` and `k₀ = 4` both lie in `F`, so
`modesTrackPlusLiteral 12 1 .ge true` vanishes identically. -/
theorem thueMorse_sixMode_modesTrackPlusLiteral_ge_eq_zero (k : Fin 12)
    (ω : ↥(Finset.univ : Finset (Composition 12)) → Bool) :
    let F : Finset (Composition 12) := (Finset.range 32).image fun k₀ ↦
      firstSymbolRuleFactor (by omega : 1 ≤ 12) (fun i : Fin 12 ↦ TauCeti.thueMorse (k₀ + i.1))
    let s₀ : Composition 12 := ⟨[1, 2, 3, 1, 3, 2], by decide, by decide⟩
    let A := orbitIn Finset.univ s₀
    2 ≤ (A.filter fun y ↦ y.1 ∈ F).card ∧
      modesTrackPlusLiteral 12 1 .ge true Finset.univ F k A ω = 0 := by
  intro F s₀ A
  let s₁ : Composition 12 := ⟨[3, 1, 3, 2, 1, 2], by decide, by decide⟩
  have hs0 : firstSymbolRuleFactor (by omega : 1 ≤ 12)
      (fun i : Fin 12 ↦ TauCeti.thueMorse (1 + i.1)) = s₀ :=
    firstSymbolRuleFactor_tm12 1 s₀ fun j ↦ by fin_cases j <;> decide
  have hs1 : firstSymbolRuleFactor (by omega : 1 ≤ 12)
      (fun i : Fin 12 ↦ TauCeti.thueMorse (4 + i.1)) = s₁ :=
    firstSymbolRuleFactor_tm12 4 s₁ fun j ↦ by fin_cases j <;> decide
  let y₀ : ↥(Finset.univ : Finset (Composition 12)) := ⟨s₀, Finset.mem_univ _⟩
  let y₁ : ↥(Finset.univ : Finset (Composition 12)) := ⟨s₁, Finset.mem_univ _⟩
  have hy₀ : y₀ ∈ A.filter fun y ↦ y.1 ∈ F := Finset.mem_filter.mpr
    ⟨mem_orbitIn_iff.mpr (self_mem_modeOrbit s₀), Finset.mem_image.mpr ⟨1, by decide, hs0⟩⟩
  have hy₁ : y₁ ∈ A.filter fun y ↦ y.1 ∈ F := Finset.mem_filter.mpr
    ⟨mem_orbitIn_iff.mpr (mem_modeOrbit_iff_exists_nat.mpr ⟨2,
      Composition.ext (by simp [y₁, s₀, s₁])⟩), Finset.mem_image.mpr ⟨4, by decide, hs1⟩⟩
  have hne : y₀ ≠ y₁ := fun h ↦ by
    have := congrArg (fun z : ↥(Finset.univ : Finset (Composition 12)) ↦ z.1.blocks) h
    simp [y₀, y₁, s₀, s₁] at this
  have h2 : 2 ≤ (A.filter fun y ↦ y.1 ∈ F).card := (Finset.card_pair hne).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy₁)))
  exact ⟨h2, modesTrackPlusLiteral_ge_one_eq_zero_of_two_le_frozen Finset.univ F s₀ k ω h2⟩

/-- Modes literal discrepancy (c), local penalty: in the literal `≤` case at `j = 1`, an orbit with
`onCount = 1` receives `Φ⁻ = 1` instead of `0`. -/
theorem modesTrackMinusLiteral_le_one_of_onCount_eq_one {n : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) (s : X) (ω : X → Bool) (h1 : onCount (orbitIn X s.1) ω = 1) :
    modesTrackMinusLiteral n 1 .le false X F
      ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ (orbitIn X s.1) ω = 1 := by
  have hcond := modesRegionAux_orbitIn_cond hn X s
  dsimp only [modesTrackMinusLiteral, modesRegionAux, modesBody]
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]; simp [effectiveOnCount_false, h1]

/-- Modes literal discrepancy (c), global maximum: in the literal `≤` case at `j = 1`
(`mag = false`), every non-zero configuration has strictly lower energy than `all Off`. -/
theorem interactionHamiltonian_modesTrackLiteral_le_one_lt_all_off {n : ℕ} (hn : 1 ≤ n)
    (X F : Finset (Composition n)) {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol) (hMinus : 0 < βMinus)
    {eqWeights : Fin n → ℝ} (hw : ∀ k, 0 < eqWeights k) (ω : X → Bool)
    (hω : ω ≠ fun _ ↦ false) :
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlusLiteral n 1 .le false X F) (modesTrackMinusLiteral n 1 .le false X F)) ω <
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesTrackPlusLiteral n 1 .le false X F)
      (modesTrackMinusLiteral n 1 .le false X F)) (fun _ ↦ false) := by
  have hham := interactionHamiltonian_modes_le_one_aux hn false false X F βVol βPlus βMinus
    eqWeights
  simp only [Bool.false_eq_true, ↓reduceIte, effectiveOnCount_false] at hham
  change interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesRegionAux false true 1 .le false X F)
      (modesRegionAux false false 1 .le false X F)) ω <
    interactionHamiltonian (genericTrackInteraction X βVol βPlus βMinus eqWeights
      (modesRegionAux false true 1 .le false X F)
      (modesRegionAux false false 1 .le false X F)) (fun _ ↦ false)
  rw [hham ω, hham (fun _ ↦ false)]
  have hoff : (∑ A ∈ orbitRegions X,
      eqWeights ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ *
      iverson ((1 : ℝ) ≤ onCount A (fun _ ↦ false))) = 0 :=
    Finset.sum_eq_zero fun A _ ↦ by
      have : onCount A (fun _ ↦ false) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ iverson_false _ Bool.false_ne_true
      rw [this, iverson_false _ (by norm_num), mul_zero]
  obtain ⟨s, hs⟩ : ∃ s : X, ω s = true := by
    by_contra hno; push Not at hno; exact hω (funext fun s ↦ Bool.eq_false_iff.mpr (hno s))
  have hpos : 0 < ∑ A ∈ orbitRegions X,
      eqWeights ⟨orbitLength X A - 1, by have := orbitLength_le X A; omega⟩ *
      iverson ((1 : ℝ) ≤ onCount A ω) := by
    refine Finset.sum_pos' (fun A _ ↦ mul_nonneg (hw _).le (iverson_nonneg _))
      ⟨orbitIn X s.1, mem_orbitRegions_iff.mpr ⟨s, rfl⟩, mul_pos (hw _) ?_⟩
    rw [iverson_true _ (by
      rw [onCount_eq_card_filter, Nat.one_le_cast, Finset.one_le_card]
      exact ⟨s, Finset.mem_filter.mpr ⟨mem_orbitIn_iff.mpr (self_mem_modeOrbit s.1), hs⟩⟩)]
    exact zero_lt_one
  rw [hoff, mul_zero, neg_zero]; linarith [mul_pos (mul_pos hVol hMinus) hpos]

/-! ### Interpolation Tracks (`§3.5.4`) -/

/-- Interpolation neighborhood `A_s = (⋃_{j ∈ J⁺} N_{𝔉^{j+}}(s)) ∪ (⋃_{j ∈ J⁻} N_{𝔉^{j-}}(s))`
restricted to `X`. -/
def interpRegion {n : ℕ} (X : Finset (Composition n)) (JPlus JMinus : Finset ℕ)
    (s : Composition n) : Finset X :=
  Finset.univ.filter fun y : X ↦
    (∃ j ∈ JPlus, interpStepPlus j y.1 s) ∨ (∃ j ∈ JMinus, interpStepMinus j y.1 s)
theorem interpRegion_def {n : ℕ} (X : Finset (Composition n)) (JPlus JMinus : Finset ℕ)
    (s : Composition n) :
    interpRegion X JPlus JMinus s = Finset.univ.filter fun y : X ↦
      (∃ j ∈ JPlus, interpStepPlus j y.1 s) ∨ (∃ j ∈ JMinus, interpStepMinus j y.1 s) := by rfl
@[simp] theorem mem_interpRegion_iff {n : ℕ} {X : Finset (Composition n)}
    {JPlus JMinus : Finset ℕ} {s : Composition n} {y : X} :
    y ∈ interpRegion X JPlus JMinus s ↔
      (∃ j ∈ JPlus, interpStepPlus j y.1 s) ∨ (∃ j ∈ JMinus, interpStepMinus j y.1 s) := by
  simp [interpRegion]

/-- Anchor-collision discrepancy (`§3.5.4`, `L1446–1465`): for `n = 3`, `X = univ`,
`J⁺ = J⁻ = {1}`, `(3)` and `(1, 1, 1)` have identical interpolation regions yet lengths
`1 ≠ 3`. -/
theorem exists_interpRegion_eq_ne_length :
    ∃ s₁ s₂ : Composition 3,
      interpRegion Finset.univ {1} {1} s₁ = interpRegion Finset.univ {1} {1} s₂ ∧
        s₁.length ≠ s₂.length := by
  let s₁ : Composition 3 := Composition.single 3 (by omega)
  let s₂ : Composition 3 := Composition.ones 3
  have hs₁ : s₁.length = 1 := by simp [s₁, Composition.length]
  have hs₂ : s₂.length = 3 := by simp [s₂, Composition.length]
  have hp₁ : pitchClassSet s₁ = ∅ :=
    Finset.card_eq_zero.mp (by rw [card_pitchClassSet (by omega), hs₁])
  have hp₂ : pitchClassSet s₂ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_pitchClassSet (by omega), hs₂]; rfl)
  refine ⟨s₁, s₂, ?_, by omega⟩; ext y
  have := y.1.length_pos_iff.mpr (by omega); have := y.1.length_le
  simp only [mem_interpRegion_iff, Finset.mem_singleton, exists_eq_left,
    interpStepPlus_iff, interpStepMinus_iff, hp₁, hp₂, hs₁, hs₂,
    Finset.empty_subset, Finset.subset_univ, true_and, le_refl]
  omega

private noncomputable def interpSiteAux (withSpin mag : Bool) {n : ℕ}
    (X F : Finset (Composition n)) (JPlus JMinus : Finset ℕ) (βPlus βMinus : ℝ) (k : Fin n)
    (s : X) : LocalInteraction X where
  potential A ω := if A = insert s (interpRegion X JPlus JMinus s.1) then
    (if withSpin then isingSpin (ω s) else 1) * iverson (s.1.length = k.1 + 1) *
      (βPlus * iverson (0 < effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω) -
        βMinus * iverson (effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω = 0))
  else 0
  isLocal A ω ω' h := by
    by_cases hA : A = insert s (interpRegion X JPlus JMinus s.1)
    · have hs := h s (hA ▸ Finset.mem_insert_self s _)
      have he := effectiveOnCount_congr mag F fun y hy ↦ h y (hA ▸ Finset.mem_insert_of_mem hy)
      simp only [hA, ↓reduceIte]
      cases withSpin <;> simp [hs, he]
    · simp only [hA, ↓reduceIte]

private lemma interactionHamiltonian_interpAux {n : ℕ} (hn : 1 ≤ n) (withSpin mag : Bool)
    (X F : Finset (Composition n)) (JPlus JMinus : Finset ℕ) (βVol βPlus βMinus : ℝ)
    (eqWeights : Fin n → ℝ) (ω : X → Bool) :
    interactionHamiltonian (∑ s : X, βVol • ∑ k : Fin n, eqWeights k •
      interpSiteAux withSpin mag X F JPlus JMinus βPlus βMinus k s) ω =
      ∑ s : X, (if withSpin then isingSpin (ω s) else 1) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (βPlus * iverson (0 < effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω) -
            βMinus *
              iverson (effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω = 0))) := by
  simp only [interactionHamiltonian_sum, interactionHamiltonian_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs_pos : 0 < s.1.length := s.1.length_pos_iff.mpr (by omega)
  let k₀ : Fin n := ⟨s.1.length - 1, by have := s.1.length_le; omega⟩
  rw [Finset.sum_eq_single k₀]
  · rw [interactionHamiltonian_def,
      Finset.sum_eq_single (insert s (interpRegion X JPlus JMinus s.1))]
    · dsimp only [interpSiteAux]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [k₀, Nat.sub_add_cancel hs_pos, iverson_true_prop, mul_one]; ring
    · intro A _ hA; dsimp only [interpSiteAux]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro k _ hk; rw [interactionHamiltonian_def]
    have hne : s.1.length ≠ k.1 + 1 := fun heq ↦ hk (Fin.ext (by dsimp [k₀]; omega))
    have h0 :
        (∑ A : Finset X, interpSiteAux withSpin mag X F JPlus JMinus βPlus βMinus k s A ω) = 0 :=
      Finset.sum_eq_zero fun A _ ↦ by dsimp only [interpSiteAux]; split_ifs <;> simp [hne]
    rw [h0, mul_zero]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ k₀))

/-- Anchor-indexed interpolation interaction `Φ_s` supported on `{s} ∪ A_s` (`§3.5.4`). -/
noncomputable def interpSiteInteraction {n : ℕ} (mag : Bool) (X F : Finset (Composition n))
    (JPlus JMinus : Finset ℕ) (βPlus βMinus : ℝ) (k : Fin n) (s : X) : LocalInteraction X :=
  interpSiteAux true mag X F JPlus JMinus βPlus βMinus k s
theorem interpSiteInteraction_def {n : ℕ} (mag : Bool) (X F : Finset (Composition n))
    (JPlus JMinus : Finset ℕ) (βPlus βMinus : ℝ) (k : Fin n) (s : X) (A : Finset X)
    (ω : X → Bool) :
    interpSiteInteraction mag X F JPlus JMinus βPlus βMinus k s A ω =
      if A = insert s (interpRegion X JPlus JMinus s.1) then
        isingSpin (ω s) * iverson (s.1.length = k.1 + 1) *
          (βPlus * iverson (0 < effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω) -
            βMinus * iverson (effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω = 0))
      else 0 := by rfl
@[simp] theorem interpSiteInteraction_self_region {n : ℕ} (mag : Bool)
    (X F : Finset (Composition n)) (JPlus JMinus : Finset ℕ) (βPlus βMinus : ℝ) (k : Fin n)
    (s : X) (ω : X → Bool) :
    interpSiteInteraction mag X F JPlus JMinus βPlus βMinus k s
        (insert s (interpRegion X JPlus JMinus s.1)) ω =
      isingSpin (ω s) * iverson (s.1.length = k.1 + 1) *
        (βPlus * iverson (0 < effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω) -
          βMinus * iverson (effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω = 0)) := by
  rw [interpSiteInteraction_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Total interpolation track interaction summed over anchor sites `s : X` and bands `k : Fin n`. -/
noncomputable def interpTrackInteraction {n : ℕ} (mag : Bool) (X F : Finset (Composition n))
    (JPlus JMinus : Finset ℕ) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ) :
    LocalInteraction X :=
  ∑ s : X, βVol • ∑ k : Fin n, eqWeights k •
    interpSiteInteraction mag X F JPlus JMinus βPlus βMinus k s
theorem interpTrackInteraction_def {n : ℕ} (mag : Bool) (X F : Finset (Composition n))
    (JPlus JMinus : Finset ℕ) (βVol βPlus βMinus : ℝ) (eqWeights : Fin n → ℝ) :
    interpTrackInteraction mag X F JPlus JMinus βVol βPlus βMinus eqWeights =
      ∑ s : X, βVol • ∑ k : Fin n, eqWeights k •
        interpSiteInteraction mag X F JPlus JMinus βPlus βMinus k s := by rfl

/-- Total Hamiltonian induced by `interpTrackInteraction` on `X` (`1 ≤ n`). -/
theorem interactionHamiltonian_interpTrack {n : ℕ} (hn : 1 ≤ n) (mag : Bool)
    (X F : Finset (Composition n)) (JPlus JMinus : Finset ℕ) (βVol βPlus βMinus : ℝ)
    (eqWeights : Fin n → ℝ) (ω : X → Bool) :
    interactionHamiltonian
        (interpTrackInteraction mag X F JPlus JMinus βVol βPlus βMinus eqWeights) ω =
      ∑ s : X, isingSpin (ω s) *
        (βVol * eqWeights ⟨s.1.length - 1, by have := s.1.length_le; omega⟩ *
          (βPlus * iverson (0 < effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω) -
            βMinus * iverson (effectiveOnCount mag F (interpRegion X JPlus JMinus s.1) ω = 0))) :=
  interactionHamiltonian_interpAux hn true mag X F JPlus JMinus βVol βPlus βMinus eqWeights ω

/-- Literal `§3.5.4` interpolation site interaction without `isingSpin (ω s)`. -/
noncomputable def interpSiteInteractionLiteral {n : ℕ} (mag : Bool) (X F : Finset (Composition n))
    (JPlus JMinus : Finset ℕ) (βPlus βMinus : ℝ) (k : Fin n) (s : X) : LocalInteraction X :=
  interpSiteAux false mag X F JPlus JMinus βPlus βMinus k s
/-- Literal `§3.5.4` interpolation track interaction without `isingSpin (ω s)`. -/
noncomputable def interpTrackInteractionLiteral {n : ℕ} (mag : Bool)
    (X F : Finset (Composition n)) (JPlus JMinus : Finset ℕ) (βVol βPlus βMinus : ℝ)
    (eqWeights : Fin n → ℝ) : LocalInteraction X :=
  ∑ s : X, βVol • ∑ k : Fin n, eqWeights k •
    interpSiteInteractionLiteral mag X F JPlus JMinus βPlus βMinus k s

/-- Literal interpolation discrepancy (`§3.5.4`, `L1455–1465`): without `isingSpin (ω s)`, for
`n = 2` and `J⁺ = J⁻ = {1}`, `all false` achieves the unique strict minimum of
`interactionHamiltonian`. -/
theorem interpTrackLiteral_all_false_lt {βVol βPlus βMinus : ℝ} (hVol : 0 < βVol)
    (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin 2 → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : ↥(Finset.univ : Finset (Composition 2)) → Bool)
    (hω : ω ≠ fun _ ↦ false) :
    interactionHamiltonian (interpTrackInteractionLiteral false Finset.univ ∅ {1} {1}
      βVol βPlus βMinus eqWeights) (fun _ ↦ false) <
    interactionHamiltonian (interpTrackInteractionLiteral false Finset.univ ∅ {1} {1}
      βVol βPlus βMinus eqWeights) ω := by
  let X2 : Finset (Composition 2) := Finset.univ
  let s₀ : X2 := ⟨Composition.single 2 (by omega), Finset.mem_univ _⟩
  let s₁ : X2 := ⟨Composition.ones 2, Finset.mem_univ _⟩
  have hl0 : s₀.1.length = 1 := by simp [s₀, Composition.length]
  have hl1 : s₁.1.length = 2 := by simp [s₁, Composition.length]
  have hp0 : pitchClassSet s₀.1 = ∅ :=
    Finset.card_eq_zero.mp (by rw [card_pitchClassSet (by omega), hl0])
  have hp1 : pitchClassSet s₁.1 = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_pitchClassSet (by omega), hl1]; rfl)
  have hs₀₁ : s₀ ≠ s₁ := fun h ↦ by have := congrArg (fun x : X2 ↦ x.1.length) h; omega
  have heq_of_pcs : ∀ u v : Composition 2, pitchClassSet u = pitchClassSet v → u = v := fun u v hp ↦
    (compHypercubeEquiv 2 (by omega)).injective (funext fun i ↦ by
      rw [compHypercubeEquiv_apply, compHypercubeEquiv_apply]; simp [hp])
  have huniv : (Finset.univ : Finset X2) = {s₀, s₁} := by
    ext ⟨u, _⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have := u.length_pos_iff.mpr (by omega); have := u.length_le
    rcases (by omega : u.length = 1 ∨ u.length = 2) with h1 | h2
    · exact Or.inl (Subtype.ext (heq_of_pcs u s₀.1 (hp0 ▸ Finset.card_eq_zero.mp
        (by rw [card_pitchClassSet (by omega), h1]))))
    · exact Or.inr (Subtype.ext (heq_of_pcs u s₁.1 (hp1 ▸ Finset.eq_univ_of_card _
        (by rw [card_pitchClassSet (by omega), h2]; rfl))))
  have hreg₀ : interpRegion X2 {1} {1} s₀.1 = {s₁} := by
    ext y; simp only [mem_interpRegion_iff, Finset.mem_singleton, exists_eq_left,
      interpStepPlus_iff, interpStepMinus_iff, hp0, hl0, Finset.empty_subset, true_and, le_refl]
    rcases (by simpa [huniv] using Finset.mem_univ y : y = s₀ ∨ y = s₁) with rfl | rfl <;>
      simp [s₀, s₁, hl0, hl1, hs₀₁]
  have hreg₁ : interpRegion X2 {1} {1} s₁.1 = {s₀} := by
    ext y; simp only [mem_interpRegion_iff, Finset.mem_singleton, exists_eq_left,
      interpStepPlus_iff, interpStepMinus_iff, hp1, hl1, Finset.subset_univ, true_and, le_refl]
    rcases (by simpa [huniv] using Finset.mem_univ y : y = s₀ ∨ y = s₁) with rfl | rfl <;>
      simp [s₀, s₁, hl0, hl1, hs₀₁.symm]
  have heval : ∀ ω' : X2 → Bool, interactionHamiltonian
      (interpTrackInteractionLiteral false X2 ∅ {1} {1} βVol βPlus βMinus eqWeights) ω' =
      βVol * eqWeights 0 * (βPlus * iverson (ω' s₁ = true) - βMinus * iverson (ω' s₁ = false)) +
      βVol * eqWeights 1 * (βPlus * iverson (ω' s₀ = true) - βMinus * iverson (ω' s₀ = false)) := by
    intro ω'
    simp only [interpTrackInteractionLiteral, interpSiteInteractionLiteral]
    rw [interactionHamiltonian_interpAux (by omega) false false, huniv, Finset.sum_pair hs₀₁]
    have hk0 : (⟨s₀.1.length - 1, by have := s₀.1.length_le; omega⟩ : Fin 2) = 0 :=
      Fin.ext (by simp [hl0])
    have hk1 : (⟨s₁.1.length - 1, by have := s₁.1.length_le; omega⟩ : Fin 2) = 1 :=
      Fin.ext (by simp [hl1])
    rw [hk0, hk1, hreg₀, hreg₁]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, effectiveOnCount_false]
    have hon : ∀ x : X2, (0 < onCount ({x} : Finset X2) ω' ↔ ω' x = true) ∧
        (onCount ({x} : Finset X2) ω' = 0 ↔ ω' x = false) := fun x ↦ by
      rw [onCount_singleton]; cases ω' x <;> simp
    rw [iverson_congr (hon s₁).1, iverson_congr (hon s₁).2,
      iverson_congr (hon s₀).1, iverson_congr (hon s₀).2]
  rw [heval (fun _ ↦ false), heval ω]
  have hle : ∀ b : Bool, -βMinus ≤ βPlus * iverson (b = true) - βMinus * iverson (b = false) := by
    rintro (_ | _)
    · simp
    · simp; linarith
  have hlt : -βMinus < βPlus * iverson (true = true) - βMinus * iverson (true = false) := by
    simp; linarith
  simp only [Bool.false_eq_true, iverson_false_prop, iverson_true_prop, mul_zero, mul_one, zero_sub]
  rcases h0 : ω s₀ with _ | _ <;> rcases h1 : ω s₁ with _ | _
  · exact absurd (funext fun x ↦ by
      rcases (by simpa [huniv] using Finset.mem_univ x : x = s₀ ∨ x = s₁) with rfl | rfl <;>
        assumption) hω
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (mul_pos hVol (hw 0)))
      (mul_le_mul_of_nonneg_left (hle _) (mul_pos hVol (hw 1)).le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle _) (mul_pos hVol (hw 0)).le)
      (mul_lt_mul_of_pos_left hlt (mul_pos hVol (hw 1)))
  · exact add_lt_add (mul_lt_mul_of_pos_left hlt (mul_pos hVol (hw 0)))
      (mul_lt_mul_of_pos_left hlt (mul_pos hVol (hw 1)))

/-- Consequently, as `-β → +∞` (`β → -∞`), the Boltzmann distribution of the literal interpolation
track for `n = 2`, `J⁺ = J⁻ = {1}` concentrates on `all Off` instead of hypercube kernels. -/
theorem tendsto_boltzmannDist_interpTrackLiteral_all_false {βVol βPlus βMinus : ℝ}
    (hVol : 0 < βVol) (hPlus : 0 < βPlus) (hMinus : 0 < βMinus) {eqWeights : Fin 2 → ℝ}
    (hw : ∀ k, 0 < eqWeights k) (ω : ↥(Finset.univ : Finset (Composition 2)) → Bool) :
    Filter.Tendsto
      (fun β ↦ boltzmannDist
        (-interactionHamiltonian
          (interpTrackInteractionLiteral false Finset.univ ∅ {1} {1}
            βVol βPlus βMinus eqWeights)) β ω)
      Filter.atBot (nhds (if ω = fun _ ↦ false then 1 else 0)) :=
  tendsto_boltzmannDist_neg_atBot_of_unique_min _
    (interpTrackLiteral_all_false_lt hVol hPlus hMinus hw) ω

end Papers.arxiv_2507_00071
