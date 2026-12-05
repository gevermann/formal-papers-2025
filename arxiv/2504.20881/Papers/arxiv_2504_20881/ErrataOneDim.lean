module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.OneDimSFTTheorem

/-!
# Erratum 2 Counterexample and Theorem 5.1 Non-Vacuity Witness

This module proves a concrete counterexample to the verbatim final sentence of Theorem 5.1
(`thm:one_sided_SFT`) of Chazottes--Kucherenko--Quas (`arXiv:2504.20881`), together with a joint
non-vacuity witness for the repaired Theorem 5.1 (`thm_one_sided_SFT`), both under standard Lean
axioms.

## Main declarations

* `erratum_thm_one_sided_SFT_last_sentence_counterexample`: refutes the verbatim final sentence of
  Theorem 5.1 on `A = Bool` with the reducible one-step SFT `X₀⁺ = {x : ∀ n, x n = true →
  x (n + 1) = true}` (allowed transitions `false → false`, `false → true`, `true → true`) and
  `a j = (max j 1)⁻¹`. Its communicating classes are `{false}` and `{true}`, both of topological
  entropy `0`, yet every shift-invariant probability measure on `X₀⁺` is supported on the strictly
  smaller subshift `{false^ℕ, true^ℕ}`, so `oneSidedPotentialOfSeq X₀⁺ a` does not freeze on `X₀⁺`.
* `witness_thm_one_sided_SFT`: joint non-vacuity witness for both parts of `thm_one_sided_SFT`
  (including the repaired final sentence) on the one-sided golden-mean SFT over `Bool` with
  `a j = (max j 1)⁻¹`, whose unique communicating class is `Set.univ`.

## Source correspondence

* Section 5, Theorem 5.1 (`thm:one_sided_SFT`) of `arXiv:2504.20881`.

## Formalization Notes

* Erratum 2 (final sentence of Theorem 5.1 `thm:one_sided_SFT`): equal topological entropy of all
  transitive components does not imply freezing on `X₀⁺` unless `X₀⁺` is the union of its
  transitive components (as repaired in `OneDimSFTTheorem.lean`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators Matrix

namespace Papers.arxiv_2504_20881

/-! ### 1. Shared Harmonic Decay Sequence -/

section SharedSeq

/-- Slow decay sequence `a j = (max j 1)⁻¹`, positive, antitone, converging to `0`, and
dominating `1 / j` for `j ≥ 1`. -/
private def harmonicSeq (j : ℕ) : ℝ :=
  ((max j 1 : ℕ) : ℝ)⁻¹

private lemma harmonicSeq_pos (j : ℕ) : 0 < harmonicSeq j := by
  dsimp only [harmonicSeq]
  have h1 : 1 ≤ max j 1 := le_max_right j 1
  positivity

private lemma harmonicSeq_antitone : Antitone harmonicSeq := by
  intro i j hij
  dsimp only [harmonicSeq]
  have hi : (0 : ℝ) < ((max i 1 : ℕ) : ℝ) := by
    have : 1 ≤ max i 1 := le_max_right i 1
    positivity
  exact inv_anti₀ hi (by exact_mod_cast max_le_max_right 1 hij)

private lemma tendsto_harmonicSeq : Tendsto harmonicSeq atTop (𝓝 0) := by
  have hmax : Tendsto (fun j : ℕ ↦ max j 1) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ le_max_left j 1) tendsto_id
  exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hmax

private lemma harmonicSeq_ge (j : ℕ) (hj : 1 ≤ j) : (j : ℝ)⁻¹ ≤ harmonicSeq j := by
  simp [harmonicSeq, max_eq_left hj]

end SharedSeq

/-! ### 2. Erratum 2 Counterexample (Final Sentence of Theorem 5.1) -/

section Erratum2

/-- Upper-triangular `0`-`1` transition matrix on `Bool` forbidding only `true → false`. -/
private def upperTriMatrix : Matrix Bool Bool ℕ :=
  Matrix.of fun a b ↦ if a = true ∧ b = false then 0 else 1

/-- The reducible one-step SFT on `Bool` allowing `false → false`, `false → true`, and
`true → true` (forbidding only `true → false`). -/
private def upperTriSFT : Subshift Bool ℕ :=
  oneSidedMarkovShift upperTriMatrix

private lemma isOneStepSFT_upperTriSFT : IsOneStepSFT upperTriSFT :=
  isOneStepSFT_iff.mpr ⟨upperTriMatrix, rfl⟩

private lemma mem_upperTriSFT_iff {x : ℕ → Bool} :
    x ∈ upperTriSFT.carrier ↔ ∀ n : ℕ, x n = true → x (n + 1) = true := by
  change x ∈ oneSidedMarkovShift upperTriMatrix ↔ _
  rw [mem_oneSidedMarkovShift_iff]
  refine forall_congr' fun n ↦ ?_
  cases x n <;> cases x (n + 1) <;> simp [upperTriMatrix]

private lemma upperTriSFT_nonempty : upperTriSFT.carrier.Nonempty :=
  ⟨fun _ ↦ false, mem_upperTriSFT_iff.mpr fun _ h ↦ by cases h⟩

private lemma upperTriSFT_ne_univ : upperTriSFT.carrier ≠ Set.univ := by
  intro h
  have hmem : (fun n : ℕ ↦ decide (n = 0)) ∈ upperTriSFT.carrier := h.symm ▸ Set.mem_univ _
  have h1 := mem_upperTriSFT_iff.mp hmem 0 rfl
  simp at h1

private lemma const_mem_upperTriSFT (b : Bool) : (fun _ : ℕ ↦ b) ∈ upperTriSFT.carrier :=
  mem_upperTriSFT_iff.mpr fun _ h ↦ h

private lemma step_mem_upperTriSFT : (fun n : ℕ ↦ decide (1 ≤ n)) ∈ upperTriSFT.carrier := by
  refine mem_upperTriSFT_iff.mpr fun n hn ↦ ?_
  have h1 : 1 ≤ n := of_decide_eq_true hn
  exact decide_eq_true (by omega)

private lemma essentialMatrix_upperTriSFT_false_false :
    essentialMatrix upperTriSFT false false = 1 :=
  essentialMatrix_eq_one_iff.mpr ⟨fun _ ↦ false, const_mem_upperTriSFT false, rfl, rfl⟩

private lemma essentialMatrix_upperTriSFT_false_true :
    essentialMatrix upperTriSFT false true = 1 :=
  essentialMatrix_eq_one_iff.mpr ⟨fun n ↦ decide (1 ≤ n), step_mem_upperTriSFT, rfl, rfl⟩

private lemma essentialMatrix_upperTriSFT_true_true :
    essentialMatrix upperTriSFT true true = 1 :=
  essentialMatrix_eq_one_iff.mpr ⟨fun _ ↦ true, const_mem_upperTriSFT true, rfl, rfl⟩

private lemma essentialMatrix_upperTriSFT_true_false :
    essentialMatrix upperTriSFT true false = 0 := by
  refine essentialMatrix_eq_zero_iff.mpr ?_
  rintro ⟨x, hx, hx0, hx1⟩
  have h1 := mem_upperTriSFT_iff.mp hx 0 hx0
  rw [hx1] at h1
  cases h1

private lemma essentialMatrix_upperTriSFT_pow_true_false (m : ℕ) :
    ((essentialMatrix upperTriSFT) ^ m) true false = 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_bool, ih, essentialMatrix_upperTriSFT_true_false]
    simp

private lemma not_hasAccess_upperTriSFT_true_false :
    ¬ Matrix.HasAccess (essentialMatrix upperTriSFT) true false := by
  rw [Matrix.hasAccess_def]
  rintro ⟨m, _, hm⟩
  rw [essentialMatrix_upperTriSFT_pow_true_false] at hm
  exact lt_irrefl 0 hm

private lemma upperTriSFT_communicatingClass_eq_singleton {J : Set Bool}
    (hJ : Matrix.IsCommunicatingClass (essentialMatrix upperTriSFT) J) :
    J = {false} ∨ J = {true} := by
  obtain ⟨⟨b, hb⟩, hcomm, _⟩ := (Matrix.isCommunicatingClass_def _ _).mp hJ
  cases b
  · left
    ext c
    cases c
    · simp [hb]
    · simp only [Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
      intro ht
      exact not_hasAccess_upperTriSFT_true_false
        ((Matrix.communicates_def _ _ _).mp (hcomm false hb true ht)).2
  · right
    ext c
    cases c
    · simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      intro hf
      exact not_hasAccess_upperTriSFT_true_false
        ((Matrix.communicates_def _ _ _).mp (hcomm true hb false hf)).1
    · simp [hb]

private lemma oneSidedTopEntropy_upperTriSFT_singleton (b : Bool) :
    oneSidedTopEntropy (sftClassSubshift upperTriSFT {b}) = 0 := by
  have hcar : (sftClassSubshift upperTriSFT {b}).carrier = {fun _ : ℕ ↦ b} := by
    ext x
    simp only [mem_sftClassSubshift_iff, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun ⟨_, h⟩ n ↦ h n, fun h ↦ ⟨by
      have hx : x = fun _ ↦ b := funext h
      rw [hx]; exact const_mem_upperTriSFT b, h⟩⟩
  have hcard : ∀ n : ℕ, oneSidedLanguageCard (sftClassSubshift upperTriSFT {b}) n = 1 := fun n ↦ by
    have hwords : oneSidedWords (sftClassSubshift upperTriSFT {b}).carrier n =
        {fun _ : Fin n ↦ b} := by
      ext w
      simp only [mem_oneSidedWords, hcar, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun ⟨x, hx, hxw⟩ i ↦ (hxw i).symm.trans (hx i.1),
        fun h ↦ ⟨fun _ ↦ b, fun _ ↦ rfl, fun i ↦ (h i).symm⟩⟩
    rw [oneSidedLanguageCard_def, hwords, Nat.card_coe_set_eq, Set.ncard_singleton]
  rw [oneSidedTopEntropy_def]
  have himg : ((fun n : ℕ ↦ Real.log (oneSidedLanguageCard (sftClassSubshift upperTriSFT {b}) n) /
      (n : ℝ)) '' Set.Ici 1) = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff, hcard, Nat.cast_one,
      Real.log_one, zero_div]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, le_rfl, h.symm⟩⟩
  rw [himg, csInf_singleton]

/-- The strictly smaller subshift `{false^ℕ, true^ℕ} ⊊ upperTriSFT`. -/
private def constBoolSubshift : Subshift Bool ℕ where
  carrier := {fun _ : ℕ ↦ false, fun _ : ℕ ↦ true}
  isClosed := isClosed_singleton.union isClosed_singleton
  mapsTo _ _ hx := by
    rcases hx with rfl | rfl
    · left; ext _; rfl
    · right; ext _; rfl

private lemma shift_one_iterate_apply {A : Type*} (n : ℕ) (x : ℕ → A) (k : ℕ) :
    ((shift (A := A) (1 : ℕ))^[n] x) k = x (n + k) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shift_apply]
    congr 1; omega

private lemma upperTriSFT_all_true_from {x : ℕ → Bool} (hx : x ∈ upperTriSFT.carrier)
    {m : ℕ} (hm : x m = true) : ∀ k : ℕ, m ≤ k → x k = true := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => simpa using hm
  | succ r ih => exact mem_upperTriSFT_iff.mp hx (m + r) ih

private lemma measure_constBoolSubshift_compl_eq_zero {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ oneSidedInvariantProbOn upperTriSFT) :
    (μ : Measure (ℕ → Bool)) constBoolSubshift.carrierᶜ = 0 := by
  let m : Measure (ℕ → Bool) := (μ : Measure (ℕ → Bool))
  have hinv : MeasurePreserving (shift (A := Bool) (1 : ℕ)) m m := by
    have h1 := (mem_oneSidedInvariantProbOn_iff.mp hμ).1
    rw [mem_oneSidedInvariantProb_iff, isOneSidedShiftInvariant_def] at h1
    exact h1
  have hsupp : m upperTriSFT.carrierᶜ = 0 := (mem_oneSidedInvariantProbOn_iff.mp hμ).2
  let E : Set (ℕ → Bool) := {x | x 0 = false ∧ x 1 = true} ∩ upperTriSFT.carrier
  have hE_meas : MeasurableSet E := by
    have hpre : {x : ℕ → Bool | x 0 = false ∧ x 1 = true} =
        ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {false}) ∩ ((fun x : ℕ → Bool ↦ x 1) ⁻¹' {true}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    rw [show E = {x : ℕ → Bool | x 0 = false ∧ x 1 = true} ∩ upperTriSFT.carrier from rfl, hpre]
    exact (((measurable_pi_apply 0) (measurableSet_singleton false)).inter
      ((measurable_pi_apply 1) (measurableSet_singleton true))).inter
      upperTriSFT.isClosed.measurableSet
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ (shift (A := Bool) (1 : ℕ))^[n] ⁻¹' E) := by
    intro i j hne
    wlog hlt : i < j generalizing i j
    · exact (this hne.symm (by omega)).symm
    refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
    have hi_in : (shift (A := Bool) (1 : ℕ))^[i] x ∈ upperTriSFT.carrier := hi.2
    have hi1 : x (i + 1) = true := by
      have h := hi.1.2
      rwa [shift_one_iterate_apply] at h
    have hj0 : x j = false := by
      have h := hj.1.1
      simpa [shift_one_iterate_apply] using h
    have hall := upperTriSFT_all_true_from hi_in (m := 1)
      (by simpa [shift_one_iterate_apply] using hi1) (j - i) (by omega)
    rw [shift_one_iterate_apply, show i + (j - i) = j by omega, hj0] at hall
    cases hall
  have hE_zero : m E = 0 := by
    have htsum : ∑' _ : ℕ, m E ≤ 1 := by
      calc ∑' _ : ℕ, m E
          = ∑' n : ℕ, m ((shift (A := Bool) (1 : ℕ))^[n] ⁻¹' E) := by
            congr 1; ext n
            exact ((hinv.iterate n).measure_preimage hE_meas.nullMeasurableSet).symm
        _ = m (⋃ n : ℕ, (shift (A := Bool) (1 : ℕ))^[n] ⁻¹' E) :=
            (measure_iUnion hdisj fun n ↦ (hinv.iterate n).measurable hE_meas).symm
        _ ≤ m Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    by_contra hne0
    have hinf : ∑' _ : ℕ, m E = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne0
    rw [hinf] at htsum
    exact ENNReal.one_ne_top (top_le_iff.mp htsum)
  have hsub_union : constBoolSubshift.carrierᶜ ∩ upperTriSFT.carrier ⊆
      ⋃ n : ℕ, (shift (A := Bool) (1 : ℕ))^[n] ⁻¹' E := by
    intro x ⟨hxC, hxU⟩
    have hneF : x ≠ fun _ ↦ false := fun h ↦ hxC (Or.inl h)
    have hneT : x ≠ fun _ ↦ true := fun h ↦ hxC (Or.inr h)
    have hexT : ∃ k : ℕ, x k = true := by
      by_contra hall
      push Not at hall
      exact hneF (funext fun k ↦ Bool.eq_false_iff.mpr (hall k))
    have hexF : ∃ k : ℕ, x k = false := by
      by_contra hall
      push Not at hall
      exact hneT (funext fun k ↦ by cases h : x k <;> simp_all)
    have hx0 : x 0 = false := by
      cases h0 : x 0 with
      | false => rfl
      | true =>
        obtain ⟨k, hk⟩ := hexF
        have hkt := upperTriSFT_all_true_from hxU h0 k (Nat.zero_le k)
        rw [hk] at hkt; cases hkt
    classical
    let k₀ := Nat.find hexT
    have hk₀T : x k₀ = true := Nat.find_spec hexT
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra hlt
      have hk₀0 : k₀ = 0 := by omega
      rw [hk₀0, hx0] at hk₀T; cases hk₀T
    refine Set.mem_iUnion.mpr ⟨k₀ - 1, ?_⟩
    have hprev : x (k₀ - 1) = false := by
      have hneT' := Nat.find_min hexT (show k₀ - 1 < k₀ by omega)
      exact Bool.eq_false_iff.mpr hneT'
    refine ⟨⟨by simpa [shift_one_iterate_apply] using hprev,
      by rw [shift_one_iterate_apply, show k₀ - 1 + 1 = k₀ by omega]; exact hk₀T⟩, ?_⟩
    have hshift : (shift (A := Bool) (1 : ℕ))^[k₀ - 1] x = shift (k₀ - 1) x := by
      ext j; exact shift_one_iterate_apply (k₀ - 1) x j
    rw [hshift]
    exact upperTriSFT.mapsTo (k₀ - 1) hxU
  have hunion_zero : m (⋃ n : ℕ, (shift (A := Bool) (1 : ℕ))^[n] ⁻¹' E) = 0 := by
    rw [measure_iUnion hdisj fun n ↦ (hinv.iterate n).measurable hE_meas]
    have hzero : ∀ n : ℕ, m ((shift (A := Bool) (1 : ℕ))^[n] ⁻¹' E) = 0 := fun n ↦ by
      rw [(hinv.iterate n).measure_preimage hE_meas.nullMeasurableSet, hE_zero]
    simp [hzero]
  have hinter_zero : m (constBoolSubshift.carrierᶜ ∩ upperTriSFT.carrier) = 0 :=
    measure_mono_null hsub_union hunion_zero
  have hcover : constBoolSubshift.carrierᶜ ⊆
      (constBoolSubshift.carrierᶜ ∩ upperTriSFT.carrier) ∪ upperTriSFT.carrierᶜ := by
    intro x hx
    by_cases h : x ∈ upperTriSFT.carrier
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  change m constBoolSubshift.carrierᶜ = 0
  exact le_antisymm ((measure_mono hcover).trans
    ((measure_union_le _ _).trans (by rw [hinter_zero, hsupp, add_zero]))) bot_le

/-- **Erratum 2 (final sentence of Theorem 5.1 `thm:one_sided_SFT`, counterexample)**:
on `A = Bool`, the reducible one-step SFT `X₀⁺ = {x : ∀ n, x n = true → x (n + 1) = true}` with
`a j = (max j 1)⁻¹` satisfies every hypothesis of the verbatim final sentence of Theorem 5.1
(including equal topological entropy `0` across all communicating classes `{false}` and `{true}`),
yet `oneSidedPotentialOfSeq X₀⁺ a` does not freeze on `X₀⁺` because all invariant probability
measures on `X₀⁺` are supported on `{false^ℕ, true^ℕ} ⊊ X₀⁺`. -/
theorem erratum_thm_one_sided_SFT_last_sentence_counterexample :
    ∃ (X0p : Subshift Bool ℕ) (a : ℕ → ℝ),
      IsOneStepSFT X0p ∧
        X0p.carrier.Nonempty ∧
        X0p.carrier ≠ Set.univ ∧
        (∀ j : ℕ, 0 < a j) ∧
        Antitone a ∧
        Tendsto a atTop (𝓝 0) ∧
        (∀ j : ℕ, 1 ≤ j → (j : ℝ)⁻¹ ≤ a j) ∧
        (∀ J₁ J₂ : Set Bool,
          Matrix.IsCommunicatingClass (essentialMatrix X0p) J₁ →
          Matrix.IsCommunicatingClass (essentialMatrix X0p) J₂ →
          oneSidedTopEntropy (sftClassSubshift X0p J₁) =
            oneSidedTopEntropy (sftClassSubshift X0p J₂)) ∧
        ¬ FreezesOnOneSided X0p (oneSidedPotentialOfSeq X0p a) := by
  have hequal : ∀ J₁ J₂ : Set Bool,
      Matrix.IsCommunicatingClass (essentialMatrix upperTriSFT) J₁ →
      Matrix.IsCommunicatingClass (essentialMatrix upperTriSFT) J₂ →
      oneSidedTopEntropy (sftClassSubshift upperTriSFT J₁) =
        oneSidedTopEntropy (sftClassSubshift upperTriSFT J₂) := by
    intro J₁ J₂ hJ₁ hJ₂
    rcases upperTriSFT_communicatingClass_eq_singleton hJ₁ with rfl | rfl <;>
      rcases upperTriSFT_communicatingClass_eq_singleton hJ₂ with rfl | rfl <;>
      simp [oneSidedTopEntropy_upperTriSFT_singleton]
  refine ⟨upperTriSFT, harmonicSeq, isOneStepSFT_upperTriSFT, upperTriSFT_nonempty,
    upperTriSFT_ne_univ, harmonicSeq_pos, harmonicSeq_antitone, tendsto_harmonicSeq,
    harmonicSeq_ge, hequal, ?_⟩
  intro hfreeze
  obtain ⟨⟨βc, _, _, hZTA⟩, _⟩ := thm_one_sided_SFT isOneStepSFT_upperTriSFT
    upperTriSFT_nonempty upperTriSFT_ne_univ harmonicSeq_antitone tendsto_harmonicSeq harmonicSeq_ge
  obtain ⟨_, hfr⟩ := freezesOnOneSided_iff.mp hfreeze
  have hsmall := (freezesOnAtOneSided_iff.mp hfr).2
  have hsub : upperTriSFT.carrier ⊆ constBoolSubshift.carrier :=
    (isSmallestOneSidedSubshiftContainingSupports_iff.mp hsmall).2 constBoolSubshift fun μ hμ ↦ by
      rw [hZTA] at hμ
      exact measure_constBoolSubshift_compl_eq_zero (mem_oneSidedMME_iff.mp hμ).1
  have hstep_in : (fun n : ℕ ↦ decide (1 ≤ n)) ∈ constBoolSubshift.carrier :=
    hsub step_mem_upperTriSFT
  rcases hstep_in with hF | hT
  · have h1 := congrFun hF 1; simp at h1
  · have h0 := congrFun hT 0; simp at h0

end Erratum2

/-! ### 3. Joint Non-Vacuity Witness for Theorem 5.1 (`thm_one_sided_SFT`) -/

section WitnessOneDim

/-- Transition matrix of the one-sided golden-mean SFT on `Bool` (forbidding `true → true`). -/
private def goldenMeanMatrix : Matrix Bool Bool ℕ :=
  Matrix.of fun a b ↦ if a = true ∧ b = true then 0 else 1

/-- The one-sided golden-mean SFT over `Bool`. -/
private def oneSidedGoldenMeanSFT : Subshift Bool ℕ :=
  oneSidedMarkovShift goldenMeanMatrix

private lemma isOneStepSFT_oneSidedGoldenMeanSFT : IsOneStepSFT oneSidedGoldenMeanSFT :=
  isOneStepSFT_iff.mpr ⟨goldenMeanMatrix, rfl⟩

private lemma mem_oneSidedGoldenMeanSFT_iff {x : ℕ → Bool} :
    x ∈ oneSidedGoldenMeanSFT.carrier ↔ ∀ n : ℕ, ¬ (x n = true ∧ x (n + 1) = true) := by
  change x ∈ oneSidedMarkovShift goldenMeanMatrix ↔ _
  rw [mem_oneSidedMarkovShift_iff]
  refine forall_congr' fun n ↦ ?_
  cases x n <;> cases x (n + 1) <;> simp [goldenMeanMatrix]

private lemma false_mem_oneSidedGoldenMeanSFT :
    (fun _ : ℕ ↦ false) ∈ oneSidedGoldenMeanSFT.carrier :=
  mem_oneSidedGoldenMeanSFT_iff.mpr fun _ ⟨h, _⟩ ↦ by cases h

private lemma alt_mem_oneSidedGoldenMeanSFT :
    (fun n : ℕ ↦ decide (Even n)) ∈ oneSidedGoldenMeanSFT.carrier := by
  refine mem_oneSidedGoldenMeanSFT_iff.mpr fun n ⟨h1, h2⟩ ↦ ?_
  exact (Nat.even_add_one.mp (of_decide_eq_true h2)) (of_decide_eq_true h1)

private lemma oneSidedGoldenMeanSFT_nonempty : oneSidedGoldenMeanSFT.carrier.Nonempty :=
  ⟨fun _ ↦ false, false_mem_oneSidedGoldenMeanSFT⟩

private lemma oneSidedGoldenMeanSFT_ne_univ : oneSidedGoldenMeanSFT.carrier ≠ Set.univ := by
  intro h
  have hmem : (fun _ : ℕ ↦ true) ∈ oneSidedGoldenMeanSFT.carrier := h.symm ▸ Set.mem_univ _
  exact mem_oneSidedGoldenMeanSFT_iff.mp hmem 0 ⟨rfl, rfl⟩

private lemma oneSidedGoldenMeanSFT_hasAccess_all (a b : Bool) :
    Matrix.HasAccess (essentialMatrix oneSidedGoldenMeanSFT) a b := by
  have hFF : essentialMatrix oneSidedGoldenMeanSFT false false = 1 :=
    essentialMatrix_eq_one_iff.mpr ⟨fun _ ↦ false, false_mem_oneSidedGoldenMeanSFT, rfl, rfl⟩
  have hFT : essentialMatrix oneSidedGoldenMeanSFT false true = 1 :=
    essentialMatrix_eq_one_iff.mpr
      ⟨fun n ↦ decide (n = 1), mem_oneSidedGoldenMeanSFT_iff.mpr fun n ⟨h1, h2⟩ ↦ by
        have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega, rfl, rfl⟩
  have hTF : essentialMatrix oneSidedGoldenMeanSFT true false = 1 :=
    essentialMatrix_eq_one_iff.mpr ⟨fun n ↦ decide (Even n), alt_mem_oneSidedGoldenMeanSFT,
      by decide, by decide⟩
  cases a <;> cases b
  · exact Matrix.hasAccess_of_pos (by rw [hFF]; norm_num)
  · exact Matrix.hasAccess_of_pos (by rw [hFT]; norm_num)
  · exact Matrix.hasAccess_of_pos (by rw [hTF]; norm_num)
  · exact (Matrix.hasAccess_of_pos (by rw [hTF]; norm_num)).trans
      (essentialMatrix_nonneg _) (Matrix.hasAccess_of_pos (by rw [hFT]; norm_num))

private lemma oneSidedGoldenMeanSFT_isCommunicatingClass_univ :
    Matrix.IsCommunicatingClass (essentialMatrix oneSidedGoldenMeanSFT) Set.univ := by
  rw [Matrix.isCommunicatingClass_def]
  exact ⟨⟨false, trivial⟩,
    fun a _ b _ ↦ (Matrix.communicates_def _ _ _).mpr
      ⟨oneSidedGoldenMeanSFT_hasAccess_all a b, oneSidedGoldenMeanSFT_hasAccess_all b a⟩,
    fun _ _ _ hk ↦ absurd (Set.mem_univ _) hk⟩

/-- **Joint non-vacuity witness for Theorem 5.1 (`thm_one_sided_SFT`)**:
on `A = Bool`, the one-sided golden-mean SFT `X₀⁺` with `a j = (max j 1)⁻¹` is nonempty, proper,
contains at least two distinct configurations, is a single transitive component (`J = Set.univ`),
and satisfies all hypotheses and conclusions of both parts of `thm_one_sided_SFT`, including
`FreezesOnOneSided X₀⁺ (oneSidedPotentialOfSeq X₀⁺ a)`. -/
theorem witness_thm_one_sided_SFT :
    ∃ (X0p : Subshift Bool ℕ) (a : ℕ → ℝ) (x₀ x₁ : ℕ → Bool),
      x₀ ∈ X0p.carrier ∧ x₁ ∈ X0p.carrier ∧ x₀ ≠ x₁ ∧
        IsOneStepSFT X0p ∧
        X0p.carrier.Nonempty ∧
        X0p.carrier ≠ Set.univ ∧
        (∀ j : ℕ, 0 < a j) ∧
        Antitone a ∧
        Tendsto a atTop (𝓝 0) ∧
        (∀ j : ℕ, 1 ≤ j → (j : ℝ)⁻¹ ≤ a j) ∧
        (∀ x ∈ X0p.carrier, ∃ J : Set Bool,
          Matrix.IsCommunicatingClass (essentialMatrix X0p) J ∧
          x ∈ (sftClassSubshift X0p J).carrier) ∧
        (∀ J₁ J₂ : Set Bool,
          Matrix.IsCommunicatingClass (essentialMatrix X0p) J₁ →
          Matrix.IsCommunicatingClass (essentialMatrix X0p) J₂ →
          oneSidedTopEntropy (sftClassSubshift X0p J₁) =
            oneSidedTopEntropy (sftClassSubshift X0p J₂)) ∧
        (let φp := oneSidedPotentialOfSeq X0p a;
          (∃ βc : ℝ, 0 < βc ∧
            HasFreezingPhaseTransitionOneSided φp βc ∧
            oneSidedZTA φp = oneSidedMME X0p) ∧
          FreezesOnOneSided X0p φp) := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  let x₁ : ℕ → Bool := fun n ↦ decide (Even n)
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrFun h 0
    simp [x₀, x₁] at h0
  have hcov : ∀ x ∈ oneSidedGoldenMeanSFT.carrier, ∃ J : Set Bool,
      Matrix.IsCommunicatingClass (essentialMatrix oneSidedGoldenMeanSFT) J ∧
      x ∈ (sftClassSubshift oneSidedGoldenMeanSFT J).carrier := fun x hx ↦
    ⟨Set.univ, oneSidedGoldenMeanSFT_isCommunicatingClass_univ,
      mem_sftClassSubshift_iff.mpr ⟨hx, fun _ ↦ Set.mem_univ _⟩⟩
  have heq_ent : ∀ J₁ J₂ : Set Bool,
      Matrix.IsCommunicatingClass (essentialMatrix oneSidedGoldenMeanSFT) J₁ →
      Matrix.IsCommunicatingClass (essentialMatrix oneSidedGoldenMeanSFT) J₂ →
      oneSidedTopEntropy (sftClassSubshift oneSidedGoldenMeanSFT J₁) =
        oneSidedTopEntropy (sftClassSubshift oneSidedGoldenMeanSFT J₂) := by
    intro J₁ J₂ hJ₁ hJ₂
    obtain ⟨b₁, hb₁⟩ := ((Matrix.isCommunicatingClass_def _ _).mp hJ₁).1
    obtain ⟨b₂, hb₂⟩ := ((Matrix.isCommunicatingClass_def _ _).mp hJ₂).1
    have h1 : J₁ = Set.univ :=
      hJ₁.eq_of_mem_of_mem oneSidedGoldenMeanSFT_isCommunicatingClass_univ hb₁ (Set.mem_univ b₁)
    have h2 : J₂ = Set.univ :=
      hJ₂.eq_of_mem_of_mem oneSidedGoldenMeanSFT_isCommunicatingClass_univ hb₂ (Set.mem_univ b₂)
    rw [h1, h2]
  obtain ⟨hpart1, hpart2⟩ := thm_one_sided_SFT isOneStepSFT_oneSidedGoldenMeanSFT
    oneSidedGoldenMeanSFT_nonempty oneSidedGoldenMeanSFT_ne_univ
    harmonicSeq_antitone tendsto_harmonicSeq harmonicSeq_ge
  exact ⟨oneSidedGoldenMeanSFT, harmonicSeq, x₀, x₁,
    false_mem_oneSidedGoldenMeanSFT, alt_mem_oneSidedGoldenMeanSFT, hne,
    isOneStepSFT_oneSidedGoldenMeanSFT, oneSidedGoldenMeanSFT_nonempty,
    oneSidedGoldenMeanSFT_ne_univ, harmonicSeq_pos, harmonicSeq_antitone,
    tendsto_harmonicSeq, harmonicSeq_ge, hcov, heq_ent, hpart1, hpart2 hcov heq_ent⟩

end WitnessOneDim

end Papers.arxiv_2504_20881
