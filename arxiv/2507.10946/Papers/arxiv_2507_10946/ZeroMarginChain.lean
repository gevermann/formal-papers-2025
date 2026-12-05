module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PerceptronMain
public import Papers.arxiv_2507_10946.ZeroMarginGeom

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algorithm 3 Adaptive Chain and Privacy Analysis (Section 4)

This module constructs the adaptive `4 d`-step Markov chain for Algorithm 3 (`alg:general-case`,
`main.tex:887-930`) and establishes **Proposition `lem:general-privacy`** (`main.tex:936-944`),
along with reusable chain probability and matrix-pivot tools consumed by `ZeroMarginLP.lean`:

* Case-1 counterexample `laplace_tail_missing_inv_eps_counterexample` witnessing the omitted
  `1 / ε` factor in the Laplace threshold tail bound (`main.tex:911, 919, 1182`).
* Discrete finite encoding `SubspaceCode d U` of integer-spanned subspaces in `ℝᵈ⁺¹`, yielding
  a `CountablyGenerated` uniform transcript output type `StepOut d U`.
* Input clipping (`clipIntLP`), deterministic transcript state (`activeList`, `j1List`, `j2List`,
  `accumW`), finite-mask measurability, and `ListNeighbor` stability.
* Algorithm 3 (`generalLPSolverMechanism`) and **Proposition `lem:general-privacy`**
  (`generalLP_advanced_privacy`).
* Conditional union bound (`adaptiveChain_compl_le_sum`), two-sided Laplace tail bound
  (`laplace_two_sided_tail`), and full-row-rank pivot selection
  (`exists_submatrix_det_ne_zero_of_linearIndependent_row`).
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory Matrix

public section

namespace Papers.arxiv_2507_10946

/-! ### Classical Boolean Helper and Case-1 Counterexample -/

/-- Uniform classical boolean decision helper avoiding `Decidable` instance mismatches. -/
@[expose] noncomputable def decB (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

/-- `decB p = true` if and only if `p`. -/
theorem decB_eq_true {p : Prop} : decB p = true ↔ p := by
  unfold decB; exact Iff.of_eq (@decide_eq_true_eq p (Classical.propDecidable p))

/-- `decB p = false` if and only if `¬ p`. -/
theorem decB_eq_false {p : Prop} : decB p = false ↔ ¬ p := by
  unfold decB; exact @decide_eq_false_iff_not p (Classical.propDecidable p)

/-- Case-1 counterexample to `Pr[Lap(1 / ε) ≤ -log(1 / δ)] ≤ δ` (`main.tex:1182`, missing `1 / ε`
factor on `log(1 / δ)` in Algorithm 3 Lines 7 and 10): at `ε = 1 / 4` and `δ = 1 / 16`, the actual
tail probability is `(1 / 2) * (1 / 16)^(1 / 4) = 1 / 4 > 1 / 16 = δ`. -/
theorem laplace_tail_missing_inv_eps_counterexample :
    let ε : ℝ := 1 / 4
    let δ : ℝ := 1 / 16
    0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      δ < (laplaceMeasure 0 (1 / ε)).real (Set.Iic (-Real.log (1 / δ))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hlog : 0 ≤ Real.log (1 / (1 / 16 : ℝ)) := Real.log_nonneg (by norm_num)
  rw [laplaceMeasure_zero_Iic_neg (by norm_num) hlog]
  have h16 : (1 / (1 / 16 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.log_pow]
  have hdiv : -(↑(4 : ℕ) * Real.log 2) / (1 / (1 / 4 : ℝ)) = -Real.log 2 := by
    push_cast; ring
  rw [hdiv, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-! ### Finite Encoding of Integer-Spanned Subspaces -/

/-- Subspace of `ℝᵈ⁺¹` spanned by integer vectors with coordinates in `[-U, U]`. -/
@[ext]
structure SubspaceCode (d U : ℕ) where
  /-- The underlying linear subspace of `ℝᵈ⁺¹`. -/
  carrier : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))
  isIntSpan : IsIntSpanSubspace U carrier

/-- Supremum of two integer-spanned subspaces is integer-spanned. -/
theorem isIntSpanSubspace_sup {d U : ℕ}
    {W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    (h₁ : IsIntSpanSubspace U W₁) (h₂ : IsIntSpanSubspace U W₂) :
    IsIntSpanSubspace U (W₁ ⊔ W₂) := by
  obtain ⟨S₁, rfl, hS₁⟩ := h₁
  obtain ⟨S₂, rfl, hS₂⟩ := h₂
  exact ⟨S₁ ∪ S₂, (Submodule.span_union S₁ S₂).symm, fun v hv ↦ hv.elim (hS₁ v) (hS₂ v)⟩

/-- Coordinate-zero subspace for negative coordinates of `x` is integer-spanned (`U ≥ 1`). -/
theorem isIntSpanSubspace_negCoords {d U : ℕ} (hU : 1 ≤ U)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsIntSpanSubspace U
      (Submodule.span ℝ
        {v | ∃ j : Fin d, x.ofLp j < 0 ∧
          v = eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)}) := by
  refine ⟨_, rfl, fun v hv ↦ ?_⟩
  obtain ⟨j, _, rfl⟩ := hv
  refine ⟨fun i ↦ if i = j.castSucc then -1 else 0, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [eqToHomVec_eq_homogenizeRow]
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · simp [homogenizeRow_ofLp_last, (Fin.castSucc_ne_last j).symm]
    · rw [homogenizeRow_ofLp_castSucc]
      simp only [EuclideanSpace.single, PiLp.single_apply]
      by_cases hr : r = j
      · subst hr; simp
      · have hne : r.castSucc ≠ j.castSucc := fun h ↦ hr (Fin.castSucc_injective d h)
        simp [hr, hne]
  · dsimp only
    split_ifs
    · simp; omega
    · simp

/-- Bottom subspace encoded as a `SubspaceCode`. -/
noncomputable def botSubspaceCode (d U : ℕ) : SubspaceCode d U :=
  ⟨⊥, isIntSpanSubspace_bot (U := U)⟩

/-- Join of two `SubspaceCode` values. -/
noncomputable def supSubspaceCode {d U : ℕ} (W₁ W₂ : SubspaceCode d U) : SubspaceCode d U :=
  ⟨W₁.carrier ⊔ W₂.carrier, isIntSpanSubspace_sup W₁.isIntSpan W₂.isIntSpan⟩

/-- Negative-coordinate zeroing subspace encoded as a `SubspaceCode`. -/
noncomputable def negCoordsSubspaceCode {d U : ℕ} (hU : 1 ≤ U)
    (x : EuclideanSpace ℝ (Fin d)) : SubspaceCode d U :=
  ⟨Submodule.span ℝ
      {v | ∃ j : Fin d, x.ofLp j < 0 ∧ v = eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)},
    isIntSpanSubspace_negCoords hU x⟩

/-- Encode any subspace of `ℝᵈ⁺¹` into `SubspaceCode d U` (defaulting to `⊥`). -/
noncomputable def encodeSubspace {d : ℕ} (U : ℕ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) : SubspaceCode d U := by
  classical
  exact if h : IsIntSpanSubspace U W then ⟨W, h⟩ else botSubspaceCode d U

/-- Carrier of `botSubspaceCode` is `⊥`. -/
theorem botSubspaceCode_carrier (d U : ℕ) : (botSubspaceCode d U).carrier = ⊥ := by rfl

/-- Carrier of `supSubspaceCode` is the supremum of carriers. -/
theorem supSubspaceCode_carrier {d U : ℕ} (W₁ W₂ : SubspaceCode d U) :
    (supSubspaceCode W₁ W₂).carrier = W₁.carrier ⊔ W₂.carrier := by rfl

/-- Carrier of `negCoordsSubspaceCode` is the span of negative coordinate equations. -/
theorem negCoordsSubspaceCode_carrier {d U : ℕ} (hU : 1 ≤ U) (x : EuclideanSpace ℝ (Fin d)) :
    (negCoordsSubspaceCode hU x).carrier =
      Submodule.span ℝ
        {v | ∃ j : Fin d, x.ofLp j < 0 ∧
          v = eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)} := by rfl

/-- `encodeSubspace` preserves any integer-spanned subspace. -/
theorem encodeSubspace_carrier_of_isIntSpan {d U : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))} (hW : IsIntSpanSubspace U W) :
    (encodeSubspace U W).carrier = W := by
  classical
  simp [encodeSubspace, hW]

instance instMeasurableSpaceSubspaceCode (d U : ℕ) : MeasurableSpace (SubspaceCode d U) := ⊤

instance instDiscreteMeasurableSpaceSubspaceCode (d U : ℕ) :
    DiscreteMeasurableSpace (SubspaceCode d U) :=
  ⟨fun _ ↦ trivial⟩

instance instFiniteSubspaceCode (d U : ℕ) : Finite (SubspaceCode d U) := by
  let vecOf : (Fin (d + 1) → Set.Icc (-(U : ℤ)) (U : ℤ)) →
      EuclideanSpace ℝ (Fin (d + 1)) :=
    fun f ↦ WithLp.toLp 2 fun i ↦ ((f i).1 : ℝ)
  let codeOf : SubspaceCode d U → Set (Fin (d + 1) → Set.Icc (-(U : ℤ)) (U : ℤ)) :=
    fun W ↦ {f | vecOf f ∈ W.carrier}
  have hinj : Function.Injective codeOf := by
    intro W₁ W₂ heq
    have hle : ∀ (A B : SubspaceCode d U), codeOf A = codeOf B → A.carrier ≤ B.carrier := by
      intro A B hAB
      obtain ⟨S, hspan, hS⟩ := A.isIntSpan
      rw [hspan, Submodule.span_le]
      intro v hv
      have hvA : v ∈ A.carrier := by rw [hspan]; exact Submodule.subset_span hv
      obtain ⟨vZ, hv_eq, hvU⟩ := hS v hv
      let f : Fin (d + 1) → Set.Icc (-(U : ℤ)) (U : ℤ) :=
        fun i ↦ ⟨vZ i, abs_le.mp (hvU i)⟩
      have hvf : vecOf f = v := by
        ext i; simp [vecOf, f, hv_eq i]
      have hfA : f ∈ codeOf A := by change vecOf f ∈ A.carrier; rwa [hvf]
      rw [hAB] at hfA
      change vecOf f ∈ B.carrier at hfA
      rwa [hvf] at hfA
    exact SubspaceCode.ext (le_antisymm (hle W₁ W₂ heq) (hle W₂ W₁ heq.symm))
  have : Finite (Set.Icc (-(U : ℤ)) (U : ℤ)) := Set.finite_Icc (-(U : ℤ)) (U : ℤ)
  exact Finite.of_injective codeOf hinj

instance instCountableSubspaceCode (d U : ℕ) : Countable (SubspaceCode d U) :=
  Finite.to_countable

instance instCountablyGeneratedSubspaceCode (d U : ℕ) :
    MeasurableSpace.CountablyGenerated (SubspaceCode d U) := by
  refine ⟨Set.range (fun w : SubspaceCode d U ↦ ({w} : Set (SubspaceCode d U))),
    Set.countable_range _, ?_⟩
  refine le_antisymm ?_ le_top
  intro s _
  have hs_eq : s = ⋃ w ∈ s, ({w} : Set (SubspaceCode d U)) := by ext x; simp
  rw [hs_eq]
  refine MeasurableSet.biUnion (Set.to_countable s) fun w _ ↦ ?_
  exact MeasurableSpace.measurableSet_generateFrom ⟨w, rfl⟩

/-- Uniform output type of each of the `4 d` adaptive steps of Algorithm 3. -/
abbrev StepOut (d U : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ × SubspaceCode d U

/-- `StepOut d U` satisfies `CountableOrCountablyGenerated` for `adaptiveChain_dp`. -/
theorem stepOut_cg (d U k : ℕ) :
    MeasurableSpace.CountableOrCountablyGenerated (Fin k → StepOut d U) (StepOut d U) :=
  inferInstance

/-! ### Input Clipping, Active Sublists, and Deterministic Transcript State -/

/-- Clip an integer LP to rows with entries bounded by `U`, cast to `GeneralLP d`. -/
noncomputable def clipIntLP {d : ℕ} (U : ℕ) (P : IntLP d) : GeneralLP d :=
  (P.filter fun ab ↦ decB ((∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ))).map
    fun ab ↦ (intVecToEuclidean ab.1, (ab.2 : ℝ))

/-- Clipping is exact when all rows of `P` are bounded by `U`. -/
theorem clipIntLP_eq_of_bounded {d : ℕ} {U : ℕ} {P : IntLP d}
    (hP : ∀ ab ∈ P, (∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ)) :
    clipIntLP U P = intLPToGeneralLP P := by
  rw [clipIntLP, intLPToGeneralLP_eq_map]
  congr 1
  exact List.filter_eq_self.mpr fun ab hab ↦ decB_eq_true.mpr (hP ab hab)

/-- Every row of `clipIntLP U P` satisfies `IsIntBoundedRow U`. -/
theorem clipIntLP_all_intBounded {d : ℕ} (U : ℕ) (P : IntLP d) :
    ∀ ab ∈ clipIntLP U P, IsIntBoundedRow U ab := by
  intro ab hab
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hab
  obtain ⟨_, hbd⟩ := List.mem_filter.mp hr
  have hbd' := decB_eq_true.mp hbd
  exact ⟨r.1, r.2, fun j ↦ intVecToEuclidean_ofLp r.1 j, rfl, hbd'.1, hbd'.2⟩

/-- Clipping preserves `ListNeighbor` (up to equality). -/
theorem clipIntLP_eq_or_neighbor {d : ℕ} (U : ℕ) {P P' : IntLP d} (h : ListNeighbor P P') :
    clipIntLP U P = clipIntLP U P' ∨ ListNeighbor (clipIntLP U P) (clipIntLP U P') := by
  rcases h.filter_eq_or_neighbor
      (fun ab ↦ decB ((∀ j, |ab.1 j| ≤ (U : ℤ)) ∧ |ab.2| ≤ (U : ℤ))) with heq | hnb
  · left; simp only [clipIntLP, heq]
  · right; exact hnb.map _

/-- Extract the Perceptron vector `x^{(t)}` from a transcript `h`. -/
noncomputable def stepX {d U k : ℕ} (h : Fin k → StepOut d U) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  if ht : 4 * t < k then (h ⟨4 * t, ht⟩).1 else 0

/-- Extract the noisy `|J₂|` count `r₂^{(t)}` from a transcript `h`. -/
noncomputable def stepR2 {d U k : ℕ} (h : Fin k → StepOut d U) (t : ℕ) : ℝ :=
  if ht : 4 * t + 1 < k then (h ⟨4 * t + 1, ht⟩).2.1 else 0

/-- Extract the sanitized subspace `W_new^{(t)}` from a transcript `h`. -/
noncomputable def stepW {d U k : ℕ} (h : Fin k → StepOut d U) (t : ℕ) : SubspaceCode d U :=
  if ht : 4 * t + 2 < k then (h ⟨4 * t + 2, ht⟩).2.2 else botSubspaceCode d U

/-- Extract the noisy `|J₁|` count `r₁^{(t)}` from a transcript `h`. -/
noncomputable def stepR1 {d U k : ℕ} (h : Fin k → StepOut d U) (t : ℕ) : ℝ :=
  if ht : 4 * t + 3 < k then (h ⟨4 * t + 3, ht⟩).2.1 else 0

theorem measurable_stepX {d U k : ℕ} (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ stepX h t) := by
  unfold stepX
  split_ifs with ht
  · exact measurable_fst.comp (measurable_pi_apply (⟨4 * t, ht⟩ : Fin k))
  · exact measurable_const

theorem measurable_stepR2 {d U k : ℕ} (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ stepR2 h t) := by
  unfold stepR2
  split_ifs with ht
  · exact measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (⟨4 * t + 1, ht⟩ : Fin k)))
  · exact measurable_const

theorem measurable_stepW {d U k : ℕ} (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ stepW h t) := by
  unfold stepW
  split_ifs with ht
  · exact measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (⟨4 * t + 2, ht⟩ : Fin k)))
  · exact measurable_const

theorem measurable_stepR1 {d U k : ℕ} (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ stepR1 h t) := by
  unfold stepR1
  split_ifs with ht
  · exact measurable_fst.comp (measurable_snd.comp (measurable_pi_apply (⟨4 * t + 3, ht⟩ : Fin k)))
  · exact measurable_const

theorem stepX_snoc_of_lt {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t < k) :
    stepX (Fin.snoc h r) t = stepX h t := by
  have ht' : 4 * t < k + 1 := by omega
  simp only [stepX, ht, ht', ↓reduceDIte]
  have hidx : (⟨4 * t, ht'⟩ : Fin (k + 1)) = (⟨4 * t, ht⟩ : Fin k).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]

theorem stepX_snoc_eq {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t = k) :
    stepX (Fin.snoc h r) t = r.1 := by
  have ht' : 4 * t < k + 1 := by omega
  simp only [stepX, ht', ↓reduceDIte]
  have hidx : (⟨4 * t, ht'⟩ : Fin (k + 1)) = Fin.last k := Fin.ext ht
  rw [hidx, Fin.snoc_last]

theorem stepR2_snoc_of_lt {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t + 1 < k) :
    stepR2 (Fin.snoc h r) t = stepR2 h t := by
  have ht' : 4 * t + 1 < k + 1 := by omega
  simp only [stepR2, ht, ht', ↓reduceDIte]
  have hidx : (⟨4 * t + 1, ht'⟩ : Fin (k + 1)) = (⟨4 * t + 1, ht⟩ : Fin k).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]

theorem stepR2_snoc_eq {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t + 1 = k) :
    stepR2 (Fin.snoc h r) t = r.2.1 := by
  have ht' : 4 * t + 1 < k + 1 := by omega
  simp only [stepR2, ht', ↓reduceDIte]
  have hidx : (⟨4 * t + 1, ht'⟩ : Fin (k + 1)) = Fin.last k := Fin.ext ht
  rw [hidx, Fin.snoc_last]

theorem stepW_snoc_of_lt {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t + 2 < k) :
    stepW (Fin.snoc h r) t = stepW h t := by
  have ht' : 4 * t + 2 < k + 1 := by omega
  simp only [stepW, ht, ht', ↓reduceDIte]
  have hidx : (⟨4 * t + 2, ht'⟩ : Fin (k + 1)) = (⟨4 * t + 2, ht⟩ : Fin k).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]

theorem stepW_snoc_eq {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t + 2 = k) :
    stepW (Fin.snoc h r) t = r.2.2 := by
  have ht' : 4 * t + 2 < k + 1 := by omega
  simp only [stepW, ht', ↓reduceDIte]
  have hidx : (⟨4 * t + 2, ht'⟩ : Fin (k + 1)) = Fin.last k := Fin.ext ht
  rw [hidx, Fin.snoc_last]

theorem stepR1_snoc_of_lt {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t + 3 < k) :
    stepR1 (Fin.snoc h r) t = stepR1 h t := by
  have ht' : 4 * t + 3 < k + 1 := by omega
  simp only [stepR1, ht, ht', ↓reduceDIte]
  have hidx : (⟨4 * t + 3, ht'⟩ : Fin (k + 1)) = (⟨4 * t + 3, ht⟩ : Fin k).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]

theorem stepR1_snoc_eq {d U k : ℕ} (h : Fin k → StepOut d U) (r : StepOut d U)
    {t : ℕ} (ht : 4 * t + 3 = k) :
    stepR1 (Fin.snoc h r) t = r.2.1 := by
  have ht' : 4 * t + 3 < k + 1 := by omega
  simp only [stepR1, ht', ↓reduceDIte]
  have hidx : (⟨4 * t + 3, ht'⟩ : Fin (k + 1)) = Fin.last k := Fin.ext ht
  rw [hidx, Fin.snoc_last]

/-- Active inequality constraints at the start of iteration `t` (`A, b` in Algorithm 3). -/
noncomputable def activeList {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) : ℕ → GeneralLP d
  | 0 => L
  | t + 1 => (activeList L h t).filter fun ab ↦ decB (⟪ab.1, stepX h t⟫ ≤ ab.2)

/-- Constraints in `activeList L h t` satisfied by `x^{(t)}` (`J₁` in Algorithm 3, Line 6). -/
noncomputable def j1List {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) : GeneralLP d :=
  (activeList L h t).filter fun ab ↦ decB (⟪ab.1, stepX h t⟫ ≤ ab.2)

/-- Constraints in `activeList L h t` nearly tight at `x^{(t)}` (`J₂` in Algorithm 3, Line 6). -/
noncomputable def j2List {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) : GeneralLP d :=
  (activeList L h t).filter fun ab ↦
    decB (ab.2 < ⟪ab.1, stepX h t⟫ ∧ ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U)

/-- Accumulated equality subspace at the start of iteration `t` (`E` in Algorithm 3, augmented
with public zero-coordinate constraints for any `x^{(i)}_j < 0`). -/
noncomputable def accumW {d U k : ℕ} (hU : 1 ≤ U)
    (h : Fin k → StepOut d U) : ℕ → SubspaceCode d U
  | 0 => botSubspaceCode d U
  | t + 1 =>
      supSubspaceCode (supSubspaceCode (accumW hU h t) (stepW h t))
        (negCoordsSubspaceCode hU (stepX h t))

theorem activeList_zero {d U k : ℕ} (L : GeneralLP d) (h : Fin k → StepOut d U) :
    activeList L h 0 = L := by rfl

theorem activeList_succ {d U k : ℕ} (L : GeneralLP d) (h : Fin k → StepOut d U) (t : ℕ) :
    activeList L h (t + 1) = j1List L h t := by rfl

theorem j1List_eq_filter {d U k : ℕ} (L : GeneralLP d) (h : Fin k → StepOut d U) (t : ℕ) :
    j1List L h t = (activeList L h t).filter fun ab ↦ decB (⟪ab.1, stepX h t⟫ ≤ ab.2) := by rfl

theorem j2List_eq_filter {d U k : ℕ} (L : GeneralLP d) (h : Fin k → StepOut d U) (t : ℕ) :
    j2List (U := U) L h t = (activeList L h t).filter fun ab ↦
      decB (ab.2 < ⟪ab.1, stepX h t⟫ ∧ ⟪ab.1, stepX h t⟫ ≤ ab.2 + zeroMarginEta d U) := by rfl

theorem accumW_zero {d U k : ℕ} (hU : 1 ≤ U) (h : Fin k → StepOut d U) :
    accumW hU h 0 = botSubspaceCode d U := by rfl

theorem accumW_succ_carrier {d U k : ℕ} (hU : 1 ≤ U) (h : Fin k → StepOut d U) (t : ℕ) :
    (accumW hU h (t + 1)).carrier =
      ((accumW hU h t).carrier ⊔ (stepW h t).carrier) ⊔
        (negCoordsSubspaceCode hU (stepX h t)).carrier := by rfl

theorem activeList_snoc {d U k : ℕ} (L : GeneralLP d) (h : Fin k → StepOut d U)
    (r : StepOut d U) {t : ℕ} (ht : 4 * t ≤ k) :
    activeList L (Fin.snoc h r) t = activeList L h t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [activeList]
    rw [ih (by omega), stepX_snoc_of_lt h r (by omega)]

theorem accumW_snoc {d U k : ℕ} (hU : 1 ≤ U) (h : Fin k → StepOut d U)
    (r : StepOut d U) {t : ℕ} (ht : 4 * t ≤ k) :
    accumW hU (Fin.snoc h r) t = accumW hU h t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [accumW]
    rw [ih (by omega), stepW_snoc_of_lt h r (by omega), stepX_snoc_of_lt h r (by omega)]

theorem accumW_mono {d U k : ℕ} (hU : 1 ≤ U) (h : Fin k → StepOut d U)
    {s t : ℕ} (hst : s ≤ t) :
    (accumW hU h s).carrier ≤ (accumW hU h t).carrier := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left.trans le_sup_left)

theorem activeList_eq_or_neighbor {d U k : ℕ} {L L' : GeneralLP d}
    (hLL' : L = L' ∨ ListNeighbor L L') (h : Fin k → StepOut d U) (t : ℕ) :
    activeList L h t = activeList L' h t ∨ ListNeighbor (activeList L h t) (activeList L' h t) := by
  induction t with
  | zero => exact hLL'
  | succ t ih =>
    rcases ih with heq | hnb
    · left; simp [activeList, heq]
    · exact hnb.filter_eq_or_neighbor _

theorem j1List_eq_or_neighbor {d U k : ℕ} {L L' : GeneralLP d}
    (hLL' : L = L' ∨ ListNeighbor L L') (h : Fin k → StepOut d U) (t : ℕ) :
    j1List L h t = j1List L' h t ∨ ListNeighbor (j1List L h t) (j1List L' h t) := by
  rcases activeList_eq_or_neighbor hLL' h t with heq | hnb
  · left; simp [j1List, heq]
  · exact hnb.filter_eq_or_neighbor _

theorem j2List_eq_or_neighbor {d U k : ℕ} {L L' : GeneralLP d}
    (hLL' : L = L' ∨ ListNeighbor L L') (h : Fin k → StepOut d U) (t : ℕ) :
    j2List (U := U) L h t = j2List (U := U) L' h t ∨
      ListNeighbor (j2List (U := U) L h t) (j2List (U := U) L' h t) := by
  rcases activeList_eq_or_neighbor hLL' h t with heq | hnb
  · left; simp [j2List, heq]
  · exact hnb.filter_eq_or_neighbor _

theorem activeList_mem_of_mem {d U k : ℕ} (L : GeneralLP d) (h : Fin k → StepOut d U)
    (t : ℕ) {ab : EuclideanSpace ℝ (Fin d) × ℝ} (hab : ab ∈ activeList L h t) : ab ∈ L := by
  induction t with
  | zero => exact hab
  | succ t ih => exact ih (List.mem_filter.mp hab).1

/-- Extract the sublist of `L` selected by a boolean mask `m : Fin L.length → Bool`. -/
def sublistByMask {α : Type*} (L : List α) (m : Fin L.length → Bool) : List α :=
  ((List.finRange L.length).filter m).map fun i ↦ L.get i

theorem sublistByMask_true {α : Type*} (L : List α) :
    sublistByMask L (fun _ ↦ true) = L := by
  simp only [sublistByMask, List.filter_true]
  rw [← List.ofFn_eq_map, List.ofFn_get]

theorem sublistByMask_filter {α : Type*} (L : List α) (m : Fin L.length → Bool) (p : α → Bool) :
    (sublistByMask L m).filter p = sublistByMask L (fun i ↦ m i && p (L.get i)) := by
  simp only [sublistByMask, List.filter_map]
  congr 1
  rw [List.filter_filter]
  refine List.filter_congr fun i _ ↦ ?_
  simp [Function.comp_apply, Bool.and_comm]

/-- Boolean indicator mask of constraints remaining active at iteration `t`. -/
noncomputable def activeMask {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) : ℕ → (Fin L.length → Bool)
  | 0 => fun _ ↦ true
  | t + 1 => fun i ↦ activeMask L h t i && decB (⟪(L.get i).1, stepX h t⟫ ≤ (L.get i).2)

/-- Boolean indicator mask of the satisfied sublist `J₁` at iteration `t`. -/
noncomputable def j1Mask {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) : Fin L.length → Bool :=
  fun i ↦ activeMask L h t i && decB (⟪(L.get i).1, stepX h t⟫ ≤ (L.get i).2)

/-- Boolean indicator mask of the near-tight sublist `J₂` at iteration `t`. -/
noncomputable def j2Mask {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) : Fin L.length → Bool :=
  fun i ↦ activeMask L h t i &&
    decB ((L.get i).2 < ⟪(L.get i).1, stepX h t⟫ ∧
      ⟪(L.get i).1, stepX h t⟫ ≤ (L.get i).2 + zeroMarginEta d U)

theorem activeList_eq_sublistByMask {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) :
    activeList L h t = sublistByMask L (activeMask L h t) := by
  induction t with
  | zero => exact (sublistByMask_true L).symm
  | succ t ih => simp only [activeList, activeMask, ih, sublistByMask_filter]

theorem j1List_eq_sublistByMask {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) :
    j1List L h t = sublistByMask L (j1Mask L h t) := by
  simp only [j1List, activeList_eq_sublistByMask, sublistByMask_filter]; rfl

theorem j2List_eq_sublistByMask {d U k : ℕ} (L : GeneralLP d)
    (h : Fin k → StepOut d U) (t : ℕ) :
    j2List (U := U) L h t = sublistByMask L (j2Mask (U := U) L h t) := by
  simp only [j2List, activeList_eq_sublistByMask, sublistByMask_filter]; rfl

private theorem measurable_decB_of_measurableSet {X : Type*} [MeasurableSpace X]
    {p : X → Prop} (hp : MeasurableSet {x | p x}) :
    Measurable (fun x : X ↦ decB (p x)) := by
  classical
  have heq : (fun x : X ↦ decB (p x)) = fun x ↦ if p x then true else false := by
    funext x
    by_cases hx : p x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), decB_eq_true.mpr hx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), decB_eq_false.mpr hx]
  rw [heq]
  exact Measurable.ite hp measurable_const measurable_const

theorem measurable_activeMask {d U k : ℕ} (L : GeneralLP d) (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ activeMask L h t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h1 : Measurable (fun h : Fin k → StepOut d U ↦ activeMask L h t i) :=
      (measurable_pi_apply i).comp ih
    have hset : MeasurableSet {h : Fin k → StepOut d U | ⟪(L.get i).1, stepX h t⟫ ≤ (L.get i).2} :=
      measurableSet_le ((continuous_const.inner continuous_id).measurable.comp (measurable_stepX t))
        measurable_const
    have h2 := measurable_decB_of_measurableSet hset
    exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp (h1.prodMk h2)

theorem measurable_j1Mask {d U k : ℕ} (L : GeneralLP d) (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ j1Mask L h t) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable (fun h : Fin k → StepOut d U ↦ activeMask L h t i) :=
    (measurable_pi_apply i).comp (measurable_activeMask L t)
  have hset : MeasurableSet {h : Fin k → StepOut d U | ⟪(L.get i).1, stepX h t⟫ ≤ (L.get i).2} :=
    measurableSet_le ((continuous_const.inner continuous_id).measurable.comp (measurable_stepX t))
      measurable_const
  have h2 := measurable_decB_of_measurableSet hset
  exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp (h1.prodMk h2)

theorem measurable_j2Mask {d U k : ℕ} (L : GeneralLP d) (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ j2Mask (U := U) L h t) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable (fun h : Fin k → StepOut d U ↦ activeMask L h t i) :=
    (measurable_pi_apply i).comp (measurable_activeMask L t)
  have hinn : Measurable (fun h : Fin k → StepOut d U ↦ ⟪(L.get i).1, stepX h t⟫) :=
    (continuous_const.inner continuous_id).measurable.comp (measurable_stepX t)
  have hset : MeasurableSet {h : Fin k → StepOut d U |
      (L.get i).2 < ⟪(L.get i).1, stepX h t⟫ ∧
        ⟪(L.get i).1, stepX h t⟫ ≤ (L.get i).2 + zeroMarginEta d U} :=
    (measurableSet_lt measurable_const hinn).inter (measurableSet_le hinn measurable_const)
  have h2 := measurable_decB_of_measurableSet hset
  exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp (h1.prodMk h2)

theorem measurable_negCoordsSubspaceCode {d U : ℕ} (hU : 1 ≤ U) :
    Measurable (negCoordsSubspaceCode (d := d) hU) := by
  let mask : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) := fun x j ↦ decB (x.ofLp j < 0)
  let ofMask : (Fin d → Bool) → SubspaceCode d U := fun m ↦
    ⟨Submodule.span ℝ {v | ∃ j : Fin d, m j = true ∧
        v = eqToHomVec (EuclideanSpace.single j (1 : ℝ), 0)},
      by
        refine ⟨_, rfl, fun v hv ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := hv
        refine ⟨fun i ↦ if i = j.castSucc then -1 else 0, fun i ↦ ?_, fun i ↦ ?_⟩
        · rw [eqToHomVec_eq_homogenizeRow]
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simp [homogenizeRow_ofLp_last, (Fin.castSucc_ne_last j).symm]
          · rw [homogenizeRow_ofLp_castSucc]
            simp only [EuclideanSpace.single, PiLp.single_apply]
            by_cases hr : r = j
            · subst hr; simp
            · have hne : r.castSucc ≠ j.castSucc := fun h ↦ hr (Fin.castSucc_injective d h)
              simp [hr, hne]
        · dsimp only
          split_ifs
          · simp; omega
          · simp⟩
  have hfac : negCoordsSubspaceCode hU = ofMask ∘ mask := by
    funext x
    apply SubspaceCode.ext
    simp only [Function.comp_apply, negCoordsSubspaceCode, ofMask, mask, decB_eq_true]
  have hmask : Measurable mask := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x.ofLp j < 0} :=
      measurableSet_lt (EuclideanSpace.proj j).continuous.measurable measurable_const
    exact measurable_decB_of_measurableSet hset
  rw [hfac]
  exact (Measurable.of_discrete (f := ofMask)).comp hmask

/-- Measurability of any function of two discrete countable-valued measurable maps. -/
theorem measurable_comp_prod_discrete {X α β Y : Type*}
    [MeasurableSpace X] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Y]
    [Countable α] [Countable β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    (f : α → β → Y) {g₁ : X → α} {g₂ : X → β} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable fun x ↦ f (g₁ x) (g₂ x) := by
  intro s _
  have heq : (fun x ↦ f (g₁ x) (g₂ x)) ⁻¹' s =
      ⋃ (a : α) (b : β) (_ : f a b ∈ s), (g₁ ⁻¹' {a}) ∩ (g₂ ⁻¹' {b}) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
    MeasurableSet.iUnion fun _ ↦
      (hg₁ MeasurableSet.of_discrete).inter (hg₂ MeasurableSet.of_discrete)

theorem measurable_accumW {d U k : ℕ} (hU : 1 ≤ U) (t : ℕ) :
    Measurable (fun h : Fin k → StepOut d U ↦ accumW hU h t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : Measurable (fun h : Fin k → StepOut d U ↦
        supSubspaceCode (accumW hU h t) (stepW h t)) :=
      measurable_comp_prod_discrete supSubspaceCode ih (measurable_stepW t)
    have h2 : Measurable (fun h : Fin k → StepOut d U ↦ negCoordsSubspaceCode hU (stepX h t)) :=
      (measurable_negCoordsSubspaceCode hU).comp (measurable_stepX t)
    exact measurable_comp_prod_discrete supSubspaceCode h1 h2

/-! ### Algorithm 3 Parameters, Step Kernels, and Solution Extractor -/

/-- Uniform per-iteration Perceptron dropped-constraint budget `B_perc` for Algorithm 3. -/
@[expose] noncomputable def genBPerc (d U : ℕ) (ε δ β : ℝ) : ℝ :=
  (10 ^ 8 : ℝ) * (((d : ℝ) + 1) ^ 2 / ε) * Real.sqrt (Real.log (2 / zeroMarginRho d U)) *
    (Real.log (2 * ((d : ℝ) + 1) / (β * δ))) ^ 2

/-- Public constraint repetition factor `rep = ⌈B_perc⌉ + 1` in `buildElimHomLP`. -/
@[expose] noncomputable def genRep (d U : ℕ) (ε δ β : ℝ) : ℕ :=
  Nat.ceil (genBPerc d U ε δ β) + 1

/-- Per-iteration sanitization error budget `B_san` (for `sanitizeSubspace ε (δ / 2)`). -/
@[expose] noncomputable def genBSan (d : ℕ) (ε δ : ℝ) : ℝ :=
  ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2)))

/-- Laplace two-sided concentration shift `(1 / ε) log (4 / δ)` (failure probability `≤ δ / 4`). -/
@[expose] noncomputable def genLapShift (ε δ : ℝ) : ℝ :=
  (1 / ε) * Real.log (4 / δ)

/-- Explicit formula for `genBPerc`. -/
theorem genBPerc_eq_formula (d U : ℕ) (ε δ β : ℝ) :
    genBPerc d U ε δ β =
      (10 ^ 8 : ℝ) * (((d : ℝ) + 1) ^ 2 / ε) * Real.sqrt (Real.log (2 / zeroMarginRho d U)) *
        (Real.log (2 * ((d : ℝ) + 1) / (β * δ))) ^ 2 := by rfl

/-- Explicit formula for `genBSan`. -/
theorem genBSan_eq_formula (d : ℕ) (ε δ : ℝ) :
    genBSan d ε δ =
      ((d : ℝ) + 1) ^ 2 * (3 + (12 / ε) * Real.log (4 * ((d : ℝ) + 1) / (δ / 2))) := by rfl

/-- Explicit formula for `genLapShift`. -/
theorem genLapShift_eq_formula (ε δ : ℝ) :
    genLapShift ε δ = (1 / ε) * Real.log (4 / δ) := by rfl

theorem genBPerc_nonneg {d U : ℕ} {ε δ β : ℝ} (hε : 0 < ε) :
    0 ≤ genBPerc d U ε δ β := by
  unfold genBPerc
  have h1 : 0 ≤ Real.sqrt (Real.log (2 / zeroMarginRho d U)) := Real.sqrt_nonneg _
  positivity

theorem genBPerc_lt_genRep (d U : ℕ) (ε δ β : ℝ) :
    genBPerc d U ε δ β < (genRep d U ε δ β : ℝ) := by
  unfold genRep
  push_cast
  linarith [Nat.le_ceil (genBPerc d U ε δ β)]

theorem genLapShift_nonneg {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ genLapShift ε δ := by
  unfold genLapShift
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  rw [one_le_div hδ0]; linarith

/-- Step-`0` (eliminated relaxed Perceptron) distribution for active list `L` and subspace `W`. -/
noncomputable def step0Measure {d U : ℕ} (ε δ β : ℝ)
    (L : GeneralLP d) (W : SubspaceCode d U) : Measure (StepOut d U) := by
  classical
  let k := Module.finrank ℝ W.carrier
  let C := subspaceEqMatrix W.carrier
  let g := subspaceEqRhs W.carrier
  exact if h : k < d ∧ ∃ e : Fin k ↪ Fin d, (C.submatrix id e).det ≠ 0 then
    let P := PivotPartition.ofEmb (Classical.choose h.2)
    let H := buildElimHomLP U (genRep d U ε δ β) C g P L
    (privatePerceptronMainMechanism (by omega : 0 < d - k + 1) (zeroMarginRho d U) ε δ β H).map
      fun y ↦ (liftHomSolution C g P y, (0 : ℝ), botSubspaceCode d U)
  else
    Measure.dirac (0, (0 : ℝ), botSubspaceCode d U)

theorem step0Measure_eq_of_cond {d U : ℕ} (ε δ β : ℝ)
    (L : GeneralLP d) (W : SubspaceCode d U)
    (h : Module.finrank ℝ W.carrier < d ∧
      ∃ e : Fin (Module.finrank ℝ W.carrier) ↪ Fin d,
        ((subspaceEqMatrix W.carrier).submatrix id e).det ≠ 0) :
    step0Measure ε δ β L W =
      let k := Module.finrank ℝ W.carrier
      let C := subspaceEqMatrix W.carrier
      let g := subspaceEqRhs W.carrier
      let P := PivotPartition.ofEmb (Classical.choose h.2)
      let H := buildElimHomLP U (genRep d U ε δ β) C g P L
      (privatePerceptronMainMechanism (by omega : 0 < d - k + 1) (zeroMarginRho d U) ε δ β H).map
        fun y ↦ (liftHomSolution C g P y, (0 : ℝ), botSubspaceCode d U) := by
  classical
  unfold step0Measure; dsimp only
  split_ifs
  rfl

theorem isProbabilityMeasure_step0Measure {d U : ℕ} {ε δ β : ℝ} (hε : 0 < ε)
    (L : GeneralLP d) (W : SubspaceCode d U) :
    IsProbabilityMeasure (step0Measure ε δ β L W) := by
  classical
  unfold step0Measure
  dsimp only
  split_ifs with h
  · have := isProbabilityMeasure_privatePerceptronMain (d := d - Module.finrank ℝ W.carrier + 1)
      (by omega) hε (ρ₀ := zeroMarginRho d U) (δ := δ) (β := β)
      (buildElimHomLP U (genRep d U ε δ β) (subspaceEqMatrix W.carrier)
        (subspaceEqRhs W.carrier) (PivotPartition.ofEmb (Classical.choose h.2)) L)
    have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (d - Module.finrank ℝ W.carrier + 1)) ↦
        (liftHomSolution (subspaceEqMatrix W.carrier) (subspaceEqRhs W.carrier)
          (PivotPartition.ofEmb (Classical.choose h.2)) y, (0 : ℝ), botSubspaceCode d U)) :=
      (measurable_liftHomSolution _ _ _).prodMk (measurable_const.prodMk measurable_const)
    exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  · exact Measure.dirac.isProbabilityMeasure

/-- Step-`k` distribution of Algorithm 3 (`4` steps per iteration `t = k / 4`). -/
noncomputable def generalStepDist {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (k : ℕ) (P : IntLP d) (h : Fin k → StepOut d U) : Measure (StepOut d U) :=
  let L₀ := clipIntLP U P
  let t := k / 4
  if k % 4 = 0 then
    step0Measure ε δ β (activeList L₀ h t) (accumW hU h t)
  else if k % 4 = 1 then
    (laplaceMeasure ((j2List (U := U) L₀ h t).length : ℝ) (1 / ε)).map
      fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)
  else if k % 4 = 2 then
    let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
    (sanitizeSubspace ε (δ / 2) (j2List (U := U) L₀ h t)).map
      fun W ↦ ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)
  else
    (laplaceMeasure ((j1List L₀ h t).length : ℝ) (1 / ε)).map
      fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)

/-- Step-`k` Markov kernel of Algorithm 3. -/
noncomputable def generalStepKernel {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (k : ℕ) (P : IntLP d) : Kernel (Fin k → StepOut d U) (StepOut d U) := by
  let L₀ := clipIntLP U P
  let t := k / 4
  refine ⟨generalStepDist hU ε δ β k P, ?_⟩
  unfold generalStepDist
  dsimp only
  split_ifs with h0 h1 h2
  · have heq : (fun h : Fin k → StepOut d U ↦
          step0Measure ε δ β (activeList L₀ h t) (accumW hU h t)) =
        fun h ↦ step0Measure ε δ β (sublistByMask L₀ (activeMask L₀ h t)) (accumW hU h t) := by
      funext h; simp [activeList_eq_sublistByMask]
    rw [heq]
    exact measurable_comp_prod_discrete (fun m W ↦ step0Measure ε δ β (sublistByMask L₀ m) W)
      (measurable_activeMask L₀ t) (measurable_accumW hU t)
  · let f : (Fin L₀.length → Bool) → Measure (StepOut d U) := fun m ↦
      (laplaceMeasure ((sublistByMask L₀ m).length : ℝ) (1 / ε)).map
        fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)
    have heq : (fun h : Fin k → StepOut d U ↦
          (laplaceMeasure ((j2List (U := U) L₀ h t).length : ℝ) (1 / ε)).map
            fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) =
        f ∘ (fun h ↦ j2Mask (U := U) L₀ h t) := by
      funext h; simp [f, j2List_eq_sublistByMask]
    rw [heq]
    exact (Measurable.of_discrete (f := f)).comp (measurable_j2Mask L₀ t)
  · let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
    let f : (Fin L₀.length → Bool) → Measure (StepOut d U) := fun m ↦
      (sanitizeSubspace ε (δ / 2) (sublistByMask L₀ m)).map
        fun W ↦ ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)
    have heq : (fun h : Fin k → StepOut d U ↦
          (sanitizeSubspace ε (δ / 2) (j2List (U := U) L₀ h t)).map
            fun W ↦ ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)) =
        f ∘ (fun h ↦ j2Mask (U := U) L₀ h t) := by
      funext h; simp [f, j2List_eq_sublistByMask]
    rw [heq]
    exact (Measurable.of_discrete (f := f)).comp (measurable_j2Mask L₀ t)
  · let f : (Fin L₀.length → Bool) → Measure (StepOut d U) := fun m ↦
      (laplaceMeasure ((sublistByMask L₀ m).length : ℝ) (1 / ε)).map
        fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)
    have heq : (fun h : Fin k → StepOut d U ↦
          (laplaceMeasure ((j1List L₀ h t).length : ℝ) (1 / ε)).map
            fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) =
        f ∘ (fun h ↦ j1Mask L₀ h t) := by
      funext h; simp [f, j1List_eq_sublistByMask]
    rw [heq]
    exact (Measurable.of_discrete (f := f)).comp (measurable_j1Mask L₀ t)

theorem generalStepKernel_apply {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (k : ℕ) (P : IntLP d) (h : Fin k → StepOut d U) :
    generalStepKernel hU ε δ β k P h = generalStepDist hU ε δ β k P h := by rfl

theorem generalStepDist_mod0 {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    {k : ℕ} (h0 : k % 4 = 0) (P : IntLP d) (h : Fin k → StepOut d U) :
    generalStepDist hU ε δ β k P h =
      step0Measure ε δ β (activeList (clipIntLP U P) h (k / 4)) (accumW hU h (k / 4)) := by
  unfold generalStepDist; simp only [h0, ↓reduceIte]

theorem generalStepDist_mod1 {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    {k : ℕ} (h1 : k % 4 = 1) (P : IntLP d) (h : Fin k → StepOut d U) :
    generalStepDist hU ε δ β k P h =
      (laplaceMeasure ((j2List (U := U) (clipIntLP U P) h (k / 4)).length : ℝ) (1 / ε)).map
        fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U) := by
  unfold generalStepDist; simp only [h1, Nat.one_ne_zero, ↓reduceIte]

theorem generalStepDist_mod2 {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    {k : ℕ} (h2 : k % 4 = 2) (P : IntLP d) (h : Fin k → StepOut d U) :
    generalStepDist hU ε δ β k P h =
      let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
      (sanitizeSubspace ε (δ / 2) (j2List (U := U) (clipIntLP U P) h (k / 4))).map
        fun W ↦ ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W) := by
  unfold generalStepDist
  simp only [h2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]

theorem generalStepDist_mod3 {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    {k : ℕ} (h0 : k % 4 ≠ 0) (h1 : k % 4 ≠ 1) (h2 : k % 4 ≠ 2)
    (P : IntLP d) (h : Fin k → StepOut d U) :
    generalStepDist hU ε δ β k P h =
      (laplaceMeasure ((j1List (clipIntLP U P) h (k / 4)).length : ℝ) (1 / ε)).map
        fun r ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U) := by
  unfold generalStepDist; simp only [h0, h1, h2, ↓reduceIte]

theorem isMarkovKernel_generalStepKernel {d U : ℕ} (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε : 0 < ε) (k : ℕ) (P : IntLP d) :
    IsMarkovKernel (generalStepKernel hU ε δ β k P) := by
  refine ⟨fun h ↦ ?_⟩
  rw [generalStepKernel_apply]
  unfold generalStepDist
  dsimp only
  split_ifs with h0 h1 h2
  · exact isProbabilityMeasure_step0Measure hε _ _
  · have := isProbabilityMeasure_laplaceMeasure (by positivity : 0 < 1 / ε)
      ((j2List (U := U) (clipIntLP U P) h (k / 4)).length : ℝ)
    have hm : Measurable (fun r : ℝ ↦
        ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  · let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
    have hprob_san : IsProbabilityMeasure
        (sanitizeSubspace ε (δ / 2) (j2List (U := U) (clipIntLP U P) h (k / 4))) :=
      isProbabilityMeasure_sanitizeSubspace hε _
    have hm : Measurable (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) ↦
        ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)) :=
      fun _ _ ↦ trivial
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hprob_san
  · have := isProbabilityMeasure_laplaceMeasure (by positivity : 0 < 1 / ε)
      ((j1List (clipIntLP U P) h (k / 4)).length : ℝ)
    have hm : Measurable (fun r : ℝ ↦
        ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Deterministically pick a nonnegative solution `x ≥ 0` orthogonal to `W` (if one exists;
otherwise `0`). Pure post-processing of a subspace `W : SubspaceCode d U`. -/
noncomputable def pickNonnegSol {d U : ℕ} (W : SubspaceCode d U) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ ∀ w ∈ W.carrier, ⟪w, homogenizePoint x⟫ = 0 then
    Classical.choose h
  else 0

theorem pickNonnegSol_spec {d U : ℕ} (W : SubspaceCode d U)
    (h : ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ ∀ w ∈ W.carrier, ⟪w, homogenizePoint x⟫ = 0) :
    (∀ j, 0 ≤ (pickNonnegSol W).ofLp j) ∧
      ∀ w ∈ W.carrier, ⟪w, homogenizePoint (pickNonnegSol W)⟫ = 0 := by
  classical
  simp only [pickNonnegSol, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Deterministic Algorithm 3 post-processing extractor walking iterations `t, t+1, ..., d-1`. -/
noncomputable def extractFrom {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (h : Fin (4 * d) → StepOut d U) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | n + 1 =>
    let t := d - (n + 1)
    let Wt := accumW hU h t
    let Wt1 := accumW hU h (t + 1)
    let x := stepX h t
    let r2 := stepR2 h t
    let r1 := stepR1 h t
    if decB (d ≤ Module.finrank ℝ Wt.carrier) = true then pickNonnegSol Wt
    else if decB ((∀ j : Fin d, 0 ≤ x.ofLp j) ∧
        r2 ≤ genBSan d ε δ + genLapShift ε δ) = true then x
    else if decB (d ≤ Module.finrank ℝ Wt1.carrier ∨
        r1 < genBPerc d U ε δ β + genLapShift ε δ) = true then pickNonnegSol Wt1
    else extractFrom hU ε δ β h n

theorem extractFrom_succ {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (h : Fin (4 * d) → StepOut d U) (n : ℕ) :
    extractFrom hU ε δ β h (n + 1) =
      let t := d - (n + 1)
      let Wt := accumW hU h t
      let Wt1 := accumW hU h (t + 1)
      let x := stepX h t
      let r2 := stepR2 h t
      let r1 := stepR1 h t
      if decB (d ≤ Module.finrank ℝ Wt.carrier) = true then pickNonnegSol Wt
      else if decB ((∀ j : Fin d, 0 ≤ x.ofLp j) ∧
          r2 ≤ genBSan d ε δ + genLapShift ε δ) = true then x
      else if decB (d ≤ Module.finrank ℝ Wt1.carrier ∨
          r1 < genBPerc d U ε δ β + genLapShift ε δ) = true then pickNonnegSol Wt1
      else extractFrom hU ε δ β h n := by
  rfl

theorem measurable_extractFrom {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ) (n : ℕ) :
    Measurable (fun h : Fin (4 * d) → StepOut d U ↦ extractFrom hU ε δ β h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    set t := d - (n + 1)
    have hWt := measurable_accumW (d := d) (k := 4 * d) hU t
    have hWt1 := measurable_accumW (d := d) (k := 4 * d) hU (t + 1)
    have hx := measurable_stepX (d := d) (U := U) (k := 4 * d) t
    have hr2 := measurable_stepR2 (d := d) (U := U) (k := 4 * d) t
    have hr1 := measurable_stepR1 (d := d) (U := U) (k := 4 * d) t
    have hs1 : MeasurableSet {h : Fin (4 * d) → StepOut d U |
        decB (d ≤ Module.finrank ℝ (accumW hU h t).carrier) = true} := by
      have heq : {h : Fin (4 * d) → StepOut d U |
            decB (d ≤ Module.finrank ℝ (accumW hU h t).carrier) = true} =
          (fun h ↦ accumW hU h t) ⁻¹' {W | d ≤ Module.finrank ℝ W.carrier} := by
        ext h; simp [decB_eq_true]
      rw [heq]; exact hWt trivial
    have hs2_nn : MeasurableSet {h : Fin (4 * d) → StepOut d U |
        ∀ j : Fin d, 0 ≤ (stepX h t).ofLp j} := by
      have heq : {h : Fin (4 * d) → StepOut d U | ∀ j : Fin d, 0 ≤ (stepX h t).ofLp j} =
          ⋂ j : Fin d, {h | 0 ≤ (stepX h t).ofLp j} := by ext h; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const ((EuclideanSpace.proj j).continuous.measurable.comp hx)
    have hs2 : MeasurableSet {h : Fin (4 * d) → StepOut d U |
        decB ((∀ j : Fin d, 0 ≤ (stepX h t).ofLp j) ∧
          stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ) = true} := by
      have heq : {h : Fin (4 * d) → StepOut d U |
            decB ((∀ j : Fin d, 0 ≤ (stepX h t).ofLp j) ∧
              stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ) = true} =
          {h | ∀ j : Fin d, 0 ≤ (stepX h t).ofLp j} ∩
            {h | stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ} := by
        ext h; simp [decB_eq_true]
      rw [heq]; exact hs2_nn.inter (measurableSet_le hr2 measurable_const)
    have hs3 : MeasurableSet {h : Fin (4 * d) → StepOut d U |
        decB (d ≤ Module.finrank ℝ (accumW hU h (t + 1)).carrier ∨
          stepR1 h t < genBPerc d U ε δ β + genLapShift ε δ) = true} := by
      have heq : {h : Fin (4 * d) → StepOut d U |
            decB (d ≤ Module.finrank ℝ (accumW hU h (t + 1)).carrier ∨
              stepR1 h t < genBPerc d U ε δ β + genLapShift ε δ) = true} =
          ((fun h ↦ accumW hU h (t + 1)) ⁻¹' {W | d ≤ Module.finrank ℝ W.carrier}) ∪
            {h | stepR1 h t < genBPerc d U ε δ β + genLapShift ε δ} := by
        ext h; simp [decB_eq_true]
      rw [heq]; exact (hWt1 trivial).union (measurableSet_lt hr1 measurable_const)
    have hpick1 : Measurable (fun h : Fin (4 * d) → StepOut d U ↦
        pickNonnegSol (accumW hU h t)) :=
      (Measurable.of_discrete (f := pickNonnegSol)).comp hWt
    have hpick2 : Measurable (fun h : Fin (4 * d) → StepOut d U ↦
        pickNonnegSol (accumW hU h (t + 1))) :=
      (Measurable.of_discrete (f := pickNonnegSol)).comp hWt1
    have heq : (fun h : Fin (4 * d) → StepOut d U ↦ extractFrom hU ε δ β h (n + 1)) =
        fun h ↦
          if decB (d ≤ Module.finrank ℝ (accumW hU h t).carrier) = true then
            pickNonnegSol (accumW hU h t)
          else if decB ((∀ j : Fin d, 0 ≤ (stepX h t).ofLp j) ∧
              stepR2 h t ≤ genBSan d ε δ + genLapShift ε δ) = true then stepX h t
          else if decB (d ≤ Module.finrank ℝ (accumW hU h (t + 1)).carrier ∨
              stepR1 h t < genBPerc d U ε δ β + genLapShift ε δ) = true then
            pickNonnegSol (accumW hU h (t + 1))
          else extractFrom hU ε δ β h n := by
      funext h; exact extractFrom_succ hU ε δ β h n
    rw [heq]
    exact Measurable.ite hs1 hpick1 (Measurable.ite hs2 hx (Measurable.ite hs3 hpick2 ih))

/-- **Algorithm 3 (`alg:general-case`, `main.tex:887-930`)**: differentially private solver for
general (potentially zero-margin) integer linear programs `A x ≤ b, x ≥ 0` with entries bounded by
`U` in absolute value. -/
noncomputable def generalLPSolverMechanism {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ)
    (P : IntLP d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (adaptiveChain (generalStepKernel hU ε δ β) (4 * d) P).map (fun h ↦ extractFrom hU ε δ β h d)

theorem generalLPSolverMechanism_eq_map {d U : ℕ} (hU : 1 ≤ U) (ε δ β : ℝ) (P : IntLP d) :
    generalLPSolverMechanism hU ε δ β P =
      (adaptiveChain (generalStepKernel hU ε δ β) (4 * d) P).map
        (fun h ↦ extractFrom hU ε δ β h d) := by rfl

/-- `generalLPSolverMechanism` is a probability measure for every `ε > 0`. -/
theorem isProbabilityMeasure_generalLPSolver {d U : ℕ} (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε : 0 < ε) (P : IntLP d) :
    IsProbabilityMeasure (generalLPSolverMechanism hU ε δ β P) := by
  have := isProbabilityMeasure_adaptiveChain (generalStepKernel hU ε δ β)
    (fun k Q ↦ isMarkovKernel_generalStepKernel hU hε k Q) (4 * d) P
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_extractFrom hU ε δ β d).aemeasurable).mpr inferInstance

/-! ### Proposition `lem:general-privacy`: Privacy of Algorithm 3 -/

/-- Monotonicity of `(ε, δ)`-differential privacy in `ε` and `δ`. -/
theorem measDP_mono {D R : Type*} [MeasurableSpace R] {Adj : D → D → Prop}
    {M : D → Measure R} {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂)
    (hdp : MeasDifferentiallyPrivate Adj M ε₁ δ₁) :
    MeasDifferentiallyPrivate Adj M ε₂ δ₂ := by
  rw [measDifferentiallyPrivate_iff] at hdp ⊢
  intro x y hxy S hS
  refine (hdp hxy hS).trans ?_
  gcongr

private theorem generalStepKernel_dp {d U : ℕ} (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (k : ℕ) (h : Fin k → StepOut d U) :
    MeasDifferentiallyPrivate ListNeighbor (fun P ↦ generalStepKernel hU ε δ β k P h)
      ε (if k % 4 = 0 then δ else if k % 4 = 2 then δ / 2 else 0) := by
  rw [measDifferentiallyPrivate_iff]
  intro P P' hPP' S hS
  rw [generalStepKernel_apply, generalStepKernel_apply]
  have hclip := clipIntLP_eq_or_neighbor U hPP'
  have htriv : ∀ (μ : Measure (StepOut d U)) {δ₀ : ℝ}, 0 ≤ δ₀ →
      μ S ≤ ENNReal.ofReal (Real.exp ε) * μ S + ENNReal.ofReal δ₀ := fun μ {δ₀} _ ↦ by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    calc μ S = 1 * μ S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * μ S := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) * μ S + ENNReal.ofReal δ₀ := le_self_add
  have hsens_len : ∀ ⦃A B : GeneralLP d⦄, ListNeighbor A B →
      |(A.length : ℝ) - (B.length : ℝ)| ≤ 1 := by
    intro A B hAB
    rw [listNeighbor_iff] at hAB
    rcases hAB with ⟨pre, suf, r, rfl, rfl⟩ | ⟨pre, suf, r, rfl, rfl⟩ <;>
      simp [List.length_append]
  have hlap_dp : ∀ ⦃A B : GeneralLP d⦄, ListNeighbor A B →
      (laplaceMeasure (A.length : ℝ) (1 / ε)).map
          (fun r : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) S ≤
        ENNReal.ofReal (Real.exp ε) *
          (laplaceMeasure (B.length : ℝ) (1 / ε)).map
            (fun r : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) S +
          ENNReal.ofReal 0 := by
    intro A B hAB
    have hb : 0 < 1 / ε := by positivity
    have hmeas : Measurable (fun r : ℝ ↦
        ((0 : EuclideanSpace ℝ (Fin d)), r, botSubspaceCode d U)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    rw [ENNReal.ofReal_zero, add_zero, Measure.map_apply hmeas hS, Measure.map_apply hmeas hS,
        laplaceMeasure_eq_withDensity, laplaceMeasure_eq_withDensity,
        withDensity_apply _ (hmeas hS), withDensity_apply _ (hmeas hS),
        ← lintegral_const_mul _ (measurable_laplacePDF _ _)]
    refine setLIntegral_mono' (hmeas hS) fun z _ ↦ ?_
    refine (laplacePDF_le_exp_mul_laplacePDF hb (A.length : ℝ) (B.length : ℝ) z).trans ?_
    gcongr
    have hle : |(A.length : ℝ) - (B.length : ℝ)| / (1 / ε) ≤ ε := by
      calc |(A.length : ℝ) - (B.length : ℝ)| / (1 / ε)
          ≤ 1 / (1 / ε) := div_le_div_of_nonneg_right (hsens_len hAB) hb.le
        _ = ε := one_div_one_div ε
    exact hle
  unfold generalStepDist
  dsimp only
  by_cases h0 : k % 4 = 0
  · simp only [h0, ↓reduceIte]
    rcases activeList_eq_or_neighbor hclip h (k / 4) with heq | hnb
    · rw [heq]; exact htriv _ hδ0.le
    · unfold step0Measure
      dsimp only
      split_ifs with hcond
      · have hnbH := buildElimHomLP_neighbor (U := U) (rep := genRep d U ε δ β)
          (subspaceEqMatrix (accumW hU h (k / 4)).carrier)
          (subspaceEqRhs (accumW hU h (k / 4)).carrier)
          (PivotPartition.ofEmb (Classical.choose hcond.2)) hnb
        have hdpP := privatePerceptronMain_dp
          (d := d - Module.finrank ℝ (accumW hU h (k / 4)).carrier + 1) (by omega)
          (zeroMarginRho_pos (d := d) hU) (zeroMarginRho_le_one (d := d) hU)
          hε0 hε1 hδ0 hδ1 hβ0 hβ1
        have hmeas : Measurable (fun y : EuclideanSpace ℝ
              (Fin (d - Module.finrank ℝ (accumW hU h (k / 4)).carrier + 1)) ↦
            (liftHomSolution (subspaceEqMatrix (accumW hU h (k / 4)).carrier)
              (subspaceEqRhs (accumW hU h (k / 4)).carrier)
              (PivotPartition.ofEmb (Classical.choose hcond.2)) y, (0 : ℝ),
              botSubspaceCode d U)) :=
          (measurable_liftHomSolution _ _ _).prodMk (measurable_const.prodMk measurable_const)
        exact (hdpP.map hmeas).measure_le hnbH hS
      · exact htriv _ hδ0.le
  · by_cases h1 : k % 4 = 1
    · rw [h1]; simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte]
      rcases j2List_eq_or_neighbor (U := U) hclip h (k / 4) with heq | hnb
      · rw [heq]; exact htriv _ le_rfl
      · exact hlap_dp hnb
    · by_cases h2 : k % 4 = 2
      · rw [h2]; simp only [OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rcases j2List_eq_or_neighbor (U := U) hclip h (k / 4) with heq | hnb
        · rw [heq]; exact htriv _ (by positivity)
        · let _ : MeasurableSpace (Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) := ⊤
          have hdpS := sanitizeSubspace_dp (d := d) hε0 (half_pos hδ0) (by linarith)
          have hmeas : Measurable (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) ↦
              ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ), encodeSubspace U W)) :=
            fun _ _ ↦ trivial
          exact (hdpS.map hmeas).measure_le hnb hS
      · simp only [h0, h1, h2, ↓reduceIte]
        rcases j1List_eq_or_neighbor hclip h (k / 4) with heq | hnb
        · rw [heq]; exact htriv _ le_rfl
        · exact hlap_dp hnb

/-- Sum of a periodic mod-4 function over `Fin (4 * m)`. -/
theorem sum_fin_four_mul (f : ℕ → ℝ) (hf : ∀ k, f (k + 4) = f k) (m : ℕ) :
    (∑ k : Fin (4 * m), f k.1) = (m : ℝ) * (f 0 + f 1 + f 2 + f 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 := by omega
    have hrew : (∑ k : Fin (4 * (m + 1)), f k.1) =
        ∑ k : Fin (4 * m + 1 + 1 + 1 + 1), f k.1 := by
      refine Fintype.sum_equiv (finCongr h4) _ _ fun k ↦ rfl
    rw [hrew, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hper : ∀ (n r : ℕ), f (4 * n + r) = f r := by
      intro n r
      induction n with
      | zero => simp
      | succ n ihn =>
        have : 4 * (n + 1) + r = (4 * n + r) + 4 := by omega
        rw [this, hf, ihn]
    have h0 : f (4 * m) = f 0 := by simpa using hper m 0
    have h1 : f (4 * m + 1) = f 1 := hper m 1
    have h2 : f (4 * m + 1 + 1) = f 2 := by
      rw [show 4 * m + 1 + 1 = 4 * m + 2 by omega]; exact hper m 2
    have h3 : f (4 * m + 1 + 1 + 1) = f 3 := by
      rw [show 4 * m + 1 + 1 + 1 = 4 * m + 3 by omega]; exact hper m 3
    rw [h0, h1, h2, h3]
    push_cast; ring

/-- **Proposition `lem:general-privacy` (`main.tex:936-944`, sharp 4-step accounting)**:
Algorithm 3 (`generalLPSolverMechanism`) is `(ε', δ')`-differentially private with
`ε' = 2 d ε² + √(8 d ε² log(1 / δ))` and `δ' = ((3 / 2) d + 1) δ` (hence also
`(2 d ε² + √(8 d ε² log(1 / δ)), (3 d + 1) δ)`-DP). -/
theorem generalLP_advanced_privacy {d U : ℕ} (hU : 1 ≤ U) {ε δ β : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    MeasDifferentiallyPrivate ListNeighbor (generalLPSolverMechanism (d := d) hU ε δ β)
      (2 * (d : ℝ) * ε ^ 2 + Real.sqrt (8 * (d : ℝ) * ε ^ 2 * Real.log (1 / δ)))
      (((3 : ℝ) / 2 * (d : ℝ) + 1) * δ) := by
  have : Std.Symm (ListNeighbor (α := (Fin d → ℤ) × ℤ)) := ⟨fun _ _ h ↦ listNeighbor_symm h⟩
  let εs : ℕ → ℝ := fun _ ↦ ε
  let δs : ℕ → ℝ := fun k ↦ if k % 4 = 0 then δ else if k % 4 = 2 then δ / 2 else 0
  have hε_nn : ∀ k, 0 ≤ εs k := fun _ ↦ hε0.le
  have hδ_nn : ∀ k, 0 ≤ δs k := fun k ↦ by dsimp only [δs]; split_ifs <;> linarith
  have hdp_chain := adaptiveChain_dp (stepOut_cg d U) (Adj := ListNeighbor)
    (generalStepKernel hU ε δ β) (fun k P ↦ isMarkovKernel_generalStepKernel hU hε0 k P)
    εs δs hε_nn hδ_nn
    (fun k h ↦ generalStepKernel_dp hU hε0 hε1 hδ0 hδ1 hβ0 hβ1 k h)
    (4 * d) hδ0 hδ1
  have hsum_ε : (∑ k : Fin (4 * d), (εs k.1) ^ 2) = 4 * (d : ℝ) * ε ^ 2 := by
    simp only [εs, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsum_δ : (∑ k : Fin (4 * d), δs k.1) = (3 : ℝ) / 2 * (d : ℝ) * δ := by
    rw [sum_fin_four_mul δs (fun k ↦ by simp [δs]) d]
    simp only [δs]; norm_num; ring
  have hε_eq : (∑ k : Fin (4 * d), (εs k.1) ^ 2) / 2 +
        Real.sqrt (2 * (∑ k : Fin (4 * d), (εs k.1) ^ 2) * Real.log (1 / δ)) =
      2 * (d : ℝ) * ε ^ 2 + Real.sqrt (8 * (d : ℝ) * ε ^ 2 * Real.log (1 / δ)) := by
    rw [hsum_ε]
    congr 1
    · ring
    · congr 1; ring
  have hδ_eq : δ + ∑ k : Fin (4 * d), δs k.1 = ((3 : ℝ) / 2 * (d : ℝ) + 1) * δ := by
    rw [hsum_δ]; ring
  rw [hε_eq, hδ_eq] at hdp_chain
  exact hdp_chain.map (measurable_extractFrom hU ε δ β d)

/-! ### Reusable Chain Probability, Laplace Tail, and Matrix Pivot Lemmas -/

/-- Generic conditional union bound for `adaptiveChain`: if `Good 0 = univ` and step `k`
preserves `Good` with conditional failure probability `≤ p k` on `Good k`, then
`(adaptiveChain K m P).real (Good m)ᶜ ≤ ∑ k < m, p k`. -/
theorem adaptiveChain_compl_le_sum {D R : Type*} [MeasurableSpace R]
    (K : (k : ℕ) → D → Kernel (Fin k → R) R) (P : D)
    (hK : ∀ k x, IsMarkovKernel (K k x))
    (Good : (k : ℕ) → Set (Fin k → R))
    (hGood0 : Good 0 = Set.univ)
    (hGood_meas : ∀ k, MeasurableSet (Good k))
    (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hstep : ∀ k (h : Fin k → R), h ∈ Good k →
      (K k P h).real {r | Fin.snoc h r ∉ Good (k + 1)} ≤ p k)
    (m : ℕ) :
    (adaptiveChain K m P).real (Good m)ᶜ ≤ ∑ k : Fin m, p k.1 := by
  induction m with
  | zero =>
    simp [hGood0]
  | succ m ih =>
    have hprob_m : IsProbabilityMeasure (adaptiveChain K m P) :=
      isProbabilityMeasure_adaptiveChain K hK m P
    have hprob_m1 : IsProbabilityMeasure (adaptiveChain K (m + 1) P) :=
      isProbabilityMeasure_adaptiveChain K hK (m + 1) P
    have : IsMarkovKernel (K m P) := hK m P
    have hfin_m : adaptiveChain K m P (Good m)ᶜ ≠ ⊤ := measure_ne_top _ _
    have hpre_meas : MeasurableSet
        ((finSnocMeasurableEquiv m R) ⁻¹' (Good (m + 1))ᶜ) :=
      (finSnocMeasurableEquiv m R).measurable (hGood_meas (m + 1)).compl
    have hstep_enn : adaptiveChain K (m + 1) P (Good (m + 1))ᶜ ≤
        adaptiveChain K m P (Good m)ᶜ + ENNReal.ofReal (p m) := by
      rw [adaptiveChain_succ, Measure.map_apply (finSnocMeasurableEquiv m R).measurable
          (hGood_meas (m + 1)).compl, Measure.compProd_apply hpre_meas]
      calc ∫⁻ h, K m P h (Prod.mk h ⁻¹' ((finSnocMeasurableEquiv m R) ⁻¹' (Good (m + 1))ᶜ))
              ∂adaptiveChain K m P
          ≤ ∫⁻ h, ((Good m)ᶜ.indicator (1 : (Fin m → R) → ℝ≥0∞) h + ENNReal.ofReal (p m))
              ∂adaptiveChain K m P := by
            refine lintegral_mono fun h ↦ ?_
            have hpre_eq : Prod.mk h ⁻¹' ((finSnocMeasurableEquiv m R) ⁻¹' (Good (m + 1))ᶜ) =
                {r | Fin.snoc h r ∉ Good (m + 1)} := by
              ext r; simp [finSnocMeasurableEquiv_apply]
            rw [hpre_eq]
            by_cases hh : h ∈ Good m
            · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hh), zero_add]
              have hle := hstep m h hh
              have hfin : K m P h {r | Fin.snoc h r ∉ Good (m + 1)} ≠ ⊤ := measure_ne_top _ _
              rw [← ENNReal.ofReal_toReal hfin]
              exact ENNReal.ofReal_le_ofReal hle
            · simp only [Set.indicator_of_mem (Set.mem_compl hh), Pi.one_apply]
              calc K m P h _ ≤ K m P h Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
                _ ≤ 1 + ENNReal.ofReal (p m) := le_self_add
        _ = (∫⁻ h, (Good m)ᶜ.indicator (1 : (Fin m → R) → ℝ≥0∞) h ∂adaptiveChain K m P) +
              (∫⁻ _h, ENNReal.ofReal (p m) ∂adaptiveChain K m P) :=
            lintegral_add_right _ measurable_const
        _ = adaptiveChain K m P (Good m)ᶜ + ENNReal.ofReal (p m) := by
            rw [lintegral_indicator_one (hGood_meas m).compl, lintegral_const, measure_univ,
                mul_one]
    have hreal : (adaptiveChain K (m + 1) P).real (Good (m + 1))ᶜ ≤
        (adaptiveChain K m P).real (Good m)ᶜ + p m := by
      rw [measureReal_def, measureReal_def]
      calc (adaptiveChain K (m + 1) P (Good (m + 1))ᶜ).toReal
          ≤ (adaptiveChain K m P (Good m)ᶜ + ENNReal.ofReal (p m)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_m, ENNReal.ofReal_ne_top⟩) hstep_enn
        _ = (adaptiveChain K m P (Good m)ᶜ).toReal + p m := by
            rw [ENNReal.toReal_add hfin_m ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hp m)]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- List filter counting bound: if every element satisfying `p` satisfies `p₁ ∨ p₂ ∨ p₃`, then
the filtered length is bounded by the sum of the three filtered lengths. -/
theorem length_filter_le_three {α : Type*} (L : List α) (p p₁ p₂ p₃ : α → Bool)
    (himp : ∀ a ∈ L, p a = true → p₁ a = true ∨ p₂ a = true ∨ p₃ a = true) :
    (L.filter p).length ≤ (L.filter p₁).length + (L.filter p₂).length + (L.filter p₃).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have iht := ih fun x hx ↦ himp x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte, List.length_cons]
      rcases himp a List.mem_cons_self hp with h1 | h2 | h3
      · simp only [h1, ↓reduceIte, List.length_cons]; split_ifs <;> simp <;> omega
      · simp only [h2, ↓reduceIte, List.length_cons]; split_ifs <;> simp <;> omega
      · simp only [h3, ↓reduceIte, List.length_cons]; split_ifs <;> simp <;> omega
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp <;> omega

/-- Two-sided Laplace tail bound: `Pr[|X - μ| > (1 / ε) log (4 / δ)] ≤ δ / 4`. -/
theorem laplace_two_sided_tail {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (μ : ℝ) :
    (laplaceMeasure μ (1 / ε)).real {r | genLapShift ε δ < |r - μ|} ≤ δ / 4 := by
  have hb : 0 < 1 / ε := by positivity
  have hs_nn : 0 ≤ genLapShift ε δ := genLapShift_nonneg hε hδ0 hδ1
  have : IsProbabilityMeasure (laplaceMeasure 0 (1 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb 0
  have : IsProbabilityMeasure (laplaceMeasure μ (1 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb μ
  rw [laplaceMeasure_eq_map_add hb μ]
  have hmeas : MeasurableSet {r : ℝ | genLapShift ε δ < |r - μ|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  rw [measureReal_def, Measure.map_apply (measurable_const_add μ) hmeas, ← measureReal_def]
  have hsub : (μ + ·) ⁻¹' {r : ℝ | genLapShift ε δ < |r - μ|} ⊆
      Set.Ioi (genLapShift ε δ) ∪ Set.Iic (-genLapShift ε δ) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left] at hx
    rcases lt_abs.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (show x ≤ -genLapShift ε δ by linarith)
  have hexp : Real.exp (-genLapShift ε δ / (1 / ε)) / 2 = δ / 8 := by
    unfold genLapShift
    have harg : -((1 / ε) * Real.log (4 / δ)) / (1 / ε) = -Real.log (4 / δ) := by
      have hne : (1 / ε : ℝ) ≠ 0 := hb.ne'
      rw [neg_div, mul_div_cancel_left₀ _ hne]
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    ring
  calc (laplaceMeasure 0 (1 / ε)).real ((μ + ·) ⁻¹' {r | genLapShift ε δ < |r - μ|})
      ≤ (laplaceMeasure 0 (1 / ε)).real (Set.Ioi (genLapShift ε δ) ∪ Set.Iic (-genLapShift ε δ)) :=
        measureReal_mono hsub
    _ ≤ (laplaceMeasure 0 (1 / ε)).real (Set.Ioi (genLapShift ε δ)) +
          (laplaceMeasure 0 (1 / ε)).real (Set.Iic (-genLapShift ε δ)) :=
        measureReal_union_le _ _
    _ = Real.exp (-genLapShift ε δ / (1 / ε)) / 2 + Real.exp (-genLapShift ε δ / (1 / ε)) / 2 := by
        rw [laplaceMeasure_zero_Ioi hb hs_nn, laplaceMeasure_zero_Iic_neg hb hs_nn]
    _ = δ / 4 := by rw [hexp]; ring

/-- Every `k × d` real matrix with linearly independent rows has an invertible `k × k` column
submatrix (`∃ e : Fin k ↪ Fin d, (C.submatrix id e).det ≠ 0`). -/
theorem exists_submatrix_det_ne_zero_of_linearIndependent_row {k d : ℕ}
    (C : Matrix (Fin k) (Fin d) ℝ) (hLI : LinearIndependent ℝ C.row) :
    ∃ e : Fin k ↪ Fin d, (C.submatrix id e).det ≠ 0 := by
  classical
  let cols : Fin d → EuclideanSpace ℝ (Fin k) := fun j ↦ WithLp.toLp 2 (C.col j)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ (Set.range cols)
  have hW_top : W = ⊤ := by
    by_contra hne
    have horth_ne : Wᗮ ≠ ⊥ := by
      intro hbot
      have h1 := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)
      rw [hbot, sup_bot_eq] at h1
      exact hne h1
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hcomb : ∑ i : Fin k, v.ofLp i • C.row i = 0 := by
      ext j
      have h0 : ⟪cols j, v⟫ = 0 := (Submodule.mem_orthogonal W v).mp hv_mem (cols j)
        (Submodule.subset_span ⟨j, rfl⟩)
      rw [PiLp.inner_apply] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply]
      simpa only [cols, Matrix.col_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h0
    have hv0 : ∀ i : Fin k, v.ofLp i = 0 := Fintype.linearIndependent_iff.mp hLI v.ofLp hcomb
    exact hv_ne (by ext i; exact hv0 i)
  obtain ⟨b, hb_sub, hb_span, hb_LI⟩ := exists_linearIndependent ℝ (Set.range cols)
  have hb_top : Submodule.span ℝ b = ⊤ := by rw [hb_span]; exact hW_top
  have hfin_b : Set.Finite b := (Set.finite_range cols).subset hb_sub
  let : Fintype b := hfin_b.fintype
  let B : Module.Basis b ℝ (EuclideanSpace ℝ (Fin k)) :=
    Module.Basis.mk hb_LI (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_top])
  have hcard : Fintype.card b = k := by
    have h1 := Module.finrank_eq_card_basis B
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let eqv : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem_range : ∀ p : Fin k, ∃ j : Fin d, cols j = (eqv p).1 := fun p ↦ hb_sub (eqv p).2
  let efun : Fin k → Fin d := fun p ↦ Classical.choose (hmem_range p)
  have hefun_spec : ∀ p : Fin k, cols (efun p) = (eqv p).1 := fun p ↦
    Classical.choose_spec (hmem_range p)
  have hefun_inj : Function.Injective efun := fun p₁ p₂ heq ↦ by
    have h1 : (eqv p₁).1 = (eqv p₂).1 := by rw [← hefun_spec p₁, ← hefun_spec p₂, heq]
    exact eqv.injective (Subtype.ext h1)
  let e : Fin k ↪ Fin d := ⟨efun, hefun_inj⟩
  refine ⟨e, ?_⟩
  have hcol_LI : LinearIndependent ℝ (C.submatrix id e).col := by
    have hB_LI : LinearIndependent ℝ (fun p : Fin k ↦ cols (e p)) := by
      have : (fun p : Fin k ↦ cols (e p)) = (fun x : b ↦ (x : EuclideanSpace ℝ (Fin k))) ∘ eqv := by
        funext p; exact hefun_spec p
      rw [this]
      exact hb_LI.comp eqv eqv.injective
    rw [Fintype.linearIndependent_iff] at hB_LI ⊢
    intro c hc
    refine hB_LI c ?_
    ext i
    have hi := congr_fun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply,
      Matrix.submatrix_apply, id] at hi
    simpa [cols, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hi
  have hrow_t : LinearIndependent ℝ (C.submatrix id e)ᵀ.row := hcol_LI
  have hu : IsUnit (C.submatrix id e)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow_t)
  rw [Matrix.det_transpose] at hu
  exact isUnit_iff_ne_zero.mp hu

/-- Uniqueness of solution when a consistent subspace `W ≤ ℝᵈ⁺¹` has `finrank ℝ W ≥ d`. -/
theorem eq_of_orth_of_finrank_ge {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hdim : d ≤ Module.finrank ℝ W)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    (hx₁ : ∀ w ∈ W, ⟪w, homogenizePoint x₁⟫ = 0)
    (hx₂ : ∀ w ∈ W, ⟪w, homogenizePoint x₂⟫ = 0) :
    x₁ = x₂ := by
  have hLI : LinearIndependent ℝ (subspaceEqMatrix W).row :=
    subspaceEqMatrix_linearIndependent_rows ⟨x₁, hx₁⟩
  have hle : Module.finrank ℝ W ≤ d := by
    have := hLI.fintype_card_le_finrank
    simpa [Module.finrank_pi] using this
  have heq_dim : Module.finrank ℝ W = d := le_antisymm hle hdim
  have hC1 := (subspaceEqMatrix_mulVec_iff W x₁).mp hx₁
  have hC2 := (subspaceEqMatrix_mulVec_iff W x₂).mp hx₂
  have hdiff : subspaceEqMatrix W *ᵥ (x₁.ofLp - x₂.ofLp) = 0 := by
    rw [Matrix.mulVec_sub, hC1, hC2, sub_self]
  let e : Fin d ≃ Fin (Module.finrank ℝ W) := finCongr heq_dim.symm
  let M : Matrix (Fin d) (Fin d) ℝ := (subspaceEqMatrix W).submatrix e id
  have hM_LI : LinearIndependent ℝ M.row := hLI.comp e e.injective
  have hM_det : M.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hM_LI))
  have hM_diff : M *ᵥ (x₁.ofLp - x₂.ofLp) = 0 := by
    ext i
    simpa [M, Matrix.mulVec, dotProduct] using congr_fun hdiff (e i)
  have hzero : x₁.ofLp - x₂.ofLp = 0 := by
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det)
    calc x₁.ofLp - x₂.ofLp = 1 *ᵥ (x₁.ofLp - x₂.ofLp) := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ (x₁.ofLp - x₂.ofLp) := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ (x₁.ofLp - x₂.ofLp)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hM_diff]
      _ = 0 := Matrix.mulVec_zero _
  ext j
  exact sub_eq_zero.mp (congr_fun hzero j)

/-- Characterization of `generalViolatedCount` via `decB` without unfolding `Defs.lean`. -/
theorem generalViolatedCount_eq_filter_decB {d : ℕ} (L : GeneralLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalViolatedCount L x = (L.filter fun ab ↦ decB (ab.2 < ⟪ab.1, x⟫)).length := by
  induction L with
  | nil =>
    have ha := generalViolatedCount_append ([] : GeneralLP d) [] x
    simp only [List.nil_append] at ha
    simp only [List.filter_nil, List.length_nil]
    omega
  | cons ab tl ih =>
    have hc : ab :: tl = [ab] ++ tl := rfl
    rw [hc, generalViolatedCount_append, generalViolatedCount_singleton, ih]
    simp only [List.singleton_append, List.filter_cons]
    by_cases hlt : ab.2 < ⟪ab.1, x⟫
    · rw [decB_eq_true.mpr hlt]; simp [hlt]; omega
    · rw [decB_eq_false.mpr hlt]; simp [hlt]

/-- `generalViolatedCount L x = 0` iff every constraint in `L` is satisfied by `x`. -/
theorem generalViolatedCount_eq_zero_iff {d : ℕ} (L : GeneralLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalViolatedCount L x = 0 ↔ ∀ ab ∈ L, ⟪ab.1, x⟫ ≤ ab.2 := by
  rw [generalViolatedCount_eq_filter_decB, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h ab hab
    by_contra hlt
    exact h ab hab (decB_eq_true.mpr (lt_of_not_ge hlt))
  · intro h ab hab htrue
    exact not_lt.mpr (h ab hab) (decB_eq_true.mp htrue)

/-- `generalViolatedCount L x` is at most `L.length`. -/
theorem generalViolatedCount_le_length {d : ℕ} (L : GeneralLP d)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalViolatedCount L x ≤ L.length := by
  rw [generalViolatedCount_eq_filter_decB]
  exact List.length_filter_le _ _

end Papers.arxiv_2507_10946
