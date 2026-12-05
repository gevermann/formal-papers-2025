module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Core Definitions for the Random Access Problem in DNA Storage

Formalizes the foundational definitions, remark on column invariance, and finiteness/non-vacuity
properties from Section 2 (`Preliminaries`) of Boruchovsky et al., "Making It to First: The Random
Access Problem in DNA Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2501_12274.recoveryFamilyMatrix`,
  `Papers.arxiv_2501_12274.alphaCount`,
  `Papers.arxiv_2501_12274.betaCount`: column recovery sets and their cardinality counts.
* `Papers.arxiv_2501_12274.tauMatrix`, `Papers.arxiv_2501_12274.iidColMeasure`,
  `Papers.arxiv_2501_12274.tauExpMatrix`, `Papers.arxiv_2501_12274.TmaxMatrix`,
  `Papers.arxiv_2501_12274.TqnField`, `Papers.arxiv_2501_12274.Tqn`,
  `Papers.arxiv_2501_12274.Tq`, `Papers.arxiv_2501_12274.TAsymp`:
  Problem 1 random-access stopping times, expectations, and asymptotic infima.
* `Papers.arxiv_2501_12274.recoveryFamilyPG`, `Papers.arxiv_2501_12274.tauDist`,
  `Papers.arxiv_2501_12274.tauExpDist`, `Papers.arxiv_2501_12274.TmaxDist`,
  `Papers.arxiv_2501_12274.TbarField`, `Papers.arxiv_2501_12274.Tbar`:
  Problem 2 projective-point distribution formulation.
-/

public section

namespace Papers.arxiv_2501_12274

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Standard basis recovery families and subset counts -/

/-- Set of column-index subsets of `G` whose corresponding columns span the `i`-th standard basis
vector `Pi.single i 1`. -/
noncomputable def recoveryFamilyMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : Set (Finset (Fin n)) :=
  {S : Finset (Fin n) |
    (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F (G.col '' (S : Set (Fin n)))}

theorem recoveryFamilyMatrix_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    recoveryFamilyMatrix G i =
      {S : Finset (Fin n) |
        (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F (G.col '' (S : Set (Fin n)))} := by
  rfl

@[simp]
theorem mem_recoveryFamilyMatrix {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {i : Fin k} {S : Finset (Fin n)} :
    S ∈ recoveryFamilyMatrix G i ↔
      (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F (G.col '' (S : Set (Fin n))) := by
  rfl

theorem isUpperSet_recoveryFamilyMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    IsUpperSet (recoveryFamilyMatrix G i) := fun _ _ hsub hmem ↦
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hmem

theorem empty_notMem_recoveryFamilyMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    ∅ ∉ recoveryFamilyMatrix G i := by
  rw [mem_recoveryFamilyMatrix, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot]
  intro h
  have h0 : (Pi.single i (1 : F) : Fin k → F) i = 0 := congrFun h i
  simp at h0

theorem univ_mem_recoveryFamilyMatrix_of_rank_eq {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    Finset.univ ∈ recoveryFamilyMatrix G i := by
  rw [mem_recoveryFamilyMatrix, Finset.coe_univ, Set.image_univ]
  have hfin : Module.finrank F (Submodule.span F (Set.range G.col)) =
      Module.finrank F (Fin k → F) := by
    rw [← Matrix.rank_eq_finrank_span_cols, hG, Module.finrank_fin_fun]
  rw [Submodule.eq_top_of_finrank_eq hfin]
  trivial

/-- Number of `s`-element subsets of column indices of `G` that recover the `i`-th standard basis
vector. -/
noncomputable def alphaCount {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin n) // S.card = s ∧ S ∈ recoveryFamilyMatrix G i}

theorem alphaCount_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ) :
    alphaCount G i s =
      Nat.card {S : Finset (Fin n) // S.card = s ∧ S ∈ recoveryFamilyMatrix G i} := by rfl

theorem alphaCount_eq_card_filter {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ S ∈ recoveryFamilyMatrix G i] :
    alphaCount G i s =
      ((Finset.univ : Finset (Finset (Fin n))).filter
        fun S ↦ S.card = s ∧ S ∈ recoveryFamilyMatrix G i).card := by
  rw [alphaCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem alphaCount_eq_card_powersetCard {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ)
    [DecidablePred (· ∈ recoveryFamilyMatrix G i)] :
    alphaCount G i s =
      ((Finset.powersetCard s (Finset.univ : Finset (Fin n))).filter
        (· ∈ recoveryFamilyMatrix G i)).card := by
  rw [alphaCount_eq_card_filter]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

/-- Number of `s`-element subsets of column indices of `G` that do not recover the `i`-th standard
basis vector. -/
noncomputable def betaCount {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin n) // S.card = s ∧ S ∉ recoveryFamilyMatrix G i}

theorem betaCount_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ) :
    betaCount G i s =
      Nat.card {S : Finset (Fin n) // S.card = s ∧ S ∉ recoveryFamilyMatrix G i} := by rfl

theorem betaCount_eq_card_filter {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ S ∉ recoveryFamilyMatrix G i] :
    betaCount G i s =
      ((Finset.univ : Finset (Finset (Fin n))).filter
        fun S ↦ S.card = s ∧ S ∉ recoveryFamilyMatrix G i).card := by
  rw [betaCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem betaCount_eq_card_powersetCard {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ)
    [DecidablePred (· ∉ recoveryFamilyMatrix G i)] :
    betaCount G i s =
      ((Finset.powersetCard s (Finset.univ : Finset (Fin n))).filter
        (· ∉ recoveryFamilyMatrix G i)).card := by
  rw [betaCount_eq_card_filter]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

theorem alphaCount_add_betaCount {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (s : ℕ) :
    alphaCount G i s + betaCount G i s = n.choose s := by
  classical
  rw [alphaCount_eq_card_powersetCard, betaCount_eq_card_powersetCard,
    Finset.card_filter_add_card_filter_not, Finset.card_powersetCard, Finset.card_fin]

/-! ### Problem 1: Random access stopping times and optimal expectations -/

/-- Minimum number of column draws along a sample path `ω : ℕ → Fin n` until the sampled columns
of `G` span the `i`-th standard basis vector. -/
noncomputable def tauMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (ω : ℕ → Fin n) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun m x ↦ (Finset.range m).image x)
    (recoveryFamilyMatrix G i) 0 ω

theorem tauMatrix_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (ω : ℕ → Fin n) :
    tauMatrix G i ω =
      MeasureTheory.hittingAfter (fun m x ↦ (Finset.range m).image x)
        (recoveryFamilyMatrix G i) 0 ω := by rfl

private lemma hittingAfter_image_le_coe_iff {α : Type*} [DecidableEq α]
    {s : Set (Finset α)} (hs : IsUpperSet s) (ω : ℕ → α) (m : ℕ) :
    MeasureTheory.hittingAfter (fun t x ↦ (Finset.range t).image x) s 0 ω ≤ (m : WithTop ℕ) ↔
      (Finset.range m).image ω ∈ s := by
  refine (MeasureTheory.hittingAfter_le_iff (u := fun t x ↦ (Finset.range t).image x)
    (s := s) (n := 0) (i := m) (ω := ω)).trans ?_
  constructor
  · rintro ⟨j, hj, hmem⟩
    exact hs (Finset.image_subset_image (Finset.range_mono hj.2)) hmem
  · intro hmem
    exact ⟨m, ⟨Nat.zero_le m, le_rfl⟩, hmem⟩

private lemma coe_succ_le_hittingAfter_image_iff {α : Type*} [DecidableEq α]
    {s : Set (Finset α)} (hs : IsUpperSet s) (ω : ℕ → α) (m : ℕ) :
    ((m + 1 : ℕ) : WithTop ℕ) ≤
        MeasureTheory.hittingAfter (fun t x ↦ (Finset.range t).image x) s 0 ω ↔
      (Finset.range m).image ω ∉ s := by
  rw [← hittingAfter_image_le_coe_iff hs ω m, not_le]
  induction MeasureTheory.hittingAfter (fun t x ↦ (Finset.range t).image x) s 0 ω
    using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    exact WithTop.coe_le_coe.trans (Nat.succ_le_iff.trans WithTop.coe_lt_coe.symm)

theorem tauMatrix_le_coe_iff {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (ω : ℕ → Fin n) (m : ℕ) :
    tauMatrix G i ω ≤ (m : WithTop ℕ) ↔
      (Finset.range m).image ω ∈ recoveryFamilyMatrix G i := by
  rw [tauMatrix_def]
  exact hittingAfter_image_le_coe_iff (isUpperSet_recoveryFamilyMatrix G i) ω m

theorem coe_succ_le_tauMatrix_iff {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (ω : ℕ → Fin n) (m : ℕ) :
    ((m + 1 : ℕ) : WithTop ℕ) ≤ tauMatrix G i ω ↔
      (Finset.range m).image ω ∉ recoveryFamilyMatrix G i := by
  rw [tauMatrix_def]
  exact coe_succ_le_hittingAfter_image_iff (isUpperSet_recoveryFamilyMatrix G i) ω m

theorem one_le_tauMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (ω : ℕ → Fin n) :
    (1 : WithTop ℕ) ≤ tauMatrix G i ω := by
  rw [show (1 : WithTop ℕ) = ((0 + 1 : ℕ) : WithTop ℕ) by rfl, coe_succ_le_tauMatrix_iff,
    Finset.range_zero, Finset.image_empty]
  exact empty_notMem_recoveryFamilyMatrix G i

private lemma measurableSet_tauMatrix_le {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (m : ℕ) :
    MeasurableSet {ω : ℕ → Fin n | tauMatrix G i ω ≤ (m : WithTop ℕ)} := by
  have heq : {ω : ℕ → Fin n | tauMatrix G i ω ≤ (m : WithTop ℕ)} =
      (Finset.range m).restrict ⁻¹'
        {x : (Finset.range m → Fin n) |
          (Finset.univ : Finset (Finset.range m)).image x ∈ recoveryFamilyMatrix G i} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, tauMatrix_le_coe_iff]
    have himg : (Finset.range m).image ω =
        (Finset.univ : Finset (Finset.range m)).image ((Finset.range m).restrict ω) := by
      ext y
      simp [Finset.restrict_def]
    rw [himg]
  rw [heq]
  exact (Set.toFinite _).measurableSet.preimage (Finset.measurable_restrict _)

theorem measurable_tauMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    Measurable (tauMatrix G i) := by
  refine measurable_to_countable' fun t ↦ ?_
  induction t using WithTop.recTopCoe with
  | top =>
    have heq : (tauMatrix G i) ⁻¹' {⊤} =
        (⋃ m : ℕ, {ω : ℕ → Fin n | tauMatrix G i ω ≤ (m : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      cases tauMatrix G i ω with
      | top => simp
      | coe j =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
        exact ⟨j, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun m ↦ measurableSet_tauMatrix_le G i m).compl
  | coe m =>
    cases m with
    | zero =>
      convert measurableSet_tauMatrix_le G i 0 using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (bot_le : (⊥ : WithTop ℕ) ≤ tauMatrix G i ω)⟩
    | succ m =>
      convert (measurableSet_tauMatrix_le G i (m + 1)).diff (measurableSet_tauMatrix_le G i m)
        using 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      induction tauMatrix G i ω using WithTop.recTopCoe with
      | top =>
        constructor
        · intro h
          exact False.elim (WithTop.top_ne_coe h)
        · rintro ⟨h1, _⟩
          exact False.elim (WithTop.not_top_le_coe _ h1)
      | coe j =>
        refine WithTop.coe_inj.trans ⟨fun h ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
        · subst h
          exact ⟨le_rfl, fun hle ↦ (Nat.not_succ_le_self m) (WithTop.coe_le_coe.mp hle)⟩
        · have hj1 : j ≤ m + 1 := WithTop.coe_le_coe.mp h2
          have hj2 : ¬ j ≤ m := fun hle ↦ h3 (WithTop.coe_le_coe.mpr hle)
          omega

/-- Product measure modeling i.i.d. uniform draws from `Fin n`. -/
noncomputable def iidColMeasure (n : ℕ) [NeZero n] : MeasureTheory.Measure (ℕ → Fin n) :=
  MeasureTheory.Measure.infinitePiNat fun _ ↦
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))

theorem iidColMeasure_def (n : ℕ) [NeZero n] :
    iidColMeasure n =
      MeasureTheory.Measure.infinitePiNat fun _ ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) := by rfl

instance isProbabilityMeasure_iidColMeasure (n : ℕ) [NeZero n] :
    MeasureTheory.IsProbabilityMeasure (iidColMeasure n) := by
  rw [iidColMeasure_def]
  infer_instance

theorem iidColMeasure_eq_infinitePi (n : ℕ) [NeZero n] :
    iidColMeasure n =
      MeasureTheory.Measure.infinitePi fun _ ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) := by
  rw [iidColMeasure_def]
  let μ : ℕ → Measure (Fin n) := fun _ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))
  exact (MeasureTheory.Measure.isProjectiveLimit_infinitePiNat μ).unique
    (MeasureTheory.Measure.isProjectiveLimit_infinitePi μ)

/-- Expected number of column draws to recover the `i`-th standard basis vector from `G`, or `⊤`
if `n = 0`. -/
noncomputable def tauExpMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : ℝ≥0∞ :=
  if hn : 0 < n then
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ∫⁻ ω, ENat.toENNReal (tauMatrix G i ω) ∂iidColMeasure n
  else ⊤

theorem tauExpMatrix_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    tauExpMatrix G i =
      if hn : 0 < n then
        have : NeZero n := ⟨Nat.ne_of_gt hn⟩
        ∫⁻ ω, ENat.toENNReal (tauMatrix G i ω) ∂iidColMeasure n
      else ⊤ := by rfl

theorem tauExpMatrix_eq_of_pos {F : Type*} [Field F] {k n : ℕ} (hn : 0 < n) [NeZero n]
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    tauExpMatrix G i = ∫⁻ ω, ENat.toENNReal (tauMatrix G i ω) ∂iidColMeasure n := by
  rw [tauExpMatrix_def, dite_eq_left hn]

theorem tauExpMatrix_eq_top_of_zero {F : Type*} [Field F] {k : ℕ}
    (G : Matrix (Fin k) (Fin 0) F) (i : Fin k) :
    tauExpMatrix G i = ⊤ := by
  rw [tauExpMatrix_def, dite_eq_right (lt_irrefl 0)]

/-- Worst-case expected number of column draws over all `k` information strands for matrix `G`. -/
noncomputable def TmaxMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : ℝ≥0∞ :=
  ⨆ i : Fin k, tauExpMatrix G i

theorem TmaxMatrix_def {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    TmaxMatrix G = ⨆ i : Fin k, tauExpMatrix G i := by rfl

theorem tauExpMatrix_le_TmaxMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    tauExpMatrix G i ≤ TmaxMatrix G := by
  rw [TmaxMatrix_def]
  exact le_iSup (fun j ↦ tauExpMatrix G j) i

theorem TmaxMatrix_le_iff {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {b : ℝ≥0∞} :
    TmaxMatrix G ≤ b ↔ ∀ i : Fin k, tauExpMatrix G i ≤ b := by
  rw [TmaxMatrix_def]
  exact iSup_le_iff

/-- Minimum worst-case random access expectation among all full-rank `k × n` matrices over `F`. -/
noncomputable def TqnField (F : Type*) [Field F] (n k : ℕ) : ℝ≥0∞ :=
  ⨅ (G : Matrix (Fin k) (Fin n) F) (_ : G.rank = k), TmaxMatrix G

theorem TqnField_def (F : Type*) [Field F] (n k : ℕ) :
    TqnField F n k = ⨅ (G : Matrix (Fin k) (Fin n) F) (_ : G.rank = k), TmaxMatrix G := by rfl

theorem TqnField_le_of_rank_eq {F : Type*} [Field F] {n k : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    TqnField F n k ≤ TmaxMatrix G := by
  rw [TqnField_def]
  exact iInf₂_le G hG

/-- Minimum worst-case random access expectation over all `k × n` full-rank matrices over finite
fields of cardinality `q`. -/
noncomputable def Tqn (q n k : ℕ) : ℝ≥0∞ :=
  ⨅ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fintype.card F = q), TqnField F n k

theorem Tqn_def (q n k : ℕ) :
    Tqn q n k =
      ⨅ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fintype.card F = q), TqnField F n k := by
  rfl

theorem Tqn_le_TqnField {F : Type} [Field F] [Fintype F] {q n k : ℕ}
    (hcard : Fintype.card F = q) :
    Tqn q n k ≤ TqnField F n k := by
  rw [Tqn_def]
  exact iInf_le_of_le F <| iInf_le_of_le ‹_› <| iInf_le_of_le ‹_› <| iInf_le _ hcard

/-- Asymptotic infimum of `Tqn q n k` as block length `n` tends to infinity. -/
noncomputable def Tq (q k : ℕ) : ℝ≥0∞ :=
  Filter.liminf (fun n ↦ Tqn q n k) Filter.atTop

theorem Tq_def (q k : ℕ) :
    Tq q k = Filter.liminf (fun n ↦ Tqn q n k) Filter.atTop := by rfl

/-- Asymptotic infimum of `Tq q k` as the prime power `q` tends to infinity. -/
noncomputable def TAsymp (k : ℕ) : ℝ≥0∞ :=
  Filter.liminf (fun q ↦ Tq q k) (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q})

theorem TAsymp_def (k : ℕ) :
    TAsymp k = Filter.liminf (fun q ↦ Tq q k)
      (Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}) := by
  rfl

/-! ### Problem 2: Projective-point distribution formulation -/

/-- Set of finite subsets of projective points `Projectivization F (Fin k → F)` whose spanned
subspace contains the `i`-th standard basis vector. -/
noncomputable def recoveryFamilyPG {F : Type*} [Field F] {k : ℕ} (i : Fin k) :
    Set (Finset (Projectivization F (Fin k → F))) :=
  {S : Finset (Projectivization F (Fin k → F)) |
    (Pi.single i (1 : F) : Fin k → F) ∈
      (⨆ P ∈ S, P.submodule : Submodule F (Fin k → F))}

theorem recoveryFamilyPG_def {F : Type*} [Field F] {k : ℕ} (i : Fin k) :
    recoveryFamilyPG (F := F) i =
      {S : Finset (Projectivization F (Fin k → F)) |
        (Pi.single i (1 : F) : Fin k → F) ∈
          (⨆ P ∈ S, P.submodule : Submodule F (Fin k → F))} := by rfl

@[simp]
theorem mem_recoveryFamilyPG {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    (S : Finset (Projectivization F (Fin k → F))) :
    S ∈ recoveryFamilyPG i ↔
      (Pi.single i (1 : F) : Fin k → F) ∈
        (⨆ P ∈ S, P.submodule : Submodule F (Fin k → F)) := by rfl

theorem mem_recoveryFamilyPG_iff_span_rep {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    (S : Finset (Projectivization F (Fin k → F))) :
    S ∈ recoveryFamilyPG i ↔
      (Pi.single i (1 : F) : Fin k → F) ∈
        Submodule.span F
          (Projectivization.rep '' (S : Set (Projectivization F (Fin k → F)))) := by
  have hsup : (⨆ P ∈ S, P.submodule : Submodule F (Fin k → F)) =
      Submodule.span F (Projectivization.rep '' (S : Set (Projectivization F (Fin k → F)))) := by
    have hpt : ∀ P : Projectivization F (Fin k → F), P.submodule = Submodule.span F {P.rep} :=
      fun P ↦ P.submodule_eq
    simp_rw [hpt, ← Submodule.span_iUnion]
    congr 1
    ext v
    simp [eq_comm]
  rw [mem_recoveryFamilyPG, hsup]

theorem isUpperSet_recoveryFamilyPG {F : Type*} [Field F] {k : ℕ} (i : Fin k) :
    IsUpperSet (recoveryFamilyPG (F := F) i) := fun S₁ S₂ hsub hmem ↦ by
  rw [mem_recoveryFamilyPG_iff_span_rep] at hmem ⊢
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) hmem

theorem empty_notMem_recoveryFamilyPG {F : Type*} [Field F] {k : ℕ} (i : Fin k) :
    ∅ ∉ recoveryFamilyPG (F := F) i := by
  rw [mem_recoveryFamilyPG_iff_span_rep, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot]
  intro h
  have h0 : (Pi.single i (1 : F) : Fin k → F) i = 0 := congrFun h i
  simp at h0

/-- Minimum number of i.i.d. draws of projective points until their span contains the `i`-th
standard basis vector. -/
noncomputable def tauDist {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    (ω : ℕ → Projectivization F (Fin k → F)) : WithTop ℕ := by
  classical
  exact MeasureTheory.hittingAfter (fun m x ↦ (Finset.range m).image x)
    (recoveryFamilyPG i) 0 ω

theorem tauDist_def {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    [DecidableEq (Projectivization F (Fin k → F))]
    (ω : ℕ → Projectivization F (Fin k → F)) :
    tauDist i ω =
      MeasureTheory.hittingAfter (fun m x ↦ (Finset.range m).image x)
        (recoveryFamilyPG i) 0 ω := by
  rw [tauDist]
  congr 1
  funext m x
  ext P
  simp

theorem tauDist_le_coe_iff {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    [DecidableEq (Projectivization F (Fin k → F))]
    (ω : ℕ → Projectivization F (Fin k → F)) (m : ℕ) :
    tauDist i ω ≤ (m : WithTop ℕ) ↔ (Finset.range m).image ω ∈ recoveryFamilyPG i := by
  rw [tauDist_def]
  exact hittingAfter_image_le_coe_iff (isUpperSet_recoveryFamilyPG i) ω m

theorem coe_succ_le_tauDist_iff {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    [DecidableEq (Projectivization F (Fin k → F))]
    (ω : ℕ → Projectivization F (Fin k → F)) (m : ℕ) :
    ((m + 1 : ℕ) : WithTop ℕ) ≤ tauDist i ω ↔ (Finset.range m).image ω ∉ recoveryFamilyPG i := by
  rw [tauDist_def]
  exact coe_succ_le_hittingAfter_image_iff (isUpperSet_recoveryFamilyPG i) ω m

theorem one_le_tauDist {F : Type*} [Field F] {k : ℕ} (i : Fin k)
    (ω : ℕ → Projectivization F (Fin k → F)) :
    (1 : WithTop ℕ) ≤ tauDist i ω := by
  classical
  rw [show (1 : WithTop ℕ) = ((0 + 1 : ℕ) : WithTop ℕ) by rfl, coe_succ_le_tauDist_iff,
    Finset.range_zero, Finset.image_empty]
  exact empty_notMem_recoveryFamilyPG i

/-- Expected number of i.i.d. projective-point draws from `μ` needed to recover the `i`-th
standard basis vector. -/
noncomputable def tauExpDist {F : Type*} [Field F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) : ℝ≥0∞ :=
  let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
  ∫⁻ ω, ENat.toENNReal (tauDist i ω)
    ∂(MeasureTheory.Measure.infinitePiNat fun _ ↦ μ.toMeasure)

theorem tauExpDist_def {F : Type*} [Field F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) :
    tauExpDist μ i =
      let _ : MeasurableSpace (Projectivization F (Fin k → F)) := ⊤
      ∫⁻ ω, ENat.toENNReal (tauDist i ω)
        ∂(MeasureTheory.Measure.infinitePiNat fun _ ↦ μ.toMeasure) := by rfl

theorem tauExpDist_eq_lintegral {F : Type*} [Field F] {k : ℕ}
    {m : MeasurableSpace (Projectivization F (Fin k → F))} (hm : m = ⊤)
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) :
    tauExpDist μ i =
      @MeasureTheory.lintegral (ℕ → Projectivization F (Fin k → F))
        (@MeasurableSpace.pi ℕ (fun _ ↦ Projectivization F (Fin k → F)) fun _ ↦ m)
        (@MeasureTheory.Measure.infinitePiNat (fun _ ↦ Projectivization F (Fin k → F))
          (fun _ ↦ m) (fun _ ↦ @PMF.toMeasure _ m μ)
          (fun _ ↦ @PMF.toMeasure.isProbabilityMeasure _ m μ))
        (fun ω ↦ ENat.toENNReal (tauDist i ω)) := by
  subst hm
  rfl

/-- Worst-case expected number of projective-point draws over all `k` information strands under
distribution `μ`. -/
noncomputable def TmaxDist (F : Type*) [Field F] (k : ℕ)
    (μ : PMF (Projectivization F (Fin k → F))) : ℝ≥0∞ :=
  ⨆ i : Fin k, tauExpDist μ i

theorem TmaxDist_def (F : Type*) [Field F] (k : ℕ)
    (μ : PMF (Projectivization F (Fin k → F))) :
    TmaxDist F k μ = ⨆ i : Fin k, tauExpDist μ i := by rfl

theorem tauExpDist_le_TmaxDist {F : Type*} [Field F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) (i : Fin k) :
    tauExpDist μ i ≤ TmaxDist F k μ := by
  rw [TmaxDist_def]
  exact le_iSup (fun j ↦ tauExpDist μ j) i

theorem TmaxDist_le_iff {F : Type*} [Field F] {k : ℕ}
    {μ : PMF (Projectivization F (Fin k → F))} {b : ℝ≥0∞} :
    TmaxDist F k μ ≤ b ↔ ∀ i : Fin k, tauExpDist μ i ≤ b := by
  rw [TmaxDist_def]
  exact iSup_le_iff

/-- Infimum of worst-case random access expectation over all probability distributions on
`Projectivization F (Fin k → F)`. -/
noncomputable def TbarField (F : Type*) [Field F] (k : ℕ) : ℝ≥0∞ :=
  ⨅ μ : PMF (Projectivization F (Fin k → F)), TmaxDist F k μ

theorem TbarField_def (F : Type*) [Field F] (k : ℕ) :
    TbarField F k = ⨅ μ : PMF (Projectivization F (Fin k → F)), TmaxDist F k μ := by rfl

theorem TbarField_le {F : Type*} [Field F] {k : ℕ}
    (μ : PMF (Projectivization F (Fin k → F))) :
    TbarField F k ≤ TmaxDist F k μ := by
  rw [TbarField_def]
  exact iInf_le _ μ

/-- Infimum of `TbarField F k` over all finite fields `F` of cardinality `q`. -/
noncomputable def Tbar (q k : ℕ) : ℝ≥0∞ :=
  ⨅ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fintype.card F = q), TbarField F k

theorem Tbar_def (q k : ℕ) :
    Tbar q k =
      ⨅ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Fintype.card F = q), TbarField F k := by rfl

theorem Tbar_le_TbarField {F : Type} [Field F] [Fintype F] {q k : ℕ}
    (hcard : Fintype.card F = q) :
    Tbar q k ≤ TbarField F k := by
  rw [Tbar_def]
  exact iInf_le_of_le F <| iInf_le_of_le ‹_› <| iInf_le_of_le ‹_› <| iInf_le _ hcard

/-! ### Remark 1: Invariance under column permutations and nonzero column scaling -/

theorem tauExpMatrix_submatrix_equiv {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (σ : Fin n ≃ Fin n) (i : Fin k) :
    tauExpMatrix (G.submatrix id σ) i = tauExpMatrix G i := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    rw [tauExpMatrix_eq_of_pos hn, tauExpMatrix_eq_of_pos hn,
      MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt _
        (measurable_tauMatrix (G.submatrix id σ) i),
      MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt _ (measurable_tauMatrix G i)]
    let Φ : (ℕ → Fin n) → (ℕ → Fin n) := fun ω m ↦ σ (ω m)
    have hΦmeas : Measurable Φ := by fun_prop
    have hΦmap : (iidColMeasure n).map Φ = iidColMeasure n := by
      rw [iidColMeasure_eq_infinitePi,
        Measure.infinitePi_map_pi (fun _ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))
          (fun _ ↦ measurable_of_finite _)]
      simp_rw [Equiv.map_uniformOn_univ σ]
    refine tsum_congr fun m ↦ ?_
    have hset : {ω : ℕ → Fin n | (m : WithTop ℕ) < tauMatrix (G.submatrix id σ) i ω} =
        Φ ⁻¹' {ω : ℕ → Fin n | (m : WithTop ℕ) < tauMatrix G i ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← not_le, tauMatrix_le_coe_iff,
        mem_recoveryFamilyMatrix]
      have himg : (G.submatrix id σ).col ''
          (((Finset.range m).image ω : Finset (Fin n)) : Set (Fin n)) =
          G.col '' (((Finset.range m).image (Φ ω) : Finset (Fin n)) : Set (Fin n)) := by
        ext v
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Φ]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨σ (ω a), ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨ω a, ⟨a, ha, rfl⟩, rfl⟩
      rw [himg]
    have hmeas_gt : MeasurableSet {ω : ℕ → Fin n | (m : WithTop ℕ) < tauMatrix G i ω} := by
      convert (measurableSet_tauMatrix_le G i m).compl using 1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hset, ← Measure.map_apply hΦmeas hmeas_gt, hΦmap]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [tauExpMatrix_eq_top_of_zero, tauExpMatrix_eq_top_of_zero]

theorem TmaxMatrix_submatrix_equiv {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (σ : Fin n ≃ Fin n) :
    TmaxMatrix (G.submatrix id σ) = TmaxMatrix G := by
  simp only [TmaxMatrix_def]
  exact iSup_congr fun i ↦ tauExpMatrix_submatrix_equiv G σ i

theorem recoveryFamilyMatrix_colScale {F : Type*} [Field F] {k n : ℕ}
    {G G' : Matrix (Fin k) (Fin n) F} {c : Fin n → F}
    (hc : ∀ j, c j ≠ 0) (hcol : ∀ j, G'.col j = c j • G.col j) (i : Fin k) :
    recoveryFamilyMatrix G' i = recoveryFamilyMatrix G i := by
  ext S
  simp only [mem_recoveryFamilyMatrix]
  have hspan : Submodule.span F (G'.col '' (S : Set (Fin n))) =
      Submodule.span F (G.col '' (S : Set (Fin n))) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨j, hj, rfl⟩
      rw [hcol j]
      exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      have hinv : G.col j = (c j)⁻¹ • G'.col j := by
        rw [hcol j, inv_smul_smul₀ (hc j)]
      rw [hinv]
      exact Submodule.smul_mem _ (c j)⁻¹ (Submodule.subset_span ⟨j, hj, rfl⟩)
  rw [hspan]

theorem recoveryFamilyMatrix_colScale_of {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {c : Fin n → F} (hc : ∀ j, c j ≠ 0) (i : Fin k) :
    recoveryFamilyMatrix (Matrix.of fun r j ↦ c j * G r j) i = recoveryFamilyMatrix G i :=
  recoveryFamilyMatrix_colScale hc
    (fun j ↦ by ext r; simp [Matrix.col_apply, Pi.smul_apply, smul_eq_mul]) i

theorem tauExpMatrix_colScale {F : Type*} [Field F] {k n : ℕ}
    {G G' : Matrix (Fin k) (Fin n) F} {c : Fin n → F}
    (hc : ∀ j, c j ≠ 0) (hcol : ∀ j, G'.col j = c j • G.col j) (i : Fin k) :
    tauExpMatrix G' i = tauExpMatrix G i := by
  have hfam := recoveryFamilyMatrix_colScale hc hcol i
  simp only [tauExpMatrix_def, tauMatrix_def, hfam]

theorem tauExpMatrix_colScale_of {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {c : Fin n → F} (hc : ∀ j, c j ≠ 0) (i : Fin k) :
    tauExpMatrix (Matrix.of fun r j ↦ c j * G r j) i = tauExpMatrix G i :=
  tauExpMatrix_colScale hc
    (fun j ↦ by ext r; simp [Matrix.col_apply, Pi.smul_apply, smul_eq_mul]) i

theorem TmaxMatrix_colScale {F : Type*} [Field F] {k n : ℕ}
    {G G' : Matrix (Fin k) (Fin n) F} {c : Fin n → F}
    (hc : ∀ j, c j ≠ 0) (hcol : ∀ j, G'.col j = c j • G.col j) :
    TmaxMatrix G' = TmaxMatrix G := by
  simp only [TmaxMatrix_def]
  exact iSup_congr fun i ↦ tauExpMatrix_colScale hc hcol i

theorem TmaxMatrix_colScale_of {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {c : Fin n → F} (hc : ∀ j, c j ≠ 0) :
    TmaxMatrix (Matrix.of fun r j ↦ c j * G r j) = TmaxMatrix G :=
  TmaxMatrix_colScale hc
    (fun j ↦ by ext r; simp [Matrix.col_apply, Pi.smul_apply, smul_eq_mul])

theorem alphaCount_colScale {F : Type*} [Field F] {k n : ℕ}
    {G G' : Matrix (Fin k) (Fin n) F} {c : Fin n → F}
    (hc : ∀ j, c j ≠ 0) (hcol : ∀ j, G'.col j = c j • G.col j) (i : Fin k) (s : ℕ) :
    alphaCount G' i s = alphaCount G i s := by
  rw [alphaCount_def, alphaCount_def, recoveryFamilyMatrix_colScale hc hcol i]

theorem betaCount_colScale {F : Type*} [Field F] {k n : ℕ}
    {G G' : Matrix (Fin k) (Fin n) F} {c : Fin n → F}
    (hc : ∀ j, c j ≠ 0) (hcol : ∀ j, G'.col j = c j • G.col j) (i : Fin k) (s : ℕ) :
    betaCount G' i s = betaCount G i s := by
  rw [betaCount_def, betaCount_def, recoveryFamilyMatrix_colScale hc hcol i]

/-! ### Finiteness and non-vacuity guards -/

private lemma pos_width_of_rank_eq {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (hk : 0 < k) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  have hzero : G.rank = 0 := by
    rw [Matrix.rank_eq_finrank_span_cols, Set.range_eq_empty, Submodule.span_empty, finrank_bot]
  omega

theorem tauExpMatrix_ne_top_of_rank_eq {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) (i : Fin k) :
    tauExpMatrix G i ≠ ⊤ := by
  have hk : 0 < k := Fin.pos i
  have hn : 0 < n := pos_width_of_rank_eq hG hk
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [tauExpMatrix_eq_of_pos hn]
  refine ne_of_lt ?_
  have hmeas : Measurable (tauMatrix G i) := measurable_tauMatrix G i
  have hle := MeasureTheory.lintegral_toENNReal_le_mul_tsum_measure_ge_mul
    (iidColMeasure n) hmeas (m := n + 1) (Nat.succ_pos n)
  let e : ℕ × Fin (n + 1) ≃ ℕ :=
    { toFun := fun p ↦ p.1 * (n + 1) + p.2.1
      invFun := fun m ↦ (m / (n + 1), ⟨m % (n + 1), Nat.mod_lt m (Nat.succ_pos n)⟩)
      left_inv := fun ⟨j, r, hr⟩ ↦ by
        have hmul : j * (n + 1) + r = r + (n + 1) * j := by rw [Nat.mul_comm, Nat.add_comm]
        ext
        · simp [hmul, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hr]
        · simp [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      right_inv := fun m ↦ by
        simpa [Nat.mul_comm] using Nat.div_add_mod m (n + 1) }
  let φ : (ℕ → Fin n) → (ℕ → Fin (n + 1) → Fin n) :=
    fun ω j r ↦ ω (j * (n + 1) + r.1)
  have hφ_eq : φ = (MeasurableEquiv.curry ℕ (Fin (n + 1)) (Fin n)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Fin n) e).symm := by
    ext ω j r
    rfl
  let μ₀ : Measure (Fin (n + 1) → Fin n) :=
    Measure.infinitePi fun _ : Fin (n + 1) ↦ uniformOn (Set.univ : Set (Fin n))
  have hφ_map : (iidColMeasure n).map φ = Measure.infinitePi fun _ : ℕ ↦ μ₀ := by
    rw [iidColMeasure_eq_infinitePi, hφ_eq, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have hmap1 : (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n))).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Fin n) e).symm =
        Measure.infinitePi fun _ : ℕ × Fin (n + 1) ↦ uniformOn (Set.univ : Set (Fin n)) := by
      rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
      have hsymm : ((MeasurableEquiv.piCongrLeft (fun _ ↦ Fin n) e).symm).symm =
          MeasurableEquiv.piCongrLeft (fun _ ↦ Fin n) e := rfl
      rw [hsymm]
      exact (Measure.infinitePi_map_piCongrLeft
        (fun _ ↦ uniformOn (Set.univ : Set (Fin n))) e).symm
    rw [hmap1]
    exact Measure.infinitePi_map_curry (fun _ _ ↦ uniformOn (Set.univ : Set (Fin n)))
  let T : Set (Fin (n + 1) → Fin n) :=
    {f | ∃ r : Fin n, f ⟨r.1, Nat.lt_succ_of_lt r.2⟩ ≠ r}
  have hT_compl : Tᶜ =
      ((Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < n : Finset (Fin (n + 1))) : Set _).pi
        (fun x ↦ if hx : x.1 < n then ({⟨x.1, hx⟩} : Set (Fin n)) else Set.univ) := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_not, Set.mem_pi,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T]
    constructor
    · intro hf x hx
      rw [dite_eq_left hx, Set.mem_singleton_iff]
      simpa using hf ⟨x.1, hx⟩
    · intro hf r
      have hmem := hf ⟨r.1, Nat.lt_succ_of_lt r.2⟩ r.2
      rw [dite_eq_left r.2, Set.mem_singleton_iff] at hmem
      exact hmem
  have hμ₀_compl : μ₀ Tᶜ = (n : ℝ≥0∞)⁻¹ ^ n := by
    rw [hT_compl, Measure.infinitePi_pi _ (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    have hcard : (Finset.univ.filter fun x : Fin (n + 1) ↦ x.1 < n).card = n := by
      have himg : Finset.univ.filter (fun x : Fin (n + 1) ↦ x.1 < n) =
          Finset.univ.image (Fin.castSucc) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
          Fin.val_castSucc]
        exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
      rw [himg, Finset.card_image_of_injective _ (Fin.castSucc_injective n), Finset.card_fin]
    have hprod : ∀ x ∈ Finset.univ.filter (fun x : Fin (n + 1) ↦ x.1 < n),
        uniformOn (Set.univ : Set (Fin n))
          (if hx : x.1 < n then ({⟨x.1, hx⟩} : Set (Fin n)) else Set.univ) =
          (n : ℝ≥0∞)⁻¹ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [dite_eq_left hx, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin, one_div]
    rw [Finset.prod_congr rfl hprod, Finset.prod_const, hcard]
  let p : ℝ≥0∞ := 1 - (n : ℝ≥0∞)⁻¹ ^ n
  have hμ₀_T : μ₀ T = p := by
    have hprob : IsProbabilityMeasure μ₀ := inferInstance
    have hcompl := prob_compl_eq_one_sub (μ := μ₀) (Set.toFinite Tᶜ).measurableSet
    rw [compl_compl, hμ₀_compl] at hcompl
    exact hcompl
  have hp_lt_one : p < 1 := by
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
    refine pow_ne_zero n ?_
    simp
  have hbound : ∀ t : ℕ,
      iidColMeasure n {ω | ((t * (n + 1) : ℕ) : WithTop ℕ) ≤ tauMatrix G i ω} ≤ p ^ t := by
    intro t
    have hsub : {ω : ℕ → Fin n | ((t * (n + 1) : ℕ) : WithTop ℕ) ≤ tauMatrix G i ω} ⊆
        φ ⁻¹' ((Finset.range t : Set ℕ).pi fun _ ↦ T) := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      intro j hj
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_exists, not_not, T, φ] at hnot
      have hpos_t : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
      have hsub_univ : Finset.univ ⊆ (Finset.range (t * (n + 1) - 1)).image ω := by
        intro r _
        rw [Finset.mem_image]
        refine ⟨j * (n + 1) + r.1, Finset.mem_range.mpr ?_, hnot r⟩
        have hjle : j + 1 ≤ t := hj
        have hrlt : r.1 < n := r.2
        have hstep1 : j * (n + 1) + r.1 + 1 < (j + 1) * (n + 1) := by
          rw [Nat.add_mul, one_mul]
          omega
        have hstep2 : (j + 1) * (n + 1) ≤ t * (n + 1) := Nat.mul_le_mul_right _ hjle
        have hlt_prod : j * (n + 1) + r.1 + 1 < t * (n + 1) := lt_of_lt_of_le hstep1 hstep2
        omega
      have hmem : (Finset.range (t * (n + 1) - 1)).image ω ∈ recoveryFamilyMatrix G i :=
        isUpperSet_recoveryFamilyMatrix G i hsub_univ
          (univ_mem_recoveryFamilyMatrix_of_rank_eq hG i)
      have hle_tau : tauMatrix G i ω ≤ ((t * (n + 1) - 1 : ℕ) : WithTop ℕ) :=
        (tauMatrix_le_coe_iff G i ω _).mpr hmem
      have hlt : ((t * (n + 1) - 1 : ℕ) : WithTop ℕ) < ((t * (n + 1) : ℕ) : WithTop ℕ) := by
        norm_cast
        have : 0 < t * (n + 1) := Nat.mul_pos hpos_t (Nat.succ_pos n)
        omega
      exact (lt_of_le_of_lt (le_trans hω hle_tau) hlt).false
    calc iidColMeasure n {ω | ((t * (n + 1) : ℕ) : WithTop ℕ) ≤ tauMatrix G i ω}
        ≤ iidColMeasure n (φ ⁻¹' ((Finset.range t : Set ℕ).pi fun _ ↦ T)) := measure_mono hsub
      _ = ((iidColMeasure n).map φ) ((Finset.range t : Set ℕ).pi fun _ ↦ T) := by
          rw [Measure.map_apply (by fun_prop)
            (.pi (Finset.countable_toSet _) fun _ _ ↦ (Set.toFinite _).measurableSet)]
      _ = (Measure.infinitePi fun _ : ℕ ↦ μ₀) ((Finset.range t : Set ℕ).pi fun _ ↦ T) := by
          rw [hφ_map]
      _ = p ^ t := by
          rw [Measure.infinitePi_pi _ fun _ _ ↦ (Set.toFinite _).measurableSet,
            Finset.prod_const, Finset.card_range, hμ₀_T]
  have htsum_le : ∑' t : ℕ, iidColMeasure n
      {ω | ((t * (n + 1) : ℕ) : WithTop ℕ) ≤ tauMatrix G i ω} ≤ ∑' t : ℕ, p ^ t :=
    tsum_le_tsum hbound
  refine lt_of_le_of_lt (hle.trans (mul_le_mul_right htsum_le _)) ?_
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (tsum_geometric_lt_top.mpr hp_lt_one)

theorem TmaxMatrix_ne_top_of_rank_eq {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : G.rank = k) :
    TmaxMatrix G ≠ ⊤ := by
  rw [TmaxMatrix_def]
  refine ne_of_lt (iSup_lt_iff.mpr ?_)
  cases k with
  | zero => exact ⟨0, ENNReal.zero_lt_top, fun i ↦ Fin.elim0 i⟩
  | succ k =>
    let b : ℝ≥0∞ := Finset.univ.sup fun i : Fin (k + 1) ↦ tauExpMatrix G i
    have hb : b < ⊤ := (Finset.sup_lt_iff (bot_lt_top : (⊥ : ℝ≥0∞) < ⊤)).mpr fun i _ ↦
      (tauExpMatrix_ne_top_of_rank_eq hG i).lt_top
    exact ⟨b, hb, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩

theorem Tqn_ne_top_of_isPrimePow_of_le {q n k : ℕ}
    (hq : IsPrimePow q) (hkn : k ≤ n) :
    Tqn q n k ≠ ⊤ := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, m, hp, hm, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let F : Type := GaloisField p m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm.ne'
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hrank : G.rank = k := by
    have hspan : Submodule.span F (Set.range G.col) = ⊤ := by
      refine eq_top_iff.mpr fun v _ ↦ ?_
      have hsingle : ∀ i : Fin k,
          (Pi.single i (1 : F) : Fin k → F) ∈ Submodule.span F (Set.range G.col) := by
        intro i
        refine Submodule.subset_span ?_
        refine ⟨⟨i.1, lt_of_lt_of_le i.2 hkn⟩, ?_⟩
        ext r
        simp [G, Matrix.col_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
      have hv : v = ∑ i : Fin k, v i • (Pi.single i (1 : F) : Fin k → F) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hsingle i)
    rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]
  have hle : Tqn (p ^ m) n k ≤ TmaxMatrix G :=
    (Tqn_le_TqnField hcard).trans (TqnField_le_of_rank_eq hrank)
  exact ne_top_of_le_ne_top (TmaxMatrix_ne_top_of_rank_eq hrank) hle

end Papers.arxiv_2501_12274
