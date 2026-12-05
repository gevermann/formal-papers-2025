module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Islas, Benjamín A. Itzá Ortiz, Rocío
   Leonel, "Generalized cell maps", arXiv:2501.14126, https://arxiv.org/abs/2501.14126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14126.Examples
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples to Literal Statements (`arXiv:2501.14126`)

This module formalizes compiling counterexamples establishing the necessity of the extra hypotheses
and statement adjustments documented in `README.md#formalization-notes` for Carlos Islas,
Benjamín A. Itzá-Ortiz, and Rocío Leonel, *Generalized cell maps*
(`main.tex`, `arXiv:2501.14126`):

1. `liftF2_hasNeighborhoodSep_continuous_no_lift`: refutes the literal statement of Theorem
   `\label{liftF}` (2) (`main.tex:469–473`) on g-cell structures `liftF2G` and `liftF2H` both
   satisfying `HasNeighborhoodSep`, levelwise equivalence relations, and compact Hausdorff levels.
2. `closecells1b_counterexample`: refutes the unguarded literal statement of Lemma
   `\label{closecells}` (1b) (`main.tex:719`) on Debski–Tymchatyn cell structures `closeG` and
   `closeH` when the slice `f(y_i) ∩ H_k` is empty.
3. `propGCellMap_inducedThread_counterexample`: refutes Proposition `\label{prop:gcellmap}`'s
   thread-selection claim (`main.tex:839–846`) when levelwise relations on `H_k` fail transitivity
   even though `H` is a g-cell structure.
4. `singleSummandUSC_gcellMap_discontinuous_inducedThread`: strengthens
   `Topology.exists_singleSummandUpper_not_upperHemicontinuous` to an actual `IsGCellMap` with
   singleton diagonal slices, refuting the literal single-summand semicontinuity wording of
   `main.tex:185, 984–1000`.
5. `thmLast_counterexample`: refutes the literal statement of Theorem `\label{thm:last}`
   (`main.tex:1012–1035`) when `H_0` (1-based `H_1`) is a simplex and singleton point-pullback
   slices are compact, Hausdorff, and nonempty, yet ball-pullback slices fail to be simplices.

## Main declarations

* `Papers.«arxiv-2501.14126».liftF2_hasNeighborhoodSep_continuous_no_lift`.
* `Papers.«arxiv-2501.14126».closecells1b_counterexample`.
* `Papers.«arxiv-2501.14126».propGCellMap_inducedThread_counterexample`.
* `Papers.«arxiv-2501.14126».singleSummandUSC_gcellMap_discontinuous_inducedThread`.
* `Papers.«arxiv-2501.14126».thmLast_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2501.14126`):
  - Section 2 Theorem `\label{liftF}` (2) (lines 469–473):
    `liftF2_hasNeighborhoodSep_continuous_no_lift`.
  - Section 3 Lemma `\label{closecells}` (1b) (line 719): `closecells1b_counterexample`.
  - Section 3 Proposition `\label{prop:gcellmap}` proof (lines 839–846):
    `propGCellMap_inducedThread_counterexample`.
  - Section 1 & Section 3 single-summand USC (lines 185, 984–1000):
    `singleSummandUSC_gcellMap_discontinuous_inducedThread`.
  - Section 3 Theorem `\label{thm:last}` (lines 1012–1035): `thmLast_counterexample`.
-/

public section

open Filter Set

namespace Papers.arxiv_2501_14126

open Topology

section LiftFPart2Counterexample

/-- Two-interval disjoint union carrier `Bool × [0, 1]` for the `\label{liftF}` (2)
counterexample. -/
abbrev LiftF2Carrier : Type :=
  Bool × Set.Icc (0 : ℝ) 1

/-- Cellular graph on `Bool × [0, 1]` identifying `(false, 1)` with `(true, 0)`. -/
@[expose] def liftF2Graph : CellularGraph.{0} where
  carrier := LiftF2Carrier
  nonempty := ⟨(false, ⟨0, le_rfl, zero_le_one⟩)⟩
  rel p q := p = q ∨
    (p = (false, ⟨1, zero_le_one, le_rfl⟩) ∧ q = (true, ⟨0, le_rfl, zero_le_one⟩)) ∨
    (p = (true, ⟨0, le_rfl, zero_le_one⟩) ∧ q = (false, ⟨1, zero_le_one, le_rfl⟩))
  refl _ := Or.inl rfl
  symm := by
    rintro p q (rfl | ⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hq, hp⟩)
    · exact Or.inr (Or.inl ⟨hq, hp⟩)

/-- Domain g-cell structure `[0, 1]_Δ` for the `\label{liftF}` (2) counterexample. -/
@[expose] def liftF2G : CellularInverseSeq.{0} :=
  CellularInverseSeq.const unitIccGraphOfEq

/-- Target g-cell structure on `Bool × [0, 1]` gluing `(false, 1) ~ (true, 0)`. -/
@[expose] def liftF2H : CellularInverseSeq.{0} :=
  CellularInverseSeq.const liftF2Graph

instance instIsGCellStructureLiftF2G : IsGCellStructure liftF2G :=
  ⟨fun {_ _ _} huv hvw n ↦ (huv n).trans (hvw n)⟩

instance instIsGCellStructureLiftF2H : IsGCellStructure liftF2H := by
  refine ⟨fun {u v w} huv hvw n ↦ ?_⟩
  rcases huv n with h1 | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [h1]; exact hvw n
  · rcases hvw n with h2 | ⟨hv', _⟩ | ⟨_, hw⟩
    · rw [← h2]; exact Or.inr (Or.inl ⟨hu, hv⟩)
    · rw [hv] at hv'; exact absurd (congrArg Prod.fst hv') (by decide)
    · rw [hu, hw]; exact Or.inl rfl
  · rcases hvw n with h2 | ⟨_, hw⟩ | ⟨hv', _⟩
    · rw [← h2]; exact Or.inr (Or.inr ⟨hu, hv⟩)
    · rw [hu, hw]; exact Or.inl rfl
    · rw [hv] at hv'; exact absurd (congrArg Prod.fst hv') (by decide)

/-- Piecewise-linear parametrization of `Bool × [0, 1]` traversing `{false} × [0, 1]` on
`[0, 1/2]` and `{true} × [0, 1]` on `(1/2, 1]`. -/
@[expose] noncomputable def liftF2CurvePt (t : ℝ) : LiftF2Carrier :=
  if t ≤ 1 / 2 then (false, ⟨max 0 (min 1 (2 * t)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩)
  else (true, ⟨max 0 (min 1 (2 * t - 1)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩)

/-- Constant inverse-limit thread in `liftF2H` at `liftF2CurvePt t`. -/
@[expose] noncomputable def liftF2Curve (t : ℝ) : InverseLimit liftF2H.toInverseSeq :=
  ⟨fun _ ↦ liftF2CurvePt t, fun _ ↦ rfl⟩

/-- Continuous quotient map `liftF2F : liftF2G^* → liftF2H^*` identifying `[0, 1]` with the
glued union of two intervals. -/
@[expose] noncomputable def liftF2F : GCellQuotient liftF2G → GCellQuotient liftF2H :=
  Quotient.lift (fun x ↦ liftF2H.gcellQuotProj (liftF2Curve (x 0 : Set.Icc (0 : ℝ) 1).1))
    fun _ _ hxy ↦ by
      have h0 : (_ : Set.Icc (0 : ℝ) 1) = _ :=
        ((CellularInverseSeq.limitSetoid_rel liftF2G _ _).mp hxy) 0
      rw [h0]

/-- Both `liftF2G` and `liftF2H` are g-cell structures with compact Hausdorff levels and
`HasNeighborhoodSep`, and `liftF2F` is continuous, yet no continuous weak g-cell lift `f` of
`liftF2F` exists (`\label{liftF}` part (2) counterexample). -/
theorem liftF2_hasNeighborhoodSep_continuous_no_lift :
    let _ : ∀ n, TopologicalSpace (liftF2G.toInverseSeq.obj n) := fun n ↦ (liftF2G.graph n).topology
    let _ : ∀ n, TopologicalSpace (liftF2H.toInverseSeq.obj n) := fun n ↦ (liftF2H.graph n).topology
    liftF2G.HasNeighborhoodSep ∧ liftF2H.HasNeighborhoodSep ∧
    (∀ n : ℕ, CompactSpace (liftF2H.graph n) ∧ T2Space (liftF2H.graph n)) ∧
    Continuous liftF2F ∧
    ¬ ∃ (f : InverseLimit liftF2G.toInverseSeq → InverseLimit liftF2H.toInverseSeq)
        (hf : IsWeakGCellMap liftF2G liftF2H f),
        WeakGCellMap.quotMap hf = liftF2F ∧ Continuous f := by
  intro _ _
  have hH_sep : liftF2H.HasNeighborhoodSep := fun n x U hU hxU ↦ by
    let pF : LiftF2Carrier := (false, ⟨1, zero_le_one, le_rfl⟩)
    let pT : LiftF2Carrier := (true, ⟨0, le_rfl, zero_le_one⟩)
    by_cases hxF : x = pF
    · refine ⟨U ∩ { p : LiftF2Carrier | p.1 = false },
        hU.inter ((isOpen_discrete {false}).preimage continuous_fst),
        ⟨hxU (CellularGraph.mem_ball_self _ x), hxF ▸ rfl⟩, fun v hv ↦ ?_⟩
      rcases (CellularGraph.mem_ballSet_iff).mp hv with
        ⟨a, ⟨haU, haF⟩, rfl | ⟨ha_eq, hv_eq⟩ | ⟨ha_eq, _⟩⟩
      · exact haU
      · exact hxU (hxF ▸ Or.inr (Or.inl ⟨rfl, hv_eq⟩))
      · rw [ha_eq] at haF; cases haF
    · by_cases hxT : x = pT
      · refine ⟨U ∩ { p : LiftF2Carrier | p.1 = true },
          hU.inter ((isOpen_discrete {true}).preimage continuous_fst),
          ⟨hxU (CellularGraph.mem_ball_self _ x), hxT ▸ rfl⟩, fun v hv ↦ ?_⟩
        rcases (CellularGraph.mem_ballSet_iff).mp hv with
          ⟨a, ⟨haU, haT⟩, rfl | ⟨ha_eq, _⟩ | ⟨ha_eq, hv_eq⟩⟩
        · exact haU
        · rw [ha_eq] at haT; cases haT
        · exact hxU (hxT ▸ Or.inr (Or.inr ⟨rfl, hv_eq⟩))
      · let S : Set LiftF2Carrier := {pF, pT}
        have hS_closed : IsClosed S := isClosed_singleton.union isClosed_singleton
        have hxS : x ∉ S := fun h ↦ h.elim hxF (fun h' ↦ hxT h')
        refine ⟨U \ S, hU.sdiff hS_closed, ⟨hxU (CellularGraph.mem_ball_self _ x), hxS⟩,
          fun v hv ↦ ?_⟩
        rcases (CellularGraph.mem_ballSet_iff).mp hv with
          ⟨a, ⟨haU, haS⟩, rfl | ⟨ha_eq, _⟩ | ⟨ha_eq, _⟩⟩
        · exact haU
        · exact absurd (Or.inl ha_eq) haS
        · exact absurd (Or.inr ha_eq) haS
  have hH_top : ∀ n : ℕ, CompactSpace (liftF2H.graph n) ∧ T2Space (liftF2H.graph n) := fun _ ↦
    ⟨inferInstanceAs (CompactSpace LiftF2Carrier), inferInstanceAs (T2Space LiftF2Carrier)⟩
  have hF_cont : Continuous liftF2F := by
    refine Continuous.quotient_lift ?_ _
    let fL : ℝ → LiftF2Carrier := fun t ↦ (false, ⟨max 0 (min 1 (2 * t)),
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    let fR : ℝ → LiftF2Carrier := fun t ↦ (true, ⟨max 0 (min 1 (2 * t - 1)),
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    have hfL_cont : Continuous fL :=
      continuous_const.prodMk (((continuous_const.max
        (continuous_const.min (continuous_const.mul continuous_id)))).subtype_mk _)
    have hfR_cont : Continuous fR :=
      continuous_const.prodMk (((continuous_const.max
        (continuous_const.min ((continuous_const.mul continuous_id).sub
          continuous_const)))).subtype_mk _)
    have hL_on : ContinuousOn (fun t : ℝ ↦ liftF2H.gcellQuotProj (liftF2Curve t))
        (Set.Icc 0 (1 / 2)) := by
      have heq : EqOn (fun t : ℝ ↦ liftF2H.gcellQuotProj (liftF2Curve t))
          (fun t : ℝ ↦ liftF2H.gcellQuotProj ⟨fun _ ↦ fL t, fun _ ↦ rfl⟩)
          (Set.Icc 0 (1 / 2)) := by
        intro t ht
        simp only [liftF2Curve, liftF2CurvePt, ht.2, ↓reduceIte, fL]
      exact ((CellularInverseSeq.continuous_gcellQuotProj liftF2H).comp
        (Continuous.subtype_mk (continuous_pi fun _ ↦ hfL_cont) _)).continuousOn.congr heq
    have hR_on : ContinuousOn (fun t : ℝ ↦ liftF2H.gcellQuotProj (liftF2Curve t))
        (Set.Icc (1 / 2) 1) := by
      have heq : EqOn (fun t : ℝ ↦ liftF2H.gcellQuotProj (liftF2Curve t))
          (fun t : ℝ ↦ liftF2H.gcellQuotProj ⟨fun _ ↦ fR t, fun _ ↦ rfl⟩)
          (Set.Icc (1 / 2) 1) := by
        intro t ht
        by_cases heq_half : t = 1 / 2
        · subst heq_half
          refine (liftF2H.gcellQuotProj_eq_iff).mpr fun _ ↦ Or.inr (Or.inl ⟨?_, ?_⟩)
          · simp only [liftF2Curve, liftF2CurvePt, le_refl, ↓reduceIte]
            exact Prod.ext rfl (Subtype.ext (by norm_num))
          · simp only [fR]
            exact Prod.ext rfl (Subtype.ext (by norm_num))
        · have hgt : ¬ t ≤ 1 / 2 := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm heq_half))
          simp only [liftF2Curve, liftF2CurvePt, hgt, ↓reduceIte, fR]
      exact ((CellularInverseSeq.continuous_gcellQuotProj liftF2H).comp
        (Continuous.subtype_mk (continuous_pi fun _ ↦ hfR_cont) _)).continuousOn.congr heq
    have hIcc_on : ContinuousOn (fun t : ℝ ↦ liftF2H.gcellQuotProj (liftF2Curve t))
        (Set.Icc 0 1) := by
      rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
      exact hL_on.union_of_isClosed hR_on isClosed_Icc isClosed_Icc
    have hsub : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
        liftF2H.gcellQuotProj (liftF2Curve t.1)) :=
      (continuousOn_iff_continuous_domRestrict.mp hIcc_on).comp continuous_id
    exact hsub.comp (InverseLimit.continuous_proj 0)
  refine ⟨unitIcc_hasNeighborhoodSep, hH_sep, hH_top, hF_cont, ?_⟩
  rintro ⟨f, hf, hquot, hf_cont⟩
  let g : Set.Icc (0 : ℝ) 1 → Bool := fun t ↦ (f (constIccThread t) 0 : LiftF2Carrier).1
  have hg_cont : Continuous g :=
    continuous_fst.comp
      ((InverseLimit.continuous_proj 0).comp (hf_cont.comp continuous_constIccThread))
  have h0 : g ⟨0, le_rfl, zero_le_one⟩ = false := by
    let xt : InverseLimit liftF2G.toInverseSeq := constIccThread ⟨0, le_rfl, zero_le_one⟩
    have hxt0 : (xt 0 : Set.Icc (0 : ℝ) 1).1 = 0 := rfl
    have hq : liftF2H.gcellQuotProj (f xt) = liftF2F (liftF2G.gcellQuotProj xt) :=
      (WeakGCellMap.quotMap_proj hf xt).symm.trans (congrFun hquot (liftF2G.gcellQuotProj xt))
    have hrel := (liftF2H.gcellQuotProj_eq_iff).mp hq
    have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rcases hrel 0 with h_eq | ⟨_, h2⟩ | ⟨_, h2⟩
    · have hfst := congrArg Prod.fst h_eq
      dsimp [g, liftF2Curve, liftF2CurvePt] at hfst ⊢
      rw [hxt0] at hfst
      simp only [h0le, ↓reduceIte] at hfst
      exact hfst
    · have hfst := congrArg Prod.fst h2
      dsimp [liftF2Curve, liftF2CurvePt] at hfst
      rw [hxt0] at hfst
      simp only [h0le, ↓reduceIte] at hfst
      cases hfst
    · have hsnd := congrArg (fun p : LiftF2Carrier ↦ p.2.1) h2
      dsimp [liftF2Curve, liftF2CurvePt] at hsnd
      rw [hxt0] at hsnd
      simp only [h0le, ↓reduceIte] at hsnd
      norm_num at hsnd
  have h1 : g ⟨1, zero_le_one, le_rfl⟩ = true := by
    let xt : InverseLimit liftF2G.toInverseSeq := constIccThread ⟨1, zero_le_one, le_rfl⟩
    have hxt1 : (xt 0 : Set.Icc (0 : ℝ) 1).1 = 1 := rfl
    have hq : liftF2H.gcellQuotProj (f xt) = liftF2F (liftF2G.gcellQuotProj xt) :=
      (WeakGCellMap.quotMap_proj hf xt).symm.trans (congrFun hquot (liftF2G.gcellQuotProj xt))
    have hrel := (liftF2H.gcellQuotProj_eq_iff).mp hq
    have h1nle : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    rcases hrel 0 with h_eq | ⟨_, h2⟩ | ⟨_, h2⟩
    · have hfst := congrArg Prod.fst h_eq
      dsimp [g, liftF2Curve, liftF2CurvePt] at hfst ⊢
      rw [hxt1] at hfst
      simp only [h1nle, ↓reduceIte] at hfst
      exact hfst
    · have hsnd := congrArg (fun p : LiftF2Carrier ↦ p.2.1) h2
      dsimp [liftF2Curve, liftF2CurvePt] at hsnd
      rw [hxt1] at hsnd
      simp only [h1nle, ↓reduceIte] at hsnd
      norm_num at hsnd
    · have hfst := congrArg Prod.fst h2
      dsimp [liftF2Curve, liftF2CurvePt] at hfst
      rw [hxt1] at hfst
      simp only [h1nle, ↓reduceIte] at hfst
      cases hfst
  have _ : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have hclopen : IsClopen (g ⁻¹' {false}) :=
    ⟨isClosed_singleton.preimage hg_cont, (isOpen_discrete _).preimage hg_cont⟩
  have huniv : g ⁻¹' {false} = Set.univ :=
    hclopen.eq_univ ⟨⟨0, le_rfl, zero_le_one⟩, h0⟩
  have hmem1 : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ g ⁻¹' {false} :=
    huniv ▸ Set.mem_univ _
  change g ⟨1, zero_le_one, le_rfl⟩ = false at hmem1
  rw [h1] at hmem1
  cases hmem1

end LiftFPart2Counterexample

section CloseCells1bCounterexample

/-- Level-`n` cellular graph on `Bool` which is complete at `n = 0` and diagonal for `n ≥ 1`. -/
@[expose] def closeGGraph (n : ℕ) : CellularGraph.{0} where
  carrier := Bool
  nonempty := ⟨false⟩
  rel a b := n = 0 ∨ a = b
  refl _ := Or.inr rfl
  symm _ _ h := h.imp id Eq.symm

/-- Domain cellular inverse sequence on `Bool` with complete level `0` and diagonal higher
levels. -/
@[expose] def closeG : CellularInverseSeq.{0} where
  graph := closeGGraph
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond n _ _ h := by
    rcases h with h0 | rfl
    · omega
    · exact Or.inr rfl

/-- Level-`k` diagonal cellular graph on `Bool`. -/
@[expose] def closeHGraph (_ : ℕ) : CellularGraph.{0} where
  carrier := Bool
  nonempty := ⟨false⟩
  rel a b := a = b
  refl _ := rfl
  symm _ _ h := h.symm

/-- Target cellular inverse sequence on `Bool` with diagonal relations at all levels. -/
@[expose] def closeH : CellularInverseSeq.{0} where
  graph := closeHGraph
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond _ _ _ h := h

instance instIsCellStructureCloseG : IsCellStructure closeG := by
  refine ⟨fun _ ↦ inferInstanceAs (DiscreteTopology Bool),
    fun x i ↦ ⟨i, le_rfl, ?_⟩,
    fun x i ↦ ⟨i, le_rfl, Set.Finite.subset (Set.finite_univ (α := Bool)) (Set.subset_univ _)⟩⟩
  cases i with
  | zero =>
    rintro _ ⟨_, _, rfl⟩
    rw [closeG.bondingMap_self]
    exact (CellularGraph.mem_ball_iff).mpr (Or.inl rfl)
  | succ i =>
    rintro _ ⟨a, ha, rfl⟩
    rcases (CellularGraph.mem_ballTwo_iff).mp ha with ⟨b, hxb, hba⟩
    rcases hxb with h0 | rfl
    · omega
    · rcases hba with h0 | rfl
      · omega
      · rw [closeG.bondingMap_self]
        exact (CellularGraph.mem_ball_iff).mpr (Or.inr rfl)

instance instIsCellStructureCloseH : IsCellStructure closeH :=
  ⟨fun _ ↦ inferInstanceAs (DiscreteTopology Bool),
    fun x i ↦ ⟨i, le_rfl, by
      rintro _ ⟨a, ha, rfl⟩
      rcases (CellularGraph.mem_ballTwo_iff).mp ha with ⟨b, hxb, hba⟩
      change x i = b at hxb
      change b = a at hba
      subst hxb hba
      rw [closeH.bondingMap_self]
      exact (CellularGraph.mem_ball_iff).mpr rfl⟩,
    fun _ _ ↦ ⟨_, le_rfl, Set.Finite.subset (Set.finite_univ (α := Bool)) (Set.subset_univ _)⟩⟩

/-- Explicit g-cell map `closeF` between cell structures `closeG` and `closeH` whose slice at
`⟨0, true⟩` is empty. -/
@[expose] def closeF : (Σ n, closeG.graph n) → Set (Σ k, closeH.graph k)
  | ⟨0, false⟩ => {⟨0, false⟩}
  | ⟨0, true⟩ => ∅
  | ⟨_ + 1, b⟩ => { q | q.2 = b }

private lemma closeG_bondingMap_eq {i j : ℕ} (hij : i ≤ j) (x : closeG.graph j) :
    closeG.bondingMap i j hij x = x := by
  induction hij with
  | refl => rw [closeG.bondingMap_self]; rfl
  | @step q hiq ih =>
    rw [closeG.bondingMap_succ_right hiq]
    exact ih (closeG.bond q x)

private lemma closeH_bondingMap_eq {i j : ℕ} (hij : i ≤ j) (y : closeH.graph j) :
    closeH.bondingMap i j hij y = y := by
  induction hij with
  | refl => rw [closeH.bondingMap_self]; rfl
  | @step q hiq ih =>
    rw [closeH.bondingMap_succ_right hiq]
    exact ih (closeH.bond q y)

/-- Literal Lemma `\label{closecells}` (1b) (`main.tex:719`) fails even for Debski–Tymchatyn
cell structures when `f ⟨i, y i⟩ ∩ H_{b.1}` is empty. -/
theorem closecells1b_counterexample :
    IsCellStructure closeG ∧ IsCellStructure closeH ∧ IsGCellMap closeG closeH closeF ∧
    ∃ (x y : InverseLimit closeG.toInverseSeq) (i j : ℕ) (a b : Σ k, closeH.graph k),
      closeG.CloseCells (n := i) (m := j) (x i) (y j) ∧ a ∈ closeF ⟨i, x i⟩ ∧
      b ∈ closeF ⟨j, y j⟩ ∧ ¬ closeH.CloseCells a.2 b.2 := by
  have hf : IsGCellMap closeG closeH closeF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨n, u⟩ i j hij y hy
      cases n with
      | zero =>
        cases u with
        | false =>
          change ⟨j, y⟩ ∈ ({⟨0, false⟩} : Set (Σ k, closeH.graph k)) at hy
          rw [Set.mem_singleton_iff] at hy
          cases hy
          have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
          subst hi0
          exact Set.mem_singleton _
        | true => exact False.elim hy
      | succ n =>
        change y = u at hy
        change closeH.bondingMap i j hij y = u
        rw [closeH_bondingMap_eq hij y, hy]
    · intro i j hij x k hne
      rw [closeG_bondingMap_eq hij x] at hne ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact ⟨hne, subset_rfl⟩
        | succ j =>
          cases x with
          | true =>
            rcases hne with ⟨a, ha⟩
            exact False.elim ha
          | false =>
            rcases hne with ⟨a, ha⟩
            cases k with
            | zero =>
              refine ⟨⟨false, rfl⟩, fun z hz ↦ ?_⟩
              change z = false at hz
              subst hz
              exact Set.mem_singleton _
            | succ k => cases ha
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact ⟨hne, subset_rfl⟩
    · rintro i k x y a b hxy ha hb
      cases i with
      | zero =>
        cases x with
        | true => exact False.elim ha
        | false =>
          cases y with
          | true => exact False.elim hb
          | false =>
            change ⟨k, a⟩ ∈ ({⟨0, false⟩} : Set (Σ m, closeH.graph m)) at ha
            change ⟨k, b⟩ ∈ ({⟨0, false⟩} : Set (Σ m, closeH.graph m)) at hb
            rw [Set.mem_singleton_iff] at ha hb
            cases ha
            cases hb
            rfl
      | succ i =>
        rcases hxy with h0 | rfl
        · omega
        · change a = x at ha
          change b = x at hb
          subst ha hb
          rfl
    · intro x k
      let _ : TopologicalSpace (closeH.graph k) := (closeH.graph k).topology
      refine ⟨1, ?_⟩
      have hseq : { a : closeH.graph k | ⟨k, a⟩ ∈ closeF ⟨1, x 1⟩ } = {(x 1 : Bool)} := by
        ext a
        change a = (x 1 : Bool) ↔ a = (x 1 : Bool)
        exact Iff.rfl
      dsimp only
      rw [hseq]
      exact ⟨isCompact_singleton,
        ⟨fun {a b} hne ↦ by exfalso; apply hne; ext; exact a.2.trans b.2.symm⟩,
        Set.singleton_nonempty _⟩
  let x : InverseLimit closeG.toInverseSeq := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
  let y : InverseLimit closeG.toInverseSeq := ⟨fun _ ↦ true, fun _ ↦ rfl⟩
  refine ⟨instIsCellStructureCloseG, instIsCellStructureCloseH, hf,
    x, y, 0, 1, ⟨0, false⟩, ⟨1, true⟩, ?_, Set.mem_singleton _, rfl, ?_⟩
  · have hiff := closeG.closeCells_iff_of_le (n := 1) (m := 0) (Nat.zero_le 1)
    exact closeG.closeCells_symm ((hiff (y 1) (x 0)).mpr (Or.inl rfl))
  · intro hcl
    have hiff := closeH.closeCells_iff_of_le (n := 1) (m := 0) (Nat.zero_le 1)
    have hcl' : false = closeH.bondingMap 0 1 (Nat.zero_le 1) (true : closeH.graph 1) :=
      (hiff (⟨0, false⟩ : Σ k, closeH.graph k).2
        (⟨1, true⟩ : Σ k, closeH.graph k).2).mp hcl
    have hb : closeH.bondingMap 0 1 (Nat.zero_le 1) (true : closeH.graph 1) = true := rfl
    rw [hb] at hcl'
    cases hcl'

end CloseCells1bCounterexample

section PropGCellMapCounterexample

/-- Base vertex type `ℕ ⊔ {falsePt, truePt}` with Alexandroff compactification around `falsePt`. -/
inductive PropBasePt : Type
  | nat (m : ℕ)
  | falsePt
  | truePt
  deriving DecidableEq

instance instTopologicalSpacePropBasePt : TopologicalSpace PropBasePt where
  IsOpen U := .falsePt ∈ U → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → .nat m ∈ U
  isOpen_univ _ := ⟨0, fun _ _ ↦ trivial⟩
  isOpen_inter _ _ hs ht hmem := by
    obtain ⟨Ms, hMs⟩ := hs hmem.1
    obtain ⟨Mt, hMt⟩ := ht hmem.2
    exact ⟨max Ms Mt, fun m hm ↦ ⟨hMs m (le_trans (le_max_left _ _) hm),
      hMt m (le_trans (le_max_right _ _) hm)⟩⟩
  isOpen_sUnion S hS hmem := by
    rcases Set.mem_sUnion.mp hmem with ⟨U, hUS, hU⟩
    obtain ⟨M, hM⟩ := hS U hUS hU
    exact ⟨M, fun m hm ↦ Set.mem_sUnion.mpr ⟨U, hUS, hM m hm⟩⟩

instance instT2SpacePropBasePt : T2Space PropBasePt := by
  refine ⟨fun {x y} hne ↦ ?_⟩
  cases x with
  | nat m₁ =>
    cases y with
    | nat m₂ =>
      refine ⟨{.nat m₁}, {.nat m₂}, fun h ↦ PropBasePt.noConfusion h,
        fun h ↦ PropBasePt.noConfusion h, rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Set.mem_singleton_iff.mp hz1] at hz2
      exact hne (Set.mem_singleton_iff.mp hz2)
    | falsePt =>
      refine ⟨{.nat m₁}, { p | p = .falsePt ∨ ∃ k, m₁ < k ∧ p = .nat k },
        fun h ↦ PropBasePt.noConfusion h, fun _ ↦ ⟨m₁ + 1, fun m hm ↦ Or.inr ⟨m, by omega, rfl⟩⟩,
        rfl, Or.inl rfl, ?_⟩
      rw [Set.disjoint_left]
      rintro z hz1 (hz2 | ⟨k, hk, hzk⟩)
      · rw [Set.mem_singleton_iff.mp hz1] at hz2; exact PropBasePt.noConfusion hz2
      · rw [Set.mem_singleton_iff.mp hz1] at hzk; cases hzk; omega
    | truePt =>
      refine ⟨{.nat m₁}, {.truePt}, fun h ↦ PropBasePt.noConfusion h,
        fun h ↦ PropBasePt.noConfusion h, rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Set.mem_singleton_iff.mp hz1] at hz2
      exact PropBasePt.noConfusion (Set.mem_singleton_iff.mp hz2)
  | falsePt =>
    cases y with
    | nat m₂ =>
      refine ⟨{ p | p = .falsePt ∨ ∃ k, m₂ < k ∧ p = .nat k }, {.nat m₂},
        fun _ ↦ ⟨m₂ + 1, fun m hm ↦ Or.inr ⟨m, by omega, rfl⟩⟩, fun h ↦ PropBasePt.noConfusion h,
        Or.inl rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      rintro z (hz1 | ⟨k, hk, hzk⟩) hz2
      · rw [Set.mem_singleton_iff.mp hz2] at hz1; exact PropBasePt.noConfusion hz1
      · rw [Set.mem_singleton_iff.mp hz2] at hzk; cases hzk; omega
    | falsePt => exact absurd rfl hne
    | truePt =>
      refine ⟨{ p | p ≠ .truePt }, {.truePt}, fun _ ↦ ⟨0, fun _ _ h ↦ PropBasePt.noConfusion h⟩,
        fun h ↦ PropBasePt.noConfusion h, fun h ↦ PropBasePt.noConfusion h, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact hz1 (Set.mem_singleton_iff.mp hz2)
  | truePt =>
    cases y with
    | nat m₂ =>
      refine ⟨{.truePt}, {.nat m₂}, fun h ↦ PropBasePt.noConfusion h,
        fun h ↦ PropBasePt.noConfusion h, rfl, rfl, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Set.mem_singleton_iff.mp hz1] at hz2
      exact PropBasePt.noConfusion (Set.mem_singleton_iff.mp hz2)
    | falsePt =>
      refine ⟨{.truePt}, { p | p ≠ .truePt }, fun h ↦ PropBasePt.noConfusion h,
        fun _ ↦ ⟨0, fun _ _ h ↦ PropBasePt.noConfusion h⟩, rfl,
        fun h ↦ PropBasePt.noConfusion h, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact hz2 (Set.mem_singleton_iff.mp hz1)
    | truePt => exact absurd rfl hne

/-- Domain complete cellular inverse sequence on `Bool` for the `\label{prop:gcellmap}`
counterexample. -/
@[expose] def propG : CellularInverseSeq.{0} :=
  CellularInverseSeq.const (CellularGraph.complete Bool)

/-- Level-`k` target cellular graph `{ v : PropBasePt // ∀ m, v = .nat m → k ≤ m }` whose
relation connects both `falsePt` and `truePt` to `.nat m` while keeping `falsePt ≁ truePt`. -/
@[expose] def propHGraph (k : ℕ) : CellularGraph.{0} where
  carrier := { v : PropBasePt // ∀ m : ℕ, v = .nat m → k ≤ m }
  nonempty := ⟨⟨.truePt, fun _ h ↦ PropBasePt.noConfusion h⟩⟩
  rel a b := (a.1 = .falsePt → b.1 ≠ .truePt) ∧ (a.1 = .truePt → b.1 ≠ .falsePt)
  refl a := ⟨fun ha h ↦ PropBasePt.noConfusion (ha.symm.trans h),
    fun ha h ↦ PropBasePt.noConfusion (ha.symm.trans h)⟩
  symm := by
    rintro a b ⟨h1, h2⟩
    exact ⟨fun hb ha ↦ h2 ha hb, fun hb ha ↦ h1 ha hb⟩

/-- Target g-cell structure `propH` whose level relations fail transitivity while `limitRel` is
equality (hence transitive). -/
@[expose] def propH : CellularInverseSeq.{0} where
  graph := propHGraph
  bond _ x := ⟨x.1, fun m hm ↦ Nat.le_of_succ_le (x.2 m hm)⟩
  continuous_bond _ := continuous_subtype_val.subtype_mk _
  map_rel_bond _ _ _ h := h

instance instIsGCellStructurePropG : IsGCellStructure propG :=
  ⟨fun {_ _ _} _ _ _ ↦ trivial⟩

private lemma propH_thread_val_ne_nat (y : InverseLimit propH.toInverseSeq) (k m : ℕ) :
    (y k : propH.graph k).1 ≠ .nat m := by
  have hk : (y k : propH.graph k).1 = (y (m + 1) : propH.graph (m + 1)).1 := by
    have hconst : ∀ n, (y n : propH.graph n).1 = (y 0 : propH.graph 0).1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have hb := congrArg Subtype.val (InverseLimit.bond_proj y n)
        change (y (n + 1) : propH.graph (n + 1)).1 = (y n : propH.graph n).1 at hb
        exact hb.trans ih
    exact (hconst k).trans (hconst (m + 1)).symm
  intro hnat
  rw [hk] at hnat
  have hle := (y (m + 1)).2 m hnat
  omega

instance instIsGCellStructurePropH : IsGCellStructure propH := by
  refine ⟨fun {u v w} huv hvw k ↦ ?_⟩
  have hu_ne : ∀ m, (u k : propH.graph k).1 ≠ .nat m := propH_thread_val_ne_nat u k
  have hv_ne : ∀ m, (v k : propH.graph k).1 ≠ .nat m := propH_thread_val_ne_nat v k
  have hw_ne : ∀ m, (w k : propH.graph k).1 ≠ .nat m := propH_thread_val_ne_nat w k
  rcases huv k with ⟨hu1, hu2⟩
  rcases hvw k with ⟨hv1, hv2⟩
  constructor
  · intro huf hw_true
    have hvf : (v k : propH.graph k).1 = .falsePt := by
      cases hv_eq : (v k : propH.graph k).1 with
      | nat m => exact absurd hv_eq (hv_ne m)
      | falsePt => rfl
      | truePt => exact absurd hv_eq (hu1 huf)
    exact hv1 hvf hw_true
  · intro hut hw_false
    have hvt : (v k : propH.graph k).1 = .truePt := by
      cases hv_eq : (v k : propH.graph k).1 with
      | nat m => exact absurd hv_eq (hv_ne m)
      | falsePt => exact absurd hv_eq (hu2 hut)
      | truePt => rfl
    exact hv2 hvt hw_false

/-- Explicit g-cell map `propF : propG → propH` satisfying Axiom (4) via `⟨0, false⟩` and
`⟨1, true⟩`, while `falsePt` and `truePt` lie in non-related `propH` threads. -/
@[expose] def propF : (Σ n, propG.graph n) → Set (Σ k, propH.graph k)
  | ⟨0, false⟩ => { q | q.2.1 ≠ .truePt }
  | ⟨0, true⟩ => ∅
  | ⟨n + 1, false⟩ => { q | ∃ m : ℕ, max q.1 (n + 1) ≤ m ∧ q.2.1 = .nat m }
  | ⟨_ + 1, true⟩ => { q | q.2.1 = .truePt }

private lemma propH_bondingMap_val {i j : ℕ} (hij : i ≤ j) (y : propH.graph j) :
    (propH.bondingMap i j hij y).1 = y.1 := by
  induction hij with
  | refl => rw [propH.bondingMap_self]; rfl
  | @step q hiq ih =>
    rw [propH.bondingMap_succ_right hiq]
    exact ih (propH.bond q y)

private lemma propG_bondingMap_eq {i j : ℕ} (hij : i ≤ j) (x : propG.graph j) :
    propG.bondingMap i j hij x = x := by
  induction hij with
  | refl => rw [propG.bondingMap_self]; rfl
  | @step q hiq ih =>
    rw [propG.bondingMap_succ_right hiq]
    exact ih (propG.bond q x)

/-- Even when both `G` and `H` are g-cell structures and `hf : IsGCellMap propG propH propF`
holds, `hf.inducedThread` (and in fact any thread selector from slices of `propF`) fails to be
a weak g-cell map when level relations on `H_k` lack transitivity. -/
theorem propGCellMap_inducedThread_counterexample :
    IsGCellStructure propG ∧ IsGCellStructure propH ∧
    ∃ hf : IsGCellMap propG propH propF,
      ¬ IsWeakGCellMap propG propH hf.inducedThread ∧
      ¬ ∃ fbar : InverseLimit propG.toInverseSeq → InverseLimit propH.toInverseSeq,
          (∀ (x : InverseLimit propG.toInverseSeq) (k : ℕ),
            ∃ i : ℕ, ⟨k, fbar x k⟩ ∈ propF ⟨i, x i⟩) ∧
          IsWeakGCellMap propG propH fbar := by
  classical
  have hf : IsGCellMap propG propH propF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨n, u⟩ i j hij y hy
      cases n with
      | zero =>
        cases u with
        | false =>
          change y.1 ≠ .truePt at hy
          change (propH.bondingMap i j hij y).1 ≠ .truePt
          rwa [propH_bondingMap_val hij y]
        | true => exact False.elim hy
      | succ n =>
        cases u with
        | false =>
          rcases hy with ⟨m, hm, hym⟩
          refine ⟨m, le_trans (max_le (le_trans hij (le_max_left _ _)) (le_max_right _ _)) hm, ?_⟩
          rw [propH_bondingMap_val hij y, hym]
        | true =>
          change y.1 = .truePt at hy
          change (propH.bondingMap i j hij y).1 = .truePt
          rwa [propH_bondingMap_val hij y]
    · intro i j hij x k hne
      rw [propG_bondingMap_eq hij x] at hne ⊢
      cases i with
      | zero =>
        cases j with
        | zero => exact ⟨hne, subset_rfl⟩
        | succ n =>
          cases x with
          | true =>
            rcases hne with ⟨a, ha⟩
            exact False.elim ha
          | false =>
            refine ⟨⟨⟨.nat (max k (n + 1)), fun m hm ↦ by cases hm; exact le_max_left _ _⟩,
              max k (n + 1), le_rfl, rfl⟩, fun a ha ↦ ?_⟩
            rcases ha with ⟨m, _, ham⟩
            change a.1 ≠ .truePt
            rw [ham]
            exact fun h ↦ PropBasePt.noConfusion h
      | succ n =>
        cases j with
        | zero => omega
        | succ m =>
          have hnm : n ≤ m := Nat.le_of_succ_le_succ hij
          cases x with
          | false =>
            refine ⟨⟨⟨.nat (max k (m + 1)), fun p hp ↦ by cases hp; exact le_max_left _ _⟩,
              max k (m + 1), le_rfl, rfl⟩, fun a ⟨q, hq, haq⟩ ↦ ?_⟩
            exact ⟨q, le_trans (max_le (le_max_left _ _) (le_trans (Nat.succ_le_succ hnm)
              (le_max_right _ _))) hq, haq⟩
          | true => exact ⟨hne, subset_rfl⟩
    · rintro i k x y a b _ ha hb
      cases i with
      | zero =>
        cases x with
        | true => exact False.elim ha
        | false =>
          cases y with
          | true => exact False.elim hb
          | false =>
            change a.1 ≠ .truePt at ha
            change b.1 ≠ .truePt at hb
            exact ⟨fun _ ↦ hb, fun h ↦ absurd h ha⟩
      | succ n =>
        have ha_ne : a.1 ≠ .falsePt := by
          cases x with
          | false => rcases ha with ⟨m, _, hm⟩; rw [hm]; exact fun h ↦ PropBasePt.noConfusion h
          | true => change a.1 = .truePt at ha; rw [ha]; exact fun h ↦ PropBasePt.noConfusion h
        have hb_ne : b.1 ≠ .falsePt := by
          cases y with
          | false => rcases hb with ⟨m, _, hm⟩; rw [hm]; exact fun h ↦ PropBasePt.noConfusion h
          | true => change b.1 = .truePt at hb; rw [hb]; exact fun h ↦ PropBasePt.noConfusion h
        exact ⟨fun h ↦ absurd h ha_ne, fun _ ↦ hb_ne⟩
    · intro x k
      let _ : TopologicalSpace (propH.graph k) := (propH.graph k).topology
      have ht2_sub : ∀ S : Set (propH.graph k), T2Space S := fun S ↦
        ⟨fun {a b} hne ↦ by
          have hne_base : a.1.1 ≠ b.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
          obtain ⟨U, V, hU, hV, haU, hbV, hdisj⟩ := t2_separation hne_base
          let proj : S → PropBasePt := fun z ↦ z.1.1
          have hproj : Continuous proj := continuous_subtype_val.comp continuous_subtype_val
          exact ⟨proj ⁻¹' U, proj ⁻¹' V, hU.preimage hproj, hV.preimage hproj,
            haU, hbV, hdisj.preimage _⟩⟩
      cases hx0 : (x 0 : Bool) with
      | false =>
        have hx0' : x 0 = (false : Bool) := hx0
        refine ⟨0, ?_, ht2_sub _, ?_⟩
        · rw [isCompact_iff_finite_subcover]
          intro ι U hU_open hU_cov
          let pf : propH.graph k := ⟨.falsePt, fun _ h ↦ PropBasePt.noConfusion h⟩
          have hpf_mem : pf ∈ { a : propH.graph k | ⟨k, a⟩ ∈ propF ⟨0, x 0⟩ } := by
            rw [hx0']; exact fun h ↦ PropBasePt.noConfusion h
          rcases Set.mem_iUnion.mp (hU_cov hpf_mem) with ⟨i₀, hi₀⟩
          rcases isOpen_induced_iff.mp (hU_open i₀) with ⟨V₀, hV₀_open, hV₀_eq⟩
          have hfalse_V₀ : PropBasePt.falsePt ∈ V₀ := by
            have : pf ∈ Subtype.val ⁻¹' V₀ := hV₀_eq.symm ▸ hi₀
            exact this
          obtain ⟨M, hM⟩ := hV₀_open hfalse_V₀
          let pick : Fin M → ι := fun j ↦
            if hkj : k ≤ j.1 then
              have hmem_j : (⟨.nat j.1, fun m hm ↦ by cases hm; exact hkj⟩ : propH.graph k) ∈
                  { a : propH.graph k | ⟨k, a⟩ ∈ propF ⟨0, x 0⟩ } := by
                rw [hx0']
                exact fun h ↦ PropBasePt.noConfusion h
              (Set.mem_iUnion.mp (hU_cov hmem_j)).choose
            else i₀
          refine ⟨insert i₀ (Finset.univ.image pick), fun a ha ↦ ?_⟩
          cases ha1 : a.1 with
          | falsePt =>
            refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, ?_⟩
            have : a = pf := Subtype.ext ha1
            rwa [this]
          | truePt =>
            rw [hx0'] at ha
            exact absurd ha1 ha
          | nat m =>
            by_cases hmM : M ≤ m
            · refine Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, ?_⟩
              rw [← hV₀_eq]
              change a.1 ∈ V₀
              rw [ha1]
              exact hM m hmM
            · have hm_lt : m < M := Nat.lt_of_not_le hmM
              have hkm : k ≤ m := a.2 m ha1
              let j : Fin M := ⟨m, hm_lt⟩
              have hj_mem : pick j ∈ insert i₀ (Finset.univ.image pick) :=
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
              refine Set.mem_iUnion₂.mpr ⟨pick j, hj_mem, ?_⟩
              have hmem_j : (⟨.nat j.1, fun q hq ↦ by cases hq; exact hkm⟩ : propH.graph k) ∈
                  { a : propH.graph k | ⟨k, a⟩ ∈ propF ⟨0, x 0⟩ } := by
                rw [hx0']
                exact fun h ↦ PropBasePt.noConfusion h
              have hspec := (Set.mem_iUnion.mp (hU_cov hmem_j)).choose_spec
              have hpick_eq : pick j = (Set.mem_iUnion.mp (hU_cov hmem_j)).choose := by
                dsimp [pick]
                split_ifs with h
                · rfl
                · exact False.elim (h hkm)
              have ha_eq : a = ⟨.nat j.1, fun q hq ↦ by cases hq; exact hkm⟩ := Subtype.ext ha1
              rw [ha_eq, hpick_eq]
              exact hspec
        · exact ⟨⟨.falsePt, fun _ h ↦ PropBasePt.noConfusion h⟩,
            by rw [hx0']; exact fun h ↦ PropBasePt.noConfusion h⟩
      | true =>
        have hx0' : x 0 = (true : Bool) := hx0
        have hx1 : x 1 = (true : Bool) := by
          have hb : propG.bond 0 (x 1) = x 0 := InverseLimit.bond_proj x 0
          change (x 1 : Bool) = (x 0 : Bool) at hb
          exact hb.trans hx0'
        refine ⟨1, ?_, ht2_sub _, ?_⟩
        · rw [hx1]
          have hseq : { a : propH.graph k | ⟨k, a⟩ ∈ propF ⟨1, (true : Bool)⟩ } =
              {⟨.truePt, fun _ h ↦ PropBasePt.noConfusion h⟩} := by
            ext a
            change a.1 = PropBasePt.truePt ↔ a = ⟨.truePt, fun _ h ↦ PropBasePt.noConfusion h⟩
            exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
          rw [hseq]
          exact isCompact_singleton
        · exact ⟨⟨.truePt, fun _ h ↦ PropBasePt.noConfusion h⟩, by rw [hx1]; rfl⟩
  have hno : ∀ fbar : InverseLimit propG.toInverseSeq → InverseLimit propH.toInverseSeq,
      (∀ (x : InverseLimit propG.toInverseSeq) (k : ℕ), ∃ i : ℕ, ⟨k, fbar x k⟩ ∈ propF ⟨i, x i⟩) →
      ¬ IsWeakGCellMap propG propH fbar := by
    intro fbar hmem hfbar
    let xf : InverseLimit propG.toInverseSeq := ⟨fun _ ↦ false, fun _ ↦ rfl⟩
    let xt : InverseLimit propG.toInverseSeq := ⟨fun _ ↦ true, fun _ ↦ rfl⟩
    have hrel_G : propG.limitRel xf xt := fun _ ↦ trivial
    have hrel_H := hfbar hrel_G 0
    obtain ⟨if0, hif0⟩ := hmem xf 0
    obtain ⟨it0, hit0⟩ := hmem xt 0
    have hyf_ne_true : (fbar xf 0 : propH.graph 0).1 ≠ .truePt := by
      cases if0 with
      | zero => exact hif0
      | succ n => rcases hif0 with ⟨m, _, hm⟩; rw [hm]; exact fun h ↦ PropBasePt.noConfusion h
    have hyf_eq_false : (fbar xf 0 : propH.graph 0).1 = .falsePt := by
      cases hval : (fbar xf 0 : propH.graph 0).1 with
      | nat m => exact absurd hval (propH_thread_val_ne_nat (fbar xf) 0 m)
      | falsePt => rfl
      | truePt => exact absurd hval hyf_ne_true
    have hyt_eq_true : (fbar xt 0 : propH.graph 0).1 = .truePt := by
      cases it0 with
      | zero => exact False.elim hit0
      | succ n => exact hit0
    exact hrel_H.1 hyf_eq_false hyt_eq_true
  refine ⟨instIsGCellStructurePropG, instIsGCellStructurePropH, hf, ?_, fun ⟨fbar, hmem, hfbar⟩ ↦
    hno fbar hmem hfbar⟩
  refine hno hf.inducedThread fun x k ↦ ?_
  have ex := hf.exists_thread_subseq_of_isGCellMap x
  exact ⟨ex.choose_spec.choose k,
    ex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 k k le_rfl⟩

end PropGCellMapCounterexample

section SingleSummandUSCCounterexample

/-- Level-`n` diagonal cellular graph on `ℝ`. -/
@[expose] def singleUscGraph (_ : ℕ) : CellularGraph.{0} where
  carrier := ℝ
  nonempty := ⟨0⟩
  rel a b := a = b
  refl _ := rfl
  symm _ _ h := h.symm

/-- Constant diagonal cellular inverse sequence on `ℝ` for the single-summand upper
semicontinuity counterexample. -/
@[expose] def singleUscG : CellularInverseSeq.{0} where
  graph := singleUscGraph
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond _ _ _ h := h

/-- Target constant diagonal cellular inverse sequence on `ℝ`. -/
@[expose] def singleUscH : CellularInverseSeq.{0} where
  graph := singleUscGraph
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond _ _ _ h := h

instance instIsGCellStructureSingleUscG : IsGCellStructure singleUscG :=
  ⟨fun {_ _ _} huv hvw n ↦ (huv n).trans (hvw n)⟩

instance instIsGCellStructureSingleUscH : IsGCellStructure singleUscH :=
  ⟨fun {_ _ _} huv hvw n ↦ (huv n).trans (hvw n)⟩

/-- Coercion of a level-`n` vertex of `singleUscG` to `ℝ`. -/
@[expose] def singleUscValG {n : ℕ} (x : singleUscG.graph n) : ℝ := x

/-- Coercion of a level-`k` vertex of `singleUscH` to `ℝ`. -/
@[expose] def singleUscValH {k : ℕ} (y : singleUscH.graph k) : ℝ := y

private def singleUscOfReal (k : ℕ) (r : ℝ) : singleUscH.graph k := r

/-- Set-valued g-cell map `p = ⟨n, t⟩ ↦ { ⟨k, y⟩ | k ≤ max n 1 ∧ y = if t ≤ 0 then 0 else 1 }`
with singleton diagonal slices whose values span at least levels `0` and `1`. -/
@[expose] noncomputable def singleUscF (p : Σ n, singleUscG.graph n) :
    Set (Σ k, singleUscH.graph k) :=
  { q | q.1 ≤ max p.1 1 ∧ singleUscValH q.2 = if singleUscValG p.2 ≤ 0 then 0 else 1 }

private lemma singleUscG_bondingMap_eq {i j : ℕ} (hij : i ≤ j) (x : singleUscG.graph j) :
    singleUscG.bondingMap i j hij x = x := by
  induction hij with
  | refl => rw [singleUscG.bondingMap_self]; rfl
  | @step q hiq ih =>
    rw [singleUscG.bondingMap_succ_right hiq]
    exact ih (singleUscG.bond q x)

private lemma singleUscH_bondingMap_eq {i j : ℕ} (hij : i ≤ j) (y : singleUscH.graph j) :
    singleUscH.bondingMap i j hij y = y := by
  induction hij with
  | refl => rw [singleUscH.bondingMap_self]; rfl
  | @step q hiq ih =>
    rw [singleUscH.bondingMap_succ_right hiq]
    exact ih (singleUscH.bond q y)

/-- `singleUscF` is a g-cell map with singleton diagonal slices satisfying the literal
single-summand upper condition `∀ k W, IsOpen W → IsOpen {x | singleUscF x ⊆ Sigma.mk k '' W}`,
yet neither `hf.inducedThread` is continuous nor `singleUscF` is `UpperHemicontinuous`. -/
theorem singleSummandUSC_gcellMap_discontinuous_inducedThread :
    let _ : ∀ n, TopologicalSpace (singleUscG.toInverseSeq.obj n) :=
      fun n ↦ (singleUscG.graph n).topology
    let _ : ∀ k, TopologicalSpace (singleUscH.toInverseSeq.obj k) :=
      fun k ↦ (singleUscH.graph k).topology
    IsGCellStructure singleUscG ∧ IsGCellStructure singleUscH ∧
    ∃ hf : IsGCellMap singleUscG singleUscH singleUscF,
      (∀ (x : InverseLimit singleUscG.toInverseSeq) (i : ℕ),
        ∃! y : singleUscH.graph i, ⟨i, y⟩ ∈ singleUscF ⟨i, x i⟩) ∧
      (∀ (k : ℕ) (W : Set (singleUscH.graph k)),
        IsOpen W → IsOpen { p | singleUscF p ⊆ Sigma.mk k '' W }) ∧
      ¬ Continuous hf.inducedThread ∧
      ¬ UpperHemicontinuous singleUscF := by
  intro _ _
  have hf : IsGCellMap singleUscG singleUscH singleUscF := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨n, t⟩ i j hij y ⟨hle, hy⟩
      refine ⟨le_trans hij hle, ?_⟩
      change singleUscValH (singleUscH.bondingMap i j hij y) = _
      rw [singleUscH_bondingMap_eq hij y]
      exact hy
    · intro i j hij x k ⟨y, hki, hy⟩
      rw [singleUscG_bondingMap_eq hij x] at hki hy ⊢
      refine ⟨⟨y, le_trans hki (max_le_max hij le_rfl), hy⟩, fun z ⟨_, hz⟩ ↦ ⟨hki, hz⟩⟩
    · rintro i k x y a b hxy ⟨_, ha⟩ ⟨_, hb⟩
      change singleUscValG x = singleUscValG y at hxy
      change singleUscValH a = if singleUscValG x ≤ 0 then 0 else 1 at ha
      change singleUscValH b = if singleUscValG y ≤ 0 then 0 else 1 at hb
      change singleUscValH a = singleUscValH b
      rw [hxy] at ha
      exact ha.trans hb.symm
    · intro x k
      let _ : TopologicalSpace (singleUscH.graph k) := (singleUscH.graph k).topology
      refine ⟨k, ?_⟩
      let yk : singleUscH.graph k :=
        singleUscOfReal k (if singleUscValG (n := k) (x k) ≤ 0 then 0 else 1)
      have hseq : { a : singleUscH.graph k | ⟨k, a⟩ ∈ singleUscF ⟨k, x k⟩ } = {yk} := by
        ext a
        change (k ≤ max k 1 ∧ singleUscValH a = singleUscValH yk) ↔ a = yk
        exact and_iff_right (le_max_left k 1)
      dsimp only
      rw [hseq]
      exact ⟨isCompact_singleton,
        ⟨fun {a b} hne ↦ by exfalso; apply hne; ext; exact a.2.trans b.2.symm⟩,
        Set.singleton_nonempty _⟩
  have hsing : ∀ (x : InverseLimit singleUscG.toInverseSeq) (i : ℕ),
      ∃! y : singleUscH.graph i, ⟨i, y⟩ ∈ singleUscF ⟨i, x i⟩ := fun x i ↦
    ⟨singleUscOfReal i (if singleUscValG (n := i) (x i) ≤ 0 then 0 else 1),
      ⟨le_max_left i 1, rfl⟩, fun _ h ↦ h.2⟩
  have hsingle_open : ∀ (k : ℕ) (W : Set (singleUscH.graph k)),
      IsOpen W → IsOpen { p | singleUscF p ⊆ Sigma.mk k '' W } := fun k W _ ↦ by
    have hemp : { p : Σ n, singleUscG.graph n | singleUscF p ⊆ Sigma.mk k '' W } = ∅ := by
      ext ⟨n, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.subset_def]
      intro hsub
      rcases hsub ⟨0, singleUscOfReal 0 (if singleUscValG t ≤ 0 then 0 else 1)⟩
        ⟨Nat.zero_le _, rfl⟩ with ⟨_, _, h0⟩
      rcases hsub ⟨1, singleUscOfReal 1 (if singleUscValG t ≤ 0 then 0 else 1)⟩
        ⟨le_max_right n 1, rfl⟩ with ⟨_, _, h1⟩
      have hk0 : 0 = k := (Sigma.mk.inj_iff.mp h0).1.symm
      have hk1 : 1 = k := (Sigma.mk.inj_iff.mp h1).1.symm
      omega
    rw [hemp]
    exact isOpen_empty
  have hnot_cont : ¬ Continuous hf.inducedThread := by
    intro hcont
    let c : ℝ → InverseLimit singleUscG.toInverseSeq := fun t ↦ ⟨fun _ ↦ t, fun _ ↦ rfl⟩
    have hc_cont : Continuous c := Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_id) _
    let g : ℝ → ℝ := fun t ↦ hf.inducedThread (c t) 0
    have hg_cont : Continuous g :=
      (InverseLimit.continuous_proj 0).comp (hcont.comp hc_cont)
    have hpre : g ⁻¹' Set.Iio (1 / 2 : ℝ) = Set.Iic (0 : ℝ) := by
      ext t
      have hmem := hf.inducedThread_mem_of_singleton hsing (c t) 0
      have hgt : g t = if t ≤ 0 then (0 : ℝ) else 1 := hmem.2
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Iic, hgt]
      split_ifs with ht <;> constructor <;> intro h <;> linarith
    have hopen : IsOpen (Set.Iic (0 : ℝ)) := hpre ▸ isOpen_Iio.preimage hg_cont
    rcases Metric.isOpen_iff.mp hopen 0 (Set.mem_Iic.mpr le_rfl) with ⟨ε, hε, hball⟩
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hle : ε / 2 ≤ 0 := hball hmem
    linarith
  have hnot_usc : ¬ UpperHemicontinuous singleUscF := fun husc ↦
    hnot_cont (IsGCellMap.continuous_of_upperHemicontinuous_singleton husc hsing
      (hf.inducedThread_mem_of_singleton hsing))
  exact ⟨instIsGCellStructureSingleUscG, instIsGCellStructureSingleUscH, hf,
    hsing, hsingle_open, hnot_cont, hnot_usc⟩

end SingleSummandUSCCounterexample

section ThmLastCounterexample

/-- Level-`n` cellular graph on `[0, 1]` with edge tolerance `|x - y| ≤ (1/2)^n`. -/
@[expose] noncomputable def lastGraph (n : ℕ) : CellularGraph.{0} where
  carrier := Set.Icc (0 : ℝ) 1
  nonempty := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  rel a b := |a.1 - b.1| ≤ (1 / 2 : ℝ) ^ n
  refl a := by rw [sub_self, abs_zero]; positivity
  symm _ _ h := by rwa [abs_sub_comm]

/-- Domain g-cell structure on `[0, 1]` with edge tolerance `(1/2)^n`. -/
@[expose] noncomputable def lastG : CellularInverseSeq.{0} where
  graph := lastGraph
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond n a b hab := by
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    exact le_trans hab hpow

/-- Level-`n` cellular graph on `[0, 1]` which is complete at `n = 0` and diagonal for `n ≥ 1`. -/
@[expose] def lastHGraph (n : ℕ) : CellularGraph.{0} where
  carrier := Set.Icc (0 : ℝ) 1
  nonempty := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  rel a b := n = 0 ∨ a = b
  refl _ := Or.inr rfl
  symm _ _ h := h.imp id Eq.symm

/-- Target g-cell structure on `[0, 1]` whose level `0` (1-based `H_1`) is complete while higher
levels `n + 1` carry the diagonal relation. -/
@[expose] def lastH : CellularInverseSeq.{0} where
  graph := lastHGraph
  bond _ := id
  continuous_bond _ := continuous_id
  map_rel_bond n _ _ h := by
    rcases h with h0 | rfl
    · omega
    · exact Or.inr rfl

private lemma lastG_const_val (x : InverseLimit lastG.toInverseSeq) (n : ℕ) :
    (x n : Set.Icc (0 : ℝ) 1) = x 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb := InverseLimit.bond_proj x n
    change (x (n + 1) : Set.Icc (0 : ℝ) 1) = x n at hb
    exact hb.trans ih

private lemma lastH_const_val (y : InverseLimit lastH.toInverseSeq) (n : ℕ) :
    (y n : Set.Icc (0 : ℝ) 1) = y 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb := InverseLimit.bond_proj y n
    change (y (n + 1) : Set.Icc (0 : ℝ) 1) = y n at hb
    exact hb.trans ih

instance instIsGCellStructureLastG : IsGCellStructure lastG := by
  refine ⟨fun {u v w} huv hvw k ↦ ?_⟩
  have huv_eq : (u 0 : Set.Icc (0 : ℝ) 1) = v 0 := by
    have hle : ∀ n : ℕ, |(u 0 : Set.Icc (0 : ℝ) 1).1 - (v 0 : Set.Icc (0 : ℝ) 1).1| ≤
        (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [← lastG_const_val u n, ← lastG_const_val v n]
      exact huv n
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : |(u 0 : Set.Icc (0 : ℝ) 1).1 - (v 0 : Set.Icc (0 : ℝ) 1).1| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
    have hsub : (u 0 : Set.Icc (0 : ℝ) 1).1 - (v 0 : Set.Icc (0 : ℝ) 1).1 = 0 :=
      abs_nonpos_iff.mp h0
    exact Subtype.ext (sub_eq_zero.mp hsub)
  have hvw_eq : (v 0 : Set.Icc (0 : ℝ) 1) = w 0 := by
    have hle : ∀ n : ℕ, |(v 0 : Set.Icc (0 : ℝ) 1).1 - (w 0 : Set.Icc (0 : ℝ) 1).1| ≤
        (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [← lastG_const_val v n, ← lastG_const_val w n]
      exact hvw n
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h0 : |(v 0 : Set.Icc (0 : ℝ) 1).1 - (w 0 : Set.Icc (0 : ℝ) 1).1| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
    have hsub : (v 0 : Set.Icc (0 : ℝ) 1).1 - (w 0 : Set.Icc (0 : ℝ) 1).1 = 0 :=
      abs_nonpos_iff.mp h0
    exact Subtype.ext (sub_eq_zero.mp hsub)
  rw [lastG_const_val u k, lastG_const_val w k, huv_eq, hvw_eq]
  exact (lastG.graph k).refl _

instance instIsGCellStructureLastH : IsGCellStructure lastH := by
  refine ⟨fun {u v w} huv hvw k ↦ ?_⟩
  rcases huv 1 with h0 | h1
  · omega
  · rcases hvw 1 with h0 | h2
    · omega
    · have huw : (u 0 : Set.Icc (0 : ℝ) 1) = w 0 := by
        rw [← lastH_const_val u 1, ← lastH_const_val w 1, h1, h2]
      rw [lastH_const_val u k, lastH_const_val w k, huw]
      exact (lastH.graph k).refl _

/-- Identity quotient homeomorphism `lastF : lastG^* → lastH^*` sending `[const t]` to
`[const t]`. -/
@[expose] noncomputable def lastF : GCellQuotient lastG → GCellQuotient lastH :=
  Quotient.lift (fun x ↦ lastH.gcellQuotProj ⟨fun _ ↦ x 0, fun _ ↦ rfl⟩)
    fun u v huv ↦ (lastH.gcellQuotProj_eq_iff).mpr fun k ↦ by
      have hle : ∀ n : ℕ, |(u 0 : Set.Icc (0 : ℝ) 1).1 - (v 0 : Set.Icc (0 : ℝ) 1).1| ≤
          (1 / 2 : ℝ) ^ n := fun n ↦ by
        rw [← lastG_const_val u n, ← lastG_const_val v n]
        exact ((CellularInverseSeq.limitSetoid_rel lastG _ _).mp huv) n
      have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h0 : |(u 0 : Set.Icc (0 : ℝ) 1).1 - (v 0 : Set.Icc (0 : ℝ) 1).1| ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
      have heq : (u 0 : Set.Icc (0 : ℝ) 1) = v 0 :=
        Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h0))
      rw [heq]
      exact (lastH.graph k).refl _

/-- Literal Theorem `\label{thm:last}` (`main.tex:1012–1035`) fails without the simplex-refinement
hypothesis on ball pullbacks: `lastG` and `lastH` are g-cell structures, `lastH.graph 0` is a
simplex, `lastF` is continuous, and every point-pullback slice `{x_i}` has compact Hausdorff
nonempty image in `H_k`, yet no `IsGCellMap` admits a slice-consistent weak g-cell realization
of `lastF`. -/
theorem thmLast_counterexample :
    let _ : ∀ n, TopologicalSpace (lastG.toInverseSeq.obj n) := fun n ↦ (lastG.graph n).topology
    let _ : ∀ k, TopologicalSpace (lastH.toInverseSeq.obj k) := fun k ↦ (lastH.graph k).topology
    IsGCellStructure lastG ∧ IsGCellStructure lastH ∧
    (∀ a b : lastH.graph 0, (lastH.graph 0).rel a b) ∧
    Continuous lastF ∧
    (∀ (x : InverseLimit lastG.toInverseSeq) (k : ℕ), ∃ i : ℕ,
      let S := quotPullbackSlice (i := i) lastF {(x i : Set.Icc (0 : ℝ) 1)} k
      IsCompact S ∧ T2Space S ∧ S.Nonempty) ∧
    ¬ ∃ (f : (Σ n, lastG.graph n) → Set (Σ k, lastH.graph k)),
        IsGCellMap lastG lastH f ∧
        ∃ (fbar : InverseLimit lastG.toInverseSeq → InverseLimit lastH.toInverseSeq)
          (hfbar : IsWeakGCellMap lastG lastH fbar),
          WeakGCellMap.quotMap hfbar = lastF ∧
          (∀ (x : InverseLimit lastG.toInverseSeq) (k : ℕ),
            ∃ i : ℕ, ⟨k, fbar x k⟩ ∈ f ⟨i, x i⟩) := by
  classical
  intro _ _
  have hlift_cont : Continuous (fun x : InverseLimit lastG.toInverseSeq ↦
      lastH.gcellQuotProj ⟨fun _ ↦ x 0, fun _ ↦ rfl⟩) :=
    (CellularInverseSeq.continuous_gcellQuotProj lastH).comp
      (Continuous.subtype_mk (continuous_pi fun _ ↦ InverseLimit.continuous_proj 0) _)
  have hF_cont : Continuous lastF := Continuous.quotient_lift hlift_cont _
  have hslice_comp : ∀ (x : InverseLimit lastG.toInverseSeq) (k : ℕ), ∃ i : ℕ,
      let S := quotPullbackSlice (i := i) lastF {(x i : Set.Icc (0 : ℝ) 1)} k
      IsCompact S ∧ T2Space S ∧ S.Nonempty := fun x k ↦ by
    let _ : TopologicalSpace (lastH.graph k) := (lastH.graph k).topology
    refine ⟨0, ?_⟩
    have hseq : quotPullbackSlice (i := 0) lastF {(x 0 : Set.Icc (0 : ℝ) 1)} k =
        {(x 0 : Set.Icc (0 : ℝ) 1)} := by
      ext b
      rw [mem_quotPullbackSlice_iff]
      constructor
      · rintro ⟨u, v, hu0, huv, rfl⟩
        have hu0' : (u 0 : Set.Icc (0 : ℝ) 1) = (x 0 : Set.Icc (0 : ℝ) 1) := hu0
        have hrel := (lastH.gcellQuotProj_eq_iff).mp huv
        rcases hrel 1 with h0 | h1
        · omega
        · change (v k : Set.Icc (0 : ℝ) 1) = (x 0 : Set.Icc (0 : ℝ) 1)
          rw [lastH_const_val v k, ← lastH_const_val v 1, h1, hu0']
      · intro hb
        have hb' : b = (x 0 : Set.Icc (0 : ℝ) 1) := hb
        exact ⟨x, ⟨fun _ ↦ x 0, fun _ ↦ rfl⟩, rfl, rfl, hb'.symm⟩
    dsimp only
    rw [hseq]
    exact ⟨isCompact_singleton,
      ⟨fun {a b} hne ↦ by exfalso; apply hne; ext; exact a.2.trans b.2.symm⟩,
      Set.singleton_nonempty _⟩
  refine ⟨instIsGCellStructureLastG, instIsGCellStructureLastH, fun _ _ ↦ Or.inl rfl,
    hF_cont, hslice_comp, ?_⟩
  rintro ⟨f, hf, fbar, hfbar, hquot, hmem⟩
  have hall_t : ∀ t : Set.Icc (0 : ℝ) 1, ∃ i : ℕ, ⟨1, t⟩ ∈ f ⟨i, t⟩ := fun t ↦ by
    let xt : InverseLimit lastG.toInverseSeq := ⟨fun _ ↦ t, fun _ ↦ rfl⟩
    obtain ⟨i, hi⟩ := hmem xt 1
    have hq : lastH.gcellQuotProj (fbar xt) = lastF (lastG.gcellQuotProj xt) :=
      (WeakGCellMap.quotMap_proj hfbar xt).symm.trans (congrFun hquot (lastG.gcellQuotProj xt))
    have hrel := (lastH.gcellQuotProj_eq_iff).mp hq
    rcases hrel 1 with h0 | h1
    · omega
    · change (fbar xt 1 : Set.Icc (0 : ℝ) 1) = t at h1
      rw [h1] at hi
      exact ⟨i, hi⟩
  choose idx hidx using hall_t
  have hunc : Uncountable (Set.Icc (0 : ℝ) 1) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_Icc_real zero_lt_one]
    exact Cardinal.aleph0_lt_continuum
  have hinf_fiber : ∃ i : ℕ, Set.Infinite { t : Set.Icc (0 : ℝ) 1 | idx t = i } := by
    by_contra hfin
    push Not at hfin
    have hcount_union : (⋃ i : ℕ, { t : Set.Icc (0 : ℝ) 1 | idx t = i }).Countable :=
      Set.countable_iUnion fun i ↦ (hfin i).countable
    have huniv_eq : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) =
        ⋃ i : ℕ, { t : Set.Icc (0 : ℝ) 1 | idx t = i } := by
      ext t
      exact ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨idx t, rfl⟩, fun _ ↦ trivial⟩
    rw [← huniv_eq, Set.countable_univ_iff] at hcount_union
    exact hunc.not_countable hcount_union
  rcases hinf_fiber with ⟨i, hi_inf⟩
  let S : Type := { t : Set.Icc (0 : ℝ) 1 // idx t = i }
  have _ : Infinite S := hi_inf.to_subtype
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  let bin : S → Fin (2 ^ i + 1) := fun t ↦
    ⟨Nat.floor (t.1.1 * (2 : ℝ) ^ i),
      (Nat.floor_lt (mul_nonneg t.1.2.1 hpow_pos.le)).mpr (by
        push_cast
        nlinarith [t.1.2.2])⟩
  obtain ⟨t₁, t₂, hne, hbin⟩ := Finite.exists_ne_map_eq_of_infinite bin
  have hfl_eq : Nat.floor (t₁.1.1 * (2 : ℝ) ^ i) = Nat.floor (t₂.1.1 * (2 : ℝ) ^ i) :=
    congrArg Fin.val hbin
  let m := Nat.floor (t₁.1.1 * (2 : ℝ) ^ i)
  have hm1_le : (m : ℝ) ≤ t₁.1.1 * (2 : ℝ) ^ i :=
    Nat.floor_le (mul_nonneg t₁.1.2.1 hpow_pos.le)
  have hm1_lt : t₁.1.1 * (2 : ℝ) ^ i < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm2_le : (m : ℝ) ≤ t₂.1.1 * (2 : ℝ) ^ i := by
    dsimp [m]
    rw [hfl_eq]
    exact Nat.floor_le (mul_nonneg t₂.1.2.1 hpow_pos.le)
  have hm2_lt : t₂.1.1 * (2 : ℝ) ^ i < (m : ℝ) + 1 := by
    dsimp [m]
    rw [hfl_eq]
    exact Nat.lt_floor_add_one _
  have hdiff : |(t₁.1.1 - t₂.1.1) * (2 : ℝ) ^ i| ≤ 1 := by
    rw [sub_mul, abs_le]
    constructor <;> linarith
  have hrelG : (lastG.graph i).rel t₁.1 t₂.1 := by
    change |t₁.1.1 - t₂.1.1| ≤ (1 / 2 : ℝ) ^ i
    rw [abs_mul, abs_of_pos hpow_pos] at hdiff
    rw [one_div_pow]
    exact (le_div_iff₀ hpow_pos).mpr hdiff
  have hi1 : ⟨1, t₁.1⟩ ∈ f ⟨i, t₁.1⟩ := by
    have h := hidx t₁.1
    rw [t₁.2] at h
    exact h
  have hi2 : ⟨1, t₂.1⟩ ∈ f ⟨i, t₂.1⟩ := by
    have h := hidx t₂.1
    rw [t₂.2] at h
    exact h
  have hrelH : (lastH.graph 1).rel t₁.1 t₂.1 := hf.rel_of_mem_slice hrelG hi1 hi2
  rcases hrelH with h0 | heq
  · omega
  · exact hne (Subtype.ext heq)

end ThmLastCounterexample

end Papers.arxiv_2501_14126
