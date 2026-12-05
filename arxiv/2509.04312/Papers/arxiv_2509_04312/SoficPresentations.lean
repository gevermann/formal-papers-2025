module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2509_04312.SymbolicPreliminaries

/-!
# Two-Sided Sofic Presentations, Mixing Numbers, and Proposition 2.3

Two-sided labeled Markov and directed-multigraph presentations of sofic subshifts, mixing numbers,
and the equivalence between topological mixing and mixing numbers for two-sided and forward sofic
subshifts in Meddaugh and Stephens, *"Shadowing with small diameter sets of bounded cardinality"*
(`arXiv:2509.04312v1`, Section 2, lines 211–221, Proposition `\label{soficmixingnumber}`), inside
namespace `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`.

## Main declarations

* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.twoSidedLabeledMarkovShift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.twoSidedLabeledEdgeShift`,
  `Subshift.isSofic_iff_exists_twoSidedLabeledMarkovShift`,
  `Subshift.isSofic_iff_exists_twoSidedLabeledEdgeShift`: two-sided labeled Markov and edge-shift
  presentations of sofic subshifts.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.IsMixingNumberZ`,
  `Subshift.HasMixingNumberZ`, `Subshift.IsMixingNumberNat`, `Subshift.HasMixingNumberNat`,
  `Subshift.HasMixingNumberZ.isTopologicallyMixing`,
  `Subshift.HasMixingNumberNat.isTopologicallyMixing`,
  `Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ`,
  `Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberNat`: mixing numbers and
  Proposition 2.3.

## Source correspondence

* `arXiv:2509.04312v1` (`ShadowingBySmallSetsOfBoundedCardinality.tex`) inside namespace
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`:
  - Section 2 (line 211): `twoSidedLabeledMarkovShift`, `twoSidedLabeledEdgeShift`,
    `Subshift.isSofic_iff_exists_twoSidedLabeledMarkovShift`,
    `Subshift.isSofic_iff_exists_twoSidedLabeledEdgeShift`.
  - Section 2, Proposition (`\label{soficmixingnumber}`, lines 216–221): `Subshift.IsMixingNumberZ`,
    `Subshift.HasMixingNumberZ`, `Subshift.IsMixingNumberNat`, `Subshift.HasMixingNumberNat`,
    `Subshift.HasMixingNumberZ.isTopologicallyMixing`,
    `Subshift.HasMixingNumberNat.isTopologicallyMixing`,
    `Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ`,
    `Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberNat`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_04312.SymbolicDynamics.FullShift

open Function Set _root_.SymbolicDynamics.FullShift

/-! ### 3. Two-sided labeled graph presentations, mixing numbers, and sofic mixing -/

section TwoSidedLabeledPresentations
section VertexLabeled
variable {Q : Type*} {A : Type*} [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  [TopologicalSpace A] [T2Space A]
/-- The two-sided subshift `Φ_λ(Σ_M) ⊆ ℤ → A` presented by `(Q, M, lbl)`. -/
def twoSidedLabeledMarkovShift (M : Matrix Q Q ℕ) (lbl : Q → A) : Subshift A ℤ :=
  (twoSidedMarkovShift M).imageOfMorphism (fun ω ↦ oneBlockCode lbl ω.1)
    ((continuous_oneBlockCode_of_discrete lbl).comp continuous_subtype_val)
    (isShiftEquivariant_iff.mpr fun k ω ↦ oneBlockCode_shift lbl k ω.1)
/-- Definitional expansion of `twoSidedLabeledMarkovShift`. -/
theorem twoSidedLabeledMarkovShift_def (M : Matrix Q Q ℕ) (lbl : Q → A) :
    twoSidedLabeledMarkovShift M lbl =
      (twoSidedMarkovShift M).imageOfMorphism (fun ω ↦ oneBlockCode lbl ω.1)
        ((continuous_oneBlockCode_of_discrete lbl).comp continuous_subtype_val)
        (isShiftEquivariant_iff.mpr fun k ω ↦ oneBlockCode_shift lbl k ω.1) := rfl
@[simp, norm_cast] theorem coe_twoSidedLabeledMarkovShift (M : Matrix Q Q ℕ) (lbl : Q → A) :
    ((twoSidedLabeledMarkovShift M lbl : Subshift A ℤ) : Set (ℤ → A)) =
      oneBlockCode lbl '' (twoSidedMarkovShift M : Set (ℤ → Q)) := by
  rw [twoSidedLabeledMarkovShift_def, Subshift.coe_imageOfMorphism]
  exact Set.ext fun _ ↦ ⟨fun ⟨ω, hω⟩ ↦ ⟨ω.1, ω.2, hω⟩, fun ⟨ω, hω, hy⟩ ↦ ⟨⟨ω, hω⟩, hy⟩⟩
@[simp, grind =] theorem mem_twoSidedLabeledMarkovShift_iff {M : Matrix Q Q ℕ} {lbl : Q → A}
    {y : ℤ → A} :
    y ∈ twoSidedLabeledMarkovShift M lbl ↔
      ∃ ω ∈ twoSidedMarkovShift M, oneBlockCode lbl ω = y := by
  rw [← SetLike.mem_coe, coe_twoSidedLabeledMarkovShift, mem_image]; simp only [SetLike.mem_coe]
/-- `Set.rangeFactorization` restricts `oneBlockCode lbl` to a factor map onto
`twoSidedLabeledMarkovShift M lbl`. -/
theorem isFactorMap_twoSidedLabeledMarkovShift (M : Matrix Q Q ℕ) (lbl : Q → A) :
    (twoSidedMarkovShift M).IsFactorMap (twoSidedLabeledMarkovShift M lbl)
      (Set.rangeFactorization fun ω : twoSidedMarkovShift M ↦ oneBlockCode lbl ω.1) :=
  (twoSidedMarkovShift M).isFactorMap_rangeFactorization _ _ _
/-- Every two-sided labeled Markov shift over a finite discrete state space `Q` is sofic. -/
theorem twoSidedLabeledMarkovShift_isSofic (M : Matrix Q Q ℕ) (lbl : Q → A) :
    (twoSidedLabeledMarkovShift M lbl).IsSofic := by
  by_cases hQ : Nonempty Q
  · let _ : Inhabited Q := Classical.inhabited_of_nonempty hQ
    exact (twoSidedMarkovShift_isOfFiniteType M).isSofic.of_isFactorMap
      (isFactorMap_twoSidedLabeledMarkovShift M lbl)
  · have : IsEmpty Q := not_nonempty_iff.mp hQ
    exact (show twoSidedLabeledMarkovShift M lbl = ⊥ by
      ext y; simp only [mem_twoSidedLabeledMarkovShift_iff, Subshift.notMem_bot, iff_false,
        not_exists]
      exact fun ω ↦ isEmptyElim (ω 0)) ▸ Subshift.isSofic_bot
end VertexLabeled

section EdgeLabeled
variable {E V : Type*} {A : Type*} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
  [TopologicalSpace A] [T2Space A]
/-- The two-sided subshift presented by `(E, src, tgt, ell)`. -/
def twoSidedLabeledEdgeShift (src tgt : E → V) (ell : E → A) : Subshift A ℤ :=
  twoSidedLabeledMarkovShift (edgeTransitionMatrix src tgt) ell
/-- Definitional expansion of `twoSidedLabeledEdgeShift`. -/
theorem twoSidedLabeledEdgeShift_def (src tgt : E → V) (ell : E → A) :
    twoSidedLabeledEdgeShift src tgt ell =
      twoSidedLabeledMarkovShift (edgeTransitionMatrix src tgt) ell := rfl
@[simp, norm_cast] theorem coe_twoSidedLabeledEdgeShift (src tgt : E → V) (ell : E → A) :
    ((twoSidedLabeledEdgeShift src tgt ell : Subshift A ℤ) : Set (ℤ → A)) =
      oneBlockCode ell '' (twoSidedEdgeShift src tgt : Set (ℤ → E)) := by
  rw [twoSidedLabeledEdgeShift_def, coe_twoSidedLabeledMarkovShift, twoSidedEdgeShift_def]
@[simp, grind =] theorem mem_twoSidedLabeledEdgeShift_iff {src tgt : E → V} {ell : E → A}
    {y : ℤ → A} :
    y ∈ twoSidedLabeledEdgeShift src tgt ell ↔
      ∃ ξ ∈ twoSidedEdgeShift src tgt, oneBlockCode ell ξ = y := by
  rw [← SetLike.mem_coe, coe_twoSidedLabeledEdgeShift, mem_image]; simp only [SetLike.mem_coe]
/-- Every two-sided labeled edge shift over a finite discrete edge set `E` is sofic. -/
theorem twoSidedLabeledEdgeShift_isSofic (src tgt : E → V) (ell : E → A) :
    (twoSidedLabeledEdgeShift src tgt ell).IsSofic :=
  twoSidedLabeledMarkovShift_isSofic (edgeTransitionMatrix src tgt) ell
end EdgeLabeled

/-- Every two-sided vertex-labeled Markov shift `(Q, M, lbl)` coincides with the two-sided
edge-labeled shift on `{e : Q × Q // M e.1 e.2 = 1}`. -/
theorem twoSidedLabeledMarkovShift_eq_twoSidedLabeledEdgeShift {Q A : Type*} [TopologicalSpace Q]
    [DiscreteTopology Q] [Finite Q] [TopologicalSpace A] [T2Space A]
    (M : Matrix Q Q ℕ) (lbl : Q → A) :
    twoSidedLabeledMarkovShift M lbl =
      twoSidedLabeledEdgeShift (E := {e : Q × Q // M e.1 e.2 = 1})
        (fun e ↦ e.1.1) (fun e ↦ e.1.2) (fun e ↦ lbl e.1.1) := by
  ext y
  rw [mem_twoSidedLabeledMarkovShift_iff, mem_twoSidedLabeledEdgeShift_iff]
  refine ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨fun n ↦ ⟨(ω n, ω (n + 1)), mem_twoSidedMarkovShift_iff.mp hω n⟩,
      mem_twoSidedEdgeShift_iff.mpr fun _ ↦ rfl, hy⟩, fun ⟨ξ, hξ, hy⟩ ↦ ?_⟩
  refine ⟨fun n ↦ (ξ n).1.1, mem_twoSidedMarkovShift_iff.mpr fun n ↦ ?_, hy⟩
  rw [← mem_twoSidedEdgeShift_iff.mp hξ n]; exact (ξ n).2
end TwoSidedLabeledPresentations

section TwoSidedSoficPresentation
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
private theorem labeledMarkovShift_reindex_fin {Q : Type*} [TopologicalSpace Q]
    [DiscreteTopology Q] [Finite Q] (M₀ : Matrix Q Q ℕ) (lbl₀ : Q → A) (hM₀ : M₀.IsZeroOne) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A),
      M.IsZeroOne ∧ labeledMarkovShift M₀ lbl₀ = labeledMarkovShift M lbl := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨k, M₀.submatrix e.symm e.symm, lbl₀ ∘ e.symm, hM₀.submatrix e.symm e.symm, ?_⟩
  ext y; simp only [mem_labeledMarkovShift_iff, mem_oneSidedMarkovShift_iff, Matrix.submatrix_apply]
  refine ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨e ∘ ω, fun n ↦ by simpa using hω n, ?_⟩,
    fun ⟨ω, hω, hy⟩ ↦ ⟨e.symm ∘ ω, hω, hy⟩⟩
  ext n; simpa using congrFun hy n
private theorem twoSidedLabeledMarkovShift_reindex_fin {Q : Type*} [TopologicalSpace Q]
    [DiscreteTopology Q] [Finite Q] (M₀ : Matrix Q Q ℕ) (lbl₀ : Q → A) (hM₀ : M₀.IsZeroOne) :
    ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A),
      M.IsZeroOne ∧ twoSidedLabeledMarkovShift M₀ lbl₀ = twoSidedLabeledMarkovShift M lbl := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨k, M₀.submatrix e.symm e.symm, lbl₀ ∘ e.symm, hM₀.submatrix e.symm e.symm, ?_⟩
  ext y
  simp only [mem_twoSidedLabeledMarkovShift_iff, mem_twoSidedMarkovShift_iff,
    Matrix.submatrix_apply]
  refine ⟨fun ⟨ω, hω, hy⟩ ↦ ⟨e ∘ ω, fun n ↦ by simpa using hω n, ?_⟩,
    fun ⟨ω, hω, hy⟩ ↦ ⟨e.symm ∘ ω, hω, hy⟩⟩
  ext n; simpa using congrFun hy n
/-- **Two-sided labeled Markov presentation of sofic subshifts**: over a discrete alphabet `A`, a
two-sided subshift `Y : Subshift A ℤ` is sofic if and only if there exist `k : ℕ`, a `{0, 1}`
matrix `M : Matrix (Fin k) (Fin k) ℕ`, and a state labeling `lbl : Fin k → A` such that
`Y = twoSidedLabeledMarkovShift M lbl`. -/
theorem Subshift.isSofic_iff_exists_twoSidedLabeledMarkovShift {Y : Subshift A ℤ} :
    Y.IsSofic ↔
      ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A),
        M.IsZeroOne ∧ Y = twoSidedLabeledMarkovShift M lbl := by
  refine ⟨fun hY ↦ ?_, fun ⟨_, M, lbl, _, hY⟩ ↦ hY ▸ twoSidedLabeledMarkovShift_isSofic M lbl⟩
  by_cases hY_ne : (Y : Set (ℤ → A)).Nonempty
  · rcases Subshift.isSofic_iff.mp hY with ⟨B, tB, dB, fB, iB, X, Φ, hX_sft, hΦ_fac⟩
    obtain ⟨y₀, _⟩ := hY_ne; have _ : Nonempty A := ⟨y₀ 0⟩
    obtain ⟨U, f, hf⟩ := (X.isMorphism_iff_exists_slidingBlockCode Y Φ).mp hΦ_fac.1
    obtain ⟨W, F, hFW, hXF⟩ := hX_sft.exists_hasWindow
    let R : ℕ := max (U.sup Int.natAbs) (W.sup Int.natAbs) + 1
    let N : ℕ := 2 * R; have hN : 0 < N := by omega
    have hu_nonneg : ∀ u : U, 0 ≤ u.1 + (R : ℤ) := fun u ↦ by
      have := Finset.le_sup (f := Int.natAbs) u.2; omega
    have hu_lt : ∀ u : U, (u.1 + (R : ℤ)).toNat < N := fun u ↦ by
      have := Finset.le_sup (f := Int.natAbs) u.2; omega
    have hW_sub : ∀ p ∈ F, ∀ h ∈ p.support, -(R : ℤ) ≤ h ∧ h ≤ (R : ℤ) := fun p hp h hh ↦ by
      have := Finset.le_sup (f := Int.natAbs) (hFW p hp hh); omega
    let shiftPat : Pattern B ℤ → Pattern B ℤ := fun p ↦
      { config := fun z ↦ p.config (z - (R : ℤ))
        support := p.support.map ⟨fun z ↦ z + (R : ℤ), add_left_injective (R : ℤ)⟩
        condition := fun z hz ↦ p.condition (z - (R : ℤ)) fun hmem ↦ hz <|
          Finset.mem_map.mpr ⟨z - (R : ℤ), hmem, by dsimp; omega⟩ }
    let F' : Set (Pattern B ℤ) := shiftPat '' F
    have hF'_supp : ∀ q ∈ F', q.support ⊆ Finset.Icc 0 (N : ℤ) := by
      rintro _ ⟨p, hp, rfl⟩ z hz; rcases Finset.mem_map.mp hz with ⟨h, hh, rfl⟩
      obtain ⟨hlo, hhi⟩ := hW_sub p hp h hh
      exact Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hforb_eq : Subshift.ofForbidden F = Subshift.ofForbidden F' := by
      ext x
      simp only [Subshift.mem_ofForbidden_iff, F', mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine ⟨fun hx p hp n hoc ↦ hx p hp (n + (R : ℤ)) ?_,
        fun hx p hp n hoc ↦ hx p hp (n - (R : ℤ)) ?_⟩
      · rw [Pattern.occursInAt_iff] at hoc ⊢; intro h hh
        simpa [shiftPat, show n + (h + (R : ℤ)) = n + (R : ℤ) + h by omega] using
          hoc (h + (R : ℤ)) (Finset.mem_map.mpr ⟨h, hh, rfl⟩)
      · rw [Pattern.occursInAt_iff] at hoc ⊢; intro z hz
        rcases Finset.mem_map.mp hz with ⟨h, hh, rfl⟩
        simpa [shiftPat, show n - (R : ℤ) + (h + (R : ℤ)) = n + h by omega] using hoc h hh
    let lbl₀ : (Fin N → B) → A := fun q ↦ f fun u ↦ q ⟨(u.1 + (R : ℤ)).toNat, hu_lt u⟩
    have hrec : ∀ x : X,
        oneBlockCode lbl₀ (twoSidedHigherBlockMap N x.1) =
          (Φ (X.restrictShift (R : ℤ) x) : ℤ → A) := fun x ↦ by
      rw [hf (X.restrictShift (R : ℤ) x)]; ext n
      simp only [oneBlockCode_apply, lbl₀, twoSidedHigherBlockMap_apply, slidingBlockCode_apply,
        Subshift.coe_restrictShift, shift_apply]
      congr 1; ext u; rw [Int.toNat_of_nonneg (hu_nonneg u)]; exact congrArg x.1 (by omega)
    have hmarkov : twoSidedHigherBlockMap N '' (X : Set (ℤ → B)) =
        (twoSidedMarkovShift (twoSidedSftMarkovMatrix hN F') : Set (ℤ → (Fin N → B))) := by
      rw [hXF.trans hforb_eq]
      exact congrArg SetLike.coe (twoSidedHigherBlock_ofForbidden_eq_twoSidedMarkovShift hN
        hF'_supp)
    have hY_eq : Y = twoSidedLabeledMarkovShift (twoSidedSftMarkovMatrix hN F') lbl₀ := by
      ext y; rw [mem_twoSidedLabeledMarkovShift_iff]; simp only [← SetLike.mem_coe, ← hmarkov]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨x', hx'⟩ := hΦ_fac.2 ⟨y, hy⟩
        let x : X := X.restrictShift (-(R : ℤ)) x'
        have hx_shift : X.restrictShift (R : ℤ) x = x' := by
          dsimp only [x]; rw [← X.restrictShift_add, neg_add_cancel, X.restrictShift_zero]
        exact ⟨twoSidedHigherBlockMap N x.1, ⟨x.1, x.2, rfl⟩,
          (hrec x).trans (hx_shift.symm ▸ congrArg Subtype.val hx')⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rw [hrec ⟨x, hx⟩]; exact (Φ (X.restrictShift (R : ℤ) ⟨x, hx⟩)).2
    obtain ⟨k, M, lbl, hM01, hreidx⟩ :=
      twoSidedLabeledMarkovShift_reindex_fin (twoSidedSftMarkovMatrix hN F') lbl₀
        (isZeroOne_twoSidedSftMarkovMatrix hN F')
    exact ⟨k, M, lbl, hM01, hY_eq.trans hreidx⟩
  · rw [not_nonempty_iff_eq_empty] at hY_ne
    refine ⟨0, 0, Fin.elim0, Matrix.IsZeroOne.zero, ?_⟩
    ext y; rw [← SetLike.mem_coe, hY_ne]
    simp only [mem_empty_iff_false, mem_twoSidedLabeledMarkovShift_iff, false_iff, not_exists]
    exact fun ω ↦ (ω 0).elim0
/-- **Two-sided labeled graph presentation of sofic subshifts**: over a discrete alphabet `A`,
`Y : Subshift A ℤ` is sofic if and only if `Y = twoSidedLabeledEdgeShift src tgt ell` for some
finite directed multigraph `src tgt : Fin m → Fin k` and edge labeling `ell : Fin m → A`. -/
theorem Subshift.isSofic_iff_exists_twoSidedLabeledEdgeShift {Y : Subshift A ℤ} :
    Y.IsSofic ↔
      ∃ (m k : ℕ) (src tgt : Fin m → Fin k) (ell : Fin m → A),
        Y = twoSidedLabeledEdgeShift src tgt ell := by
  refine ⟨fun hY ↦ ?_, fun ⟨_, _, src, tgt, ell, hY⟩ ↦
    hY ▸ twoSidedLabeledEdgeShift_isSofic src tgt ell⟩
  obtain ⟨k, M, lbl, _, rfl⟩ := Subshift.isSofic_iff_exists_twoSidedLabeledMarkovShift.mp hY
  obtain ⟨m, ⟨eE⟩⟩ := Finite.exists_equiv_fin {e : Fin k × Fin k // M e.1 e.2 = 1}
  refine ⟨m, k, fun i ↦ (eE.symm i).1.1, fun i ↦ (eE.symm i).1.2, fun i ↦ lbl (eE.symm i).1.1, ?_⟩
  rw [twoSidedLabeledMarkovShift_eq_twoSidedLabeledEdgeShift M lbl]
  ext y; simp only [mem_twoSidedLabeledEdgeShift_iff, mem_twoSidedEdgeShift_iff]
  refine ⟨fun ⟨ξ, hξ, hy⟩ ↦ ⟨eE ∘ ξ, fun n ↦ by simpa using hξ n, ?_⟩,
    fun ⟨ξ, hξ, hy⟩ ↦ ⟨eE.symm ∘ ξ, hξ, hy⟩⟩
  ext n; simpa using congrFun hy n
private theorem Subshift.isSofic_iff_exists_fin_labeledMarkovShift {Y : Subshift A ℕ} :
    Y.IsSofic ↔
      ∃ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A),
        M.IsZeroOne ∧ Y = labeledMarkovShift M lbl := by
  refine ⟨fun hY ↦ ?_, fun ⟨_, M, lbl, _, hY⟩ ↦ hY ▸ labeledMarkovShift_isSofic M lbl⟩
  obtain ⟨Q, _, _, _, M₀, lbl₀, hM₀, hY_eq⟩ := Subshift.isSofic_iff_exists_labeledMarkovShift.mp hY
  obtain ⟨k, M, lbl, hM, hreidx⟩ := labeledMarkovShift_reindex_fin M₀ lbl₀ hM₀
  exact ⟨k, M, lbl, hM, hY_eq.trans hreidx⟩
end TwoSidedSoficPresentation

namespace Subshift
section MixingNumbers
variable {A : Type*} [TopologicalSpace A]
/-- `M : ℕ` is a **mixing number** for `X : Subshift A ℤ` if `0 < M` and for all
`u, v ∈ X.languageZ` and `n ≥ M`, there exists `w ∈ X.wordsOfLengthZ n` with
`u ++ w ++ v ∈ X.languageZ`. -/
def IsMixingNumberZ (X : Subshift A ℤ) (M : ℕ) : Prop :=
  0 < M ∧ ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M,
    ∃ w ∈ (Subshift.wordsOfLengthZ X) n, u ++ w ++ v ∈ (Subshift.languageZ X)
/-- Definitional expansion of `Subshift.IsMixingNumberZ`. -/
theorem isMixingNumberZ_def (X : Subshift A ℤ) (M : ℕ) :
    (Subshift.IsMixingNumberZ X) M =
      (0 < M ∧ ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M,
        ∃ w ∈ (Subshift.wordsOfLengthZ X) n, u ++ w ++ v ∈ (Subshift.languageZ X)) := rfl
@[simp, grind =] theorem isMixingNumberZ_iff {X : Subshift A ℤ} {M : ℕ} :
    (Subshift.IsMixingNumberZ X) M ↔
      0 < M ∧ ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M,
        ∃ w ∈ (Subshift.wordsOfLengthZ X) n, u ++ w ++ v ∈ (Subshift.languageZ X) := Iff.rfl
/-- `X : Subshift A ℤ` **has a mixing number** if `X.IsMixingNumberZ M` holds for some `M : ℕ`. -/
def HasMixingNumberZ (X : Subshift A ℤ) : Prop := ∃ M : ℕ, (Subshift.IsMixingNumberZ X) M
/-- Definitional expansion of `Subshift.HasMixingNumberZ`. -/
theorem hasMixingNumberZ_def (X : Subshift A ℤ) :
    (Subshift.HasMixingNumberZ X) = ∃ M : ℕ, (Subshift.IsMixingNumberZ X) M := rfl
@[simp, grind =] theorem hasMixingNumberZ_iff {X : Subshift A ℤ} :
    (Subshift.HasMixingNumberZ X) ↔ ∃ M : ℕ, (Subshift.IsMixingNumberZ X) M := Iff.rfl
/-- `M : ℕ` is a **mixing number** for `X : Subshift A ℕ` if `0 < M` and for all
`u, v ∈ X.languageNat` and `n ≥ M`, there exists `w ∈ X.wordsOfLengthNat n` with
`u ++ w ++ v ∈ X.languageNat`. -/
def IsMixingNumberNat (X : Subshift A ℕ) (M : ℕ) : Prop :=
  0 < M ∧ ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M,
    ∃ w ∈ (Subshift.wordsOfLengthNat X) n, u ++ w ++ v ∈ (Subshift.languageNat X)
/-- Definitional expansion of `Subshift.IsMixingNumberNat`. -/
theorem isMixingNumberNat_def (X : Subshift A ℕ) (M : ℕ) :
    (Subshift.IsMixingNumberNat X) M =
      (0 < M ∧ ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M,
        ∃ w ∈ (Subshift.wordsOfLengthNat X) n, u ++ w ++ v ∈ (Subshift.languageNat X)) := rfl
@[simp, grind =] theorem isMixingNumberNat_iff {X : Subshift A ℕ} {M : ℕ} :
    (Subshift.IsMixingNumberNat X) M ↔
      0 < M ∧ ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M,
        ∃ w ∈ (Subshift.wordsOfLengthNat X) n, u ++ w ++ v ∈ (Subshift.languageNat X) := Iff.rfl
/-- `X : Subshift A ℕ` **has a mixing number** if `X.IsMixingNumberNat M` holds for some `M : ℕ`. -/
def HasMixingNumberNat (X : Subshift A ℕ) : Prop := ∃ M : ℕ, (Subshift.IsMixingNumberNat X) M
/-- Definitional expansion of `Subshift.HasMixingNumberNat`. -/
theorem hasMixingNumberNat_def (X : Subshift A ℕ) :
    (Subshift.HasMixingNumberNat X) = ∃ M : ℕ, (Subshift.IsMixingNumberNat X) M := rfl
@[simp, grind =] theorem hasMixingNumberNat_iff {X : Subshift A ℕ} :
    (Subshift.HasMixingNumberNat X) ↔ ∃ M : ℕ, (Subshift.IsMixingNumberNat X) M := Iff.rfl
private theorem exists_finset_cylinder_subset_open {G : Type*} {S : Set (G → A)} {U : Set S}
    (hU : IsOpen U) (x : S) (hx : x ∈ U) :
    ∃ I : Finset G, ∀ z : S, (∀ i ∈ I, z.1 i = x.1 i) → z ∈ U := by
  obtain ⟨U', hU'_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hU'_open x.1 hx
  exact ⟨I, fun z hz ↦ hpi fun i hi ↦ hz i (Finset.mem_coe.mp hi) ▸ (hu i (Finset.mem_coe.mp hi)).2⟩
/-- Every two-sided subshift with a mixing number is topologically mixing under
`X.shiftHomeomorph`. -/
theorem HasMixingNumberZ.isTopologicallyMixing {X : Subshift A ℤ}
    (hX : (Subshift.HasMixingNumberZ X)) :
    Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph X) := by
  rcases hX with ⟨M, _, hmix⟩; rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨IU, hIU⟩ := exists_finset_cylinder_subset_open hU x hxU
  obtain ⟨IV, hIV⟩ := exists_finset_cylinder_subset_open hV y hyV
  let K : ℕ := max (IU.sup Int.natAbs) (IV.sup Int.natAbs)
  let u := intSubword x.1 (-(K : ℤ)) (2 * K + 1); let v := intSubword y.1 (-(K : ℤ)) (2 * K + 1)
  have hu : u ∈ (Subshift.languageZ X) := intSubword_mem_languageZ x.2 (-(K : ℤ)) (by omega)
  have hv : v ∈ (Subshift.languageZ X) := intSubword_mem_languageZ y.2 (-(K : ℤ)) (by omega)
  refine ⟨2 * K + 1 + M, fun n hn ↦ ?_⟩; let m := n - (2 * K + 1)
  obtain ⟨w, hw, huwv⟩ := hmix u hu v hv m (by omega)
  have hw_len : w.length = m := length_of_mem_wordsOfLengthZ hw
  obtain ⟨_, z₀, hz₀, hz_sub⟩ := mem_languageZ_iff_length_pos_and_mem.mp huwv
  rw [List.length_append, List.length_append, length_intSubword, hw_len,
    length_intSubword] at hz_sub
  obtain ⟨h_uw, h_v⟩ := List.append_inj
    ((intSubword_add z₀ 0 (2 * K + 1 + m) (2 * K + 1)).symm.trans hz_sub) (by simp [u, hw_len])
  obtain ⟨h_u, _⟩ := List.append_inj
    ((intSubword_add z₀ 0 (2 * K + 1) m).symm.trans h_uw) (by simp [u])
  let z : X := ⟨shift (K : ℤ) z₀, X.mapsTo (K : ℤ) hz₀⟩
  have hzU : z ∈ U := hIU z fun i hi ↦ by
    have habs : i.natAbs ≤ K := le_trans (Finset.le_sup (f := Int.natAbs) hi) (le_max_left _ _)
    have hj_lt : (i + (K : ℤ)).toNat < u.length := by simp [u]; omega
    have hz_get := (intSubword_eq_iff.mp h_u).2 (i + (K : ℤ)).toNat hj_lt
    have hi1 : (K : ℤ) + i = 0 + (((i + (K : ℤ)).toNat : ℕ) : ℤ) := by omega
    have hi2 : -(K : ℤ) + (((i + (K : ℤ)).toNat : ℕ) : ℤ) = i := by omega
    dsimp only [z, shift_apply]; rw [hi1, hz_get]; dsimp only [u]; rw [getElem_intSubword, hi2]
  have hzV : (⇑(Subshift.shiftHomeomorph X))^[n] z ∈ V := hIV
      ((⇑(Subshift.shiftHomeomorph X))^[n] z) fun j hj ↦ by
    have habs : j.natAbs ≤ K := le_trans (Finset.le_sup (f := Int.natAbs) hj) (le_max_right _ _)
    have hj_lt : (j + (K : ℤ)).toNat < v.length := by simp [v]; omega
    have hz_get := (intSubword_eq_iff.mp h_v).2 (j + (K : ℤ)).toNat hj_lt
    rw [coe_shiftHomeomorph_iterate]; dsimp only [z, shift_apply]
    have hj1 : (K : ℤ) + ((n : ℤ) + j) =
        0 + ((2 * K + 1 + m : ℕ) : ℤ) + (((j + (K : ℤ)).toNat : ℕ) : ℤ) := by omega
    have hj2 : -(K : ℤ) + (((j + (K : ℤ)).toNat : ℕ) : ℤ) = j := by omega
    rw [hj1, hz_get]; dsimp only [v]; rw [getElem_intSubword, hj2]
  exact ⟨(⇑(Subshift.shiftHomeomorph X))^[n] z, ⟨z, hzU, rfl⟩, hzV⟩
/-- Every one-sided subshift with a mixing number is topologically mixing under
`X.restrictShift 1`. -/
theorem HasMixingNumberNat.isTopologicallyMixing {X : Subshift A ℕ}
    (hX : (Subshift.HasMixingNumberNat X)) :
    Dynamics.IsTopologicallyMixing (X.restrictShift 1) := by
  rcases hX with ⟨M, _, hmix⟩; rw [Dynamics.isTopologicallyMixing_iff]
  intro U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨IU, hIU⟩ := exists_finset_cylinder_subset_open hU x hxU
  obtain ⟨IV, hIV⟩ := exists_finset_cylinder_subset_open hV y hyV
  let K : ℕ := max (IU.sup id) (IV.sup id) + 1
  let u := prefixWord x.1 K; let v := prefixWord y.1 K
  have hu : u ∈ (Subshift.languageNat X) := by
    simpa [u] using prefixWord_mem_languageNat x.2 0 (Nat.succ_pos _)
  have hv : v ∈ (Subshift.languageNat X) := by
    simpa [v] using prefixWord_mem_languageNat y.2 0 (Nat.succ_pos _)
  refine ⟨K + M, fun n hn ↦ ?_⟩; let m := n - K
  obtain ⟨w, hw, huwv⟩ := hmix u hu v hv m (by omega)
  have hw_len : w.length = m := length_of_mem_wordsOfLengthNat hw
  obtain ⟨_, z₀, hz₀, hz_pre⟩ := mem_languageNat_iff_length_pos_and_mem.mp huwv
  rw [List.length_append, List.length_append, length_prefixWord, hw_len,
    length_prefixWord] at hz_pre
  obtain ⟨h_uw, h_v⟩ := List.append_inj
    ((prefixWord_add z₀ (K + m) K).symm.trans hz_pre) (by simp [u, hw_len])
  obtain ⟨h_u, _⟩ := List.append_inj
    ((prefixWord_add z₀ K m).symm.trans h_uw) (by simp [u])
  let z : X := ⟨z₀, hz₀⟩
  have hzU : z ∈ U := hIU z fun i hi ↦ by
    have hiK : i < u.length := by
      simp only [u, length_prefixWord]
      exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hi) (le_max_left _ _))
    have hz_get := (prefixWord_eq_iff.mp h_u).2 i hiK
    dsimp only [z]; rw [hz_get]; dsimp only [u]; exact getElem_prefixWord x.1 K i hiK
  have hzV : (X.restrictShift 1)^[n] z ∈ V := hIV ((X.restrictShift 1)^[n] z) fun j hj ↦ by
    have hjK : j < v.length := by
      simp only [v, length_prefixWord]
      exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hj) (le_max_right _ _))
    have hz_get := (prefixWord_eq_iff.mp h_v).2 j hjK
    rw [coe_restrictShift_one_iterate_nat, show n = K + m by omega]
    dsimp only [z]; rw [hz_get]; dsimp only [v]; exact getElem_prefixWord y.1 K j hjK
  exact ⟨(X.restrictShift 1)^[n] z, ⟨z, hzU, rfl⟩, hzV⟩
end MixingNumbers

section SoficMixingCharacterization
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
private theorem isOpen_intSubword_cylinder (X : Subshift A ℤ) (u : List A) :
    IsOpen {x : X | intSubword x.1 0 u.length = u} := by
  have heq : {x : X | intSubword x.1 0 u.length = u} =
      ⋂ i : Fin u.length, ((fun p : ℤ → A ↦ p (i.1 : ℤ)) ∘ Subtype.val) ⁻¹' {u[i]} := by
    ext x; rw [Set.mem_ofPred_eq, intSubword_eq_iff, mem_iInter]
    simp only [mem_preimage, comp_apply, mem_singleton_iff, zero_add, true_and]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete {u[i]}).preimage ((continuous_apply (i.1 : ℤ)).comp continuous_subtype_val)
private theorem isOpen_prefixWord_cylinder (X : Subshift A ℕ) (u : List A) :
    IsOpen {x : X | prefixWord x.1 u.length = u} := by
  have heq : {x : X | prefixWord x.1 u.length = u} =
      ⋂ i : Fin u.length, ((fun p : ℕ → A ↦ p i.1) ∘ Subtype.val) ⁻¹' {u[i]} := by
    ext x; rw [Set.mem_ofPred_eq, prefixWord_eq_iff, mem_iInter]
    simp only [mem_preimage, comp_apply, mem_singleton_iff, true_and]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete {u[i]}).preimage ((continuous_apply i.1).comp continuous_subtype_val)
private theorem exists_word_bridge_of_mixingZ {X : Subshift A ℤ}
    (hmix : Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph X))
    {u v : List A} (hu : u ∈ (Subshift.languageZ X)) (hv : v ∈ (Subshift.languageZ X)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ w ∈ (Subshift.wordsOfLengthZ X) n, u ++ w ++ v ∈ (Subshift.languageZ X)
        := by
  obtain ⟨hu_pos, xu, hxu, hxu_sub⟩ := mem_languageZ_iff_length_pos_and_mem.mp hu
  obtain ⟨_, xv, hxv, hxv_sub⟩ := mem_languageZ_iff_length_pos_and_mem.mp hv
  obtain ⟨N, hN⟩ := Dynamics.isTopologicallyMixing_iff.mp hmix
    {x : X | intSubword x.1 0 u.length = u} {x : X | intSubword x.1 0 v.length = v}
    (isOpen_intSubword_cylinder X u) ⟨⟨xu, hxu⟩, hxu_sub⟩
    (isOpen_intSubword_cylinder X v) ⟨⟨xv, hxv⟩, hxv_sub⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨z, hz_u, rfl⟩, hz_v⟩ := hN (u.length + n) (by omega)
  simp only [Set.mem_ofPred_eq, coe_shiftHomeomorph_iterate, intSubword_shift,
    add_zero] at hz_u hz_v
  refine ⟨intSubword z.1 (u.length : ℤ) n, intSubword_mem_wordsOfLengthZ z.2 _ n, ?_⟩
  have htot : intSubword z.1 0 (u.length + n + v.length) =
      u ++ intSubword z.1 (u.length : ℤ) n ++ v := by
    rw [intSubword_add, intSubword_add, zero_add, hz_u]
    congr 1; simpa [Int.natCast_add] using hz_v
  exact htot ▸ intSubword_mem_languageZ z.2 0 (by omega)
private theorem exists_word_bridge_of_mixingNat {X : Subshift A ℕ}
    (hmix : Dynamics.IsTopologicallyMixing (X.restrictShift 1))
    {u v : List A} (hu : u ∈ (Subshift.languageNat X)) (hv : v ∈ (Subshift.languageNat X)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ w ∈ (Subshift.wordsOfLengthNat X) n, u ++ w ++ v ∈
        (Subshift.languageNat X) := by
  obtain ⟨hu_pos, xu, hxu, hxu_pre⟩ := mem_languageNat_iff_length_pos_and_mem.mp hu
  obtain ⟨_, xv, hxv, hxv_pre⟩ := mem_languageNat_iff_length_pos_and_mem.mp hv
  obtain ⟨N, hN⟩ := Dynamics.isTopologicallyMixing_iff.mp hmix
    {x : X | prefixWord x.1 u.length = u} {x : X | prefixWord x.1 v.length = v}
    (isOpen_prefixWord_cylinder X u) ⟨⟨xu, hxu⟩, hxu_pre⟩
    (isOpen_prefixWord_cylinder X v) ⟨⟨xv, hxv⟩, hxv_pre⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨z, hz_u, rfl⟩, hz_v⟩ := hN (u.length + n) (by omega)
  simp only [Set.mem_ofPred_eq, coe_restrictShift_one_iterate_nat] at hz_u hz_v
  refine ⟨prefixWord (shift u.length z.1) n,
    mem_wordsOfLengthNat_iff_exists_shift.mpr ⟨z.1, z.2, u.length, rfl⟩, ?_⟩
  have htot : prefixWord z.1 (u.length + n + v.length) =
      u ++ prefixWord (shift u.length z.1) n ++ v := by
    rw [prefixWord_add, prefixWord_add, hz_u, hz_v]
  have hz_lang : prefixWord z.1 (u.length + n + v.length) ∈ (Subshift.languageNat X) := by
    simpa using prefixWord_mem_languageNat z.2 0 (by omega : 0 < u.length + n + v.length)
  exact htot ▸ hz_lang
private def endStatesZ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A)
    (u : List A) : Set (Fin k) :=
  {q : Fin k | ∃ ω ∈ twoSidedMarkovShift M,
    intSubword (oneBlockCode lbl ω) 0 u.length = u ∧ ω ((u.length - 1 : ℕ) : ℤ) = q}
private def startStatesZ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A)
    (v : List A) : Set (Fin k) :=
  {q : Fin k | ∃ η ∈ twoSidedMarkovShift M,
    intSubword (oneBlockCode lbl η) 0 v.length = v ∧ η 0 = q}
private theorem glue_nat_markov_walk {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ}
    {ω ζ η : ℕ → Fin k} (hω : ω ∈ oneSidedMarkovShift M) (hζ : ζ ∈ oneSidedMarkovShift M)
    (hη : η ∈ oneSidedMarkovShift M) {t₀ t₁ n : ℕ} (ht₀ : t₀ < t₁) (hn : t₁ = t₀ + (n + 1))
    (hωζ : ω t₀ = ζ 0) (hζη : η 0 = ζ (n + 1)) :
    (fun t : ℕ ↦ if t ≤ t₀ then ω t else if t < t₁ then ζ (t - t₀) else η (t - t₁)) ∈
      oneSidedMarkovShift M := mem_oneSidedMarkovShift_iff.mpr fun t ↦ by
  by_cases ht1 : t + 1 ≤ t₀
  · rw [ite_eq_left (by omega), ite_eq_left ht1]; exact mem_oneSidedMarkovShift_iff.mp hω t
  · by_cases ht0 : t ≤ t₀
    · have hteq : t = t₀ := by omega
      subst hteq; rw [ite_eq_left le_rfl, ite_eq_right (by omega), hωζ]
      split_ifs
      · simpa [show t + 1 - t = 1 by omega] using mem_oneSidedMarkovShift_iff.mp hζ 0
      · rw [show t + 1 = t₁ by omega, Nat.sub_self, hζη, show n = 0 by omega]
        exact mem_oneSidedMarkovShift_iff.mp hζ 0
    · rw [ite_eq_right ht0, ite_eq_right ht1]
      by_cases hlt1 : t + 1 < t₁
      · rw [ite_eq_left (by omega), ite_eq_left hlt1]
        simpa [show t + 1 - t₀ = (t - t₀) + 1 by omega] using mem_oneSidedMarkovShift_iff.mp hζ _
      · by_cases hlt0 : t < t₁
        · rw [ite_eq_left hlt0, ite_eq_right hlt1, show t + 1 = t₁ by omega, Nat.sub_self, hζη,
            show n + 1 = (t - t₀) + 1 by omega]; exact mem_oneSidedMarkovShift_iff.mp hζ (t - t₀)
        · rw [ite_eq_right hlt0, ite_eq_right hlt1]
          simpa [show t + 1 - t₁ = (t - t₁) + 1 by omega] using mem_oneSidedMarkovShift_iff.mp hη _
private theorem glue_int_markov_walk {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ}
    {ω ζ η : ℤ → Fin k} (hω : ω ∈ twoSidedMarkovShift M) (hζ : ζ ∈ twoSidedMarkovShift M)
    (hη : η ∈ twoSidedMarkovShift M) {t₀ t₁ : ℤ} {n : ℕ} (ht₀ : t₀ < t₁)
    (hn : t₁ = t₀ + ((n + 1 : ℕ) : ℤ)) (hωζ : ω t₀ = ζ 0) (hζη : η 0 = ζ ((n + 1 : ℕ) : ℤ)) :
    (fun t : ℤ ↦ if t ≤ t₀ then ω t else if t < t₁ then ζ (t - t₀) else η (t - t₁)) ∈
      twoSidedMarkovShift M := mem_twoSidedMarkovShift_iff.mpr fun t ↦ by
  by_cases ht1 : t + 1 ≤ t₀
  · rw [ite_eq_left (by omega), ite_eq_left ht1]; exact mem_twoSidedMarkovShift_iff.mp hω t
  · by_cases ht0 : t ≤ t₀
    · have hteq : t = t₀ := by omega
      subst hteq; rw [ite_eq_left le_rfl, ite_eq_right (by omega), hωζ]
      split_ifs
      · simpa [show t + 1 - t = 1 by omega] using mem_twoSidedMarkovShift_iff.mp hζ 0
      · rw [show t + 1 = t₁ by omega, sub_self, hζη, show n = 0 by omega]
        exact mem_twoSidedMarkovShift_iff.mp hζ 0
    · rw [ite_eq_right ht0, ite_eq_right ht1]
      by_cases hlt1 : t + 1 < t₁
      · rw [ite_eq_left (by omega), ite_eq_left hlt1]
        simpa [show t + 1 - t₀ = (t - t₀) + 1 by omega] using mem_twoSidedMarkovShift_iff.mp hζ _
      · by_cases hlt0 : t < t₁
        · rw [ite_eq_left hlt0, ite_eq_right hlt1, show t + 1 = t₁ by omega, sub_self, hζη,
            show ((n + 1 : ℕ) : ℤ) = (t - t₀) + 1 by omega]
          exact mem_twoSidedMarkovShift_iff.mp hζ (t - t₀)
        · rw [ite_eq_right hlt0, ite_eq_right hlt1]
          simpa [show t + 1 - t₁ = (t - t₁) + 1 by omega] using mem_twoSidedMarkovShift_iff.mp hη _
private theorem exists_bridgeZ_iff_statePair {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ)
    (lbl : Fin k → A) {u v : List A}
    (hu : u ∈ Subshift.languageZ (twoSidedLabeledMarkovShift M lbl))
    (hv : v ∈ Subshift.languageZ (twoSidedLabeledMarkovShift M lbl)) (n : ℕ) :
    (∃ w ∈ Subshift.wordsOfLengthZ (twoSidedLabeledMarkovShift M lbl) n,
      u ++ w ++ v ∈ Subshift.languageZ (twoSidedLabeledMarkovShift M lbl)) ↔
      ∃ ζ ∈ twoSidedMarkovShift M,
        ζ 0 ∈ endStatesZ M lbl u ∧ ζ ((n + 1 : ℕ) : ℤ) ∈ startStatesZ M lbl v := by
  let Y := twoSidedLabeledMarkovShift M lbl
  have hu_pos : 0 < u.length := (mem_languageZ_iff_length_pos_and_mem.mp hu).1
  have hv_pos : 0 < v.length := (mem_languageZ_iff_length_pos_and_mem.mp hv).1
  refine ⟨fun ⟨w, hw, huwv⟩ ↦ ?_, fun ⟨ζ, hζ, ⟨ω, hω, hω_u, hω_end⟩, ⟨η, hη, hη_v, hη_start⟩⟩ ↦ ?_⟩
  · have hw_len : w.length = n := length_of_mem_wordsOfLengthZ hw
    obtain ⟨_, y, hy, hy_sub⟩ := mem_languageZ_iff_length_pos_and_mem.mp huwv
    obtain ⟨ω, hω, rfl⟩ := mem_twoSidedLabeledMarkovShift_iff.mp hy
    rw [List.length_append, List.length_append, hw_len] at hy_sub
    obtain ⟨h_uw, h_v⟩ := List.append_inj
      ((intSubword_add (oneBlockCode lbl ω) 0 (u.length + n) v.length).symm.trans hy_sub)
      (by simp [hw_len])
    obtain ⟨h_u, _⟩ := List.append_inj
      ((intSubword_add (oneBlockCode lbl ω) 0 u.length n).symm.trans h_uw) (by simp)
    refine ⟨shift ((u.length - 1 : ℕ) : ℤ) ω, (twoSidedMarkovShift M).mapsTo _ hω,
      ⟨ω, hω, h_u, by simp⟩,
      ⟨shift ((u.length + n : ℕ) : ℤ) ω, (twoSidedMarkovShift M).mapsTo _ hω, ?_, ?_⟩⟩
    · rw [oneBlockCode_shift, intSubword_shift]; simpa using h_v
    · simp only [shift_apply]; exact congrArg ω (by omega)
  · let t₀ : ℤ := ((u.length - 1 : ℕ) : ℤ); let t₁ : ℤ := ((u.length + n : ℕ) : ℤ)
    let θ : ℤ → Fin k := fun t ↦ if t ≤ t₀ then ω t else if t < t₁ then ζ (t - t₀) else η (t - t₁)
    have hθ_mem : θ ∈ twoSidedMarkovShift M :=
      glue_int_markov_walk hω hζ hη (by omega) (by omega) hω_end hη_start
    have hy_mem : oneBlockCode lbl θ ∈ Y := mem_twoSidedLabeledMarkovShift_iff.mpr ⟨θ, hθ_mem, rfl⟩
    let w : List A := intSubword (oneBlockCode lbl θ) (u.length : ℤ) n
    refine ⟨w, intSubword_mem_wordsOfLengthZ hy_mem _ n, ?_⟩
    have hsub_u : intSubword (oneBlockCode lbl θ) 0 u.length = u :=
      (intSubword_eq_intSubword_iff.mpr fun j _ hhi ↦ by
        dsimp only [oneBlockCode_apply, θ]; rw [ite_eq_left (by omega)]).trans hω_u
    have hsub_v : intSubword (oneBlockCode lbl θ) t₁ v.length = v := by
      refine ((intSubword_eq_intSubword_iff (y := shift (-t₁) (oneBlockCode lbl η))).mpr
        fun j hlo _ ↦ ?_).trans ?_
      · dsimp only [oneBlockCode_apply, θ, shift_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact congrArg (fun z ↦ lbl (η z)) (by omega)
      · rw [intSubword_shift, neg_add_cancel]; exact hη_v
    have htot : intSubword (oneBlockCode lbl θ) 0 (u.length + n + v.length) = u ++ w ++ v := by
      rw [intSubword_add, intSubword_add, zero_add, hsub_u]
      congr 1; simpa [t₁, Int.natCast_add] using hsub_v
    exact htot ▸ intSubword_mem_languageZ hy_mem 0 (by omega)
private def endStatesNat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A)
    (u : List A) : Set (Fin k) :=
  {q : Fin k | ∃ ω ∈ oneSidedMarkovShift M,
    prefixWord (oneBlockCode lbl ω) u.length = u ∧ ω (u.length - 1) = q}
private def startStatesNat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (lbl : Fin k → A)
    (v : List A) : Set (Fin k) :=
  {q : Fin k | ∃ η ∈ oneSidedMarkovShift M,
    prefixWord (oneBlockCode lbl η) v.length = v ∧ η 0 = q}
private theorem exists_bridgeNat_iff_statePair {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ)
    (lbl : Fin k → A) {u v : List A}
    (hu : u ∈ Subshift.languageNat (labeledMarkovShift M lbl))
    (hv : v ∈ Subshift.languageNat (labeledMarkovShift M lbl)) (n : ℕ) :
    (∃ w ∈ Subshift.wordsOfLengthNat (labeledMarkovShift M lbl) n,
      u ++ w ++ v ∈ Subshift.languageNat (labeledMarkovShift M lbl)) ↔
      ∃ ζ ∈ oneSidedMarkovShift M,
        ζ 0 ∈ endStatesNat M lbl u ∧ ζ (n + 1) ∈ startStatesNat M lbl v := by
  let Y := labeledMarkovShift M lbl
  have hu_pos : 0 < u.length := (mem_languageNat_iff_length_pos_and_mem.mp hu).1
  have hv_pos : 0 < v.length := (mem_languageNat_iff_length_pos_and_mem.mp hv).1
  refine ⟨fun ⟨w, hw, huwv⟩ ↦ ?_, fun ⟨ζ, hζ, ⟨ω, hω, hω_u, hω_end⟩, ⟨η, hη, hη_v, hη_start⟩⟩ ↦ ?_⟩
  · have hw_len : w.length = n := length_of_mem_wordsOfLengthNat hw
    obtain ⟨_, y, hy, hy_pre⟩ := mem_languageNat_iff_length_pos_and_mem.mp huwv
    obtain ⟨ω, hω, rfl⟩ := mem_labeledMarkovShift_iff.mp hy
    rw [List.length_append, List.length_append, hw_len] at hy_pre
    obtain ⟨h_uw, h_v⟩ := List.append_inj
      ((prefixWord_add (oneBlockCode lbl ω) (u.length + n) v.length).symm.trans hy_pre)
      (by simp [hw_len])
    obtain ⟨h_u, _⟩ := List.append_inj
      ((prefixWord_add (oneBlockCode lbl ω) u.length n).symm.trans h_uw) (by simp)
    refine ⟨shift (u.length - 1) ω, (oneSidedMarkovShift M).mapsTo _ hω,
      ⟨ω, hω, h_u, by simp⟩,
      ⟨shift (u.length + n) ω, (oneSidedMarkovShift M).mapsTo _ hω, ?_, ?_⟩⟩
    · rw [oneBlockCode_shift]; exact h_v
    · simp only [shift_apply]; exact congrArg ω (by omega)
  · let t₀ : ℕ := u.length - 1; let t₁ : ℕ := u.length + n
    let θ : ℕ → Fin k := fun t ↦ if t ≤ t₀ then ω t else if t < t₁ then ζ (t - t₀) else η (t - t₁)
    have hθ_mem : θ ∈ oneSidedMarkovShift M :=
      glue_nat_markov_walk hω hζ hη (by omega) (by omega) hω_end hη_start
    have hy_mem : oneBlockCode lbl θ ∈ Y := mem_labeledMarkovShift_iff.mpr ⟨θ, hθ_mem, rfl⟩
    let w : List A := prefixWord (shift u.length (oneBlockCode lbl θ)) n
    refine ⟨w, mem_wordsOfLengthNat_iff_exists_shift.mpr ⟨_, hy_mem, u.length, rfl⟩, ?_⟩
    have hpre_u : prefixWord (oneBlockCode lbl θ) u.length = u :=
      prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ by
        dsimp only [oneBlockCode_apply, θ]; rw [ite_eq_left (by omega)]
        exact (prefixWord_eq_iff.mp hω_u).2 i hi⟩
    have hpre_v : prefixWord (shift t₁ (oneBlockCode lbl θ)) v.length = v :=
      prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ by
        dsimp only [shift_apply, oneBlockCode_apply, θ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
        exact (prefixWord_eq_iff.mp hη_v).2 i hi⟩
    have htot : prefixWord (oneBlockCode lbl θ) (u.length + n + v.length) = u ++ w ++ v := by
      rw [prefixWord_add, prefixWord_add, hpre_u, hpre_v]
    have hy_lang : prefixWord (oneBlockCode lbl θ) (u.length + n + v.length) ∈
        (Subshift.languageNat Y) := by
      simpa using prefixWord_mem_languageNat hy_mem 0 (by omega : 0 < u.length + n + v.length)
    exact htot ▸ hy_lang
private theorem mixing_number_sup_step {α : Type*} {Pairs : Set α} (hPairs_fin : Pairs.Finite)
    {P : α → ℕ → Prop} (hPair_bridge : ∀ p ∈ Pairs, ∃ N : ℕ, ∀ n ≥ N, P p n) :
    ∃ M > 0, ∀ p ∈ Pairs, ∀ n ≥ M, P p n := by
  classical
  let bound : α → ℕ := fun p ↦ if hp : p ∈ Pairs then Classical.choose (hPair_bridge p hp) else 0
  refine ⟨hPairs_fin.toFinset.sup bound + 1, Nat.succ_pos _, fun p hp n hn ↦ ?_⟩
  have hbp : bound p ≤ hPairs_fin.toFinset.sup bound :=
    Finset.le_sup (f := bound) (hPairs_fin.mem_toFinset.mpr hp)
  have hn_ge : Classical.choose (hPair_bridge p hp) ≤ n := by
    have hb : bound p = Classical.choose (hPair_bridge p hp) := dite_eq_left hp; omega
  exact Classical.choose_spec (hPair_bridge p hp) n hn_ge

/-- **Mixing characterization for two-sided sofic subshifts**: over a discrete alphabet `A`, a
two-sided sofic subshift `X : Subshift A ℤ` is topologically mixing under `X.shiftHomeomorph` if and
only if `X` admits a mixing number (`X.HasMixingNumberZ`). -/
theorem IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ {X : Subshift A ℤ} (hX : X.IsSofic) :
    Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph X) ↔ (Subshift.HasMixingNumberZ X)
        := by
  refine ⟨fun hmix ↦ ?_, HasMixingNumberZ.isTopologicallyMixing⟩
  obtain ⟨k, M, lbl, _, rfl⟩ := isSofic_iff_exists_twoSidedLabeledMarkovShift.mp hX
  let Y := twoSidedLabeledMarkovShift M lbl
  let Pairs : Set (Set (Fin k) × Set (Fin k)) :=
    {p |
        ∃ u ∈ (Subshift.languageZ Y), ∃ v ∈ (Subshift.languageZ Y),
        (endStatesZ M lbl u, startStatesZ M lbl v) = p}
  obtain ⟨M_mix, hpos, hM⟩ := mixing_number_sup_step (Set.toFinite Pairs) (P := fun p n ↦
      ∃ ζ ∈ twoSidedMarkovShift M, ζ 0 ∈ p.1 ∧ ζ ((n + 1 : ℕ) : ℤ) ∈ p.2) (by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨N, hN⟩ := exists_word_bridge_of_mixingZ hmix hu hv
    exact ⟨N, fun n hn ↦ (exists_bridgeZ_iff_statePair M lbl hu hv n).mp (hN n hn)⟩)
  exact ⟨M_mix, hpos, fun u hu v hv n hn ↦
    (exists_bridgeZ_iff_statePair M lbl hu hv n).mpr (hM _ ⟨u, hu, v, hv, rfl⟩ n hn)⟩

/-- **Mixing characterization for one-sided sofic subshifts**: over a discrete alphabet `A`, a
one-sided sofic subshift `X : Subshift A ℕ` is topologically mixing under `X.restrictShift 1` if and
only if `X` admits a mixing number (`X.HasMixingNumberNat`). -/
theorem IsSofic.isTopologicallyMixing_iff_hasMixingNumberNat {X : Subshift A ℕ} (hX : X.IsSofic) :
    Dynamics.IsTopologicallyMixing (X.restrictShift 1) ↔ (Subshift.HasMixingNumberNat X) := by
  refine ⟨fun hmix ↦ ?_, HasMixingNumberNat.isTopologicallyMixing⟩
  obtain ⟨k, M, lbl, _, rfl⟩ := isSofic_iff_exists_fin_labeledMarkovShift.mp hX
  let Y := labeledMarkovShift M lbl
  let Pairs : Set (Set (Fin k) × Set (Fin k)) :=
    {p | ∃ u ∈ (Subshift.languageNat Y), ∃ v ∈ (Subshift.languageNat Y),
      (endStatesNat M lbl u, startStatesNat M lbl v) = p}
  obtain ⟨M_mix, hpos, hM⟩ := mixing_number_sup_step (Set.toFinite Pairs) (P := fun p n ↦
      ∃ ζ ∈ oneSidedMarkovShift M, ζ 0 ∈ p.1 ∧ ζ (n + 1) ∈ p.2) (by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨N, hN⟩ := exists_word_bridge_of_mixingNat hmix hu hv
    exact ⟨N, fun n hn ↦ (exists_bridgeNat_iff_statePair M lbl hu hv n).mp (hN n hn)⟩)
  exact ⟨M_mix, hpos, fun u hu v hv n hn ↦
    (exists_bridgeNat_iff_statePair M lbl hu hv n).mpr (hM _ ⟨u, hu, v, hv, rfl⟩ n hn)⟩
end SoficMixingCharacterization
end Subshift
end Papers.arxiv_2509_04312.SymbolicDynamics.FullShift
