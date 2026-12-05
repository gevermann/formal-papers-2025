module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Every expansive $ m
   $-concave operator has $ m $-isometric dilation", arXiv:2507.07252,
   https://arxiv.org/abs/2507.07252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07252.DilationMatrix
public import Papers.arxiv_2507_07252.ExpansiveDilation
public import Papers.arxiv_2507_07252.RieszSesquilinear
public import PaperLib.Analysis.OperatorDilation.ConcaveOperator
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Analysis.OperatorDilation.QIsometry
public import PaperLib.Analysis.OperatorDilation.WeightedShift
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Minimality of Block-Matrix Dilations and Non-Isomorphic Minimal $2$-Isometric Dilations

This module completes the formalization of Michał Buchała's paper *"Every expansive $m$-concave
operator has $m$-isometric dilation"* (`arXiv:2507.07252`, version `arXiv:2507.07252v1`) by
establishing:

1. **Minimality of block-matrix dilations (`isMinimalSingleDilation_dilationMatrixOp`,
   `LemMinimalDilations`)**: whenever `U : H →L[ℂ] H'` has dense range and the unilateral shift
   weights `w : ℕ → H' →L[ℂ] H'` are uniformly bounded and strictly positive, the block-matrix
   dilation `dilationMatrixOp T U w hw` on `H ⊕ ℓ²(ℕ, H')` is minimal, satisfying the closed-join
   identity `H ⊕ ℓ²(ℕ, H') = ⋁_{n=0}^∞ W^n H`.
2. **Minimal $m$-isometric and $3$-isometric dilations (`CorMinimalDilations`,
   `CorMinimalDilations_threeConcave`)**: every expansive $m$-concave operator (`m ≥ 2`) admits a
   minimal $m$-isometric block-matrix dilation, and every $3$-concave operator (not necessarily
   expansive) admits a minimal $3$-isometric block-matrix dilation.
3. **Non-uniqueness up to isomorphism of minimal $2$-isometric dilations (`badeaSuciuDefect`,
   `badeaSuciuDilationOp`, `not_areDilationsIsomorphic_buchala_badeaSuciu`,
   `exists_nonisomorphic_minimal_twoIsometric_dilations`)**: for every $2$-concave non-isometric
   operator `T`, the Badea–Suciu minimal $2$-isometric dilation `W'` with defect operator
   `(Q - T.betaOp 1)^{1/2}` and identity shift weights is not isomorphic to Buchała's minimal
   $2$-isometric dilation `W` built from `Q^{1/2}`.
4. **Intended-domain concrete witnesses**: infinite-dimensional non-isometric $2$-concave witness
   `ContinuousLinearMap.perturbedShiftLp ℂ` on `ℓ²(ℕ, ℂ)` and non-expansive $3$-concave witness
   `1 + OperatorDilation.jordanNilpotent ℂ` on `ℂ²`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_07252.isMinimalSingleDilation_dilationMatrixOp` and
  `Papers.arxiv_2507_07252.LemMinimalDilations`: minimality and closed-join spanning identity for
  block-matrix dilations with dense-range defect map and strictly positive shift weights.
* `Papers.arxiv_2507_07252.CorMinimalDilations` and
  `Papers.arxiv_2507_07252.CorMinimalDilations_threeConcave`: existence of minimal $m$-isometric
  and $3$-isometric block-matrix dilations.
* `Papers.arxiv_2507_07252.badeaSuciuDefect` and
  `Papers.arxiv_2507_07252.badeaSuciuDilationOp`: the Badea–Suciu $2$-isometric dilation matrix
  and its API (`badeaSuciuDefect_def`, `badeaSuciuDefect_apply`, `badeaSuciuDilationOp_def`,
  `isDilation_badeaSuciuDilationOp`, `isMinimalSingleDilation_badeaSuciuDilationOp`,
  `isMIsometric_badeaSuciuDilationOp`).
* `Papers.arxiv_2507_07252.not_areDilationsIsomorphic_buchala_badeaSuciu` and
  `Papers.arxiv_2507_07252.exists_nonisomorphic_minimal_twoIsometric_dilations`: non-isomorphism
  of minimal $2$-isometric dilations of any $2$-concave non-isometric operator.
* `Papers.arxiv_2507_07252.isExpansive_perturbedShiftLp`,
  `Papers.arxiv_2507_07252.isMConcave_two_perturbedShiftLp`,
  `Papers.arxiv_2507_07252.not_isometry_perturbedShiftLp`,
  `Papers.arxiv_2507_07252.not_isMIsometric_two_perturbedShiftLp`,
  `Papers.arxiv_2507_07252.perturbedShiftLp_nonisomorphic_minimal_twoIsometric_dilations`, and
  `Papers.arxiv_2507_07252.one_add_jordanNilpotent_minimal_threeIsometric_dilation`: concrete
  Hilbert-space witnesses.

## Source correspondence

Corresponds to `dilations.tex` (`arXiv:2507.07252v1`, lines 205–266):
* `LemMinimalDilations` and `FormMinimalityCondition` (`dilations.tex:205-223`, `(3.9)`):
  `isMinimalSingleDilation_dilationMatrixOp` and `LemMinimalDilations`.
* `CorMinimalDilations` (`dilations.tex:224-230`): `CorMinimalDilations` and
  `CorMinimalDilations_threeConcave`.
* `Example` (`dilations.tex:232-266`, noting the typographical `W'` for `W` in the second display
  at `dilations.tex:245` and `U_1` for `U` at `dilations.tex:243`): `badeaSuciuDefect`,
  `badeaSuciuDilationOp`, `isDilation_badeaSuciuDilationOp`,
  `isMinimalSingleDilation_badeaSuciuDilationOp`, `isMIsometric_badeaSuciuDilationOp`,
  `not_areDilationsIsomorphic_buchala_badeaSuciu`, and
  `exists_nonisomorphic_minimal_twoIsometric_dilations`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_07252

open ContinuousLinearMap Finset
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace

section Minimality

private theorem span_pow_eq_iSup_range
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j : H →ₗᵢ[ℂ] K) (S : K →L[ℂ] K) :
    Submodule.span ℂ {k : K | ∃ (n : ℕ) (h : H), (S ^ n) (j h) = k} =
      ⨆ n : ℕ, LinearMap.range (((S ^ n).toLinearMap).comp j.toLinearMap) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun n ↦ ?_)
  · rintro _ ⟨n, h, rfl⟩
    exact Submodule.mem_iSup_of_mem n ⟨h, rfl⟩
  · rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨n, h, rfl⟩

/-- Any block-matrix dilation `dilationMatrixOp T U w hw` whose defect operator `U : H →L[ℂ] H'`
has dense range and whose shift weights `w j` are strictly positive is a minimal single dilation
along `WithLp.inlLi`. -/
theorem isMinimalSingleDilation_dilationMatrixOp
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (T : H →L[ℂ] H) {U : H →L[ℂ] H'} (hU : DenseRange U)
    {w : ℕ → H' →L[ℂ] H'} (hw : BddAbove (Set.range fun j ↦ ‖w j‖))
    (hw_pos : ∀ j, IsStrictlyPositive (w j)) :
    OperatorDilation.IsMinimalSingleDilation
      (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
      (dilationMatrixOp T U w hw) := by
  let jEmb := WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2)
  let W := dilationMatrixOp T U w hw
  rw [OperatorDilation.isMinimalSingleDilation_iff_forall_inner_eq_zero]
  intro k hk
  have hk0 : k.fst = 0 := by
    have h0 := hk 0 k.fst
    rw [pow_zero, one_apply_eq_self, WithLp.prod_inner_apply] at h0
    change ⟪k.fst, (jEmb k.fst).fst⟫_ℂ + ⟪k.snd, (jEmb k.fst).snd⟫_ℂ = 0 at h0
    rw [WithLp.fst_inlLi, WithLp.snd_inlLi, inner_zero_right, add_zero] at h0
    exact inner_self_eq_zero.mp h0
  have hkj : ∀ j : ℕ, k.snd j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      let P : H' →L[ℂ] H' := OperatorDilation.partialWeightProd w j
      have horth : ∀ h : H, ⟪(P†) (k.snd j), U h⟫_ℂ = 0 := fun h ↦ by
        let u := (W ^ (j + 1)) (jEmb h)
        have hu0 : ⟪k, u⟫_ℂ = 0 := hk (j + 1) h
        rw [WithLp.prod_inner_apply] at hu0
        change ⟪k.fst, u.fst⟫_ℂ + ⟪k.snd, u.snd⟫_ℂ = 0 at hu0
        rw [hk0, inner_zero_left, zero_add, lp.inner_eq_tsum] at hu0
        have hsingle : (∑' i : ℕ, ⟪k.snd i, u.snd i⟫_ℂ) = ⟪k.snd j, u.snd j⟫_ℂ := by
          refine tsum_eq_single j fun i hij ↦ ?_
          rcases lt_trichotomy i j with hij_lt | rfl | hij_gt
          · rw [ih i hij_lt, inner_zero_left]
          · exact absurd rfl hij
          · have hu_ge : u.snd i = 0 := by
              dsimp only [u, W]
              rw [pow_dilationMatrixOp_snd_ge T U w hw (j + 1) i (by omega),
                show (jEmb h).snd = 0 from rfl, lp.coeFn_zero, Pi.zero_apply, map_zero]
            rw [hu_ge, inner_zero_right]
        have huj : u.snd j = P (U h) := by
          dsimp only [u, W, P]
          rw [pow_dilationMatrixOp_snd_lt T U w hw (j + 1) j (Nat.lt_succ_self j),
            show (jEmb h).fst = h from rfl,
            show j + 1 - 1 - j = 0 by omega, pow_zero, one_apply_eq_self]
        rw [hsingle, huj] at hu0
        rw [adjoint_inner_left, hu0]
      have hPadj_zero : (P†) (k.snd j) = 0 := by
        have hall : ∀ y : H', ⟪(P†) (k.snd j), y⟫_ℂ = 0 := fun y ↦ by
          refine hU.induction (fun z hz ↦ ?_) (isClosed_eq (by fun_prop) continuous_const) y
          obtain ⟨h, rfl⟩ := hz
          exact horth h
        exact inner_self_eq_zero.mp (hall ((P†) (k.snd j)))
      have hP_unit : IsUnit P :=
        OperatorDilation.isUnit_partialWeightProd_of_forall_isUnit fun i _ ↦
          ((isStrictlyPositive_iff_complex (w i)).mp (hw_pos i)).1
      have hPadj_unit : IsUnit (P†) := by
        rw [← star_eq_adjoint]
        exact hP_unit.star
      obtain ⟨uP, huP⟩ := hPadj_unit
      have huP_zero : (uP : H' →L[ℂ] H') (k.snd j) = 0 := by rwa [huP]
      calc k.snd j
          = ((↑uP⁻¹ : H' →L[ℂ] H') * (uP : H' →L[ℂ] H')) (k.snd j) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
        _ = (↑uP⁻¹ : H' →L[ℂ] H') ((uP : H' →L[ℂ] H') (k.snd j)) := rfl
        _ = 0 := by rw [huP_zero, map_zero]
  exact WithLp.ofLp_injective 2 (Prod.ext hk0 (lp.ext (funext hkj)))

/-- Minimality of the block-matrix dilation `W` on `H ⊕ ℓ²(ℕ, closure (range U))` for any bounded
operator `U : H →L[ℂ] H` and uniformly bounded strictly positive weights `w`, proved both via
`OperatorDilation.IsMinimalSingleDilation` and as the explicit closed-join identity
`(⨆ n, range (W^n ∘ inlLi)).topologicalClosure = ⊤`. -/
theorem LemMinimalDilations
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : H →L[ℂ] H)
    (w : ℕ → U.range.closure →L[ℂ] U.range.closure)
    (hw : BddAbove (Set.range fun j ↦ ‖w j‖))
    (hw_pos : ∀ j, IsStrictlyPositive (w j)) :
    OperatorDilation.IsMinimalSingleDilation
        (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ U.range.closure) 2))
        (dilationMatrixOp T (codRestrictClosureRange U) w hw) ∧
      Submodule.topologicalClosure
        (⨆ n : ℕ,
          LinearMap.range
            (((dilationMatrixOp T (codRestrictClosureRange U) w hw) ^ n).toLinearMap.comp
              (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ U.range.closure) 2)).toLinearMap)) = ⊤ := by
  have hmin :
      OperatorDilation.IsMinimalSingleDilation
        (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ U.range.closure) 2))
        (dilationMatrixOp T (codRestrictClosureRange U) w hw) :=
    isMinimalSingleDilation_dilationMatrixOp T (denseRange_codRestrictClosureRange U) hw hw_pos
  refine ⟨hmin, ?_⟩
  rw [← span_pow_eq_iSup_range]
  exact OperatorDilation.isMinimalSingleDilation_iff.mp hmin

end Minimality

section MinimalDilationsCorollaries

/-- Every expansive $m$-concave operator (`m ≥ 2`) on a complex Hilbert space admits a minimal
$m$-isometric block-matrix dilation `W` on `H ⊕ ℓ²(ℕ, H')` (`H' ⊆ H` closed) with `U ≥ 0`,
`T† U² T = U²`, strictly positive shift weights `w j`, and `w j = 1` for `j < m - 2`. -/
theorem CorMinimalDilations
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {m : ℕ} (hm : 2 ≤ m) (hexp : T.IsExpansive) (hcon : T.IsMConcave m) :
    ∃ (H' : ClosedSubmodule ℂ H) (U : H →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
      (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
      0 ≤ H'.toSubmodule.subtypeL ∘L U ∧
      T† ∘L ((H'.toSubmodule.subtypeL ∘L U) ^ 2) ∘L T = (H'.toSubmodule.subtypeL ∘L U) ^ 2 ∧
      (∀ j, IsStrictlyPositive (w j)) ∧
      (∀ j < m - 2, w j = 1) ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) ∧
      (dilationMatrixOp T U w hw).IsMIsometric m ∧
      OperatorDilation.IsMinimalSingleDilation (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) := by
  obtain ⟨Q, hQiso, hΔQ⟩ := LemMConcaveAreQIsometries hexp hcon
  obtain ⟨w, hw, hw_pos, hw_lt, hdil, hmisom, -, -⟩ :=
    exists_mConcave_dilation_of_qIsometry hm hcon hQiso hΔQ
  let H' : ClosedSubmodule ℂ H := Q.posSqrt.range.closure
  let U : H →L[ℂ] H' := codRestrictClosureRange Q.posSqrt
  have hUeq : H'.toSubmodule.subtypeL ∘L U = Q.posSqrt :=
    subtypeL_comp_codRestrictClosureRange Q.posSqrt
  have hmin :
      OperatorDilation.IsMinimalSingleDilation (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) :=
    (LemMinimalDilations T Q.posSqrt w hw hw_pos).1
  refine ⟨H', U, w, hw, hUeq ▸ posSqrt_nonneg Q, ?_, hw_pos, hw_lt, hdil, hmisom, hmin⟩
  rw [hUeq, sq, ContinuousLinearMap.mul_def, posSqrt_comp_posSqrt hQiso.nonneg,
    hQiso.adjoint_conj_eq]

/-- Every $3$-concave operator (not necessarily expansive) on a complex Hilbert space admits a
minimal $3$-isometric block-matrix dilation `W` on `H ⊕ ℓ²(ℕ, H')` (`H' ⊆ H` closed) with `U ≥ 0`,
strictly positive shift weights `w j`, and `w 0 = 1`. -/
theorem CorMinimalDilations_threeConcave
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hcon : T.IsMConcave 3) :
    ∃ (H' : ClosedSubmodule ℂ H) (U : H →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
      (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
      0 ≤ H'.toSubmodule.subtypeL ∘L U ∧
      (∀ j, IsStrictlyPositive (w j)) ∧
      w 0 = 1 ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) ∧
      (dilationMatrixOp T U w hw).IsMIsometric 3 ∧
      OperatorDilation.IsMinimalSingleDilation (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) := by
  obtain ⟨w, hw, hw_pos, hw0, hdil, hmisom⟩ := threeConcaveDilation_spec hcon
  let Δ := T.betaOp 2
  let H' : ClosedSubmodule ℂ H := Δ.posSqrt.range.closure
  let U : H →L[ℂ] H' := codRestrictClosureRange Δ.posSqrt
  have hUeq : H'.toSubmodule.subtypeL ∘L U = Δ.posSqrt :=
    subtypeL_comp_codRestrictClosureRange Δ.posSqrt
  have hmin :
      OperatorDilation.IsMinimalSingleDilation (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2))
        (dilationMatrixOp T U w hw) :=
    (LemMinimalDilations T Δ.posSqrt w hw hw_pos).1
  exact ⟨H', U, w, hw, hUeq ▸ posSqrt_nonneg Δ, hw_pos, hw0, hdil, hmisom, hmin⟩

end MinimalDilationsCorollaries

section BadeaSuciuExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Badea–Suciu defect operator `(Q - T.betaOp 1)^{1/2}` associated to `T, Q : H →L[ℂ] H`. -/
noncomputable def badeaSuciuDefect (T Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (Q - T.betaOp 1).posSqrt

/-- Definitional formula for `badeaSuciuDefect`. -/
theorem badeaSuciuDefect_def (T Q : H →L[ℂ] H) :
    badeaSuciuDefect T Q = (Q - T.betaOp 1).posSqrt := by
  rfl

/-- Evaluation formula for `badeaSuciuDefect`. -/
@[simp, grind =]
theorem badeaSuciuDefect_apply (T Q : H →L[ℂ] H) (x : H) :
    badeaSuciuDefect T Q x = (Q - T.betaOp 1).posSqrt x := by
  rfl

private theorem bddAbove_const_one_norm (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℂ E] :
    BddAbove (Set.range fun _ : ℕ ↦ ‖(1 : E →L[ℂ] E)‖) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_id_le⟩

/-- The Badea–Suciu block-matrix dilation `W'` on
`H ⊕ ℓ²(ℕ, closure (range (badeaSuciuDefect T Q)))` with defect map
`codRestrictClosureRange (badeaSuciuDefect T Q)` and constant identity shift weights. -/
noncomputable def badeaSuciuDilationOp (T Q : H →L[ℂ] H) :
    WithLp 2 (H × lp (fun _ : ℕ ↦ (badeaSuciuDefect T Q).range.closure) 2) →L[ℂ]
      WithLp 2 (H × lp (fun _ : ℕ ↦ (badeaSuciuDefect T Q).range.closure) 2) :=
  dilationMatrixOp T (codRestrictClosureRange (badeaSuciuDefect T Q))
    (fun _ ↦ 1) (bddAbove_const_one_norm (badeaSuciuDefect T Q).range.closure)

/-- Definitional formula for `badeaSuciuDilationOp` as a block-matrix dilation with constant
identity weights. -/
theorem badeaSuciuDilationOp_def (T Q : H →L[ℂ] H) :
    badeaSuciuDilationOp T Q =
      dilationMatrixOp T (codRestrictClosureRange (badeaSuciuDefect T Q))
        (fun _ ↦ 1)
        (show BddAbove
            (Set.range fun _ : ℕ ↦
              ‖(1 : (badeaSuciuDefect T Q).range.closure →L[ℂ]
                (badeaSuciuDefect T Q).range.closure)‖) from
          ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_id_le⟩) := by
  rfl

/-- `badeaSuciuDilationOp T Q` is a dilation of `T` along `WithLp.inlLi`. -/
theorem isDilation_badeaSuciuDilationOp (T Q : H →L[ℂ] H) :
    OperatorDilation.IsDilation T
      (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ (badeaSuciuDefect T Q).range.closure) 2))
      (badeaSuciuDilationOp T Q) := by
  rw [badeaSuciuDilationOp_def]
  exact isDilation_dilationMatrixOp T (codRestrictClosureRange (badeaSuciuDefect T Q)) _ _

/-- `badeaSuciuDilationOp T Q` is a minimal single dilation along `WithLp.inlLi`. -/
theorem isMinimalSingleDilation_badeaSuciuDilationOp (T Q : H →L[ℂ] H) :
    OperatorDilation.IsMinimalSingleDilation
      (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ (badeaSuciuDefect T Q).range.closure) 2))
      (badeaSuciuDilationOp T Q) := by
  rw [badeaSuciuDilationOp_def]
  exact (LemMinimalDilations T (badeaSuciuDefect T Q) (fun _ ↦ 1) _
    fun _ ↦ isStrictlyPositive_of_one_le le_rfl).1

private theorem isMIsometric_two_weightedShift_const_one
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hw : BddAbove (Set.range fun _ : ℕ ↦ ‖(1 : E →L[ℂ] E)‖)) :
    (OperatorDilation.weightedShift (fun _ : ℕ ↦ (1 : E →L[ℂ] E)) hw).IsMIsometric 2 := by
  have heq : OperatorDilation.weightedShift (fun _ : ℕ ↦ (1 : E →L[ℂ] E)) hw =
      OperatorDilation.unweightedShift ℂ E := by
    rw [OperatorDilation.unweightedShift_def]
  rw [heq]
  have h1 : (OperatorDilation.unweightedShift ℂ E).IsMIsometric 1 := by
    rw [isMIsometric_iff]
    refine ⟨le_rfl, ?_⟩
    rw [betaOp_one, OperatorDilation.adjoint_comp_unweightedShift, sub_self]
  exact h1.mono (by norm_num)

/-- Whenever `T` is a `Q`-isometry with `T.betaOp 1 ≤ Q`, the Badea–Suciu operator
`badeaSuciuDilationOp T Q` is $2$-isometric. -/
theorem isMIsometric_badeaSuciuDilationOp
    {T Q : H →L[ℂ] H} (hQiso : T.IsQIsometry Q) (hβQ : T.betaOp 1 ≤ Q) :
    (badeaSuciuDilationOp T Q).IsMIsometric 2 := by
  rw [badeaSuciuDilationOp_def]
  rw [isMIsometric_dilationMatrixOp_iff_re T (codRestrictClosureRange (badeaSuciuDefect T Q))
    (fun _ ↦ 1) _ (by norm_num : 1 ≤ 2)]
  refine ⟨isMIsometric_two_weightedShift_const_one _ _, fun h ↦ ?_⟩
  have hP1 : ∀ k : ℕ,
      OperatorDilation.partialWeightProd
        (fun _ : ℕ ↦ (1 : (badeaSuciuDefect T Q).range.closure →L[ℂ]
          (badeaSuciuDefect T Q).range.closure)) k = 1 := by
    intro k
    induction k with
    | zero => exact OperatorDilation.partialWeightProd_zero _
    | succ k ih =>
      rw [OperatorDilation.partialWeightProd_succ, ih, ← ContinuousLinearMap.mul_def, one_mul]
  have hsub0 : 0 ≤ Q - T.betaOp 1 := by
    rw [le_def] at hβQ ⊢
    simpa only [sub_zero] using hβQ
  have hU_sq (x : H) :
      ‖codRestrictClosureRange (badeaSuciuDefect T Q) x‖ ^ 2 =
        RCLike.re ⟪Q x, x⟫_ℂ - RCLike.re ⟪T.betaOp 1 x, x⟫_ℂ := by
    rw [norm_codRestrictClosureRange_apply, badeaSuciuDefect_def,
      norm_posSqrt_apply_sq hsub0 x, sub_apply, inner_sub_left, map_sub]
  have hQTh : RCLike.re ⟪Q (T h), T h⟫_ℂ = RCLike.re ⟪Q h, h⟫_ℂ :=
    congrArg RCLike.re (hQiso.inner_apply h h)
  have hβ2 :
      RCLike.re ⟪T.betaOp 2 h, h⟫_ℂ =
        RCLike.re ⟪T.betaOp 1 (T h), T h⟫_ℂ - RCLike.re ⟪T.betaOp 1 h, h⟫_ℂ := by
    rw [betaOp_succ T 1, sub_apply, comp_apply, comp_apply, inner_sub_left, map_sub,
      adjoint_inner_left]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc2]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton]
  rw [hIcc1, hIcc2]
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton, hP1, one_apply_eq_self, Nat.reduceSub, pow_zero, pow_one]
  rw [hβ2, hU_sq (T h), hU_sq h, hQTh]
  norm_num
  ring

omit [CompleteSpace H] in
private theorem norm_sq_dilationMatrixOp_inlLi_eq
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (T : H →L[ℂ] H) (U : H →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
    (hw : BddAbove (Set.range fun j ↦ ‖w j‖)) (h : H) :
    ‖dilationMatrixOp T U w hw (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H') 2) h)‖ ^ 2 =
      ‖T h‖ ^ 2 + ‖U h‖ ^ 2 := by
  rw [dilationMatrixOp_inlLi, WithLp.prod_norm_sq_eq_of_L2]
  change ‖T h‖ ^ 2 + ‖singleZeroCLM H' (U h)‖ ^ 2 = ‖T h‖ ^ 2 + ‖U h‖ ^ 2
  rw [singleZeroCLM_apply, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]

/-- For any non-isometric operator `T` and any `Q`-isometric majorant `Q ≥ T.betaOp 1`, Buchała's
block-matrix dilation built from `Q.posSqrt` (for any uniformly bounded weights `w`) is not
isomorphic to the Badea–Suciu dilation `badeaSuciuDilationOp T Q`. -/
theorem not_areDilationsIsomorphic_buchala_badeaSuciu
    {T Q : H →L[ℂ] H} (hnot : ¬ Isometry T) (hQiso : T.IsQIsometry Q) (hβQ : T.betaOp 1 ≤ Q)
    (w : ℕ → Q.posSqrt.range.closure →L[ℂ] Q.posSqrt.range.closure)
    (hw : BddAbove (Set.range fun j ↦ ‖w j‖)) :
    ¬ OperatorDilation.AreDilationsIsomorphic
      (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ Q.posSqrt.range.closure) 2))
      (dilationMatrixOp T (codRestrictClosureRange Q.posSqrt) w hw)
      (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ (badeaSuciuDefect T Q).range.closure) 2))
      (badeaSuciuDilationOp T Q) := by
  let j₁ := WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ Q.posSqrt.range.closure) 2)
  let W := dilationMatrixOp T (codRestrictClosureRange Q.posSqrt) w hw
  let j₂ := WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ (badeaSuciuDefect T Q).range.closure) 2)
  let W' := badeaSuciuDilationOp T Q
  intro hiso
  obtain ⟨V, hVj, hVW⟩ := OperatorDilation.areDilationsIsomorphic_iff.mp hiso
  have hsub0 : 0 ≤ Q - T.betaOp 1 := by
    rw [le_def] at hβQ ⊢
    simpa only [sub_zero] using hβQ
  have hβ1_re_zero : ∀ h : H, RCLike.re ⟪T.betaOp 1 h, h⟫_ℂ = 0 := fun h ↦ by
    have Wintertwine : V (W (j₁ h)) = W' (j₂ h) := by
      have happ : V (W (j₁ h)) = W' (V (j₁ h)) := congr($hVW (j₁ h))
      rwa [hVj h] at happ
    have hnorm_lhs : ‖V (W (j₁ h))‖ ^ 2 = ‖T h‖ ^ 2 + ‖Q.posSqrt h‖ ^ 2 := by
      rw [V.norm_map, norm_sq_dilationMatrixOp_inlLi_eq, norm_codRestrictClosureRange_apply]
    have hnorm_rhs : ‖W' (j₂ h)‖ ^ 2 = ‖T h‖ ^ 2 + ‖badeaSuciuDefect T Q h‖ ^ 2 := by
      dsimp only [W']
      rw [badeaSuciuDilationOp_def, norm_sq_dilationMatrixOp_inlLi_eq,
        norm_codRestrictClosureRange_apply]
    have hnorm_eq : ‖Q.posSqrt h‖ ^ 2 = ‖badeaSuciuDefect T Q h‖ ^ 2 := by
      have hsq : ‖V (W (j₁ h))‖ ^ 2 = ‖W' (j₂ h)‖ ^ 2 := by rw [Wintertwine]
      linarith [hnorm_lhs, hnorm_rhs]
    rw [norm_posSqrt_apply_sq hQiso.nonneg h, badeaSuciuDefect_def,
      norm_posSqrt_apply_sq hsub0 h, sub_apply, inner_sub_left, map_sub] at hnorm_eq
    linarith
  have hβ1_zero : T.betaOp 1 = 0 := (betaOp_eq_zero_iff T 1).mpr hβ1_re_zero
  have hisom1 : T.IsMIsometric 1 := isMIsometric_iff.mpr ⟨le_rfl, hβ1_zero⟩
  exact hnot (isMIsometric_one_iff_isometry.mp hisom1)

/-- Every $2$-concave non-isometric operator `T` on a complex Hilbert space admits two minimal
$2$-isometric block-matrix dilations `W` and `W'` on `H ⊕ ℓ²(ℕ, H₁)` and `H ⊕ ℓ²(ℕ, H₂)`
(`H₁, H₂ ⊆ H` closed) with nonnegative defect maps and strictly positive shift weights that are
not isomorphic as dilations of `T`. -/
theorem exists_nonisomorphic_minimal_twoIsometric_dilations
    {T : H →L[ℂ] H} (hcon : T.IsMConcave 2) (hnot : ¬ Isometry T) :
    ∃ (H₁ H₂ : ClosedSubmodule ℂ H)
      (U₁ : H →L[ℂ] H₁) (w₁ : ℕ → H₁ →L[ℂ] H₁) (hw₁ : BddAbove (Set.range fun j ↦ ‖w₁ j‖))
      (U₂ : H →L[ℂ] H₂) (w₂ : ℕ → H₂ →L[ℂ] H₂) (hw₂ : BddAbove (Set.range fun j ↦ ‖w₂ j‖)),
      0 ≤ H₁.toSubmodule.subtypeL ∘L U₁ ∧
      0 ≤ H₂.toSubmodule.subtypeL ∘L U₂ ∧
      (∀ j, IsStrictlyPositive (w₁ j)) ∧
      (∀ j, IsStrictlyPositive (w₂ j)) ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H₁) 2))
        (dilationMatrixOp T U₁ w₁ hw₁) ∧
      (dilationMatrixOp T U₁ w₁ hw₁).IsMIsometric 2 ∧
      OperatorDilation.IsMinimalSingleDilation (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H₁) 2))
        (dilationMatrixOp T U₁ w₁ hw₁) ∧
      OperatorDilation.IsDilation T (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H₂) 2))
        (dilationMatrixOp T U₂ w₂ hw₂) ∧
      (dilationMatrixOp T U₂ w₂ hw₂).IsMIsometric 2 ∧
      OperatorDilation.IsMinimalSingleDilation (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H₂) 2))
        (dilationMatrixOp T U₂ w₂ hw₂) ∧
      ¬ OperatorDilation.AreDilationsIsomorphic
        (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H₁) 2)) (dilationMatrixOp T U₁ w₁ hw₁)
        (WithLp.inlLi 2 ℂ H (lp (fun _ : ℕ ↦ H₂) 2)) (dilationMatrixOp T U₂ w₂ hw₂) := by
  obtain ⟨Q, hQiso, hβQ⟩ := LemMConcaveAreQIsometries hcon.isExpansive_of_two hcon
  obtain ⟨w₁, hw₁, hw₁_pos, -, hdil₁, hmisom₁, -, -⟩ :=
    exists_mConcave_dilation_of_qIsometry (by norm_num : 2 ≤ 2) hcon hQiso hβQ
  let H₁ : ClosedSubmodule ℂ H := Q.posSqrt.range.closure
  let U₁ : H →L[ℂ] H₁ := codRestrictClosureRange Q.posSqrt
  let H₂ : ClosedSubmodule ℂ H := (badeaSuciuDefect T Q).range.closure
  let U₂ : H →L[ℂ] H₂ := codRestrictClosureRange (badeaSuciuDefect T Q)
  let w₂ : ℕ → H₂ →L[ℂ] H₂ := fun _ ↦ 1
  let hw₂ : BddAbove (Set.range fun j ↦ ‖w₂ j‖) := bddAbove_const_one_norm H₂
  have hU₁ : H₁.toSubmodule.subtypeL ∘L U₁ = Q.posSqrt :=
    subtypeL_comp_codRestrictClosureRange Q.posSqrt
  have hU₂ : H₂.toSubmodule.subtypeL ∘L U₂ = badeaSuciuDefect T Q :=
    subtypeL_comp_codRestrictClosureRange (badeaSuciuDefect T Q)
  have hmin₁ := (LemMinimalDilations T Q.posSqrt w₁ hw₁ hw₁_pos).1
  refine ⟨H₁, H₂, U₁, w₁, hw₁, U₂, w₂, hw₂,
    hU₁ ▸ posSqrt_nonneg Q,
    hU₂ ▸ posSqrt_nonneg (Q - T.betaOp 1),
    hw₁_pos,
    fun _ ↦ isStrictlyPositive_of_one_le le_rfl,
    hdil₁, hmisom₁, hmin₁,
    isDilation_badeaSuciuDilationOp T Q,
    isMIsometric_badeaSuciuDilationOp hQiso hβQ,
    isMinimalSingleDilation_badeaSuciuDilationOp T Q,
    not_areDilationsIsomorphic_buchala_badeaSuciu hnot hQiso hβQ w₁ hw₁⟩

end BadeaSuciuExample

section Witnesses

private theorem betaOp_one_perturbedShiftLp :
    (ContinuousLinearMap.perturbedShiftLp ℂ).betaOp 1 =
      ContinuousLinearMap.coordZeroProjLp ℂ := by
  let T := ContinuousLinearMap.perturbedShiftLp ℂ
  let Δ := ContinuousLinearMap.coordZeroProjLp ℂ
  change T.betaOp 1 = Δ
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [betaOp_one, sub_apply, comp_apply, one_apply_eq_self, inner_sub_left, adjoint_inner_left,
    lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs1 : Summable fun n ↦ ⟪T x n, T y n⟫_ℂ := lp.summable_inner (𝕜 := ℂ) (T x) (T y)
  have hs2 : Summable fun n ↦ ⟪x n, y n⟫_ℂ := lp.summable_inner (𝕜 := ℂ) x y
  have hs3 : Summable fun n ↦ ⟪Δ x n, y n⟫_ℂ := lp.summable_inner (𝕜 := ℂ) (Δ x) y
  rw [hs1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs1).tsum_eq_zero_add,
    hs2.tsum_eq_zero_add, hs3.tsum_eq_zero_add]
  have hT0 : ⟪T x 0, T y 0⟫_ℂ = 0 := by simp [T]
  have hT1 : ⟪T x 1, T y 1⟫_ℂ = 2 * ⟪x 0, y 0⟫_ℂ := by
    simp only [T, perturbedShiftLp_apply_one, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]
    have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    calc ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ⟪x 0, y 0⟫_ℂ)
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * ⟪x 0, y 0⟫_ℂ := by ring
      _ = 2 * ⟪x 0, y 0⟫_ℂ := by rw [hsqrt]
  have hTtail : (∑' k, ⟪T x (k + 2), T y (k + 2)⟫_ℂ) = ∑' k, ⟪x (k + 1), y (k + 1)⟫_ℂ :=
    tsum_congr fun k ↦ by simp [T]
  have hΔ0 : ⟪Δ x 0, y 0⟫_ℂ = ⟪x 0, y 0⟫_ℂ := by simp [Δ]
  have hΔtail : (∑' k, ⟪Δ x (k + 1), y (k + 1)⟫_ℂ) = 0 := by
    have hz : (fun k : ℕ ↦ ⟪Δ x (k + 1), y (k + 1)⟫_ℂ) = fun _ ↦ 0 := funext fun k ↦ by simp [Δ]
    rw [hz, tsum_zero]
  rw [hT0, zero_add, hT1, hTtail, hΔ0, hΔtail, add_zero]
  ring

private theorem betaOp_two_perturbedShiftLp :
    (ContinuousLinearMap.perturbedShiftLp ℂ).betaOp 2 =
      -ContinuousLinearMap.coordZeroProjLp ℂ := by
  have hΔT :
      ContinuousLinearMap.coordZeroProjLp ℂ ∘L ContinuousLinearMap.perturbedShiftLp ℂ = 0 := by
    ext x n
    rcases n with _ | k
    · simp
    · simp
  rw [betaOp_succ, betaOp_one_perturbedShiftLp, hΔT, comp_zero, zero_sub]

/-- The rank-one perturbed unilateral shift `perturbedShiftLp ℂ` on `ℓ²(ℕ, ℂ)` is expansive. -/
theorem isExpansive_perturbedShiftLp :
    (ContinuousLinearMap.perturbedShiftLp ℂ).IsExpansive :=
  isExpansive_iff.mpr (exists_qIsometry_perturbedShift_witness (𝕜 := ℂ)).1

/-- The rank-one perturbed unilateral shift `perturbedShiftLp ℂ` on `ℓ²(ℕ, ℂ)` is not an
isometry. -/
theorem not_isometry_perturbedShiftLp :
    ¬ Isometry (ContinuousLinearMap.perturbedShiftLp ℂ) :=
  (exists_qIsometry_perturbedShift_witness (𝕜 := ℂ)).2.1

/-- The rank-one perturbed unilateral shift `perturbedShiftLp ℂ` on `ℓ²(ℕ, ℂ)` is $2$-concave. -/
theorem isMConcave_two_perturbedShiftLp :
    (ContinuousLinearMap.perturbedShiftLp ℂ).IsMConcave 2 := by
  rw [isMConcave_iff, betaOp_two_perturbedShiftLp]
  refine ⟨by norm_num, ?_⟩
  exact neg_nonpos.mpr (exists_qIsometry_perturbedShift_witness (𝕜 := ℂ)).2.2.1

/-- The rank-one perturbed unilateral shift `perturbedShiftLp ℂ` on `ℓ²(ℕ, ℂ)` is not
$2$-isometric. -/
theorem not_isMIsometric_two_perturbedShiftLp :
    ¬ (ContinuousLinearMap.perturbedShiftLp ℂ).IsMIsometric 2 := by
  intro h
  have h0 : -ContinuousLinearMap.coordZeroProjLp ℂ = 0 :=
    betaOp_two_perturbedShiftLp.symm.trans h.betaOp_eq_zero
  exact (exists_qIsometry_perturbedShift_witness (𝕜 := ℂ)).2.2.2.1 (neg_eq_zero.mp h0)

/-- Concrete infinite-dimensional witness on `ℓ²(ℕ, ℂ)`: `perturbedShiftLp ℂ` is expansive,
$2$-concave, neither isometric nor $2$-isometric, and admits two non-isomorphic minimal
$2$-isometric block-matrix dilations. -/
theorem perturbedShiftLp_nonisomorphic_minimal_twoIsometric_dilations :
    let T := ContinuousLinearMap.perturbedShiftLp ℂ
    T.IsExpansive ∧
      T.IsMConcave 2 ∧
      ¬ Isometry T ∧
      ¬ T.IsMIsometric 2 ∧
      ∃ (H₁ H₂ : ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
        (U₁ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H₁) (w₁ : ℕ → H₁ →L[ℂ] H₁)
        (hw₁ : BddAbove (Set.range fun j ↦ ‖w₁ j‖))
        (U₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] H₂) (w₂ : ℕ → H₂ →L[ℂ] H₂)
        (hw₂ : BddAbove (Set.range fun j ↦ ‖w₂ j‖)),
        0 ≤ H₁.toSubmodule.subtypeL ∘L U₁ ∧
        0 ≤ H₂.toSubmodule.subtypeL ∘L U₂ ∧
        (∀ j, IsStrictlyPositive (w₁ j)) ∧
        (∀ j, IsStrictlyPositive (w₂ j)) ∧
        OperatorDilation.IsDilation T
          (WithLp.inlLi 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ H₁) 2))
          (dilationMatrixOp T U₁ w₁ hw₁) ∧
        (dilationMatrixOp T U₁ w₁ hw₁).IsMIsometric 2 ∧
        OperatorDilation.IsMinimalSingleDilation
          (WithLp.inlLi 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ H₁) 2))
          (dilationMatrixOp T U₁ w₁ hw₁) ∧
        OperatorDilation.IsDilation T
          (WithLp.inlLi 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ H₂) 2))
          (dilationMatrixOp T U₂ w₂ hw₂) ∧
        (dilationMatrixOp T U₂ w₂ hw₂).IsMIsometric 2 ∧
        OperatorDilation.IsMinimalSingleDilation
          (WithLp.inlLi 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ H₂) 2))
          (dilationMatrixOp T U₂ w₂ hw₂) ∧
        ¬ OperatorDilation.AreDilationsIsomorphic
          (WithLp.inlLi 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ H₁) 2))
          (dilationMatrixOp T U₁ w₁ hw₁)
          (WithLp.inlLi 2 ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ H₂) 2))
          (dilationMatrixOp T U₂ w₂ hw₂) :=
  ⟨isExpansive_perturbedShiftLp,
    isMConcave_two_perturbedShiftLp,
    not_isometry_perturbedShiftLp,
    not_isMIsometric_two_perturbedShiftLp,
    exists_nonisomorphic_minimal_twoIsometric_dilations
      isMConcave_two_perturbedShiftLp not_isometry_perturbedShiftLp⟩

/-- Concrete non-expansive $3$-concave witness on `EuclideanSpace ℂ (Fin 2)`:
`1 + OperatorDilation.jordanNilpotent ℂ` is $3$-concave and not expansive, yet admits a minimal
$3$-isometric block-matrix dilation. -/
theorem one_add_jordanNilpotent_minimal_threeIsometric_dilation :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      1 + OperatorDilation.jordanNilpotent ℂ
    T.IsMConcave 3 ∧
      ¬ T.IsExpansive ∧
      ∃ (H' : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)))
        (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] H') (w : ℕ → H' →L[ℂ] H')
        (hw : BddAbove (Set.range fun j ↦ ‖w j‖)),
        0 ≤ H'.toSubmodule.subtypeL ∘L U ∧
        (∀ j, IsStrictlyPositive (w j)) ∧
        w 0 = 1 ∧
        OperatorDilation.IsDilation T
          (WithLp.inlLi 2 ℂ (EuclideanSpace ℂ (Fin 2)) (lp (fun _ : ℕ ↦ H') 2))
          (dilationMatrixOp T U w hw) ∧
        (dilationMatrixOp T U w hw).IsMIsometric 3 ∧
        OperatorDilation.IsMinimalSingleDilation
          (WithLp.inlLi 2 ℂ (EuclideanSpace ℂ (Fin 2)) (lp (fun _ : ℕ ↦ H') 2))
          (dilationMatrixOp T U w hw) :=
  ⟨OperatorDilation.isMConcave_one_add_jordanNilpotent,
    OperatorDilation.not_isExpansive_one_add_jordanNilpotent,
    CorMinimalDilations_threeConcave OperatorDilation.isMConcave_one_add_jordanNilpotent⟩

end Witnesses

end Papers.arxiv_2507_07252
