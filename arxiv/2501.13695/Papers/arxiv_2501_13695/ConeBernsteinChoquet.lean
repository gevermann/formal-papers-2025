module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2501_13695.CompleteMonotonicity
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.MultivariateDiff

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import Papers.arxiv_2501_13695.SimplicialBernstein
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Finite-Dimensional Bernstein–Hausdorff–Widder–Choquet Theorem on Cones (Section 4)

Formalization of the full finite-dimensional **Theorem 6** and the
zero-attainment / non-superadditivity properties of completely monotone functions in Section 4 of
Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive Functions*
(`arXiv:2501.13695`), under standard Lean axioms:

- `bernstein_hausdorff_widder_choquet`: full finite-dimensional Bernstein–Hausdorff–Widder–Choquet
  Laplace representation theorem on any nonempty open convex cone `C` in a finite-dimensional real
  normed space `V`, proved by patching local simplicial-cone representations (`SimplicialBernstein`)
  over the connected open cone `C`.
- `bernstein_hausdorff_widder_choquet_prob_iff`: probability-measure normalization characterization
  `IsProbabilityMeasure μ ↔ Φ 0 = 1`.
- `eq_zero_on_closure_of_completelyMonotone_of_eq_zero`: a completely monotone function on
  `closure C` attaining `0` at any point of `closure C` vanishes identically on `closure C`.
- `eq_zero_on_closure_of_completelyMonotone_of_isStronglySuperadditiveOn`: a completely monotone
  function on `closure C` that is strongly superadditive on `closureCone C` vanishes identically on
  `closure C`.
- `bernstein_hausdorff_widder_choquet_nonvacuous_witness`: non-degenerate 2D witness on
  `piPosCone 2`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff ENNReal MeasureTheory

namespace Papers.arxiv_2501_13695

/-! ### 1. Congruence, Cone-Basis Construction, and Simplicial Transfer Helpers -/

section ConeTransferHelpers

private lemma isCompletelyMonotoneOnClosureCone_congr {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) {f g : V → ℝ}
    (hf : IsCompletelyMonotoneOnClosureCone C f)
    (heq : ∀ x ∈ closure (C : Set V), g x = f x) :
    IsCompletelyMonotoneOnClosureCone C g := by
  refine ⟨hf.1.congr heq, fun x hx ↦ ?_, hf.2.2.1.congr fun x hx ↦ heq x (subset_closure hx),
    fun k hk x hx v hv ↦ ?_⟩
  · rw [heq x (subset_closure hx)]; exact hf.2.1 x hx
  · have hev : g =ᶠ[𝓝 x] f := by
      filter_upwards [hC_open.mem_nhds hx] with y hy
      exact heq y (subset_closure hy)
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
    exact hf.2.2.2 k hk x hx v hv

private lemma isOpen_piPosCone' (d : ℕ) : IsOpen (piPosCone d : Set (Fin d → ℝ)) := by
  have h : (piPosCone d : Set (Fin d → ℝ)) = Set.pi univ (fun _ : Fin d ↦ Ioi (0 : ℝ)) := by
    ext x; simp only [SetLike.mem_coe, mem_piPosCone, Set.mem_pi, mem_univ, mem_Ioi,
      forall_true_left]
  rw [h]; exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi

private lemma isClosed_piNonnegCone' (d : ℕ) : IsClosed (piNonnegCone d : Set (Fin d → ℝ)) := by
  have h : (piNonnegCone d : Set (Fin d → ℝ)) = Set.pi univ (fun _ : Fin d ↦ Ici (0 : ℝ)) := by
    ext x; simp only [SetLike.mem_coe, mem_piNonnegCone, Set.mem_pi, mem_univ, mem_Ici,
      forall_true_left]
  rw [h]; exact isClosed_set_pi fun _ _ ↦ isClosed_Ici

private lemma closure_piPosCone' (d : ℕ) :
    closure (piPosCone d : Set (Fin d → ℝ)) = (piNonnegCone d : Set (Fin d → ℝ)) := by
  have h1 : (piPosCone d : Set (Fin d → ℝ)) = Set.pi univ (fun _ : Fin d ↦ Ioi (0 : ℝ)) := by
    ext x; simp only [SetLike.mem_coe, mem_piPosCone, Set.mem_pi, mem_univ, mem_Ioi,
      forall_true_left]
  have h2 : (piNonnegCone d : Set (Fin d → ℝ)) = Set.pi univ (fun _ : Fin d ↦ Ici (0 : ℝ)) := by
    ext x; simp only [SetLike.mem_coe, mem_piNonnegCone, Set.mem_pi, mem_univ, mem_Ici,
      forall_true_left]
  rw [h1, h2, closure_pi_set]; ext x; simp [closure_Ioi]

private lemma sum_mem_convexCone {V ι : Type*} [AddCommMonoid V] [Module ℝ V]
    (C : ConvexCone ℝ V) {s : Finset ι} (hs : s.Nonempty) {f : ι → V}
    (hf : ∀ i ∈ s, f i ∈ (C : Set V)) : (∑ i ∈ s, f i) ∈ (C : Set V) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · exact C.add_mem (hf a (Finset.mem_insert_self a s))
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For any nonzero point `p` in an open set `U` of a finite-dimensional real normed space `V`,
there exists a basis `e` of `V` indexed by `Fin (finrank ℝ V)` with all basis vectors in `U` and
barycenter `p = ∑ i, (d : ℝ)⁻¹ • e i`. -/
private lemma exists_basis_in_open_with_avg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set V} (hU : IsOpen U) {p : V} (hpU : p ∈ U) (hp0 : p ≠ 0) :
    ∃ e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      (∀ i, e i ∈ U) ∧ p = ∑ i, ((Module.finrank ℝ V : ℝ)⁻¹) • e i := by
  set d := Module.finrank ℝ V
  let b₀ : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  have hrepr_ne : b₀.repr p ≠ 0 := fun h ↦ hp0 (b₀.repr.map_eq_zero_iff.mp h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, b₀.repr p i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  have hd_pos : 0 < d := Fin.pos i₀
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p hpU
  let w : Fin d → V := fun i ↦ if i = i₀ then -(∑ j ∈ Finset.univ.erase i₀, b₀ j) else b₀ i
  let M : ℝ := 1 + ∑ i : Fin d, ‖w i‖
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (w i))
  let ε : ℝ := r / (2 * M)
  have hε_pos : 0 < ε := by positivity
  let eVec : Fin d → V := fun i ↦ p + ε • w i
  have heVec_mem : ∀ i : Fin d, eVec i ∈ U := fun i ↦ by
    refine hr_sub (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, show eVec i - p = ε • w i by simp [eVec], norm_smul, Real.norm_eq_abs,
      abs_of_pos hε_pos]
    have hwi_le : ‖w i‖ ≤ M := by
      have h1 := Finset.single_le_sum (f := fun j : Fin d ↦ ‖w j‖)
        (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_univ i)
      linarith
    calc ε * ‖w i‖ ≤ ε * M := mul_le_mul_of_nonneg_left hwi_le hε_pos.le
      _ = r / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
      _ < r := half_lt_self hr_pos
  have hw_sum : ∑ i : Fin d, w i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h1 : w i₀ = -(∑ j ∈ Finset.univ.erase i₀, b₀ j) := by simp [w]
    have h2 : ∑ j ∈ Finset.univ.erase i₀, w j = ∑ j ∈ Finset.univ.erase i₀, b₀ j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.ne_of_mem_erase hj]
    rw [h1, h2, neg_add_cancel]
  have heVec_sum : ∑ i : Fin d, eVec i = (d : ℝ) • p := by
    simp only [eVec, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, hw_sum, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ]
  have heVec_li : LinearIndependent ℝ eVec := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hexpand : ∑ i : Fin d, a i • eVec i =
        (∑ i : Fin d, a i) • p + ε • ∑ j ∈ Finset.univ.erase i₀, (a j - a i₀) • b₀ j := by
      calc ∑ i : Fin d, a i • eVec i
          = ∑ i : Fin d, a i • p + ∑ i : Fin d, a i • (ε • w i) := by
            simp only [eVec, smul_add, Finset.sum_add_distrib]
        _ = (∑ i : Fin d, a i) • p + ε • ∑ i : Fin d, a i • w i := by
            rw [Finset.sum_smul, Finset.smul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ smul_comm (a i) ε (w i)
        _ = (∑ i : Fin d, a i) • p + ε • ∑ j ∈ Finset.univ.erase i₀, (a j - a i₀) • b₀ j := by
            congr 2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have h0 : a i₀ • w i₀ = -(∑ j ∈ Finset.univ.erase i₀, a i₀ • b₀ j) := by
              simp only [w, ↓reduceIte, smul_neg, Finset.smul_sum]
            have hrest : ∑ j ∈ Finset.univ.erase i₀, a j • w j =
                ∑ j ∈ Finset.univ.erase i₀, a j • b₀ j :=
              Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.ne_of_mem_erase hj]
            rw [h0, hrest, neg_add_eq_sub, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (sub_smul (a j) (a i₀) (b₀ j)).symm
    rw [hexpand] at ha
    have hcoord0 := congrArg (b₀.coord i₀) ha
    simp only [map_zero, map_add, map_smul, map_sum, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at hcoord0
    have hsum_zero_j : ∑ j ∈ Finset.univ.erase i₀, (a j - a i₀) * (if j = i₀ then (1 : ℝ) else 0) =
        0 := Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hsum_zero_j, mul_zero, add_zero] at hcoord0
    have hsum_a : ∑ i : Fin d, a i = 0 := (mul_eq_zero.mp hcoord0).resolve_right hi₀
    rw [hsum_a, zero_smul, zero_add] at ha
    have hrem : ∑ j ∈ Finset.univ.erase i₀, (a j - a i₀) • b₀ j = 0 :=
      (smul_eq_zero.mp ha).resolve_left hε_pos.ne'
    have haj_eq : ∀ j : Fin d, a j = a i₀ := fun j ↦ by
      by_cases hji : j = i₀
      · rw [hji]
      · have hcj := congrArg (b₀.coord j) hrem
        simp only [map_zero, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_erase, ne_eq, hji, not_false_eq_true, Finset.mem_univ,
          and_self, ↓reduceIte] at hcj
        linarith
    have ha0 : a i₀ = 0 := by
      have h1 : (d : ℝ) * a i₀ = 0 := by
        simpa [haj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum_a
      exact (mul_eq_zero.mp h1).resolve_left hd_ne
    intro j; rw [haj_eq j, ha0]
  let e : Module.Basis (Fin d) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank' eVec heVec_li (Fintype.card_fin d)
  have he_coe : ∀ i : Fin d, e i = eVec i := fun i ↦ by
    simp [e, basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨e, fun i ↦ he_coe i ▸ heVec_mem i, ?_⟩
  rw [← Finset.smul_sum]
  simp_rw [he_coe]
  rw [heVec_sum, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]

/-- Continuous linear equivalence `(Fin d → ℝ) ≃L[ℝ] V` induced by a basis `e`. -/
private def basisPrimalEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V) : (Fin d → ℝ) ≃L[ℝ] V :=
  e.equivFun.symm.toContinuousLinearEquiv

private lemma basisPrimalEquiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} (e : Module.Basis (Fin d) ℝ V) (t : Fin d → ℝ) :
    basisPrimalEquiv e t = ∑ i : Fin d, t i • e i := by
  simp [basisPrimalEquiv, Module.Basis.equivFun_symm_apply]

/-- Continuous linear equivalence `(V →L[ℝ] ℝ) ≃L[ℝ] (Fin d → ℝ)` evaluating functionals on `e`. -/
private def basisDualEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (e : Module.Basis (Fin d) ℝ V) : (V →L[ℝ] ℝ) ≃L[ℝ] (Fin d →
      ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ℓ i ↦ ℓ (e i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun s ↦
        (∑ i : Fin d, s i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          (basisPrimalEquiv e).symm.toContinuousLinearMap
      left_inv := fun ℓ ↦ by
        ext x
        have hx : x = ∑ i : Fin d, ((basisPrimalEquiv e).symm x i) • e i := by
          rw [← basisPrimalEquiv_apply, (basisPrimalEquiv e).apply_symm_apply]
        conv_rhs => rw [hx, map_sum]
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_smul,
          ContinuousLinearEquiv.coe_coe]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      right_inv := fun s ↦ by
        ext i
        have hsingle : (basisPrimalEquiv e).symm (e i) = Pi.single i (1 : ℝ) := by
          apply (basisPrimalEquiv e).injective
          rw [(basisPrimalEquiv e).apply_symm_apply, basisPrimalEquiv_apply]
          simp [Pi.single_apply]
        simp [hsingle, Pi.single_apply] }

private lemma basisDualEquiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (e : Module.Basis (Fin d) ℝ V) (ℓ : V →L[ℝ] ℝ) (i : Fin d) :
    basisDualEquiv e ℓ i = ℓ (e i) := rfl

private lemma pairing_basisPrimalEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (e : Module.Basis (Fin d) ℝ V) (ℓ : V →L[ℝ] ℝ)
    (t : Fin d → ℝ) :
    ℓ (basisPrimalEquiv e t) = ∑ i : Fin d, t i * basisDualEquiv e ℓ i := by
  rw [basisPrimalEquiv_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, basisDualEquiv_apply]

private lemma pairing_basisDualEquiv_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (e : Module.Basis (Fin d) ℝ V) (s t : Fin d → ℝ) :
    (basisDualEquiv e).symm s (basisPrimalEquiv e t) = ∑ i : Fin d, t i * s i := by
  rw [pairing_basisPrimalEquiv, (basisDualEquiv e).apply_symm_apply]

private lemma integral_laplace_map_basisDualEquiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)]
    [BorelSpace (V →L[ℝ] ℝ)] {d : ℕ} (e : Module.Basis (Fin d) ℝ V)
    (μ : Measure (V →L[ℝ] ℝ))
    (hsupp : (μ.map (basisDualEquiv e)) (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0)
    (t : Fin d → ℝ) :
    ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i))
      ∂(μ.map (basisDualEquiv e)) =
    ∫ ℓ : V →L[ℝ] ℝ, Real.exp (-ℓ (basisPrimalEquiv e t)) ∂μ := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
  have hcont : Continuous (fun s : Fin d → ℝ ↦ Real.exp (-(∑ i : Fin d, t i * s i))) := by
    fun_prop
  rw [integral_map (basisDualEquiv e).continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ℓ ↦ by
    dsimp only; rw [pairing_basisPrimalEquiv])

private lemma basisPrimalEquiv_pos_mem_cone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} (hd : 0 < d) {C : ConvexCone ℝ V}
    (e : Module.Basis (Fin d) ℝ V) (he : ∀ i, e i ∈ (C : Set V)) {t : Fin d → ℝ}
    (ht : t ∈ (piPosCone d : Set (Fin d → ℝ))) :
    basisPrimalEquiv e t ∈ (C : Set V) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [basisPrimalEquiv_apply]
  exact sum_mem_convexCone C Finset.univ_nonempty fun i _ ↦ C.smul_mem (ht i) (he i)

private lemma basisPrimalEquiv_nonneg_mem_closure {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {d : ℕ} (hd : 0 < d) {C : ConvexCone ℝ V}
    (e : Module.Basis (Fin d) ℝ V) (he : ∀ i, e i ∈ (C : Set V)) {t : Fin d → ℝ}
    (ht : t ∈ (piNonnegCone d : Set (Fin d → ℝ))) :
    basisPrimalEquiv e t ∈ closure (C : Set V) := by
  rw [← closure_piPosCone'] at ht
  have himg := image_closure_subset_closure_image (basisPrimalEquiv e).continuous ⟨t, ht, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨u, hu, rfl⟩
  exact basisPrimalEquiv_pos_mem_cone hd e he hu

private lemma local_simplicial_measure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
    {d : ℕ} (hd : 0 < d) {C : ConvexCone ℝ V} {Φ : V → ℝ}
    (hΦ : IsCompletelyMonotoneOnClosureCone C Φ) (e : Module.Basis (Fin d) ℝ V)
    (he : ∀ i, e i ∈ (C : Set V)) :
    ∃ μ : Measure (V →L[ℝ] ℝ),
      IsFiniteMeasure μ ∧
      (μ (basisDualEquiv e ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) = 0) ∧
      ∀ x ∈ basisPrimalEquiv e '' (piNonnegCone d : Set (Fin d → ℝ)),
        Φ x = ∫ ℓ : V →L[ℝ] ℝ, Real.exp (-ℓ x) ∂μ := by
  let T := basisPrimalEquiv e
  let S := basisDualEquiv e
  have hT_pos : ∀ t ∈ (piPosCone d : Set (Fin d → ℝ)), T t ∈ (C : Set V) :=
    fun t ht ↦ basisPrimalEquiv_pos_mem_cone hd e he ht
  have hT_nonneg : ∀ t ∈ (piNonnegCone d : Set (Fin d → ℝ)), T t ∈ closure (C : Set V) :=
    fun t ht ↦ basisPrimalEquiv_nonneg_mem_closure hd e he ht
  have hΨ_cont : ContinuousOn (Φ ∘ T) (piNonnegCone d : Set (Fin d → ℝ)) :=
    hΦ.1.comp T.continuous.continuousOn hT_nonneg
  have hΨ_nonneg : ∀ t ∈ (piPosCone d : Set (Fin d → ℝ)), 0 ≤ (Φ ∘ T) t :=
    fun t ht ↦ hΦ.2.1 (T t) (hT_pos t ht)
  have hΨ_cd : ContDiffOn ℝ ∞ (Φ ∘ T) (piPosCone d : Set (Fin d → ℝ)) :=
    hΦ.2.2.1.comp T.contDiff.contDiffOn hT_pos
  have hΨ_deriv : ∀ k : ℕ, 1 ≤ k → ∀ t ∈ (piPosCone d : Set (Fin d → ℝ)),
      ∀ v : Fin k → (Fin d → ℝ), (∀ i, v i ∈ (piPosCone d : Set (Fin d → ℝ))) →
        0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k (Φ ∘ T) t v := by
    intro k hk t ht v hv
    rw [ContinuousLinearEquiv.iteratedFDeriv_comp_right T Φ t k,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact hΦ.2.2.2 k hk (T t) (hT_pos t ht) (fun i ↦ T (v i)) (fun i ↦ hT_pos (v i) (hv i))
  obtain ⟨ν, ⟨hν_fin, hν_supp, hν_eq⟩, _⟩ :=
    simplicial_bernstein_hausdorff_widder hΨ_cont hΨ_nonneg hΨ_cd hΨ_deriv
  let μ : Measure (V →L[ℝ] ℝ) := ν.map S.symm
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν S.symm
  have hμ_supp : μ (S ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) = 0 := by
    rw [Measure.map_apply S.symm.continuous.measurable
      ((isClosed_piNonnegCone' d).measurableSet.compl.preimage S.continuous.measurable)]
    have hpre : S.symm ⁻¹' (S ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) =
        (piNonnegCone d : Set (Fin d → ℝ))ᶜ := by
      ext s; simp
    rw [hpre]; exact hν_supp
  refine ⟨μ, hμ_fin, hμ_supp, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change (Φ ∘ T) t = _
  rw [hν_eq t ht, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_supp)]
  have hcont_exp : Continuous (fun ℓ : V →L[ℝ] ℝ ↦ Real.exp (-ℓ (T t))) :=
    Real.continuous_exp.comp (ContinuousLinearMap.apply ℝ ℝ (T t)).continuous.neg
  rw [integral_map S.symm.continuous.measurable.aemeasurable hcont_exp.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by
    dsimp only [T, S]; rw [pairing_basisDualEquiv_symm])

private lemma cone_measures_eq_of_overlap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
    {d : ℕ} (hd : 0 < d) (hd_eq : d = Module.finrank ℝ V)
    {e₁ e₂ : Module.Basis (Fin d) ℝ V} {μ₁ μ₂ : Measure (V →L[ℝ] ℝ)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (basisDualEquiv e₁ ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) = 0)
    (hsupp₂ : μ₂ (basisDualEquiv e₂ ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) = 0)
    {Φ : V → ℝ}
    (hrep₁ : ∀ x ∈ basisPrimalEquiv e₁ '' (piNonnegCone d : Set (Fin d → ℝ)),
      Φ x = ∫ ℓ : V →L[ℝ] ℝ, Real.exp (-ℓ x) ∂μ₁)
    (hrep₂ : ∀ x ∈ basisPrimalEquiv e₂ '' (piNonnegCone d : Set (Fin d → ℝ)),
      Φ x = ∫ ℓ : V →L[ℝ] ℝ, Real.exp (-ℓ x) ∂μ₂)
    {r : V} (hr0 : r ≠ 0)
    (hr₁ : r ∈ basisPrimalEquiv e₁ '' (piPosCone d : Set (Fin d → ℝ)))
    (hr₂ : r ∈ basisPrimalEquiv e₂ '' (piPosCone d : Set (Fin d → ℝ))) :
    μ₁ = μ₂ := by
  subst hd_eq
  let W₁ : Set V := basisPrimalEquiv e₁ '' (piPosCone (Module.finrank ℝ V) : Set _)
  let W₂ : Set V := basisPrimalEquiv e₂ '' (piPosCone (Module.finrank ℝ V) : Set _)
  have hW_open : IsOpen (W₁ ∩ W₂) :=
    ((basisPrimalEquiv e₁).toHomeomorph.isOpenMap _ (isOpen_piPosCone' _)).inter
      ((basisPrimalEquiv e₂).toHomeomorph.isOpenMap _ (isOpen_piPosCone' _))
  obtain ⟨er, her_mem, _⟩ := exists_basis_in_open_with_avg hW_open ⟨hr₁, hr₂⟩ hr0
  have hsub_nonneg : ∀ (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V),
      (∀ i, er i ∈ basisPrimalEquiv e '' (piPosCone (Module.finrank ℝ V) : Set _)) →
      ∀ t ∈ (piPosCone (Module.finrank ℝ V) : Set _),
        basisPrimalEquiv er t ∈ basisPrimalEquiv e '' (piNonnegCone (Module.finrank ℝ V) : Set _) :=
    by
    intro e he t ht
    have hcoords : ∀ i, ∃ u : Fin (Module.finrank ℝ V) → ℝ,
        u ∈ (piPosCone (Module.finrank ℝ V) : Set _) ∧ basisPrimalEquiv e u = er i := he
    choose u hu_pos hu_eq using hcoords
    refine ⟨∑ i, t i • u i, fun j ↦ ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i).le (hu_pos i j).le
    · rw [map_sum, basisPrimalEquiv_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hu_eq i]
  have hsupp_er : ∀ (e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (μ : Measure (V →L[ℝ] ℝ)),
      (∀ i, er i ∈ basisPrimalEquiv e '' (piPosCone (Module.finrank ℝ V) : Set _)) →
      μ (basisDualEquiv e ⁻¹' (piNonnegCone (Module.finrank ℝ V) : Set _)ᶜ) = 0 →
      (μ.map (basisDualEquiv er)) (piNonnegCone (Module.finrank ℝ V) : Set _)ᶜ = 0 := by
    intro e μ he hsupp
    rw [Measure.map_apply (basisDualEquiv er).continuous.measurable
      (isClosed_piNonnegCone' _).measurableSet.compl]
    refine measure_mono_null ?_ hsupp
    intro ℓ hℓ
    by_contra hmem
    simp only [mem_preimage, mem_compl_iff, not_not] at hmem
    apply hℓ
    intro i
    obtain ⟨u, hu_pos, hu_eq⟩ := he i
    rw [basisDualEquiv_apply, ← hu_eq, pairing_basisPrimalEquiv]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu_pos j).le (hmem j)
  have hν₁_supp := hsupp_er e₁ μ₁ (fun i ↦ (her_mem i).1) hsupp₁
  have hν₂_supp := hsupp_er e₂ μ₂ (fun i ↦ (her_mem i).2) hsupp₂
  have hfin₁ : IsFiniteMeasure (μ₁.map (basisDualEquiv er)) :=
    Measure.isFiniteMeasure_map μ₁ (basisDualEquiv er)
  have hfin₂ : IsFiniteMeasure (μ₂.map (basisDualEquiv er)) :=
    Measure.isFiniteMeasure_map μ₂ (basisDualEquiv er)
  have hmap_eq : μ₁.map (basisDualEquiv er) = μ₂.map (basisDualEquiv er) := by
    refine laplace_piPosCone_unique hν₁_supp hν₂_supp fun t ht ↦ ?_
    rw [integral_laplace_map_basisDualEquiv er μ₁ hν₁_supp t,
      integral_laplace_map_basisDualEquiv er μ₂ hν₂_supp t,
      ← hrep₁ _ (hsub_nonneg e₁ (fun i ↦ (her_mem i).1) t ht),
      ← hrep₂ _ (hsub_nonneg e₂ (fun i ↦ (her_mem i).2) t ht)]
  have hid : ∀ μ : Measure (V →L[ℝ] ℝ),
      (μ.map (basisDualEquiv er)).map (basisDualEquiv er).symm = μ := fun μ ↦ by
    rw [Measure.map_map (basisDualEquiv er).symm.continuous.measurable
      (basisDualEquiv er).continuous.measurable]
    have hcomp : ((basisDualEquiv er).symm : (Fin (Module.finrank ℝ V) → ℝ) → (V →L[ℝ] ℝ)) ∘
        (basisDualEquiv er) = id := by ext ℓ x; simp
    rw [hcomp, Measure.map_id]
  rw [← hid μ₁, ← hid μ₂, hmap_eq]

end ConeTransferHelpers

/-! ### 2. Full Finite-Dimensional Bernstein–Hausdorff–Widder–Choquet Theorem (Theorem 6) -/

section Theorem6Full

private lemma bernstein_case_zero_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) (h0 : (0 : V) ∈ (C : Set V))
    {Φ : V → ℝ} (hΦ : IsCompletelyMonotoneOnClosureCone C Φ) :
    ∃! μ : Measure (V →L[ℝ] ℝ),
      IsFiniteMeasure μ ∧
      μ (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 ∧
      ∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C μ x := by
  have hC_univ : (C : Set V) = univ := by
    ext x; simp only [mem_univ, iff_true]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC_open 0 h0
    let t : ℝ := (r / 2) / (‖x‖ + 1)
    have ht_pos : 0 < t := by positivity
    have htx : t • x ∈ (C : Set V) := hr_sub (Metric.mem_ball.mpr (by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp [t]
      calc (r / 2) / (‖x‖ + 1) * ‖x‖ ≤ (r / 2) / (‖x‖ + 1) * (‖x‖ + 1) := by gcongr; linarith
        _ = r / 2 := div_mul_cancel₀ _ (by positivity)
        _ < r := half_lt_self hr_pos))
    have hx_eq : x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [hx_eq]; exact C.smul_mem (inv_pos.mpr ht_pos) htx
  have hdual_zero : (dualCone C : Set (V →L[ℝ] ℝ)) = {0} := by
    have hmemC : ∀ z : V, z ∈ (C : Set V) := fun z ↦ by rw [hC_univ]; exact mem_univ z
    ext ℓ; simp only [SetLike.mem_coe, mem_dualCone, mem_singleton_iff]
    constructor
    · intro hℓ
      ext x
      have h1 : 0 ≤ ℓ x := hℓ x (hmemC x)
      have h2 : 0 ≤ ℓ (-x) := hℓ (-x) (hmemC (-x))
      rw [map_neg] at h2; simp; linarith
    · rintro rfl x _; simp
  have hΦ_const : ∀ x : V, Φ x = Φ 0 := fun x ↦ by
    have hmemC : ∀ z : V, z ∈ (C : Set V) := fun z ↦ by rw [hC_univ]; exact mem_univ z
    have h1 := iteratedBackDiff_nonneg_of_cone_deriv hC_open hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2
      (vs := [x]) (fun _ _ ↦ hmemC _) (hmemC 0)
    have h2 := iteratedBackDiff_nonneg_of_cone_deriv hC_open hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2
      (vs := [-x]) (fun _ _ ↦ hmemC _) (hmemC x)
    simp only [iteratedBackDiff_cons, iteratedBackDiff_nil, zero_add, add_neg_cancel] at h1 h2
    linarith
  have hlap_eq : ∀ (μ : Measure (V →L[ℝ] ℝ)) (x : V),
      laplaceConeTransform C μ x = (μ {0}).toReal := fun μ x ↦ by
    simp only [laplaceConeTransform_apply, hdual_zero]
    rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) (measurableSet_singleton 0) (fun y hy ↦ by
      simp [mem_singleton_iff.mp hy]), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  let μ₀ : Measure (V →L[ℝ] ℝ) := ENNReal.ofReal (Φ 0) • Measure.dirac 0
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hμ₀_supp : μ₀ (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 := by
    rw [hdual_zero]; simp [μ₀]
  have hμ₀_rep : ∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C μ₀ x := fun x _ ↦ by
    rw [hΦ_const x, hlap_eq]
    simp [μ₀, ENNReal.toReal_ofReal (hΦ.2.1 0 h0)]
  refine ⟨μ₀, ⟨hμ₀_fin, hμ₀_supp, hμ₀_rep⟩, ?_⟩
  rintro μ ⟨hμ_fin, hμ_supp, hμ_rep⟩
  have hμ_mass : μ {0} = ENNReal.ofReal (Φ 0) := by
    have h0_eq : Φ 0 = (μ {0}).toReal := by
      simpa [hlap_eq] using hμ_rep 0 (subset_closure h0)
    rw [h0_eq, ENNReal.ofReal_toReal (measure_ne_top μ {0})]
  ext A hA
  have hdrop : ∀ ν : Measure (V →L[ℝ] ℝ), ν ({0} : Set (V →L[ℝ] ℝ))ᶜ = 0 →
      ν A = ν (A ∩ {0}) := fun ν hν ↦ by
    have h := measure_inter_add_sdiff A (measurableSet_singleton (0 : V →L[ℝ] ℝ)) (μ := ν)
    have h0' : ν (A \ {0}) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hν
    rw [h0', add_zero] at h; exact h.symm
  rw [hdrop μ (hdual_zero ▸ hμ_supp), hdrop μ₀ (hdual_zero ▸ hμ₀_supp)]
  by_cases h0A : (0 : V →L[ℝ] ℝ) ∈ A
  · have hA0 : A ∩ {0} = {0} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0A)
    rw [hA0, hμ_mass]; simp [μ₀]
  · have hA0 : A ∩ {0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyA, hy0⟩ ↦
      h0A (mem_singleton_iff.mp hy0 ▸ hyA)
    rw [hA0, measure_empty, measure_empty]

private lemma bernstein_case_zero_notMem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) (hC_ne : (C : Set V).Nonempty)
    (h0 : (0 : V) ∉ (C : Set V)) {Φ : V → ℝ} (hΦ : IsCompletelyMonotoneOnClosureCone C Φ) :
    ∃! μ : Measure (V →L[ℝ] ℝ),
      IsFiniteMeasure μ ∧
      μ (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 ∧
      ∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C μ x := by
  obtain ⟨p₀, hp₀⟩ := hC_ne
  have hp₀_ne : p₀ ≠ 0 := fun h ↦ h0 (h ▸ hp₀)
  have : Nontrivial V := ⟨⟨p₀, 0, hp₀_ne⟩⟩
  set d := Module.finrank ℝ V
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_inv_pos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd_pos)
  let CSub := ↥(C : Set V)
  have hlocal_ex : ∀ p : CSub,
      ∃ e : Module.Basis (Fin d) ℝ V,
        (∀ i, e i ∈ (C : Set V)) ∧
        (p : V) = ∑ i, ((d : ℝ)⁻¹) • e i := fun p ↦
    exists_basis_in_open_with_avg hC_open p.2 (fun h ↦ h0 (h ▸ p.2))
  choose e he_mem he_avg using hlocal_ex
  have hmeas_ex : ∀ p : CSub,
      ∃ μ : Measure (V →L[ℝ] ℝ),
        IsFiniteMeasure μ ∧
        μ (basisDualEquiv (e p) ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) = 0 ∧
        ∀ x ∈ basisPrimalEquiv (e p) '' (piNonnegCone d : Set (Fin d → ℝ)),
          Φ x = ∫ ℓ : V →L[ℝ] ℝ, Real.exp (-ℓ x) ∂μ := fun p ↦
    local_simplicial_measure hd_pos hΦ (e p) (he_mem p)
  choose μp hμp_fin hμp_supp hμp_rep using hmeas_ex
  let W : CSub → Set V := fun p ↦
    basisPrimalEquiv (e p) '' (piPosCone d : Set (Fin d → ℝ))
  have hW_open : ∀ p : CSub, IsOpen (W p) := fun p ↦
    (basisPrimalEquiv (e p)).toHomeomorph.isOpenMap _ (isOpen_piPosCone' d)
  have hW_sub : ∀ p : CSub, W p ⊆ (C : Set V) := by
    rintro p _ ⟨t, ht, rfl⟩
    exact basisPrimalEquiv_pos_mem_cone hd_pos (e p) (he_mem p) ht
  have hp_mem_W : ∀ p : CSub, (p : V) ∈ W p := fun p ↦
    ⟨fun _ ↦ (d : ℝ)⁻¹, fun _ ↦ hd_inv_pos, by rw [basisPrimalEquiv_apply, ← he_avg p]⟩
  have hoverlap : ∀ p q : CSub, (W p ∩ W q).Nonempty → μp p = μp q := by
    rintro p q ⟨r, hrp, hrq⟩
    have : IsFiniteMeasure (μp p) := hμp_fin p
    have : IsFiniteMeasure (μp q) := hμp_fin q
    exact cone_measures_eq_of_overlap hd_pos rfl (hμp_supp p) (hμp_supp q)
      (hμp_rep p) (hμp_rep q) (fun h ↦ h0 (h ▸ hW_sub p hrp)) hrp hrq
  let p₀' : CSub := ⟨p₀, hp₀⟩
  let μ : Measure (V →L[ℝ] ℝ) := μp p₀'
  have hμ_fin : IsFiniteMeasure μ := hμp_fin p₀'
  have hμ_all : ∀ p : CSub, μp p = μ := by
    let S₁ : Set CSub := {p | μp p = μ}
    let U₁ : Set V := ⋃ p ∈ S₁, W p
    let U₂ : Set V := ⋃ p ∈ S₁ᶜ, W p
    have hU₁ : IsOpen U₁ := isOpen_biUnion fun p _ ↦ hW_open p
    have hU₂ : IsOpen U₂ := isOpen_biUnion fun p _ ↦ hW_open p
    have hcov : (C : Set V) ⊆ U₁ ∪ U₂ := fun x hx ↦ by
      by_cases hmem : (⟨x, hx⟩ : CSub) ∈ S₁
      · exact Or.inl (mem_biUnion hmem (hp_mem_W ⟨x, hx⟩))
      · exact Or.inr (mem_biUnion hmem (hp_mem_W ⟨x, hx⟩))
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨p₁, hp₁, hxp₁⟩ := mem_iUnion₂.mp hx₁
      obtain ⟨p₂, hp₂, hxp₂⟩ := mem_iUnion₂.mp hx₂
      have heq : μp p₁ = μp p₂ := hoverlap p₁ p₂ ⟨x, hxp₁, hxp₂⟩
      exact hp₂ (heq.symm.trans hp₁)
    have hne₁ : ((C : Set V) ∩ U₁).Nonempty :=
      ⟨p₀, hp₀, mem_biUnion (show p₀' ∈ S₁ from rfl) (hp_mem_W p₀')⟩
    have hsub_left := C.convex.isPreconnected U₁ U₂ hU₁ hU₂ hcov hne₁
    intro p
    by_contra hne
    have hne₂ : ((C : Set V) ∩ U₂).Nonempty :=
      ⟨p.1, p.2, mem_biUnion hne (hp_mem_W p)⟩
    obtain ⟨x, _, hx₁, hx₂⟩ := hsub_left hne₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hμ_point_null : ∀ x ∈ (C : Set V), μ {ℓ : V →L[ℝ] ℝ | ℓ x < 0} = 0 := by
    intro x hx
    let px : CSub := ⟨x, hx⟩
    rw [← hμ_all px]
    refine measure_mono_null ?_ (hμp_supp px)
    intro ℓ hℓ
    by_contra hmem
    simp only [mem_preimage, mem_compl_iff, not_not] at hmem
    have hnonneg : 0 ≤ ℓ x := by
      obtain ⟨t, ht, htx⟩ := hp_mem_W px
      have htx' : basisPrimalEquiv (e px) t = x := htx
      rw [← htx', pairing_basisPrimalEquiv]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i).le (hmem i)
    exact not_lt.mpr hnonneg hℓ
  have hμ_supp : μ (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 := by
    obtain ⟨D, hD_count, hD_sub, hC_sub_cl⟩ :=
      TopologicalSpace.exists_countable_dense_subset (C : Set V)
    have hsub_union : (dualCone C : Set (V →L[ℝ] ℝ))ᶜ ⊆
        ⋃ x ∈ D, {ℓ : V →L[ℝ] ℝ | ℓ x < 0} := by
      intro ℓ hℓ
      simp only [mem_compl_iff, SetLike.mem_coe, mem_dualCone, not_forall, not_le] at hℓ
      obtain ⟨y, hyC, hly⟩ := hℓ
      have hopen_lt : IsOpen {z : V | ℓ z < 0} := isOpen_lt ℓ.continuous continuous_const
      obtain ⟨x, hlx, hxD⟩ := mem_closure_iff.mp (hC_sub_cl hyC) _ hopen_lt hly
      exact mem_biUnion hxD hlx
    exact measure_mono_null hsub_union
      ((measure_biUnion_null_iff hD_count).mpr fun x hx ↦ hμ_point_null x (hD_sub hx))
  have hμ_rep_open : ∀ x ∈ (C : Set V), Φ x = laplaceConeTransform C μ x := by
    intro x hx
    let px : CSub := ⟨x, hx⟩
    have hx_nonneg : x ∈ basisPrimalEquiv (e px) '' (piNonnegCone d : Set (Fin d → ℝ)) := by
      obtain ⟨t, ht, htx⟩ := hp_mem_W px
      exact ⟨t, fun i ↦ (ht i).le, htx⟩
    rw [hμp_rep px x hx_nonneg, hμ_all px, laplaceConeTransform_apply,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)]
  have hlap_cont : ContinuousOn (laplaceConeTransform C μ) (closure (C : Set V)) :=
    (laplaceConeTransform_isCompletelyMonotoneOnClosureCone hC_open μ).1
  have hμ_rep : ∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C μ x := by
    intro x hx
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have h1 : Tendsto (fun n ↦ Φ (u n)) atTop (𝓝 (Φ x)) :=
      (hΦ.1 x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_lim (Eventually.of_forall fun n ↦ subset_closure (hu_mem n)))
    have h2 : Tendsto (fun n ↦ laplaceConeTransform C μ (u n)) atTop
        (𝓝 (laplaceConeTransform C μ x)) :=
      (hlap_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hu_lim (Eventually.of_forall fun n ↦ subset_closure (hu_mem n)))
    exact tendsto_nhds_unique (h1.congr fun n ↦ hμ_rep_open (u n) (hu_mem n)) h2
  refine ⟨μ, ⟨hμ_fin, hμ_supp, hμ_rep⟩, ?_⟩
  rintro μ' ⟨hμ'_fin, hμ'_supp, hμ'_rep⟩
  have hsub_dual : ∀ ν : Measure (V →L[ℝ] ℝ), ν (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 →
      ν (basisDualEquiv (e p₀') ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ) = 0 := fun ν hν ↦
    measure_mono_null (fun ℓ hℓ ↦ by
      by_contra hmem
      simp only [mem_compl_iff, not_not] at hmem
      apply hℓ
      intro i; exact hmem (e p₀' i) (he_mem p₀' i)) hν
  have hrep_T : ∀ ν : Measure (V →L[ℝ] ℝ), ν (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 →
      (∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C ν x) →
      ∀ x ∈ basisPrimalEquiv (e p₀') '' (piNonnegCone d : Set (Fin d → ℝ)),
        Φ x = ∫ ℓ : V →L[ℝ] ℝ, Real.exp (-ℓ x) ∂ν := by
    rintro ν hν hν_rep _ ⟨t, ht, rfl⟩
    rw [hν_rep _ (basisPrimalEquiv_nonneg_mem_closure hd_pos (e p₀') (he_mem p₀') ht),
      laplaceConeTransform_apply, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)]
  exact cone_measures_eq_of_overlap hd_pos rfl (hsub_dual μ' hμ'_supp) (hsub_dual μ hμ_supp)
    (hrep_T μ' hμ'_supp hμ'_rep) (hrep_T μ hμ_supp hμ_rep) hp₀_ne (hp_mem_W p₀') (hp_mem_W p₀')

/-- **Theorem 6 (`\label{thm_BHWCh}`, Bernstein–Hausdorff–Widder–Choquet theorem)**: on any
nonempty open convex cone `C` in a finite-dimensional real normed space `V`, a function
`Φ : V → ℝ` is completely monotone on `closure C` if and only if there exists a unique finite
positive Borel measure `μ` on `V →L[ℝ] ℝ` supported on the dual cone `C*` whose Laplace transform
represents `Φ` on `closure C`. -/
theorem bernstein_hausdorff_widder_choquet {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) (hC_ne : (C : Set V).Nonempty)
    (Φ : V → ℝ) :
    IsCompletelyMonotoneOnClosureCone C Φ ↔
      ∃! μ : MeasureTheory.Measure (V →L[ℝ] ℝ),
        MeasureTheory.IsFiniteMeasure μ ∧
          μ (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0 ∧
          ∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C μ x := by
  constructor
  · intro hΦ
    by_cases h0 : (0 : V) ∈ (C : Set V)
    · exact bernstein_case_zero_mem hC_open h0 hΦ
    · exact bernstein_case_zero_notMem hC_open hC_ne h0 hΦ
  · rintro ⟨μ, ⟨hμ_fin, _, hμ_rep⟩, _⟩
    exact isCompletelyMonotoneOnClosureCone_congr hC_open
      (laplaceConeTransform_isCompletelyMonotoneOnClosureCone hC_open μ) hμ_rep

/-- **Probability-measure normalization for Theorem 6**: a finite measure `μ` supported on `C*`
representing `Φ` on `closure C` is a probability measure if and only if `Φ 0 = 1`. -/
theorem bernstein_hausdorff_widder_choquet_prob_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)]
    {C : ConvexCone ℝ V} (hC_ne : (C : Set V).Nonempty)
    (Φ : V → ℝ) (μ : MeasureTheory.Measure (V →L[ℝ] ℝ))
    [MeasureTheory.IsFiniteMeasure μ]
    (hsupp : μ (dualCone C : Set (V →L[ℝ] ℝ))ᶜ = 0)
    (hrep : ∀ x ∈ closure (C : Set V), Φ x = laplaceConeTransform C μ x) :
    MeasureTheory.IsProbabilityMeasure μ ↔ Φ 0 = 1 := by
  have hΦ0 : Φ 0 = (μ univ).toReal := by
    rw [hrep 0 (zero_mem_closureCone hC_ne), laplaceConeTransform_apply,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
    simp [Measure.real]
  rw [hΦ0]
  constructor
  · intro hprob; simp [hprob.measure_univ]
  · intro h1
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), h1, ENNReal.ofReal_one]

end Theorem6Full

/-! ### 3. Zero-Attainment Vanishing, Non-Superadditivity, and Non-Vacuity Witness -/

section ZeroVanishingAndWitness

/-- **Zero-attainment vanishing (Section 4)**: if `Φ` is completely monotone on `closure C` for a
nonempty open convex cone `C` in a finite-dimensional real normed space `V` and attains `0` at some
point `x₀ ∈ closure C`, then `Φ` vanishes identically on `closure C`. -/
theorem eq_zero_on_closure_of_completelyMonotone_of_eq_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) (hC_ne : (C : Set V).Nonempty)
    {Φ : V → ℝ} (hΦ : IsCompletelyMonotoneOnClosureCone C Φ)
    (hzero : ∃ x₀ ∈ closure (C : Set V), Φ x₀ = 0) :
    ∀ x ∈ closure (C : Set V), Φ x = 0 := by
  let _ : MeasurableSpace (V →L[ℝ] ℝ) := borel (V →L[ℝ] ℝ)
  have _ : BorelSpace (V →L[ℝ] ℝ) := ⟨rfl⟩
  obtain ⟨μ, ⟨hμ_fin, _, hμ_rep⟩, _⟩ := (bernstein_hausdorff_widder_choquet hC_open hC_ne Φ).mp hΦ
  obtain ⟨x₀, hx₀, hΦx₀⟩ := hzero
  let ν : Measure (V →L[ℝ] ℝ) := μ.restrict (dualCone C : Set (V →L[ℝ] ℝ))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_ne_top μ _)
  have hint : IntegrableOn (fun y : V →L[ℝ] ℝ ↦ Real.exp (-y x₀))
      (dualCone C : Set (V →L[ℝ] ℝ)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (ContinuousLinearMap.apply ℝ ℝ x₀).continuous.neg
        ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isClosed_dualCone C).measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg_on_closure_of_mem_dualCone hy hx₀))
  have hzero_int : ∫ y in (dualCone C : Set (V →L[ℝ] ℝ)), Real.exp (-y x₀) ∂μ = 0 := by
    simpa [laplaceConeTransform_apply] using (hμ_rep x₀ hx₀).symm.trans hΦx₀
  have hae0 : (fun y : V →L[ℝ] ℝ ↦ Real.exp (-y x₀)) =ᵐ[ν] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (f := fun y : V →L[ℝ] ℝ ↦ Real.exp (-y x₀))
      (Eventually.of_forall fun y ↦ (Real.exp_pos (-y x₀)).le) hint).mp hzero_int
  have hν_zero : ν = 0 := by
    refine Measure.measure_univ_eq_zero.mp ?_
    have hnull : ν {y : V →L[ℝ] ℝ | Real.exp (-y x₀) ≠ 0} = 0 := ae_iff.mp hae0
    have huniv : {y : V →L[ℝ] ℝ | Real.exp (-y x₀) ≠ 0} = univ := by
      ext y; simp [Real.exp_ne_zero]
    rwa [huniv] at hnull
  intro x hx
  rw [hμ_rep x hx, laplaceConeTransform_apply]
  change ∫ y : V →L[ℝ] ℝ, Real.exp (-y x) ∂ν = 0
  rw [hν_zero, integral_zero_measure]

/-- **Non-superadditivity of nontrivial completely monotone functions (Section 4)**: if `Φ` is
completely monotone on `closure C` and strongly superadditive on `closureCone C`, then `Φ` vanishes
identically on `closure C`. -/
theorem eq_zero_on_closure_of_completelyMonotone_of_isStronglySuperadditiveOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hC_open : IsOpen (C : Set V)) (hC_ne : (C : Set V).Nonempty)
    {Φ : V → ℝ} (hΦ : IsCompletelyMonotoneOnClosureCone C Φ)
    (hssa : IsStronglySuperadditiveOn (closureCone C) Φ) :
    ∀ x ∈ closure (C : Set V), Φ x = 0 := by
  have h0_mem : (0 : V) ∈ closureCone C := zero_mem_closureCone hC_ne
  have hΦ0_le : Φ 0 ≤ 0 := by
    have hsup := hssa.1 h0_mem h0_mem
    rw [add_zero] at hsup; linarith
  have hΦ0_eq : Φ 0 = 0 := le_antisymm hΦ0_le (hΦ.nonneg_on_closure 0 h0_mem)
  intro x hx
  have hle : 0 ≤ Φ 0 - Φ x := by
    have hbd := iteratedBackDiff_nonneg_on_closure hC_open hC_ne hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2
      (vs := [x]) (fun v hv ↦ by rwa [List.mem_singleton.mp hv]) h0_mem
    simpa [iteratedBackDiff_cons, iteratedBackDiff_nil] using hbd
  linarith [hΦ.nonneg_on_closure x hx, hΦ0_eq]

/-- **Non-vacuity witness for Theorem 6**: on the 2D open positive orthant `piPosCone 2`,
`Φ x = Real.exp (-(x 0 + 2 * x 1))` is completely monotone on `closure (piPosCone 2)` with
explicit representing Dirac probability measure at `ℓ₀(x) = x 0 + 2 * x 1 ∈ dualCone (piPosCone 2)`
and `Φ 0 = 1`. -/
theorem bernstein_hausdorff_widder_choquet_nonvacuous_witness :
    let Φ : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (-(x 0 + 2 * x 1))
    let ℓ₀ : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let μ : MeasureTheory.Measure ((Fin 2 → ℝ) →L[ℝ] ℝ) := MeasureTheory.Measure.dirac ℓ₀
    IsOpen (piPosCone 2 : Set (Fin 2 → ℝ)) ∧
      (piPosCone 2 : Set (Fin 2 → ℝ)).Nonempty ∧
      IsCompletelyMonotoneOnClosureCone (piPosCone 2) Φ ∧
      ℓ₀ ∈ dualCone (piPosCone 2) ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      μ (dualCone (piPosCone 2) : Set ((Fin 2 → ℝ) →L[ℝ] ℝ))ᶜ = 0 ∧
      (∀ x ∈ closure (piPosCone 2 : Set (Fin 2 → ℝ)),
        Φ x = laplaceConeTransform (piPosCone 2) μ x) ∧
      Φ 0 = 1 := by
  intro Φ ℓ₀ μ
  have hopen : IsOpen (piPosCone 2 : Set (Fin 2 → ℝ)) := isOpen_piPosCone' 2
  have hne : (piPosCone 2 : Set (Fin 2 → ℝ)).Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  have hℓ₀_apply : ∀ x : Fin 2 → ℝ, ℓ₀ x = x 0 + 2 * x 1 := fun x ↦ by simp [ℓ₀]
  have hℓ₀_dual : ℓ₀ ∈ dualCone (piPosCone 2) := fun x hx ↦ by
    rw [hℓ₀_apply]; linarith [hx 0, hx 1]
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hsupp : μ (dualCone (piPosCone 2) : Set ((Fin 2 → ℝ) →L[ℝ] ℝ))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (isClosed_dualCone (piPosCone 2)).measurableSet.compl]
    simp [Set.indicator_of_notMem, hℓ₀_dual]
  have hrep : ∀ x ∈ closure (piPosCone 2 : Set (Fin 2 → ℝ)),
      Φ x = laplaceConeTransform (piPosCone 2) μ x := fun x _ ↦ by
    rw [laplaceConeTransform_apply, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
    simp [μ, Φ, hℓ₀_apply]
  have hcm : IsCompletelyMonotoneOnClosureCone (piPosCone 2) Φ :=
    isCompletelyMonotoneOnClosureCone_congr hopen
      (laplaceConeTransform_isCompletelyMonotoneOnClosureCone hopen μ) hrep
  exact ⟨hopen, hne, hcm, hℓ₀_dual, hprob, hsupp, hrep, by simp [Φ]⟩

end ZeroVanishingAndWitness

end Papers.arxiv_2501_13695
