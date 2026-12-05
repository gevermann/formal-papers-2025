module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Lucas Michel, Erika
   Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm
   Zénaïdi, "Projective Delineability for Single Cell Construction", arXiv:2508.00512,
   https://arxiv.org/abs/2508.00512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2508_00512.CyclicOrder
public import Papers.arxiv_2508_00512.Defs
import Mathlib.Analysis.Convex.Contractible
import Papers.arxiv_2508_00512.Delineability
import Papers.arxiv_2508_00512.ResultantLifting
import Papers.arxiv_2508_00512.SignInvariance
import TauCeti.Analysis.Analytic.Submanifold.Graph
import TauCeti.Analysis.Analytic.Submanifold.Transport

/-!
# Single Cell Construction, Locally Cylindrical Cells, and Worked Examples

This module formalizes the geometric invariants of locally cylindrical lifted cells (Basu,
Pollack, Roy 2006, Prop. 5.3, cited in Section 3, `main.tex:661`), the symbolic-interval
single-cell construction algorithms (**Algorithm 1 `alg:scc`** and **Algorithm 2
`alg:modifications`**), the cyclic-transitivity closure of the symmetric non-crossing relation
`notApprox` (`main.tex:840`), and concrete worked examples and intended-domain non-vacuity
witnesses from `arXiv:2508.00512`:

* **Locally cylindrical cell invariants**: over any simply connected `d`-dimensional analytic
  submanifold `R ⊆ ℝⁱ`, each of the five lifted cell shapes (`sectionGraph`, `sectorBetween`,
  `sectorBelow`, `sectorAbove`, `cylinderSet`) is again a simply connected analytic submanifold
  of `ℝ^{i+1}` (dimension `d` for sections, `d + 1` for sectors/cylinders), sustaining the
  inductive hypothesis of Theorem 3.1 (`thm:pdel`) across all projection levels.
* **Algorithm 1 (`alg:scc`) and Algorithm 2 (`alg:modifications`) soundness**:
  `alg_scc_step_sound` and `alg_modifications_step_sound` certify that a level-`(i+1)`
  projection step produces a simply connected analytic submanifold cell containing the sample
  point on which every level-`(i+1)` polynomial is sign-invariant.
* **Algorithm 2 Line 837 witness**: `alg_modifications_line837_counterexample` demonstrates on
  `p(x₁, x₂) = x₁ x₂ - 1` at `s = (0, 0)` why the no-real-roots leading-coefficient guard at
  `main.tex:837` requires checking `ldcf_{x_i}(p)(s_{[i-1]}) = 0` rather than the syntactic
  polynomial condition `ldcf_{x_i}(p) ≠ 0`.
* **Worked examples & joint non-vacuity**:
  * **Figure 3 (`fig:pdel:pdel`, `main.tex:655`)**: `p = (x₁ x₂ - 1)((x₁ - 1) x₂ - 1)` is
    analytically projectively delineable on all of `ℝ` with `disc_{x₂}(p) = 1`.
  * **Example `ex:scc` & Section 4 (`main.tex:594-600, 720-725`)**: `p₂ = x₁² + x₂² - 1`,
    `p₃ = (1/2) x₁ - 1/2 - x₂`, `p₄ = -x₁ x₂ - 3/4` at `s = (1/4, -7/10)` over the enlarged
    interval `(-3/5, 1)` crossing the leading-coefficient singularity `x₁ = 0` of `p₄`,
    providing a joint non-degenerate intended-domain witness for all headline theorems.

## Main definitions

* `Papers.arxiv_2508_00512.SymbolicInterval`: symbolic interval `I_i` (Section 2, `alg:scc`).
* `Papers.arxiv_2508_00512.SymbolicInterval.liftSet`: lifted cell `R × I_i ⊆ ℝ^{i+1}`.
* `Papers.arxiv_2508_00512.CyclicTransClosure`: symmetric cyclic-transitivity closure of
  `notApprox` on `Θ ∪ {∞}` (`alg:modifications`, Line 840).

## Main results

* `Papers.arxiv_2508_00512.simplyConnectedSpace_sectionGraph`,
  `simplyConnectedSpace_sectorBetween`, `simplyConnectedSpace_sectorBelow`,
  `simplyConnectedSpace_sectorAbove`, `simplyConnectedSpace_cylinderSet`.
* `Papers.arxiv_2508_00512.isAnalyticSubmanifold_sectionGraph`,
  `isAnalyticSubmanifold_sectorBetween`, `isAnalyticSubmanifold_sectorBelow`,
  `isAnalyticSubmanifold_sectorAbove`, `isAnalyticSubmanifold_cylinderSet`.
* `Papers.arxiv_2508_00512.alg_scc_step_sound`: Algorithm 1 single-level soundness.
* `Papers.arxiv_2508_00512.alg_modifications_step_sound`: Algorithm 2 single-level soundness.
* `Papers.arxiv_2508_00512.alg_modifications_line837_counterexample`: witness for Line 837.
* `Papers.arxiv_2508_00512.fig3_projectivelyDelineable_on_univ`: Figure 3 witness.
* `Papers.arxiv_2508_00512.example_scc_enlarged_cell_signInvariant`: Example `ex:scc` +
  Section 4 enlarged cell witness.
-/

public section

open Filter Function MvPolynomial Polynomial Set Topology
open scoped OnePoint

namespace Papers.arxiv_2508_00512

/-! ### Simply connectedness of locally cylindrical lifted cells (Basu–Pollack–Roy Prop. 5.3) -/

private theorem continuous_finInit {i : ℕ} :
    Continuous (fun x : Fin (i + 1) → ℝ ↦ (Fin.init x : Fin i → ℝ)) :=
  continuous_pi fun j ↦ continuous_apply j.castSucc

private theorem finSnoc_init_last {i : ℕ} (x : Fin (i + 1) → ℝ) :
    Fin.snoc (Fin.init x) (x (Fin.last i)) = x := by
  ext k
  cases k using Fin.lastCases with
  | last => simp
  | cast j => simp [Fin.init]

/-- Every section `R × θ` over a simply connected base `R` is simply connected
(homeomorphic to `R`). -/
theorem simplyConnectedSpace_sectionGraph {i : ℕ} {R : Set (Fin i → ℝ)}
    [SimplyConnectedSpace R] {θ : R → ℝ} (hθ : Continuous θ) :
    SimplyConnectedSpace (sectionGraph R θ) := by
  have hmem_init (x : sectionGraph R θ) : Fin.init x.1 ∈ R := by
    rcases mem_sectionGraph.mp x.2 with ⟨r, hr⟩
    simp [hr]
  let e : sectionGraph R θ ≃ₜ R := {
    toFun := fun x ↦ ⟨Fin.init x.1, hmem_init x⟩
    invFun := fun r ↦ ⟨Fin.snoc r.1 (θ r), mem_sectionGraph.mpr ⟨r, rfl⟩⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      rcases mem_sectionGraph.mp x.2 with ⟨r, hr⟩
      have hinit : (⟨Fin.init x.1, hmem_init x⟩ : R) = r := by
        apply Subtype.ext
        simp [hr]
      dsimp only
      rw [hinit, show Fin.init x.1 = r.1 from congrArg Subtype.val hinit]
      exact hr.symm
    right_inv := fun r ↦ by
      apply Subtype.ext
      simp
    continuous_toFun := (continuous_finInit.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_finSnoc.comp (continuous_subtype_val.prodMk hθ)).subtype_mk _
  }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- Generic vertical straight-line deformation retraction: any subset `E ⊆ R × ℝ` whose fibers
over `R` are star-shaped around a continuous section `ref : R → ℝ` is homotopy equivalent to `R`,
and hence simply connected whenever `R` is. -/
private theorem simplyConnectedSpace_of_fiber_retract {i : ℕ} {R : Set (Fin i → ℝ)}
    [SimplyConnectedSpace R] {E : Set (Fin (i + 1) → ℝ)} {ref : R → ℝ}
    (href : Continuous ref)
    (hinit : ∀ x ∈ E, Fin.init x ∈ R)
    (hsec : ∀ r : R, Fin.snoc r.1 (ref r) ∈ E)
    (hstar : ∀ (r : R) (y : ℝ) (t : unitInterval),
      Fin.snoc r.1 y ∈ E →
      Fin.snoc r.1 ((1 - (t : ℝ)) * ref r + (t : ℝ) * y) ∈ E) :
    SimplyConnectedSpace E := by
  let toFun : C(E, R) :=
    ⟨fun x ↦ ⟨Fin.init x.1, hinit x.1 x.2⟩,
      (continuous_finInit.comp continuous_subtype_val).subtype_mk _⟩
  let invFun : C(R, E) :=
    ⟨fun r ↦ ⟨Fin.snoc r.1 (ref r), hsec r⟩,
      (continuous_finSnoc.comp (continuous_subtype_val.prodMk href)).subtype_mk _⟩
  let H : ContinuousMap.Homotopy (invFun.comp toFun) (ContinuousMap.id E) := {
    toFun := fun p ↦
      ⟨Fin.snoc (toFun p.2).1 ((1 - (p.1 : ℝ)) * ref (toFun p.2) +
        (p.1 : ℝ) * p.2.1 (Fin.last i)),
        hstar (toFun p.2) (p.2.1 (Fin.last i)) p.1 (by
          simpa only [toFun, ContinuousMap.coe_mk, finSnoc_init_last] using p.2.2)⟩
    continuous_toFun := by
      have ht : Continuous (fun p : unitInterval × E ↦ (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hr : Continuous (fun p : unitInterval × E ↦ ref (toFun p.2)) :=
        href.comp (toFun.continuous.comp continuous_snd)
      have hy : Continuous (fun p : unitInterval × E ↦ p.2.1 (Fin.last i)) :=
        (continuous_apply (Fin.last i)).comp (continuous_subtype_val.comp continuous_snd)
      have hpair : Continuous (fun p : unitInterval × E ↦
          ((toFun p.2).1, (1 - (p.1 : ℝ)) * ref (toFun p.2) + (p.1 : ℝ) * p.2.1 (Fin.last i))) :=
        (continuous_subtype_val.comp (toFun.continuous.comp continuous_snd)).prodMk
          (((continuous_const.sub ht).mul hr).add (ht.mul hy))
      exact (continuous_finSnoc.comp hpair).subtype_mk _
    map_zero_left := fun x ↦ by
      apply Subtype.ext
      simp [invFun, toFun]
    map_one_left := fun x ↦ by
      apply Subtype.ext
      simp only [ContinuousMap.id_apply, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      exact finSnoc_init_last x.1
  }
  have hright : ContinuousMap.Homotopic (toFun.comp invFun) (ContinuousMap.id R) := by
    have heq : toFun.comp invFun = ContinuousMap.id R := by ext r j; simp [toFun, invFun]
    rw [heq]
  exact ({ toFun := toFun, invFun := invFun, left_inv := ⟨H⟩, right_inv := hright } :
    ContinuousMap.HomotopyEquiv E R).simplyConnectedSpace

/-- Every bounded sector `R × (θ_ℓ, θ_u)` over a simply connected base `R` is simply connected
(deformation retracts onto the midpoint section over `R`). -/
theorem simplyConnectedSpace_sectorBetween {i : ℕ} {R : Set (Fin i → ℝ)}
    [SimplyConnectedSpace R] {θ_l θ_u : R → ℝ} (hl : Continuous θ_l) (hu : Continuous θ_u)
    (hlt : ∀ r : R, θ_l r < θ_u r) :
    SimplyConnectedSpace (sectorBetween R θ_l θ_u) := by
  refine simplyConnectedSpace_of_fiber_retract (ref := fun r ↦ (θ_l r + θ_u r) / 2)
    ((hl.add hu).div_const 2)
    (fun x hx ↦ by rcases mem_sectorBetween.mp hx with ⟨r, _, _, _, rfl⟩; simp)
    (fun r ↦ mem_sectorBetween.mpr ⟨r, (θ_l r + θ_u r) / 2,
      by linarith [hlt r], by linarith [hlt r], rfl⟩)
    fun r y t hmem ↦ ?_
  rcases mem_sectorBetween.mp hmem with ⟨r', y', hly, hyu, heq⟩
  have hrr : r' = r := Subtype.ext (by simpa using (congrArg Fin.init heq).symm)
  have hyy : y' = y := by simpa using (congrArg (fun f ↦ f (Fin.last i)) heq).symm
  rw [hrr, hyy] at hly hyu
  exact mem_sectorBetween.mpr ⟨r, _, by nlinarith [t.2.1, t.2.2, hlt r],
    by nlinarith [t.2.1, t.2.2, hlt r], rfl⟩

/-- Every lower-unbounded sector `R × (-∞, θ_u)` over a simply connected base `R` is simply
connected. -/
theorem simplyConnectedSpace_sectorBelow {i : ℕ} {R : Set (Fin i → ℝ)}
    [SimplyConnectedSpace R] {θ_u : R → ℝ} (hu : Continuous θ_u) :
    SimplyConnectedSpace (sectorBelow R θ_u) := by
  refine simplyConnectedSpace_of_fiber_retract (ref := fun r ↦ θ_u r - 1)
    (hu.sub continuous_const)
    (fun x hx ↦ by rcases mem_sectorBelow.mp hx with ⟨r, _, _, rfl⟩; simp)
    (fun r ↦ mem_sectorBelow.mpr ⟨r, θ_u r - 1, by linarith, rfl⟩) fun r y t hmem ↦ ?_
  rcases mem_sectorBelow.mp hmem with ⟨r', y', hyu, heq⟩
  have hrr : r' = r := Subtype.ext (by simpa using (congrArg Fin.init heq).symm)
  have hyy : y' = y := by simpa using (congrArg (fun f ↦ f (Fin.last i)) heq).symm
  rw [hrr, hyy] at hyu
  refine mem_sectorBelow.mpr ⟨r, _, ?_, rfl⟩
  by_cases ht : (t : ℝ) = 0
  · simp [ht]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    nlinarith [t.2.2, hyu]

/-- Every upper-unbounded sector `R × (θ_ℓ, +∞)` over a simply connected base `R` is simply
connected. -/
theorem simplyConnectedSpace_sectorAbove {i : ℕ} {R : Set (Fin i → ℝ)}
    [SimplyConnectedSpace R] {θ_l : R → ℝ} (hl : Continuous θ_l) :
    SimplyConnectedSpace (sectorAbove R θ_l) := by
  refine simplyConnectedSpace_of_fiber_retract (ref := fun r ↦ θ_l r + 1)
    (hl.add continuous_const)
    (fun x hx ↦ by rcases mem_sectorAbove.mp hx with ⟨r, _, _, rfl⟩; simp)
    (fun r ↦ mem_sectorAbove.mpr ⟨r, θ_l r + 1, by linarith, rfl⟩) fun r y t hmem ↦ ?_
  rcases mem_sectorAbove.mp hmem with ⟨r', y', hly, heq⟩
  have hrr : r' = r := Subtype.ext (by simpa using (congrArg Fin.init heq).symm)
  have hyy : y' = y := by simpa using (congrArg (fun f ↦ f (Fin.last i)) heq).symm
  rw [hrr, hyy] at hly
  refine mem_sectorAbove.mpr ⟨r, _, ?_, rfl⟩
  by_cases ht : (t : ℝ) = 0
  · simp [ht]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    nlinarith [t.2.2, hly]

/-- Every full cylinder `R × ℝ` over a simply connected base `R` is simply connected. -/
theorem simplyConnectedSpace_cylinderSet {i : ℕ} {R : Set (Fin i → ℝ)}
    [SimplyConnectedSpace R] :
    SimplyConnectedSpace (cylinderSet R) :=
  simplyConnectedSpace_of_fiber_retract (ref := fun _ ↦ 0)
    continuous_const
    (fun x hx ↦ by rcases mem_cylinderSet.mp hx with ⟨r, _, rfl⟩; simp)
    (fun r ↦ mem_cylinderSet.mpr ⟨r, 0, rfl⟩)
    (fun r _ _ _ ↦ mem_cylinderSet.mpr ⟨r, _, rfl⟩)

/-! ### Analytic submanifold structure of locally cylindrical lifted cells -/

private def snocToConsEquiv (i : ℕ) : Fin (i + 1) ≃ Fin (i + 1) where
  toFun := Fin.cases (Fin.last i) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv k := by cases k using Fin.cases with | zero => simp | succ j => simp
  right_inv k := by cases k using Fin.lastCases with | last => simp | cast j => simp

/-- Every analytic section `R × θ` over a `d`-dimensional analytic submanifold `R` is a
`d`-dimensional analytic submanifold of `ℝ^{i+1}`. -/
theorem isAnalyticSubmanifold_sectionGraph {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) {θ : R → ℝ}
    {f : (Fin i → ℝ) → ℝ} (hf : TauCeti.AnalyticOnSubmanifold d f R)
    (hfθ : ∀ r : R, f r.1 = θ r) :
    TauCeti.IsAnalyticSubmanifold d (sectionGraph R θ) := by
  have hgr := hS.graph hf
  have htrans := hgr.preimage_comp_equiv (snocToConsEquiv i)
  have heq : ((fun x : Fin (i + 1) → ℝ ↦ x ∘ snocToConsEquiv i) ⁻¹'
      {v : Fin (i + 1) → ℝ | Fin.tail v ∈ R ∧ v 0 = f (Fin.tail v)}) = sectionGraph R θ := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_sectionGraph]
    have htail : Fin.tail (x ∘ snocToConsEquiv i) = Fin.init x := by
      ext j; simp [Fin.tail, Fin.init, snocToConsEquiv]
    have h0 : (x ∘ snocToConsEquiv i) 0 = x (Fin.last i) := by simp [snocToConsEquiv]
    rw [htail, h0]
    constructor
    · rintro ⟨hinit, hlast⟩
      refine ⟨⟨Fin.init x, hinit⟩, ?_⟩
      calc x = Fin.snoc (Fin.init x) (x (Fin.last i)) := (finSnoc_init_last x).symm
        _ = Fin.snoc (Fin.init x) (θ ⟨Fin.init x, hinit⟩) := by
          rw [hlast, hfθ ⟨Fin.init x, hinit⟩]
    · rintro ⟨r, rfl⟩
      refine ⟨by simp, ?_⟩
      simp [hfθ r]
  rwa [heq] at htrans

/-- Every bounded sector `R × (θ_ℓ, θ_u)` over a `d`-dimensional analytic submanifold `R` is a
`(d + 1)`-dimensional analytic submanifold of `ℝ^{i+1}`. -/
theorem isAnalyticSubmanifold_sectorBetween {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) {θ_l θ_u : R → ℝ}
    (hl : Continuous θ_l) (hu : Continuous θ_u) (hlt : ∀ r : R, θ_l r < θ_u r) :
    TauCeti.IsAnalyticSubmanifold (d + 1) (sectorBetween R θ_l θ_u) := by
  classical
  let fl : (Fin i → ℝ) → ℝ := Function.extend Subtype.val θ_l 0
  let fu : (Fin i → ℝ) → ℝ := Function.extend Subtype.val θ_u 0
  have hfl_eq (r : R) : fl r.1 = θ_l r := Subtype.val_injective.extend_apply _ _ r
  have hfu_eq (r : R) : fu r.1 = θ_u r := Subtype.val_injective.extend_apply _ _ r
  have hfl_cont : ContinuousOn fl R :=
    continuousOn_iff_continuous_domRestrict.mpr (hl.congr fun r ↦ (hfl_eq r).symm)
  have hfu_cont : ContinuousOn fu R :=
    continuousOn_iff_continuous_domRestrict.mpr (hu.congr fun r ↦ (hfu_eq r).symm)
  obtain ⟨r₀, hr₀⟩ := hS.nonempty
  have hne : {v : Fin (i + 1) → ℝ | Fin.tail v ∈ R ∧
      fl (Fin.tail v) < v 0 ∧ v 0 < fu (Fin.tail v)}.Nonempty := by
    refine ⟨Fin.cons ((θ_l ⟨r₀, hr₀⟩ + θ_u ⟨r₀, hr₀⟩) / 2) r₀, ?_⟩
    simp only [mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero, hfl_eq ⟨r₀, hr₀⟩, hfu_eq ⟨r₀, hr₀⟩]
    exact ⟨hr₀, by linarith [hlt ⟨r₀, hr₀⟩], by linarith [hlt ⟨r₀, hr₀⟩]⟩
  have hbet := hS.between hfl_cont hfu_cont hne
  have htrans := hbet.preimage_comp_equiv (snocToConsEquiv i)
  have heq : ((fun x : Fin (i + 1) → ℝ ↦ x ∘ snocToConsEquiv i) ⁻¹'
      {v : Fin (i + 1) → ℝ | Fin.tail v ∈ R ∧
        fl (Fin.tail v) < v 0 ∧ v 0 < fu (Fin.tail v)}) = sectorBetween R θ_l θ_u := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_sectorBetween]
    have htail : Fin.tail (x ∘ snocToConsEquiv i) = Fin.init x := by
      ext j; simp [Fin.tail, Fin.init, snocToConsEquiv]
    have h0 : (x ∘ snocToConsEquiv i) 0 = x (Fin.last i) := by simp [snocToConsEquiv]
    rw [htail, h0]
    constructor
    · rintro ⟨hinit, hlx, hxu⟩
      rw [hfl_eq ⟨Fin.init x, hinit⟩] at hlx
      rw [hfu_eq ⟨Fin.init x, hinit⟩] at hxu
      exact ⟨⟨Fin.init x, hinit⟩, x (Fin.last i), hlx, hxu, (finSnoc_init_last x).symm⟩
    · rintro ⟨r, y, hly, hyu, rfl⟩
      simp [r.2, hfl_eq r, hfu_eq r, hly, hyu]
  rwa [heq] at htrans

/-- Every lower-unbounded sector `R × (-∞, θ_u)` over a `d`-dimensional analytic submanifold `R`
is a `(d + 1)`-dimensional analytic submanifold of `ℝ^{i+1}`. -/
theorem isAnalyticSubmanifold_sectorBelow {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) {θ_u : R → ℝ} (hu : Continuous θ_u) :
    TauCeti.IsAnalyticSubmanifold (d + 1) (sectorBelow R θ_u) := by
  classical
  let fu : (Fin i → ℝ) → ℝ := Function.extend Subtype.val θ_u 0
  have hfu_eq (r : R) : fu r.1 = θ_u r := Subtype.val_injective.extend_apply _ _ r
  have hfu_cont : ContinuousOn fu R :=
    continuousOn_iff_continuous_domRestrict.mpr (hu.congr fun r ↦ (hfu_eq r).symm)
  have htrans := (hS.below hfu_cont).preimage_comp_equiv (snocToConsEquiv i)
  have heq : ((fun x : Fin (i + 1) → ℝ ↦ x ∘ snocToConsEquiv i) ⁻¹'
      {v : Fin (i + 1) → ℝ | Fin.tail v ∈ R ∧ v 0 < fu (Fin.tail v)}) = sectorBelow R θ_u := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_sectorBelow]
    have htail : Fin.tail (x ∘ snocToConsEquiv i) = Fin.init x := by
      ext j; simp [Fin.tail, Fin.init, snocToConsEquiv]
    have h0 : (x ∘ snocToConsEquiv i) 0 = x (Fin.last i) := by simp [snocToConsEquiv]
    rw [htail, h0]
    constructor
    · rintro ⟨hinit, hxu⟩
      rw [hfu_eq ⟨Fin.init x, hinit⟩] at hxu
      exact ⟨⟨Fin.init x, hinit⟩, x (Fin.last i), hxu, (finSnoc_init_last x).symm⟩
    · rintro ⟨r, y, hyu, rfl⟩
      simp [r.2, hfu_eq r, hyu]
  rwa [heq] at htrans

/-- Every upper-unbounded sector `R × (θ_ℓ, +∞)` over a `d`-dimensional analytic submanifold `R`
is a `(d + 1)`-dimensional analytic submanifold of `ℝ^{i+1}`. -/
theorem isAnalyticSubmanifold_sectorAbove {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) {θ_l : R → ℝ} (hl : Continuous θ_l) :
    TauCeti.IsAnalyticSubmanifold (d + 1) (sectorAbove R θ_l) := by
  classical
  let fl : (Fin i → ℝ) → ℝ := Function.extend Subtype.val θ_l 0
  have hfl_eq (r : R) : fl r.1 = θ_l r := Subtype.val_injective.extend_apply _ _ r
  have hfl_cont : ContinuousOn fl R :=
    continuousOn_iff_continuous_domRestrict.mpr (hl.congr fun r ↦ (hfl_eq r).symm)
  have htrans := (hS.above hfl_cont).preimage_comp_equiv (snocToConsEquiv i)
  have heq : ((fun x : Fin (i + 1) → ℝ ↦ x ∘ snocToConsEquiv i) ⁻¹'
      {v : Fin (i + 1) → ℝ | Fin.tail v ∈ R ∧ fl (Fin.tail v) < v 0}) = sectorAbove R θ_l := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_sectorAbove]
    have htail : Fin.tail (x ∘ snocToConsEquiv i) = Fin.init x := by
      ext j; simp [Fin.tail, Fin.init, snocToConsEquiv]
    have h0 : (x ∘ snocToConsEquiv i) 0 = x (Fin.last i) := by simp [snocToConsEquiv]
    rw [htail, h0]
    constructor
    · rintro ⟨hinit, hlx⟩
      rw [hfl_eq ⟨Fin.init x, hinit⟩] at hlx
      exact ⟨⟨Fin.init x, hinit⟩, x (Fin.last i), hlx, (finSnoc_init_last x).symm⟩
    · rintro ⟨r, y, hly, rfl⟩
      simp [r.2, hfl_eq r, hly]
  rwa [heq] at htrans

/-- Every full cylinder `R × ℝ` over a `d`-dimensional analytic submanifold `R` is a
`(d + 1)`-dimensional analytic submanifold of `ℝ^{i+1}`. -/
theorem isAnalyticSubmanifold_cylinderSet {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) :
    TauCeti.IsAnalyticSubmanifold (d + 1) (cylinderSet R) := by
  have htrans := hS.cylinder.preimage_comp_equiv (snocToConsEquiv i)
  have heq : ((fun x : Fin (i + 1) → ℝ ↦ x ∘ snocToConsEquiv i) ⁻¹'
      {v : Fin (i + 1) → ℝ | Fin.tail v ∈ R}) = cylinderSet R := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_cylinderSet]
    have htail : Fin.tail (x ∘ snocToConsEquiv i) = Fin.init x := by
      ext j; simp [Fin.tail, Fin.init, snocToConsEquiv]
    rw [htail]
    constructor
    · intro hinit
      exact ⟨⟨Fin.init x, hinit⟩, x (Fin.last i), (finSnoc_init_last x).symm⟩
    · rintro ⟨r, y, rfl⟩
      simp
  rwa [heq] at htrans

/-! ### Symbolic intervals (`alg:scc` and `alg:modifications`) -/

/-- A symbolic interval `I_{i+1}` over a base cell `R ⊆ ℝⁱ` (Section 2, `alg:scc` L513–527):
either a section `θ`, a bounded sector `(θ_ℓ, θ_u)`, a half-bounded sector `(-∞, θ_u)` or
`(θ_ℓ, +∞)`, or the full real line `(-∞, +∞)`. -/
inductive SymbolicInterval {i : ℕ} (R : Set (Fin i → ℝ)) where
  /-- Section `R × θ`. -/
  | sec (θ : R → ℝ)
  /-- Bounded sector `R × (θ_ℓ, θ_u)`. -/
  | between (θ_l θ_u : R → ℝ)
  /-- Lower-unbounded sector `R × (-∞, θ_u)`. -/
  | below (θ_u : R → ℝ)
  /-- Upper-unbounded sector `R × (θ_ℓ, +∞)`. -/
  | above (θ_l : R → ℝ)
  /-- Full cylinder `R × ℝ`. -/
  | unbounded

/-- The lifted cell `R × I ⊆ ℝ^{i+1}` described by a `SymbolicInterval R`. -/
def SymbolicInterval.liftSet {i : ℕ} {R : Set (Fin i → ℝ)} :
    SymbolicInterval R → Set (Fin (i + 1) → ℝ)
  | .sec θ => sectionGraph R θ
  | .between θ_l θ_u => sectorBetween R θ_l θ_u
  | .below θ_u => sectorBelow R θ_u
  | .above θ_l => sectorAbove R θ_l
  | .unbounded => cylinderSet R

@[simp]
theorem SymbolicInterval.liftSet_sec {i : ℕ} {R : Set (Fin i → ℝ)} (θ : R → ℝ) :
    (SymbolicInterval.sec θ).liftSet = sectionGraph R θ := by
  rw [SymbolicInterval.liftSet]

@[simp]
theorem SymbolicInterval.liftSet_between {i : ℕ} {R : Set (Fin i → ℝ)} (θ_l θ_u : R → ℝ) :
    (SymbolicInterval.between θ_l θ_u).liftSet = sectorBetween R θ_l θ_u := by
  rw [SymbolicInterval.liftSet]

@[simp]
theorem SymbolicInterval.liftSet_below {i : ℕ} {R : Set (Fin i → ℝ)} (θ_u : R → ℝ) :
    (SymbolicInterval.below θ_u).liftSet = sectorBelow R θ_u := by
  rw [SymbolicInterval.liftSet]

@[simp]
theorem SymbolicInterval.liftSet_above {i : ℕ} {R : Set (Fin i → ℝ)} (θ_l : R → ℝ) :
    (SymbolicInterval.above θ_l).liftSet = sectorAbove R θ_l := by
  rw [SymbolicInterval.liftSet]

@[simp]
theorem SymbolicInterval.liftSet_unbounded {i : ℕ} {R : Set (Fin i → ℝ)} :
    (SymbolicInterval.unbounded (R := R)).liftSet = cylinderSet R := by
  rw [SymbolicInterval.liftSet]

/-! ### Cyclic-transitivity closure of `notApprox` (`alg:modifications` Line 840) -/

/-- The value in `ℙ = OnePoint ℝ` assigned to an element of `Option ι` (`Θ ∪ {∞}`):
`none` represents the point at infinity `∞`, and `some a` represents `Θ a`. -/
def evalOptRoot {i : ℕ} {R : Set (Fin i → ℝ)} {ι : Type*}
    (Θ : ι → R → OnePoint ℝ) : Option ι → R → OnePoint ℝ
  | none => fun _ ↦ ∞
  | some a => Θ a

@[simp]
theorem evalOptRoot_none {i : ℕ} {R : Set (Fin i → ℝ)} {ι : Type*}
    (Θ : ι → R → OnePoint ℝ) (r : R) : evalOptRoot Θ none r = ∞ := by
  rw [evalOptRoot]

@[simp]
theorem evalOptRoot_some {i : ℕ} {R : Set (Fin i → ℝ)} {ι : Type*}
    (Θ : ι → R → OnePoint ℝ) (a : ι) (r : R) : evalOptRoot Θ (some a) r = Θ a r := by
  rw [evalOptRoot]

/-- The symmetric cyclic-transitivity closure of a base relation `rel` on `Θ ∪ {∞}` at a sample
point `s ∈ R`, directly formalizing the "transitivity" closure of `notApprox` in Algorithm 2
(`alg:modifications`, Line 840) powered by Lemma 4.1 (`thm:ordering:pdeltrans`). -/
inductive CyclicTransClosure {i : ℕ} {R : Set (Fin i → ℝ)} {ι : Type*}
    (s : R) (Θ : ι → R → OnePoint ℝ) (rel : Option ι → Option ι → Prop) :
    Option ι → Option ι → Prop
  | base {u v : Option ι} (h : rel u v) : CyclicTransClosure s Θ rel u v
  | symm {u v : Option ι} (h : CyclicTransClosure s Θ rel u v) :
      CyclicTransClosure s Θ rel v u
  | trans4 {u v w₁ w₂ : Option ι}
      (hcyc : CyclicOrder4 (evalOptRoot Θ u s) (evalOptRoot Θ w₁ s)
        (evalOptRoot Θ v s) (evalOptRoot Θ w₂ s))
      (h1 : CyclicTransClosure s Θ rel u w₁)
      (h2 : CyclicTransClosure s Θ rel w₁ v)
      (h3 : CyclicTransClosure s Θ rel v w₂)
      (h4 : CyclicTransClosure s Θ rel w₂ u) :
      CyclicTransClosure s Θ rel u v

/-- Soundness of `CyclicTransClosure`: if `R` is connected, every `Θ a` is continuous, and
every base pair `(u, v)` in `rel` is everywhere disjoint on `R`, then every pair in
`CyclicTransClosure s Θ rel` is everywhere disjoint on `R` (by Lemma 4.1
`thm:ordering:pdeltrans`). -/
theorem CyclicTransClosure.ne_forall {i : ℕ} {R : Set (Fin i → ℝ)} (hR : IsConnected R)
    {ι : Type*} {s : R} {Θ : ι → R → OnePoint ℝ} (hΘ : ∀ a, Continuous (Θ a))
    {rel : Option ι → Option ι → Prop}
    (hrel : ∀ u v, rel u v → ∀ r : R, evalOptRoot Θ u r ≠ evalOptRoot Θ v r)
    {u v : Option ι} (h : CyclicTransClosure s Θ rel u v) :
    ∀ r : R, evalOptRoot Θ u r ≠ evalOptRoot Θ v r := by
  have hcont : ∀ o : Option ι, Continuous (evalOptRoot Θ o) := fun o ↦ by
    cases o with
    | none => exact continuous_const
    | some a => exact hΘ a
  induction h with
  | base hbase => exact hrel _ _ hbase
  | symm _ ih => exact fun r hEq ↦ ih r hEq.symm
  | trans4 hcyc _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact ne_of_cyclicOrder4_sample hR (hcont _) (hcont _) (hcont _) (hcont _)
      hcyc ih1 ih2 ih3 ih4

/-! ### Soundness of Algorithm 1 (`alg:scc`) and Algorithm 2 (`alg:modifications`) -/

/-- **Single-level soundness of Algorithm 1 (`alg:scc`, `main.tex:500-541`)**:
given a connected `d`-dimensional analytic submanifold `R ⊆ ℝⁱ` containing `s_base`, a set
`P_i` of level-`(i+1)` polynomials each having a non-nullifying coefficient `c_p` that is
sign-invariant on `R` with `c_p(s_base) ≠ 0`, `disc_{x_{i+1}}(p) ≠ 0` order-invariant on `R`,
and `ldcf_{x_{i+1}}(p)` sign-invariant on `R`, together with a symbolic interval `I` bounded by
real root functions of polynomials in `P_i` containing `s = (s_base, s_last)` and certified by
a root-ordering relation whose edges correspond to order-invariant nonzero resultants:
1. every `p ∈ P_i` is analytically delineable on `R`,
2. `s ∈ I.liftSet`,
3. `I.liftSet` is a connected analytic submanifold (of dimension `d` or `d + 1`),
4. every `p ∈ P_i` is sign-invariant on `I.liftSet`. -/
theorem alg_scc_step_sound {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) (hR : IsConnected R)
    {s_base : Fin i → ℝ} (hs : s_base ∈ R) (s_last : ℝ)
    {P : Finset (MvPolynomial (Fin (i + 1)) ℝ)}
    (hlevel : ∀ p ∈ P, HasLevel p)
    (hnonnull : ∀ p ∈ P, ∃ j : ℕ, SignInvariantPoly (coeffLast p j) R ∧
      MvPolynomial.eval s_base (coeffLast p j) ≠ 0)
    (hdisc_ne : ∀ p ∈ P, discLast p ≠ 0)
    (hdisc_ord : ∀ p ∈ P, OrderInvariant (discLast p) R)
    (hldcf : ∀ p ∈ P, SignInvariantPoly (ldcfLast p) R)
    (I : SymbolicInterval R)
    (hI_bounds : match I with
      | .sec θ => ∃ p_l ∈ P, IsRealRootFn p_l R θ ∧ s_last = θ ⟨s_base, hs⟩
      | .between θ_l θ_u =>
          ∃ p_l ∈ P, ∃ p_u ∈ P, IsRealRootFn p_l R θ_l ∧ IsRealRootFn p_u R θ_u ∧
            (∀ r : R, θ_l r < θ_u r) ∧ θ_l ⟨s_base, hs⟩ < s_last ∧ s_last < θ_u ⟨s_base, hs⟩
      | .below θ_u => ∃ p_u ∈ P, IsRealRootFn p_u R θ_u ∧ s_last < θ_u ⟨s_base, hs⟩
      | .above θ_l => ∃ p_l ∈ P, IsRealRootFn p_l R θ_l ∧ θ_l ⟨s_base, hs⟩ < s_last
      | .unbounded => True)
    (hI_ord : ∀ p ∈ P, match I with
      | .sec θ_l => ∀ θ : R → ℝ, IsRealRootFn p R θ →
          (∀ r : R, θ r < θ_l r) ∨ (∀ r : R, θ_l r < θ r) ∨ (∀ r : R, θ r = θ_l r)
      | .between θ_l θ_u => ∀ θ : R → ℝ, IsRealRootFn p R θ →
          (∀ r : R, θ r < θ_l r) ∨ (∀ r : R, θ r = θ_l r) ∨
          (∀ r : R, θ_u r < θ r) ∨ (∀ r : R, θ_u r = θ r)
      | .below θ_u => ∀ θ : R → ℝ, IsRealRootFn p R θ →
          (∀ r : R, θ_u r < θ r) ∨ (∀ r : R, θ_u r = θ r)
      | .above θ_l => ∀ θ : R → ℝ, IsRealRootFn p R θ →
          (∀ r : R, θ r < θ_l r) ∨ (∀ r : R, θ r = θ_l r)
      | .unbounded => ∀ θ : R → ℝ, ¬IsRealRootFn p R θ) :
    (∀ p ∈ P, IsAnalyticDelineable d p R) ∧
    Fin.snoc s_base s_last ∈ I.liftSet ∧
    (∃ e, (e = d ∨ e = d + 1) ∧ TauCeti.IsAnalyticSubmanifold e I.liftSet) ∧
    IsConnected I.liftSet ∧
    ∀ p ∈ P, SignInvariantPoly p I.liftSet := by
  have hnull : ∀ p ∈ P, ∀ r ∈ R, ¬IsNullified p r := by
    intro p hp r hr h0
    obtain ⟨j, hcj_sign, hcj_ne⟩ := hnonnull p hp
    have heval0 : MvPolynomial.eval r (coeffLast p j) = 0 := by
      rw [← coeff_fiberPoly, isNullified_iff.mp h0, Polynomial.coeff_zero]
    have hsign := hcj_sign.sign_eq hr hs
    rw [heval0, sign_zero] at hsign
    exact hcj_ne (sign_eq_zero_iff.mp hsign.symm)
  have hadel : ∀ p ∈ P, IsAnalyticDelineable d p R := fun p hp ↦
    (analyticDelineable_and_orderInvariant_sections hS hR (hlevel p hp) (hnull p hp)
      (hdisc_ne p hp) (hdisc_ord p hp) (hldcf p hp)).1
  refine ⟨hadel, ?_, ?_, ?_, ?_⟩
  · cases I with
    | sec θ =>
      obtain ⟨_, _, _, hs_eq⟩ := hI_bounds
      exact mem_sectionGraph.mpr ⟨⟨s_base, hs⟩, by rw [hs_eq]⟩
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, _, _, _, h1, h2⟩ := hI_bounds
      exact mem_sectorBetween.mpr ⟨⟨s_base, hs⟩, s_last, h1, h2, rfl⟩
    | below θ_u =>
      obtain ⟨_, _, _, h1⟩ := hI_bounds
      exact mem_sectorBelow.mpr ⟨⟨s_base, hs⟩, s_last, h1, rfl⟩
    | above θ_l =>
      obtain ⟨_, _, _, h1⟩ := hI_bounds
      exact mem_sectorAbove.mpr ⟨⟨s_base, hs⟩, s_last, h1, rfl⟩
    | unbounded =>
      exact mem_cylinderSet.mpr ⟨⟨s_base, hs⟩, s_last, rfl⟩
  · cases I with
    | sec θ =>
      obtain ⟨p_l, hpl, hθl, _⟩ := hI_bounds
      obtain ⟨_, _, D, hDana⟩ := isAnalyticDelineable_iff.mp (hadel p_l hpl)
      obtain ⟨D', j', hθeq⟩ := isRealRootFn_iff.mp hθl
      have hsub : Subsingleton (RealDelineation p_l R) :=
        RealDelineation.subsingleton_of_nonempty hR.nonempty
      obtain rfl : D' = D := Subsingleton.elim D' D
      obtain ⟨f, hf_ana, hf_eq⟩ := hDana j'
      refine ⟨d, Or.inl rfl, isAnalyticSubmanifold_sectionGraph hS hf_ana ?_⟩
      intro r; rw [hf_eq r, hθeq]
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, hθl, hθu, hlt, _, _⟩ := hI_bounds
      exact ⟨d + 1, Or.inr rfl,
        isAnalyticSubmanifold_sectorBetween hS hθl.continuous hθu.continuous hlt⟩
    | below θ_u =>
      obtain ⟨_, _, hθu, _⟩ := hI_bounds
      exact ⟨d + 1, Or.inr rfl, isAnalyticSubmanifold_sectorBelow hS hθu.continuous⟩
    | above θ_l =>
      obtain ⟨_, _, hθl, _⟩ := hI_bounds
      exact ⟨d + 1, Or.inr rfl, isAnalyticSubmanifold_sectorAbove hS hθl.continuous⟩
    | unbounded =>
      exact ⟨d + 1, Or.inr rfl, isAnalyticSubmanifold_cylinderSet hS⟩
  · cases I with
    | sec θ =>
      obtain ⟨_, _, hθ, _⟩ := hI_bounds
      exact isConnected_sectionGraph hR hθ.continuous
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, hθl, hθu, hlt, _, _⟩ := hI_bounds
      exact isConnected_sectorBetween hR hθl.continuous hθu.continuous hlt
    | below θ_u =>
      obtain ⟨_, _, hθu, _⟩ := hI_bounds
      exact isConnected_sectorBelow hR hθu.continuous
    | above θ_l =>
      obtain ⟨_, _, hθl, _⟩ := hI_bounds
      exact isConnected_sectorAbove hR hθl.continuous
    | unbounded =>
      exact isConnected_cylinderSet hR
  · intro p hp
    cases I with
    | sec θ_l =>
      obtain ⟨_, _, hθl, _⟩ := hI_bounds
      exact signInvariant_sectionGraph_of_delineable hR (hadel p hp).isDelineable hθl (hI_ord p hp)
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, hθl, hθu, hlt, _, _⟩ := hI_bounds
      exact signInvariant_sectorBetween_of_delineable hR (hadel p hp).isDelineable
        hθl hθu hlt (hI_ord p hp)
    | below θ_u =>
      obtain ⟨_, _, hθu, _⟩ := hI_bounds
      exact signInvariant_sectorBelow_of_delineable hR (hadel p hp).isDelineable hθu (hI_ord p hp)
    | above θ_l =>
      obtain ⟨_, _, hθl, _⟩ := hI_bounds
      exact signInvariant_sectorAbove_of_delineable hR (hadel p hp).isDelineable hθl (hI_ord p hp)
    | unbounded =>
      exact signInvariant_cylinderSet_of_delineable hR (hadel p hp).isDelineable (hI_ord p hp)

/-- **Single-level soundness of Algorithm 2 (`alg:modifications`, `main.tex:826-844`)**:
over a **simply connected** `d`-dimensional analytic submanifold `R ⊆ ℝⁱ` containing `s_base`,
if every `p ∈ P` has a non-nullifying coefficient `c_p` sign-invariant on `R` with
`c_p(s_base) ≠ 0` and `disc_{x_{i+1}}(p) ≠ 0` order-invariant on `R` (Lines 833–834, Theorem 3.1
`thm:pdel`), the interval's bounding polynomials have `ldcf` sign-invariant on `R` (Line 836,
Lemma 3.1 `thm:del:pdel`), every `p ∈ P` with no real roots at `s_base` satisfies either
`ldcf_{x_{i+1}}(p)(s_base) ≠ 0` (omitting `ldcf` by Lemma 3.2 `thm:del:pdelopt`) or `ldcf`
sign-invariant on `R` (corrected Line 837), and the projective root ordering conditions of
Theorem 4.1 (`thm:invariant:pdel`) hold (certified via resultants / Theorem 3.2, leading
coefficients / Lemma 3.1, and `CyclicTransClosure` / Lemma 4.1), then:
1. every `p ∈ P` is analytically projectively delineable on `R`,
2. `s ∈ I.liftSet`,
3. `I.liftSet` is again a **simply connected** analytic submanifold of `ℝ^{i+1}`,
4. every `p ∈ P` is sign-invariant on `I.liftSet`. -/
theorem alg_modifications_step_sound {i d : ℕ} {R : Set (Fin i → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d R) [SimplyConnectedSpace R]
    {s_base : Fin i → ℝ} (hs : s_base ∈ R) (s_last : ℝ)
    {P : Finset (MvPolynomial (Fin (i + 1)) ℝ)}
    (hlevel : ∀ p ∈ P, HasLevel p)
    (hnonnull : ∀ p ∈ P, ∃ j : ℕ, SignInvariantPoly (coeffLast p j) R ∧
      MvPolynomial.eval s_base (coeffLast p j) ≠ 0)
    (hdisc_ne : ∀ p ∈ P, discLast p ≠ 0)
    (hdisc_ord : ∀ p ∈ P, OrderInvariant (discLast p) R)
    (I : SymbolicInterval R)
    (hI_bounds : match I with
      | .sec θ => ∃ p_l ∈ P, SignInvariantPoly (ldcfLast p_l) R ∧
          IsRealRootFn p_l R θ ∧ s_last = θ ⟨s_base, hs⟩
      | .between θ_l θ_u =>
          ∃ p_l ∈ P, ∃ p_u ∈ P,
            SignInvariantPoly (ldcfLast p_l) R ∧ SignInvariantPoly (ldcfLast p_u) R ∧
            IsRealRootFn p_l R θ_l ∧ IsRealRootFn p_u R θ_u ∧
            (∀ r : R, θ_l r < θ_u r) ∧ θ_l ⟨s_base, hs⟩ < s_last ∧ s_last < θ_u ⟨s_base, hs⟩
      | .below θ_u => ∃ p_u ∈ P, SignInvariantPoly (ldcfLast p_u) R ∧
          IsRealRootFn p_u R θ_u ∧ s_last < θ_u ⟨s_base, hs⟩
      | .above θ_l => ∃ p_l ∈ P, SignInvariantPoly (ldcfLast p_l) R ∧
          IsRealRootFn p_l R θ_l ∧ θ_l ⟨s_base, hs⟩ < s_last
      | .unbounded => True)
    (hnoroots : ∀ p ∈ P, (∀ t : ℝ, ¬(fiberPoly p s_base).IsRoot t) →
      MvPolynomial.eval s_base (ldcfLast p) = 0 → SignInvariantPoly (ldcfLast p) R)
    (hI_ord : ∀ p ∈ P, (∃ t : ℝ, (fiberPoly p s_base).IsRoot t) → match I with
      | .sec θ_l => ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
          (∀ r : R, θ r ≠ (θ_l r : OnePoint ℝ)) ∨ (∀ r : R, θ r = (θ_l r : OnePoint ℝ))
      | .between θ_l θ_u => ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
          (∀ r : R, θ r = (θ_l r : OnePoint ℝ)) ∨
          (∀ r : R, θ r = (θ_u r : OnePoint ℝ)) ∨
          ((∀ r : R, (θ_l r : OnePoint ℝ) ≠ θ r ∧ θ r ≠ (θ_u r : OnePoint ℝ)) ∧
            CyclicOrder3 (θ_l ⟨s_base, hs⟩ : OnePoint ℝ)
              (θ_u ⟨s_base, hs⟩ : OnePoint ℝ) (θ ⟨s_base, hs⟩))
      | .below θ_u => ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
          (∀ r : R, θ r = (θ_u r : OnePoint ℝ)) ∨
          ((∀ r : R, (∞ : OnePoint ℝ) ≠ θ r ∧ θ r ≠ (θ_u r : OnePoint ℝ)) ∧
            CyclicOrder3 ∞ (θ_u ⟨s_base, hs⟩ : OnePoint ℝ) (θ ⟨s_base, hs⟩))
      | .above θ_l => ∀ θ : R → OnePoint ℝ, IsProjRootFn p R θ →
          (∀ r : R, θ r = (θ_l r : OnePoint ℝ)) ∨
          ((∀ r : R, (θ_l r : OnePoint ℝ) ≠ θ r ∧ θ r ≠ ∞) ∧
            CyclicOrder3 (θ ⟨s_base, hs⟩) (θ_l ⟨s_base, hs⟩ : OnePoint ℝ) ∞)
      | .unbounded => False) :
    (∀ p ∈ P, IsAnalyticProjectivelyDelineable d p R) ∧
    Fin.snoc s_base s_last ∈ I.liftSet ∧
    (∃ e, (e = d ∨ e = d + 1) ∧ TauCeti.IsAnalyticSubmanifold e I.liftSet) ∧
    SimplyConnectedSpace I.liftSet ∧
    ∀ p ∈ P, SignInvariantPoly p I.liftSet := by
  have hR : IsConnected R := isConnected_iff_connectedSpace.mpr inferInstance
  have hnull : ∀ p ∈ P, ∀ r ∈ R, ¬IsNullified p r := by
    intro p hp r hr h0
    obtain ⟨j, hcj_sign, hcj_ne⟩ := hnonnull p hp
    have heval0 : MvPolynomial.eval r (coeffLast p j) = 0 := by
      rw [← coeff_fiberPoly, isNullified_iff.mp h0, Polynomial.coeff_zero]
    have hsign := hcj_sign.sign_eq hr hs
    rw [heval0, sign_zero] at hsign
    exact hcj_ne (sign_eq_zero_iff.mp hsign.symm)
  have hapdel : ∀ p ∈ P, IsAnalyticProjectivelyDelineable d p R := fun p hp ↦
    (analyticProjectivelyDelineable_and_orderInvariant_sections hS (hnull p hp)
      (hdisc_ne p hp) (hdisc_ord p hp)).1
  have hdel_of_ldcf (p : MvPolynomial (Fin (i + 1)) ℝ) (hp : p ∈ P)
      (hld : SignInvariantPoly (ldcfLast p) R) : IsAnalyticDelineable d p R :=
    (analyticDelineable_and_orderInvariant_sections hS hR (hlevel p hp) (hnull p hp)
      (hdisc_ne p hp) (hdisc_ord p hp) hld).1
  refine ⟨hapdel, ?_, ?_, ?_, ?_⟩
  · cases I with
    | sec θ =>
      obtain ⟨_, _, _, _, hs_eq⟩ := hI_bounds
      exact mem_sectionGraph.mpr ⟨⟨s_base, hs⟩, by rw [hs_eq]⟩
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2⟩ := hI_bounds
      exact mem_sectorBetween.mpr ⟨⟨s_base, hs⟩, s_last, h1, h2, rfl⟩
    | below θ_u =>
      obtain ⟨_, _, _, _, h1⟩ := hI_bounds
      exact mem_sectorBelow.mpr ⟨⟨s_base, hs⟩, s_last, h1, rfl⟩
    | above θ_l =>
      obtain ⟨_, _, _, _, h1⟩ := hI_bounds
      exact mem_sectorAbove.mpr ⟨⟨s_base, hs⟩, s_last, h1, rfl⟩
    | unbounded =>
      exact mem_cylinderSet.mpr ⟨⟨s_base, hs⟩, s_last, rfl⟩
  · cases I with
    | sec θ =>
      obtain ⟨p_l, hpl, hld, hθl, _⟩ := hI_bounds
      obtain ⟨_, _, D, hDana⟩ := isAnalyticDelineable_iff.mp (hdel_of_ldcf p_l hpl hld)
      obtain ⟨D', j', hθeq⟩ := isRealRootFn_iff.mp hθl
      have hsub : Subsingleton (RealDelineation p_l R) :=
        RealDelineation.subsingleton_of_nonempty hR.nonempty
      obtain rfl : D' = D := Subsingleton.elim D' D
      obtain ⟨f, hf_ana, hf_eq⟩ := hDana j'
      refine ⟨d, Or.inl rfl, isAnalyticSubmanifold_sectionGraph hS hf_ana ?_⟩
      intro r; rw [hf_eq r, hθeq]
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, _, _, hθl, hθu, hlt, _, _⟩ := hI_bounds
      exact ⟨d + 1, Or.inr rfl,
        isAnalyticSubmanifold_sectorBetween hS hθl.continuous hθu.continuous hlt⟩
    | below θ_u =>
      obtain ⟨_, _, _, hθu, _⟩ := hI_bounds
      exact ⟨d + 1, Or.inr rfl, isAnalyticSubmanifold_sectorBelow hS hθu.continuous⟩
    | above θ_l =>
      obtain ⟨_, _, _, hθl, _⟩ := hI_bounds
      exact ⟨d + 1, Or.inr rfl, isAnalyticSubmanifold_sectorAbove hS hθl.continuous⟩
    | unbounded =>
      exact ⟨d + 1, Or.inr rfl, isAnalyticSubmanifold_cylinderSet hS⟩
  · cases I with
    | sec θ =>
      obtain ⟨_, _, _, hθ, _⟩ := hI_bounds
      exact simplyConnectedSpace_sectionGraph hθ.continuous
    | between θ_l θ_u =>
      obtain ⟨_, _, _, _, _, _, hθl, hθu, hlt, _, _⟩ := hI_bounds
      exact simplyConnectedSpace_sectorBetween hθl.continuous hθu.continuous hlt
    | below θ_u =>
      obtain ⟨_, _, _, hθu, _⟩ := hI_bounds
      exact simplyConnectedSpace_sectorBelow hθu.continuous
    | above θ_l =>
      obtain ⟨_, _, _, hθl, _⟩ := hI_bounds
      exact simplyConnectedSpace_sectorAbove hθl.continuous
    | unbounded =>
      exact simplyConnectedSpace_cylinderSet
  · intro p hp
    by_cases hhas : ∃ t : ℝ, (fiberPoly p s_base).IsRoot t
    · -- `p` has at least one real root at `s_base`: apply Theorem 4.1 (`thm:invariant:pdel`).
      cases I with
      | sec θ_l =>
        obtain ⟨_, _, _, hθl, _⟩ := hI_bounds
        exact signInvariant_sectionGraph_of_projectivelyDelineable hR
          (hapdel p hp).isProjectivelyDelineable hθl (hI_ord p hp hhas)
      | between θ_l θ_u =>
        obtain ⟨_, _, _, _, _, _, hθl, hθu, hlt, _, _⟩ := hI_bounds
        exact signInvariant_sectorBetween_of_projectivelyDelineable hR ⟨s_base, hs⟩
          (hapdel p hp).isProjectivelyDelineable hθl hθu hlt (hI_ord p hp hhas)
      | below θ_u =>
        obtain ⟨_, _, _, hθu, _⟩ := hI_bounds
        exact signInvariant_sectorBelow_of_projectivelyDelineable hR ⟨s_base, hs⟩
          (hapdel p hp).isProjectivelyDelineable hθu (hI_ord p hp hhas)
      | above θ_l =>
        obtain ⟨_, _, _, hθl, _⟩ := hI_bounds
        exact signInvariant_sectorAbove_of_projectivelyDelineable hR ⟨s_base, hs⟩
          (hapdel p hp).isProjectivelyDelineable hθl (hI_ord p hp hhas)
      | unbounded =>
        exact absurd (hI_ord p hp hhas) id
    · -- `p` has NO real roots at `s_base`: delineable with `0` real roots, hence sign-invariant
      -- on the entire cylinder `R × ℝ`, and thus on `I.liftSet ⊆ R × ℝ`!
      push Not at hhas
      have hdel_p : IsDelineable p R := by
        by_cases hld0 : MvPolynomial.eval s_base (ldcfLast p) = 0
        · exact isDelineable_of_projectivelyDelineable_of_signInvariant_ldcf hR
            (hapdel p hp).isProjectivelyDelineable (hnoroots p hp hhas hld0)
        · exact isDelineable_of_projectivelyDelineable_of_no_realRoots hs
            (hapdel p hp).isProjectivelyDelineable hld0 hhas
      have hno_root : ∀ θ : R → ℝ, ¬IsRealRootFn p R θ := by
        intro θ hθ
        obtain ⟨D, j, rfl⟩ := isRealRootFn_iff.mp hθ
        exact hhas (D.root j ⟨s_base, hs⟩) ((D.isRoot_iff ⟨s_base, hs⟩ _).mpr ⟨j, rfl⟩)
      have hcyl : SignInvariantPoly p (cylinderSet R) :=
        signInvariant_cylinderSet_of_delineable hR hdel_p hno_root
      have hsub : I.liftSet ⊆ cylinderSet R := by
        intro x hx
        cases I with
        | sec θ =>
          rcases mem_sectionGraph.mp hx with ⟨r, rfl⟩
          exact mem_cylinderSet.mpr ⟨r, θ r, rfl⟩
        | between θ_l θ_u =>
          rcases mem_sectorBetween.mp hx with ⟨r, y, _, _, rfl⟩
          exact mem_cylinderSet.mpr ⟨r, y, rfl⟩
        | below θ_u =>
          rcases mem_sectorBelow.mp hx with ⟨r, y, _, rfl⟩
          exact mem_cylinderSet.mpr ⟨r, y, rfl⟩
        | above θ_l =>
          rcases mem_sectorAbove.mp hx with ⟨r, y, _, rfl⟩
          exact mem_cylinderSet.mpr ⟨r, y, rfl⟩
        | unbounded => exact hx
      exact hcyl.mono hsub

/-! ### Compiling counterexample witness for Algorithm 2 Line 837 (`main.tex:837`) -/

private theorem fin2_snoc_zero (r : Fin 1 → ℝ) (y : ℝ) : (Fin.snoc r y : Fin 2 → ℝ) 0 = r 0 := by
  change (Fin.snoc r y : Fin 2 → ℝ) (Fin.castSucc 0) = r 0
  simp

private theorem fin2_snoc_one (r : Fin 1 → ℝ) (y : ℝ) : (Fin.snoc r y : Fin 2 → ℝ) 1 = y := by
  change (Fin.snoc r y : Fin 2 → ℝ) (Fin.last 1) = y
  exact Fin.snoc_last (α := fun _ ↦ ℝ) y r

private theorem finSuccEquiv'_last1_X0 :
    (MvPolynomial.finSuccEquiv' ℝ (Fin.last 1)) (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) :=
  MvPolynomial.finSuccEquiv'_X_succAbove (R := ℝ) (Fin.last 1) 0

private theorem finSuccEquiv'_last1_X1 :
    (MvPolynomial.finSuccEquiv' ℝ (Fin.last 1)) (MvPolynomial.X 1) = Polynomial.X :=
  MvPolynomial.finSuccEquiv'_X_self (R := ℝ) (Fin.last 1)

private theorem natDegree_C_mul_X_add_C_eq_one {A : Type*} [CommRing A] [IsDomain A]
    {a b : A} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have hlt : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]; exact zero_lt_one
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]

/-- Compiling witness for the pseudocode condition at Algorithm 2 Line 837 (`main.tex:837`):
for `p(x₁, x₂) = x₁ x₂ - 1` on `R = ℝ` at sample `s = (0, 0)`:
* `p` has level `2`, is nowhere nullified on `ℝ`, and has constant `disc_{x₂}(p) = 1 ≠ 0`
  (hence is analytically projectively delineable on `ℝ`),
* `p(0, x₂) = -1` has no real roots,
* `ldcf_{x₂}(p) = x₁` is nonzero as a polynomial, yet vanishes at `s₁ = 0`,
* omitting `ldcf_{x₂}(p)` leaves `p` **not** sign-invariant on `ℝ × ℝ` (`p(0, 0) = -1 < 0`
  while `p(1, 2) = 1 > 0`).
Hence Line 837 must add `ldcf_{x_i}(p)` precisely when `ldcf_{x_i}(p)(s_{[i-1]}) = 0` (the
negation of the hypothesis of Lemma 3.2 `thm:del:pdelopt`). -/
theorem alg_modifications_line837_counterexample :
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    HasLevel p ∧
    (∀ r : Fin 1 → ℝ, ¬IsNullified p r) ∧
    discLast p = 1 ∧
    IsAnalyticProjectivelyDelineable 1 p Set.univ ∧
    (∀ t : ℝ, ¬(fiberPoly p (0 : Fin 1 → ℝ)).IsRoot t) ∧
    ldcfLast p ≠ 0 ∧
    MvPolynomial.eval (0 : Fin 1 → ℝ) (ldcfLast p) = 0 ∧
    ¬SignInvariantPoly p (cylinderSet (Set.univ : Set (Fin 1 → ℝ))) := by
  intro p
  have hp_to : toLastVarPoly p = Polynomial.C (MvPolynomial.X 0) * Polynomial.X - 1 := by
    rw [toLastVarPoly_eq]
    simp only [p, map_sub, map_mul, map_one, finSuccEquiv'_last1_X0, finSuccEquiv'_last1_X1]
  have hdeg : degLast p = 1 := by
    rw [degLast_eq, hp_to]
    have hX0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hrew : Polynomial.C (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) *
        Polynomial.X - 1 =
        Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (-1) := by
      simp [sub_eq_add_neg]
    rw [hrew]
    exact natDegree_C_mul_X_add_C_eq_one hX0
  have hldcf : ldcfLast p = MvPolynomial.X 0 := by
    rw [ldcfLast_eq, Polynomial.leadingCoeff, ← degLast_eq, hdeg, hp_to]
    simp [Polynomial.coeff_one]
  have hdisc : discLast p = 1 := by
    rw [discLast_eq]
    have hne : toLastVarPoly p ≠ 0 := by
      intro h; rw [degLast_eq, h, Polynomial.natDegree_zero] at hdeg; omega
    have hdeg' : (toLastVarPoly p).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree hne, ← degLast_eq, hdeg]
      rfl
    exact Polynomial.discr_of_degree_eq_one hdeg'
  have hnull : ∀ r : Fin 1 → ℝ, ¬IsNullified p r := by
    intro r h0
    have hev : (fiberPoly p r).eval 0 = 0 := by rw [isNullified_iff.mp h0, Polynomial.eval_zero]
    rw [eval_fiberPoly] at hev
    simp [p, fin2_snoc_one] at hev
  have hS : TauCeti.IsAnalyticSubmanifold 1 (Set.univ : Set (Fin 1 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hsc : SimplyConnectedSpace (Set.univ : Set (Fin 1 → ℝ)) := by
    let _ : ContractibleSpace (Set.univ : Set (Fin 1 → ℝ)) :=
      convex_univ.contractibleSpace Set.univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hapdel : IsAnalyticProjectivelyDelineable 1 p Set.univ :=
    (analyticProjectivelyDelineable_and_orderInvariant_sections hS
      (fun r _ ↦ hnull r) (by rw [hdisc]; exact one_ne_zero)
      (orderInvariant_iff.mpr fun r _ r' _ ↦ by rw [hdisc, MvPolynomial.orderAt_one,
        MvPolynomial.orderAt_one])).1
  refine ⟨hasLevel_iff.mpr (by omega), hnull, hdisc, hapdel, ?_, ?_, ?_, ?_⟩
  · intro t hroot
    rw [Polynomial.IsRoot.def, eval_fiberPoly] at hroot
    simp [p, fin2_snoc_one] at hroot
  · rw [hldcf]; exact MvPolynomial.X_ne_zero 0
  · rw [hldcf]; simp
  · intro hsign
    have h1 : (![0, 0] : Fin 2 → ℝ) ∈ cylinderSet (Set.univ : Set (Fin 1 → ℝ)) :=
      mem_cylinderSet.mpr ⟨⟨![0], trivial⟩, 0, by ext k; fin_cases k <;> rfl⟩
    have h2 : (![1, 2] : Fin 2 → ℝ) ∈ cylinderSet (Set.univ : Set (Fin 1 → ℝ)) :=
      mem_cylinderSet.mpr ⟨⟨![1], trivial⟩, 2, by ext k; fin_cases k <;> rfl⟩
    have h := hsign.sign_eq h1 h2
    have hev1 : MvPolynomial.eval (![0, 0] : Fin 2 → ℝ) p = -1 := by simp [p]
    have hev2 : MvPolynomial.eval (![1, 2] : Fin 2 → ℝ) p = 1 := by simp [p]; norm_num
    rw [hev1, hev2] at h
    norm_num at h

/-! ### Worked Paper Examples & Joint Non-Vacuity Witnesses -/

/-- **Figure 3 (`fig:pdel:pdel`, `main.tex:655`)**:
`p(x₁, x₂) = (x₁ x₂ - 1)((x₁ - 1) x₂ - 1)` has level `2`, is nowhere nullified on `ℝ`, has
constant discriminant `disc_{x₂}(p) = 1 ≠ 0`, and is therefore analytically projectively
delineable on all of `ℝ` by Theorem 3.1 (`thm:pdel`), even though its leading coefficient
`x₁ (x₁ - 1)` vanishes at both `x₁ = 0` and `x₁ = 1` (where its two projective root functions
cross `∞`). -/
theorem fig3_projectivelyDelineable_on_univ :
    let p : MvPolynomial (Fin 2) ℝ :=
      (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) *
        ((MvPolynomial.X 0 - 1) * MvPolynomial.X 1 - 1)
    HasLevel p ∧
    (∀ r : Fin 1 → ℝ, ¬IsNullified p r) ∧
    discLast p = 1 ∧
    IsAnalyticProjectivelyDelineable 1 p Set.univ ∧
    ¬IsDelineable p Set.univ := by
  intro p
  have hp_to : toLastVarPoly p =
      Polynomial.C (MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)) * Polynomial.X ^ 2 +
      Polynomial.C (-(2 * MvPolynomial.X 0 - 1)) * Polynomial.X + 1 := by
    rw [toLastVarPoly_eq]
    simp only [p, map_mul, map_sub, map_one, finSuccEquiv'_last1_X0, finSuccEquiv'_last1_X1]
    simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_ofNat,
      Polynomial.C_1]
    ring
  have hlead_ne : (MvPolynomial.X (0 : Fin 1) * (MvPolynomial.X 0 - 1) :
      MvPolynomial (Fin 1) ℝ) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![2] : Fin 1 → ℝ)) h0
    simp at hev
    norm_num at hev
  have hdeg : degLast p = 2 := by
    rw [degLast_eq, hp_to]
    have h2 : (Polynomial.C (MvPolynomial.X (0 : Fin 1) * (MvPolynomial.X 0 - 1) :
        MvPolynomial (Fin 1) ℝ) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hlead_ne, Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C (-(2 * MvPolynomial.X (0 : Fin 1) - 1) :
        MvPolynomial (Fin 1) ℝ) * Polynomial.X + 1).natDegree < 2 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      rw [Polynomial.natDegree_one]
      have : (Polynomial.C (-(2 * MvPolynomial.X (0 : Fin 1) - 1) :
          MvPolynomial (Fin 1) ℝ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      omega
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  have hdisc : discLast p = 1 := by
    rw [discLast_eq]
    have hne : toLastVarPoly p ≠ 0 := by
      intro h; rw [degLast_eq, h, Polynomial.natDegree_zero] at hdeg; omega
    have hdeg_eq : (toLastVarPoly p).degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hne, ← degLast_eq, hdeg]
      rfl
    rw [Polynomial.discr_of_degree_eq_two hdeg_eq, hp_to]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one, Nat.reduceEqDiff, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
    ring
  have hnull : ∀ r : Fin 1 → ℝ, ¬IsNullified p r := by
    intro r h0
    have hev : (fiberPoly p r).eval 0 = 0 := by rw [isNullified_iff.mp h0, Polynomial.eval_zero]
    rw [eval_fiberPoly] at hev
    simp [p, fin2_snoc_one] at hev
  have hS : TauCeti.IsAnalyticSubmanifold 1 (Set.univ : Set (Fin 1 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hsc : SimplyConnectedSpace (Set.univ : Set (Fin 1 → ℝ)) := by
    let _ : ContractibleSpace (Set.univ : Set (Fin 1 → ℝ)) :=
      convex_univ.contractibleSpace Set.univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hapdel : IsAnalyticProjectivelyDelineable 1 p Set.univ :=
    (analyticProjectivelyDelineable_and_orderInvariant_sections hS
      (fun r _ ↦ hnull r) (by rw [hdisc]; exact one_ne_zero)
      (orderInvariant_iff.mpr fun r _ r' _ ↦ by rw [hdisc, MvPolynomial.orderAt_one,
        MvPolynomial.orderAt_one])).1
  refine ⟨hasLevel_iff.mpr (by omega), hnull, hdisc, hapdel, ?_⟩
  -- `p` is NOT classically delineable on `ℝ`: at `x₁ = 2` it has 2 real roots (`1/2` and `1`),
  -- while at `x₁ = 0` it has only 1 real root (`-1`).
  intro hdel
  obtain ⟨D⟩ := isDelineable_iff.mp hdel
  have hroot_half : (fiberPoly p (![2] : Fin 1 → ℝ)).IsRoot (1 / 2) := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]
    simp [p]
  have hroot_one : (fiberPoly p (![2] : Fin 1 → ℝ)).IsRoot 1 := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]
    simp [p]
    norm_num
  obtain ⟨j₁, hj₁⟩ := (D.isRoot_iff ⟨![2], trivial⟩ (1 / 2)).mp hroot_half
  obtain ⟨j₂, hj₂⟩ := (D.isRoot_iff ⟨![2], trivial⟩ 1).mp hroot_one
  have hjne : j₁ ≠ j₂ := by
    intro heq
    rw [heq, hj₂] at hj₁
    norm_num at hj₁
  have hr1 : (fiberPoly p (![0] : Fin 1 → ℝ)).IsRoot (D.root j₁ ⟨![0], trivial⟩) :=
    (D.isRoot_iff ⟨![0], trivial⟩ _).mpr ⟨j₁, rfl⟩
  have hr2 : (fiberPoly p (![0] : Fin 1 → ℝ)).IsRoot (D.root j₂ ⟨![0], trivial⟩) :=
    (D.isRoot_iff ⟨![0], trivial⟩ _).mpr ⟨j₂, rfl⟩
  rw [Polynomial.IsRoot.def, eval_fiberPoly] at hr1 hr2
  simp only [p, map_mul, map_sub, map_one, MvPolynomial.eval_X, fin2_snoc_zero, fin2_snoc_one,
    Matrix.cons_val_zero] at hr1 hr2
  have hval1 : D.root j₁ ⟨![0], trivial⟩ = -1 := by linarith
  have hval2 : D.root j₂ ⟨![0], trivial⟩ = -1 := by linarith
  exact hjne ((D.strictMono_root ⟨![0], trivial⟩).injective (hval1.trans hval2.symm))

/-- **Example `ex:scc` & Section 4 enlarged cell (`main.tex:594-600, 720-725`)**:
for `p₂ = x₁² + x₂² - 1`, `p₃ = (1/2) x₁ - 1/2 - x₂`, and `p₄ = -x₁ x₂ - 3/4` on the enlarged
base interval `R = (-3/5, 1) ⊆ ℝ¹` (which contains `0`, where `ldcf_{x₂}(p₄) = -x₁` changes
sign) with sample `s = (1/4, -7/10)`:
* `p₂` and `p₃` are analytically delineable on `R` (Theorem 2.1),
* `p₄` is analytically projectively delineable on `R` (Theorem 3.1), NOT classically
  delineable on `R`,
* `res_{x₂}(p₂, p₃) ≠ 0`, `res_{x₂}(p₂, p₄) ≠ 0`, and `res_{x₂}(p₃, p₄) ≠ 0` are all
  order-invariant (in fact nonvanishing) on `R`,
* the lower circle branch `θ_l` of `p₂` and line `θ_u` of `p₃` satisfy `θ_l < θ_u` on `R`
  (Theorem 2.2) and contain `s = (1/4, -7/10)`,
* every projective root of `p₄` avoids `θ_l` and `θ_u` on `R` (Theorem 3.2),
* therefore `p₄` is sign-invariant on the enlarged sector `R × (θ_l, θ_u)` crossing `x₁ = 0`
  (Theorem 4.1 `thm:invariant:pdel`), without including `ldcf_{x₂}(p₄)` in the projection! -/
theorem example_scc_enlarged_cell_signInvariant :
    let R : Set (Fin 1 → ℝ) := {r | -3 / 5 < r 0 ∧ r 0 < 1}
    let p₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    let p₃ : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 - MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X 1
    let p₄ : MvPolynomial (Fin 2) ℝ :=
      -(MvPolynomial.X 0 * MvPolynomial.X 1) - MvPolynomial.C (3 / 4 : ℝ)
    let s : Fin 2 → ℝ := ![1 / 4, -7 / 10]
    TauCeti.IsAnalyticSubmanifold 1 R ∧
    SimplyConnectedSpace R ∧
    IsAnalyticDelineable 1 p₂ R ∧
    IsAnalyticDelineable 1 p₃ R ∧
    IsAnalyticProjectivelyDelineable 1 p₄ R ∧
    ¬IsDelineable p₄ R ∧
    ∃ (θ_l θ_u : R → ℝ),
      IsRealRootFn p₂ R θ_l ∧ IsRealRootFn p₃ R θ_u ∧
      (∀ r : R, θ_l r < θ_u r) ∧
      s ∈ sectorBetween R θ_l θ_u ∧
      SignInvariantPoly p₂ (sectorBetween R θ_l θ_u) ∧
      SignInvariantPoly p₃ (sectorBetween R θ_l θ_u) ∧
      SignInvariantPoly p₄ (sectorBetween R θ_l θ_u) := by
  intro R p₂ p₃ p₄ s
  -- Geometry of `R = (-3/5, 1)`: open, convex, nonempty, hence simply connected analytic manifold.
  have hRo : IsOpen R :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  have hs0 : (![1 / 4] : Fin 1 → ℝ) ∈ R := by
    refine ⟨by norm_num, by norm_num⟩
  have h0R : (![0] : Fin 1 → ℝ) ∈ R := by
    refine ⟨by norm_num, by norm_num⟩
  have hRconv : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    constructor <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1; linarith [hy.1]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.1, hy.1, hb, hab]
    · by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        subst ha0; subst hb1; linarith [hy.2]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hx.2, hy.2, hb, hab]
  have hS : TauCeti.IsAnalyticSubmanifold 1 R := hRo.isAnalyticSubmanifold ⟨![1 / 4], hs0⟩
  have hsc : SimplyConnectedSpace R := by
    let _ : ContractibleSpace R := hRconv.contractibleSpace ⟨![1 / 4], hs0⟩
    exact SimplyConnectedSpace.ofContractible _
  have hRconn : IsConnected R := isConnected_iff_connectedSpace.mpr inferInstance
  -- Helper lemma for `finSuccEquiv' ℝ (Fin.last 1)` on constants.
  have hC (c : ℝ) : (MvPolynomial.finSuccEquiv' ℝ (Fin.last 1)) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := by
    rw [MvPolynomial.finSuccEquiv'_C]
  -- Explicit univariate forms, degrees, leading coefficients, discriminants.
  have hp₂_to : toLastVarPoly p₂ =
      Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0 ^ 2 - 1) := by
    rw [toLastVarPoly_eq]
    simp only [p₂, map_sub, map_add, map_pow, map_one,
      finSuccEquiv'_last1_X0, finSuccEquiv'_last1_X1]
    ring
  have hp₃_to : toLastVarPoly p₃ =
      Polynomial.C (-1 : MvPolynomial (Fin 1) ℝ) * Polynomial.X +
      Polynomial.C
        (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 - MvPolynomial.C (1 / 2 : ℝ)) := by
    rw [toLastVarPoly_eq]
    simp only [p₃, map_sub, map_mul, finSuccEquiv'_last1_X0, finSuccEquiv'_last1_X1, hC]
    simp only [map_neg, map_one]
    ring
  have hp₄_to : toLastVarPoly p₄ =
      Polynomial.C (-MvPolynomial.X 0) * Polynomial.X +
      Polynomial.C (-MvPolynomial.C (3 / 4 : ℝ)) := by
    rw [toLastVarPoly_eq]
    simp only [p₄, map_sub, map_neg, map_mul, finSuccEquiv'_last1_X0, finSuccEquiv'_last1_X1, hC]
    ring
  have hdeg₂ : degLast p₂ = 2 := by
    rw [degLast_eq, hp₂_to]
    have hlt : (Polynomial.C (MvPolynomial.X (0 : Fin 1) ^ 2 - 1 :
        MvPolynomial (Fin 1) ℝ)).natDegree <
        (Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 1) ℝ)).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      exact zero_lt_two
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hdeg₃ : degLast p₃ = 1 := by
    rw [degLast_eq, hp₃_to]
    exact natDegree_C_mul_X_add_C_eq_one (by norm_num)
  have hdeg₄ : degLast p₄ = 1 := by
    rw [degLast_eq, hp₄_to]
    exact natDegree_C_mul_X_add_C_eq_one (neg_ne_zero.mpr (MvPolynomial.X_ne_zero 0))
  have hld₂ : ldcfLast p₂ = 1 := by
    rw [ldcfLast_eq, Polynomial.leadingCoeff, ← degLast_eq, hdeg₂, hp₂_to]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero]
  have hld₃ : ldcfLast p₃ = -1 := by
    rw [ldcfLast_eq, Polynomial.leadingCoeff, ← degLast_eq, hdeg₃, hp₃_to]
    simp
  have hdisc₂ : discLast p₂ = -4 * (MvPolynomial.X 0 ^ 2 - 1) := by
    rw [discLast_eq]
    have hne : toLastVarPoly p₂ ≠ 0 := by
      intro h; rw [degLast_eq, h, Polynomial.natDegree_zero] at hdeg₂; omega
    have hdeg_eq : (toLastVarPoly p₂).degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hne, ← degLast_eq, hdeg₂]
      rfl
    rw [Polynomial.discr_of_degree_eq_two hdeg_eq, hp₂_to]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    ring
  have hdisc₃ : discLast p₃ = 1 := by
    rw [discLast_eq]
    have hne : toLastVarPoly p₃ ≠ 0 := by
      intro h; rw [degLast_eq, h, Polynomial.natDegree_zero] at hdeg₃; omega
    have hdeg_eq : (toLastVarPoly p₃).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree hne, ← degLast_eq, hdeg₃]
      rfl
    exact Polynomial.discr_of_degree_eq_one hdeg_eq
  have hdisc₄ : discLast p₄ = 1 := by
    rw [discLast_eq]
    have hne : toLastVarPoly p₄ ≠ 0 := by
      intro h; rw [degLast_eq, h, Polynomial.natDegree_zero] at hdeg₄; omega
    have hdeg_eq : (toLastVarPoly p₄).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree hne, ← degLast_eq, hdeg₄]
      rfl
    exact Polynomial.discr_of_degree_eq_one hdeg_eq
  -- Non-nullification on `R`.
  have hnull₂ : ∀ r ∈ R, ¬IsNullified p₂ r := fun r _ h0 ↦ by
    have h := coeff_degLast_fiberPoly p₂ r
    rw [isNullified_iff.mp h0, Polynomial.coeff_zero, hld₂, map_one] at h
    exact one_ne_zero h.symm
  have hnull₃ : ∀ r ∈ R, ¬IsNullified p₃ r := fun r _ h0 ↦ by
    have h := coeff_degLast_fiberPoly p₃ r
    rw [isNullified_iff.mp h0, Polynomial.coeff_zero, hld₃, map_neg, map_one] at h
    norm_num at h
  have hnull₄ : ∀ r ∈ R, ¬IsNullified p₄ r := fun r _ h0 ↦ by
    have hev : (fiberPoly p₄ r).eval 0 = 0 := by rw [isNullified_iff.mp h0, Polynomial.eval_zero]
    rw [eval_fiberPoly] at hev
    simp [p₄, fin2_snoc_one] at hev
  -- Order invariance of discriminants on `R`.
  have hord_of_ne_zero (Q : MvPolynomial (Fin 1) ℝ) (hQ : ∀ r ∈ R, MvPolynomial.eval r Q ≠ 0) :
      OrderInvariant Q R :=
    orderInvariant_iff.mpr fun r hr r' hr' ↦ by
      rw [MvPolynomial.orderAt_eq_zero_iff.mpr (hQ r hr),
        MvPolynomial.orderAt_eq_zero_iff.mpr (hQ r' hr')]
  have hdisc₂_ne_R : ∀ r ∈ R, MvPolynomial.eval r (discLast p₂) ≠ 0 := fun r hr ↦ by
    rw [hdisc₂]
    simp only [map_mul, map_neg, map_ofNat, map_sub, map_pow, map_one, MvPolynomial.eval_X]
    nlinarith [hr.1, hr.2]
  have hdisc₂_ne : discLast p₂ ≠ 0 := fun h ↦ hdisc₂_ne_R ![1 / 4] hs0 (by rw [h, map_zero])
  -- Apply Theorem 2.1 (`thm:delineable`) to `p₂, p₃` and Theorem 3.1 (`thm:pdel`) to `p₄`.
  have hdel₂ : IsAnalyticDelineable 1 p₂ R :=
    (analyticDelineable_and_orderInvariant_sections hS hRconn (hasLevel_iff.mpr (by omega)) hnull₂
      hdisc₂_ne (hord_of_ne_zero _ hdisc₂_ne_R)
      (signInvariantPoly_iff.mpr (by
        rw [hld₂]; simp [TauCeti.signInvariant_const]))).1
  have hdel₃ : IsAnalyticDelineable 1 p₃ R :=
    (analyticDelineable_and_orderInvariant_sections hS hRconn (hasLevel_iff.mpr (by omega)) hnull₃
      (by rw [hdisc₃]; exact one_ne_zero)
      (hord_of_ne_zero _ fun r _ ↦ by rw [hdisc₃, map_one]; exact one_ne_zero)
      (signInvariantPoly_iff.mpr (by
        rw [hld₃]; simp [TauCeti.signInvariant_const]))).1
  have hpdel₄ : IsAnalyticProjectivelyDelineable 1 p₄ R :=
    (analyticProjectivelyDelineable_and_orderInvariant_sections hS
      hnull₄ (by rw [hdisc₄]; exact one_ne_zero)
      (hord_of_ne_zero _ fun r _ ↦ by rw [hdisc₄, map_one]; exact one_ne_zero)).1
  -- `p₄` is NOT classically delineable on `R`: at `1/4 ∈ R` it has root `-3`, at `0 ∈ R` none.
  have hnot_del₄ : ¬IsDelineable p₄ R := by
    intro hdel
    obtain ⟨D⟩ := isDelineable_iff.mp hdel
    have hroot : (fiberPoly p₄ ![1 / 4]).IsRoot (-3) := by
      rw [Polynomial.IsRoot.def, eval_fiberPoly]
      simp [p₄]
      norm_num
    obtain ⟨j, _⟩ := (D.isRoot_iff ⟨![1 / 4], hs0⟩ (-3)).mp hroot
    have h0root := (D.isRoot_iff ⟨![0], h0R⟩ (D.root j ⟨![0], h0R⟩)).mpr ⟨j, rfl⟩
    rw [Polynomial.IsRoot.def, eval_fiberPoly] at h0root
    simp [p₄] at h0root
  -- Explicit real root functions `θ_l(r) = -√(1 - r₀²)` of `p₂` and `θ_u(r) = (r₀ - 1)/2` of `p₃`.
  let θ_l : R → ℝ := fun r ↦ -Real.sqrt (1 - r.1 0 ^ 2)
  let θ_u : R → ℝ := fun r ↦ (r.1 0 - 1) / 2
  have hθ_lt : ∀ r : R, θ_l r < θ_u r := by
    intro r
    have hpos : 0 < 1 - r.1 0 ^ 2 := by nlinarith [r.2.1, r.2.2]
    have hsq_gt : ((1 - r.1 0) / 2) ^ 2 < 1 - r.1 0 ^ 2 := by
      nlinarith [r.2.1, r.2.2]
    have hnonneg : 0 ≤ (1 - r.1 0) / 2 := by linarith [r.2.2]
    have hsqrt_gt : (1 - r.1 0) / 2 < Real.sqrt (1 - r.1 0 ^ 2) := by
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
    dsimp only [θ_l, θ_u]
    linarith
  -- Certify `θ_l` is a real root function of `p₂` on `R`, and `θ_u` of `p₃` on `R`.
  obtain ⟨D₂⟩ := isDelineable_iff.mp hdel₂.isDelineable
  obtain ⟨D₃⟩ := isDelineable_iff.mp hdel₃.isDelineable
  have hθl_root (r : R) : (fiberPoly p₂ r.1).IsRoot (θ_l r) := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]
    simp only [p₂, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X,
      fin2_snoc_zero, fin2_snoc_one, θ_l, neg_sq]
    rw [Real.sq_sqrt (by nlinarith [r.2.1, r.2.2] : 0 ≤ 1 - r.1 0 ^ 2)]
    ring
  have hθu_root (r : R) : (fiberPoly p₃ r.1).IsRoot (θ_u r) := by
    rw [Polynomial.IsRoot.def, eval_fiberPoly]
    simp only [p₃, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      fin2_snoc_zero, fin2_snoc_one, θ_u]
    ring
  have hθl_fn : IsRealRootFn p₂ R θ_l := by
    obtain ⟨j, hj⟩ := (D₂.isRoot_iff ⟨![1 / 4], hs0⟩ (θ_l ⟨![1 / 4], hs0⟩)).mp (hθl_root _)
    have hθl_cont : Continuous θ_l :=
      (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_apply 0).comp continuous_subtype_val).pow 2))).neg
    -- At every `r ∈ R`, `fiberPoly p₂ r` has roots `± √(1 - r₀²)` with `θ_l r < √(1 - r₀²)`,
    -- so `D₂.root j` stays equal to `θ_l` on connected `R`.
    have heq : D₂.root j = θ_l := by
      let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hRconn
      set E : Set R := {r | D₂.root j r = θ_l r}
      have hEc : IsClosed E := isClosed_eq (D₂.continuous_root j) hθl_cont
      have hEo : IsOpen E := by
        have hcompl : Eᶜ = {r | D₂.root j r = Real.sqrt (1 - r.1 0 ^ 2)} := by
          ext r
          simp only [mem_compl_iff, mem_ofPred_eq, E]
          have hr : (fiberPoly p₂ r.1).IsRoot (D₂.root j r) :=
            (D₂.isRoot_iff r _).mpr ⟨j, rfl⟩
          rw [Polynomial.IsRoot.def, eval_fiberPoly] at hr
          simp only [p₂, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X,
            fin2_snoc_zero, fin2_snoc_one] at hr
          have hsq : D₂.root j r ^ 2 = (Real.sqrt (1 - r.1 0 ^ 2)) ^ 2 := by
            rw [Real.sq_sqrt (by nlinarith [r.2.1, r.2.2] : 0 ≤ 1 - r.1 0 ^ 2)]
            linarith
          have hpos : 0 < Real.sqrt (1 - r.1 0 ^ 2) :=
            Real.sqrt_pos.mpr (by nlinarith [r.2.1, r.2.2])
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_eq | hneg_eq
          · constructor
            · intro _; exact hpos_eq
            · intro _; dsimp only [θ_l]; linarith
          · constructor
            · intro hne; exact absurd hneg_eq hne
            · intro hpos_eq; linarith
        rw [← isClosed_compl_iff, hcompl]
        exact isClosed_eq (D₂.continuous_root j)
          (Real.continuous_sqrt.comp (continuous_const.sub
            (((continuous_apply 0).comp continuous_subtype_val).pow 2)))
      have hEu : E = univ := by
        rcases isClopen_iff.mp ⟨hEc, hEo⟩ with hemp | huniv
        · exact absurd (hemp ▸ hj : (⟨![1 / 4], hs0⟩ : R) ∈ (∅ : Set R)) (notMem_empty _)
        · exact huniv
      ext r; exact Set.eq_univ_iff_forall.mp hEu r
    exact isRealRootFn_iff.mpr ⟨D₂, j, heq⟩
  have hθu_fn : IsRealRootFn p₃ R θ_u := by
    obtain ⟨j, hj⟩ := (D₃.isRoot_iff ⟨![1 / 4], hs0⟩ (θ_u ⟨![1 / 4], hs0⟩)).mp (hθu_root _)
    have heq : D₃.root j = θ_u := by
      ext r
      have hr : (fiberPoly p₃ r.1).IsRoot (D₃.root j r) := (D₃.isRoot_iff r _).mpr ⟨j, rfl⟩
      rw [Polynomial.IsRoot.def, eval_fiberPoly] at hr
      simp only [p₃, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        fin2_snoc_zero, fin2_snoc_one] at hr
      dsimp only [θ_u]
      linarith
    exact isRealRootFn_iff.mpr ⟨D₃, j, heq⟩
  -- `s = (1/4, -7/10)` lies in `sectorBetween R θ_l θ_u`.
  have hs_mem : s ∈ sectorBetween R θ_l θ_u := by
    refine mem_sectorBetween.mpr ⟨⟨![1 / 4], hs0⟩, -7 / 10, ?_, ?_, ?_⟩
    · dsimp only [θ_l, Matrix.cons_val_zero]
      have h1 : (7 / 10 : ℝ) ^ 2 < 1 - (1 / 4 : ℝ) ^ 2 := by norm_num
      have h2 : (7 / 10 : ℝ) < Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
        exact Real.sqrt_lt_sqrt (by norm_num) h1
      linarith
    · dsimp only [θ_u, Matrix.cons_val_zero]; norm_num
    · ext k; fin_cases k <;> rfl
  -- Verify `SignInvariantPoly` of `p₂, p₃, p₄` on `sectorBetween R θ_l θ_u` via Theorems 2.3 & 4.1.
  have hsign₂ : SignInvariantPoly p₂ (sectorBetween R θ_l θ_u) := by
    refine signInvariant_sectorBetween_of_delineable hRconn
      hdel₂.isDelineable hθl_fn hθu_fn hθ_lt ?_
    intro θ hθ
    obtain ⟨D, j, rfl⟩ := isRealRootFn_iff.mp hθ
    by_cases heq0 : D.root j ⟨![1 / 4], hs0⟩ = θ_l ⟨![1 / 4], hs0⟩
    · right; left
      let _ : ConnectedSpace R := isConnected_iff_connectedSpace.mp hRconn
      -- Any root of `p₂` is `±√(1 - r₀²)`, and `θ_l` is continuous.
      intro r
      have hsub : Subsingleton (RealDelineation p₂ R) :=
        RealDelineation.subsingleton_of_nonempty hRconn.nonempty
      obtain ⟨D', j', hj'⟩ := isRealRootFn_iff.mp hθl_fn
      obtain rfl : D' = D := Subsingleton.elim D' D
      have hjj : j = j' := (D'.strictMono_root ⟨![1 / 4], hs0⟩).injective
        (by rw [heq0, ← hj'])
      rw [hjj, hj']
    · right; right; left
      intro r
      have hr : (fiberPoly p₂ r.1).IsRoot (D.root j r) := (D.isRoot_iff r _).mpr ⟨j, rfl⟩
      rw [Polynomial.IsRoot.def, eval_fiberPoly] at hr
      simp only [p₂, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X,
        fin2_snoc_zero, fin2_snoc_one] at hr
      have hsq : D.root j r ^ 2 = (Real.sqrt (1 - r.1 0 ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith [r.2.1, r.2.2] : 0 ≤ 1 - r.1 0 ^ 2)]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have hsqrt_pos : 0 < Real.sqrt (1 - r.1 0 ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith [r.2.1, r.2.2])
        dsimp only [θ_u]
        linarith [r.2.2, hpos, hsqrt_pos]
      · exfalso
        have hsub : Subsingleton (RealDelineation p₂ R) :=
          RealDelineation.subsingleton_of_nonempty hRconn.nonempty
        obtain ⟨D', j', hj'⟩ := isRealRootFn_iff.mp hθl_fn
        obtain rfl : D' = D := Subsingleton.elim D' D
        have hjj : j = j' := (D'.strictMono_root r).injective (by rw [hj']; exact hneg)
        exact heq0 (by rw [hjj, hj'])
  have hsign₃ : SignInvariantPoly p₃ (sectorBetween R θ_l θ_u) := by
    refine signInvariant_sectorBetween_of_delineable hRconn
      hdel₃.isDelineable hθl_fn hθu_fn hθ_lt ?_
    intro θ hθ
    right; right; right
    intro r
    obtain ⟨D, j, rfl⟩ := isRealRootFn_iff.mp hθ
    have hr : (fiberPoly p₃ r.1).IsRoot (D.root j r) := (D.isRoot_iff r _).mpr ⟨j, rfl⟩
    rw [Polynomial.IsRoot.def, eval_fiberPoly] at hr
    simp only [p₃, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      fin2_snoc_zero, fin2_snoc_one] at hr
    dsimp only [θ_u]; linarith
  -- Theorem 4.1 (`thm:invariant:pdel`) applied to `p₄` on the enlarged cell crossing `x₁ = 0`!
  have hsign₄ : SignInvariantPoly p₄ (sectorBetween R θ_l θ_u) := by
    refine signInvariant_sectorBetween_of_projectivelyDelineable hRconn ⟨![1 / 4], hs0⟩
      hpdel₄.isProjectivelyDelineable hθl_fn hθu_fn hθ_lt ?_
    intro θ hθ
    right; right
    obtain ⟨D, j, rfl⟩ := isProjRootFn_iff.mp hθ
    have hval (r : R) : D.root j r = ∞ ∨
        ∃ y : ℝ, D.root j r = (y : OnePoint ℝ) ∧ -(r.1 0 * y) - 3 / 4 = 0 := by
      have hproj : IsProjRoot (degLast p₄) (fiberPoly p₄ r.1) (D.root j r) :=
        (D.isProjRoot_iff r _).mpr ⟨j, rfl⟩
      induction h : D.root j r using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe y =>
        rw [h, isProjRoot_coe_iff (natDegree_fiberPoly_le p₄ r.1), Polynomial.IsRoot.def,
          eval_fiberPoly] at hproj
        simp only [p₄, map_sub, map_neg, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          fin2_snoc_zero, fin2_snoc_one] at hproj
        exact Or.inr ⟨y, rfl, hproj⟩
    refine ⟨fun r ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩, ?_⟩
    · rcases hval r with hinf | ⟨y, hy, hpy⟩
      · exact OnePoint.coe_ne_infty _ (hEq.trans hinf)
      · have hy_eq : y = θ_l r := (OnePoint.coe_eq_coe.mp (hy.symm.trans hEq.symm))
        have hsq : y ^ 2 = 1 - r.1 0 ^ 2 := by
          rw [hy_eq]; dsimp only [θ_l]; rw [neg_sq, Real.sq_sqrt (by nlinarith [r.2.1, r.2.2])]
        have hprod : (r.1 0 * y) ^ 2 = (3 / 4 : ℝ) ^ 2 := by
          have : r.1 0 * y = -3 / 4 := by linarith
          rw [this]; norm_num
        rw [mul_pow, hsq] at hprod
        nlinarith [sq_nonneg (r.1 0 ^ 2 - 1 / 2)]
    · rcases hval r with hinf | ⟨y, hy, hpy⟩
      · exact OnePoint.infty_ne_coe _ (hinf.symm.trans hEq)
      · have hy_eq : y = θ_u r := OnePoint.coe_eq_coe.mp (hy.symm.trans hEq)
        rw [hy_eq] at hpy
        dsimp only [θ_u] at hpy
        nlinarith [sq_nonneg (r.1 0 - 1 / 2)]
    · -- At sample `s₀ = 1/4`: `θ_l(1/4) = -√(15)/4`, `θ_u(1/4) = -3/8`, `D.root j (1/4) = -3`.
      rcases hval ⟨![1 / 4], hs0⟩ with hinf | ⟨y, hy, hpy⟩
      · exfalso
        have hproj : IsProjRoot (degLast p₄) (fiberPoly p₄ ![1 / 4]) ∞ :=
          hinf ▸ (D.isProjRoot_iff ⟨![1 / 4], hs0⟩ _).mpr ⟨j, rfl⟩
        rw [isProjRoot_infty_iff, coeff_degLast_fiberPoly, ldcfLast_eq, Polynomial.leadingCoeff,
          ← degLast_eq, hdeg₄, hp₄_to] at hproj
        simp at hproj
      · have hy3 : y = -3 := by
          simp only [Matrix.cons_val_zero] at hpy
          linarith
        rw [hy, hy3]
        -- `-3 < -√(15)/4 < -3/8`, so `[-√(15)/4, -3/8, -3]` holds!
        have h1 : (-3 : ℝ) < θ_l ⟨![1 / 4], hs0⟩ := by
          dsimp only [θ_l, Matrix.cons_val_zero]
          have : Real.sqrt (1 - (1 / 4 : ℝ) ^ 2) < 3 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        have h2 : θ_l ⟨![1 / 4], hs0⟩ < θ_u ⟨![1 / 4], hs0⟩ := hθ_lt ⟨![1 / 4], hs0⟩
        exact (cyclicOrder3_coe_coe_coe _ _ _).mpr (Or.inr (Or.inr ⟨h1, h2⟩))
  exact ⟨hS, hsc, hdel₂, hdel₃, hpdel₄, hnot_del₄, θ_l, θ_u, hθl_fn, hθu_fn, hθ_lt,
    hs_mem, hsign₂, hsign₃, hsign₄⟩

end Papers.arxiv_2508_00512
