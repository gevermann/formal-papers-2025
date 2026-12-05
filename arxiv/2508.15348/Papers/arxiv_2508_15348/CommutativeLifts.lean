module

/- Source paper attribution (adapted work):
Markus Dannemüller and Tim Netzer, "Lifts of Operator Systems",
arXiv:2508.15348 (v1), https://arxiv.org/abs/2508.15348v1,
DOI: 10.4171/jncg/682.
Copyright © 2025 Markus Dannemüller and Tim Netzer.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranty (see Section 5 of CC BY 4.0).
This Lean 4 formalization is an AI-generated adaptation of the source paper
and does not imply endorsement by the authors. -/

public import PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Commutative Cone Lifts, Slack Factorizations, and Sum-of-Squares Characterization

Formalization of Section 2.1 of Dannemüller and Netzer (*Lifts of Operator Systems*,
`arXiv:2508.15348v1`): cone realizations and lifts, spectrahedra and spectrahedrops over
`Psd_d(ℂ)` (`Matrix.psdCone d` on `HermitianMat d`), slack operators and `K`-factorizations,
the Gouveia–Parrilo–Thomas (GPT) theorem, and the sum-of-squares characterization of
`Psd_d(ℂ)`-lifts, reusing the proper-cone, algebraic-dual, and PSD-cone infrastructure from
`PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem`.

## Main declarations

- `Papers.arxiv_2508_15348.ConvexConeLift.IsGeneratingSet`, `isGeneratingSet_self`.
- `HasConeRealization`, `HasProperConeRealization`, `HasConeLift`, `HasProperConeLift`,
  `HasConeRealization.hasConeLift`, `HasProperConeRealization.hasProperConeLift`.
- `IsSpectrahedron`, `IsSpectrahedrop`.
- `slackOperator`, `HasConeFactorization`.
- `hasConeFactorization_of_hasProperConeLift`, `hasConeLift_of_hasConeFactorization`: GPT
  lift–factorization theorem.
- `exists_hasProperConeLift_psd_le`: automatic face reduction of an arbitrary `Psd_d(ℂ)`-lift to a
  proper `Psd_r(ℂ)`-lift with `r ≤ d`.
- `hasPsdLift_of_sos`, `exists_sos_of_hasPsdLift`: sum-of-squares characterization of
  `Psd_d(ℂ)`-lifts.
- `nonnegOrthantTwo`, `nonnegOrthant_two_witness`: joint non-vacuity witness on
  `ℝ≥0² ⊆ Fin 2 → ℝ`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:lift_fact}`,
`arXiv:2508.15348v1`):

- Section 2.1 definitions (lines 73–88): `IsGeneratingSet`, `HasConeRealization`,
  `HasProperConeRealization`, `HasConeLift`, `HasProperConeLift`, `IsSpectrahedron`,
  `IsSpectrahedrop`, `slackOperator`, `HasConeFactorization` (reusing `PointedCone.IsProperCone`,
  `PointedCone.algDual`, `OperatorSpace.HermitianMat`, and `Matrix.psdCone` from
  `PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem`).
- `\label{thm:lift_iff_fact}`: `hasConeFactorization_of_hasProperConeLift`,
  `hasConeLift_of_hasConeFactorization`.
- `\label{thm:lift_iff_SOS}`: `hasPsdLift_of_sos`, `exists_sos_of_hasPsdLift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_15348.ConvexConeLift

open Set Matrix OperatorSpace
open scoped ComplexOrder MatrixOrder

section Definitions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A subset `χ ⊆ V` is a generating set for a pointed convex cone `C` if the conic hull of `χ`
equals `C`. -/
def IsGeneratingSet (C : PointedCone ℝ V) (χ : Set V) : Prop := PointedCone.hull ℝ χ = C

@[simp, grind =]
lemma isGeneratingSet_iff {C : PointedCone ℝ V} {χ : Set V} :
    IsGeneratingSet C χ ↔ PointedCone.hull ℝ χ = C := Iff.rfl

/-- Every pointed cone is a generating set for itself. -/
lemma isGeneratingSet_self (C : PointedCone ℝ V) : IsGeneratingSet C (C : Set V) := by
  simp [IsGeneratingSet]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A cone `C ⊆ V` admits a `K`-realization if `C ≅ H ∩ K` for some subspace `H ⊆ W`. -/
def HasConeRealization (C : PointedCone ℝ V) (K : PointedCone ℝ W) : Prop :=
  ∃ (H : Submodule ℝ W) (e : V ≃ₗ[ℝ] H), K.comap (H.subtype.comp e.toLinearMap) = C

lemma hasConeRealization_def (C : PointedCone ℝ V) (K : PointedCone ℝ W) :
    HasConeRealization C K ↔
      ∃ (H : Submodule ℝ W) (e : V ≃ₗ[ℝ] H), K.comap (H.subtype.comp e.toLinearMap) = C := Iff.rfl

/-- A cone `C ⊆ V` admits a proper `K`-realization if `C ≅ H ∩ K` for a subspace `H ⊆ W`
meeting the interior of `K` in the finest locally convex topology on `W`. -/
def HasProperConeRealization (C : PointedCone ℝ V) (K : PointedCone ℝ W) : Prop :=
  ∃ (H : Submodule ℝ W) (e : V ≃ₗ[ℝ] H), K.comap (H.subtype.comp e.toLinearMap) = C ∧
    ∃ h : H, (h : W) ∈ @interior W (TauCeti.finestLocallyConvexTopology W) (K : Set W)

lemma hasProperConeRealization_def (C : PointedCone ℝ V) (K : PointedCone ℝ W) :
    HasProperConeRealization C K ↔
      ∃ (H : Submodule ℝ W) (e : V ≃ₗ[ℝ] H), K.comap (H.subtype.comp e.toLinearMap) = C ∧
        ∃ h : H, (h : W) ∈ @interior W (TauCeti.finestLocallyConvexTopology W) (K : Set W) :=
  Iff.rfl

/-- A cone `C ⊆ V` admits a `K`-lift if it is the linear image of `H ∩ K` for some `H ⊆ W`. -/
def HasConeLift (C : PointedCone ℝ V) (K : PointedCone ℝ W) : Prop :=
  ∃ (H : Submodule ℝ W) (π : H →ₗ[ℝ] V), (K.comap H.subtype).map π = C

lemma hasConeLift_def (C : PointedCone ℝ V) (K : PointedCone ℝ W) :
    HasConeLift C K ↔
      ∃ (H : Submodule ℝ W) (π : H →ₗ[ℝ] V), (K.comap H.subtype).map π = C := Iff.rfl

/-- A cone `C ⊆ V` admits a proper `K`-lift if it is the linear image of `H ∩ K` for a subspace
`H ⊆ W` meeting the interior of `K` in the finest locally convex topology on `W`. -/
def HasProperConeLift (C : PointedCone ℝ V) (K : PointedCone ℝ W) : Prop :=
  ∃ (H : Submodule ℝ W) (π : H →ₗ[ℝ] V), (K.comap H.subtype).map π = C ∧
    ∃ h : H, (h : W) ∈ @interior W (TauCeti.finestLocallyConvexTopology W) (K : Set W)

lemma hasProperConeLift_def (C : PointedCone ℝ V) (K : PointedCone ℝ W) :
    HasProperConeLift C K ↔
      ∃ (H : Submodule ℝ W) (π : H →ₗ[ℝ] V), (K.comap H.subtype).map π = C ∧
        ∃ h : H, (h : W) ∈ @interior W (TauCeti.finestLocallyConvexTopology W) (K : Set W) :=
  Iff.rfl

private lemma map_symm_eq_of_comap_eq {C : PointedCone ℝ V} {K : PointedCone ℝ W}
    {H : Submodule ℝ W} (e : V ≃ₗ[ℝ] H) (hC : K.comap (H.subtype.comp e.toLinearMap) = C) :
    (K.comap H.subtype).map e.symm.toLinearMap = C := by
  ext v
  simp only [PointedCone.mem_map, PointedCone.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
  exact ⟨fun ⟨x, hx, hx'⟩ ↦ hx' ▸ (hC ▸ by simpa using hx),
    fun hv ↦ ⟨e v, by rw [← hC] at hv; simpa using hv, e.symm_apply_apply v⟩⟩

/-- Every `K`-realization gives a `K`-lift. -/
lemma HasConeRealization.hasConeLift {C : PointedCone ℝ V} {K : PointedCone ℝ W}
    (h : HasConeRealization C K) : HasConeLift C K :=
  let ⟨H, e, hC⟩ := h; ⟨H, e.symm.toLinearMap, map_symm_eq_of_comap_eq e hC⟩

/-- Every proper `K`-realization gives a proper `K`-lift. -/
lemma HasProperConeRealization.hasProperConeLift {C : PointedCone ℝ V} {K : PointedCone ℝ W}
    (h : HasProperConeRealization C K) : HasProperConeLift C K :=
  let ⟨H, e, hC, h₀, hh₀⟩ := h; ⟨H, e.symm.toLinearMap, map_symm_eq_of_comap_eq e hC, h₀, hh₀⟩

/-- A cone `C ⊆ V` is a spectrahedron if it admits a `Psd_d(ℂ)`-realization for some `d`. -/
def IsSpectrahedron (C : PointedCone ℝ V) : Prop :=
  ∃ d : ℕ, HasConeRealization C (Matrix.psdCone d)

lemma isSpectrahedron_def (C : PointedCone ℝ V) :
    IsSpectrahedron C ↔ ∃ d : ℕ, HasConeRealization C (Matrix.psdCone d) := Iff.rfl

/-- A cone `C ⊆ V` is a spectrahedrop if it admits a `Psd_d(ℂ)`-lift for some `d`. -/
def IsSpectrahedrop (C : PointedCone ℝ V) : Prop :=
  ∃ d : ℕ, HasConeLift C (Matrix.psdCone d)

lemma isSpectrahedrop_def (C : PointedCone ℝ V) :
    IsSpectrahedrop C ↔ ∃ d : ℕ, HasConeLift C (Matrix.psdCone d) := Iff.rfl

/-- The slack operator `⟨c, f⟩_C = f(c) ∈ ℝ≥0` of a pointed cone `C`. -/
def slackOperator (C : PointedCone ℝ V) (c : C) (f : C.algDual) : {r : ℝ // 0 ≤ r} :=
  ⟨f.1 c.1, f.2 c.1 c.2⟩

lemma slackOperator_def (C : PointedCone ℝ V) (c : C) (f : C.algDual) :
    slackOperator C c f = ⟨f.1 c.1, f.2 c.1 c.2⟩ := rfl

@[simp, grind =]
lemma slackOperator_coe (C : PointedCone ℝ V) (c : C) (f : C.algDual) :
    (slackOperator C c f : ℝ) = f.1 c.1 := rfl

/-- A `K`-factorization of the slack operator of `C` on generating sets `χC` and `χCd` consists
of maps `α : C → K` and `β : C^∨ → K^∨` with `⟨c, f⟩_C = ⟨α(c), β(f)⟩_K` for `c ∈ χC`, `f ∈ χCd`. -/
def HasConeFactorization (C : PointedCone ℝ V) (K : PointedCone ℝ W)
    (χC : Set V) (χCd : Set (Module.Dual ℝ V)) : Prop :=
  ∃ (α : C → K) (β : C.algDual → K.algDual),
    ∀ (c : C) (f : C.algDual), c.1 ∈ χC → f.1 ∈ χCd →
      slackOperator C c f = slackOperator K (α c) (β f)

lemma hasConeFactorization_def (C : PointedCone ℝ V) (K : PointedCone ℝ W)
    (χC : Set V) (χCd : Set (Module.Dual ℝ V)) :
    HasConeFactorization C K χC χCd ↔
      ∃ (α : C → K) (β : C.algDual → K.algDual),
        ∀ (c : C) (f : C.algDual), c.1 ∈ χC → f.1 ∈ χCd →
          slackOperator C c f = slackOperator K (α c) (β f) := Iff.rfl

end Definitions

section LiftIffFactorization

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Gouveia–Parrilo–Thomas theorem (necessity, proper lift implies factorization):**
If a pointed cone `C` has a proper `K`-lift, then for any generating sets `χC` of `C` and
`χCd` of `C^∨`, the slack operator of `C` admits a `K`-factorization. -/
theorem hasConeFactorization_of_hasProperConeLift
    {C : PointedCone ℝ V} {K : PointedCone ℝ W} {χC : Set V} {χCd : Set (Module.Dual ℝ V)}
    (hlift : HasProperConeLift C K) : HasConeFactorization C K χC χCd := by
  classical
  obtain ⟨H, π, hCeq, h₀, hh₀⟩ := hlift
  have hpre : ∀ c : C, ∃ x : H, (x : W) ∈ K ∧ π x = c.1 := fun c ↦ by
    have hc : c.1 ∈ (K.comap H.subtype).map π := hCeq.symm ▸ c.2
    simpa [PointedCone.mem_map, PointedCone.mem_comap] using hc
  let α : C → K := fun c ↦ ⟨((hpre c).choose : W), (hpre c).choose_spec.1⟩
  have hext : ∀ f : C.algDual, ∃ g : Module.Dual ℝ W,
      (∀ x : H, g (x : W) = f.1 (π x)) ∧ ∀ w ∈ K, 0 ≤ g w := fun f ↦
    riesz_extension K ⟨H, f.1.comp π⟩ (fun x hxK ↦ f.2 _ (hCeq ▸ ⟨x, hxK, rfl⟩)) fun w ↦ by
      obtain ⟨t, ht, hmem⟩ :=
        (mem_interior_finestLocallyConvexTopology_iff_algebraicCore K.convex).mp hh₀ w
      refine ⟨t⁻¹ • h₀, ?_⟩
      have hscaled := K.smul_mem (inv_pos.mpr ht).le hmem
      rwa [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hscaled
  let β : C.algDual → K.algDual := fun f ↦ ⟨(hext f).choose, (hext f).choose_spec.2⟩
  refine ⟨α, β, fun c f _ _ ↦ Subtype.ext ?_⟩
  change f.1 c.1 = (hext f).choose ((hpre c).choose : W)
  rw [(hext f).choose_spec.1 (hpre c).choose, (hpre c).choose_spec.2]

/-- **Gouveia–Parrilo–Thomas theorem (sufficiency, factorization implies lift):**
Let `C` be a proper convex cone in a real vector space `V` and let `K` be a pointed cone in `W`.
If the slack operator of `C` admits a `K`-factorization with respect to generating sets `χC` of
`C` and `χCd` of `C^∨`, then `C` admits a `K`-lift. -/
theorem hasConeLift_of_hasConeFactorization
    {C : PointedCone ℝ V} {K : PointedCone ℝ W} {χC : Set V} {χCd : Set (Module.Dual ℝ V)}
    (hC : C.IsProperCone) (hχC : IsGeneratingSet C χC) (hχCd : IsGeneratingSet C.algDual χCd)
    (hfact : HasConeFactorization C K χC χCd) : HasConeLift C K := by
  classical
  obtain ⟨α, β, hαβ⟩ := hfact
  have hαβ' : ∀ (c : C) (f : C.algDual), c.1 ∈ χC → f.1 ∈ χCd →
      f.1 c.1 = (β f).1 (α c).1 := fun c f hc hf ↦ congrArg Subtype.val (hαβ c f hc hf)
  let Z : Submodule ℝ (V × W) :=
    { carrier := {p | ∀ (f : C.algDual), f.1 ∈ χCd → f.1 p.1 = (β f).1 p.2}
      add_mem' := fun {p q} hp hq f hf ↦ by simp [map_add, hp f hf, hq f hf]
      zero_mem' := fun f _ ↦ by simp
      smul_mem' := fun r {p} hp f hf ↦ by simp [map_smul, hp f hf] }
  let πV : Z →ₗ[ℝ] V := (LinearMap.fst ℝ V W).comp Z.subtype
  let πW : Z →ₗ[ℝ] W := (LinearMap.snd ℝ V W).comp Z.subtype
  have hdual_nonneg : ∀ (z : Z), z.1.2 ∈ K → ∀ f ∈ C.algDual, 0 ≤ f z.1.1 := by
    intro z hzK f hf
    rw [← hχCd] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      have hgC : g ∈ C.algDual := hχCd ▸ PointedCone.subset_hull hg
      rw [z.2 ⟨g, hgC⟩ hg]
      exact (β ⟨g, hgC⟩).2 _ hzK
    | zero => simp
    | add _ _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂
    | smul t _ _ hg => exact mul_nonneg t.2 hg
  have hπW_inj : Function.Injective πW := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz2 : z.1.2 = 0 := hz
    have hpos : z.1.1 ∈ C :=
      (PointedCone.mem_iff_forall_algDual_nonneg hC.2.1 _).mpr
        (hdual_nonneg z (hz2 ▸ K.zero_mem))
    have hneg : -z.1.1 ∈ C :=
      (PointedCone.mem_iff_forall_algDual_nonneg hC.2.1 _).mpr
        (hdual_nonneg (-z) (by change -z.1.2 ∈ K; rw [hz2, neg_zero]; exact K.zero_mem))
    exact Subtype.ext (Prod.ext (hC.1 z.1.1 hpos hneg) hz2)
  let H : Submodule ℝ W := LinearMap.range πW
  let e : Z ≃ₗ[ℝ] H := LinearEquiv.ofInjective πW hπW_inj
  let π : H →ₗ[ℝ] V := πV.comp e.symm.toLinearMap
  refine ⟨H, π, le_antisymm ?_ ?_⟩
  · rintro v ⟨h, hhK, rfl⟩
    let z : Z := e.symm h
    have hzW : z.1.2 = (h : W) := congrArg Subtype.val (e.apply_symm_apply h)
    exact (PointedCone.mem_iff_forall_algDual_nonneg hC.2.1 _).mpr
      (hdual_nonneg z (hzW.symm ▸ hhK))
  · rw [← hχC, Submodule.span_le]
    intro c hcχ
    have hcC : c ∈ C := hχC ▸ PointedCone.subset_hull hcχ
    let z : Z := ⟨(c, (α ⟨c, hcC⟩).1), fun f hf ↦ hαβ' ⟨c, hcC⟩ f hcχ hf⟩
    refine ⟨e z, ?_, ?_⟩
    · change (e z : W) ∈ K; exact (α ⟨c, hcC⟩).2
    · change π (e z) = c; simp [π, πV, z]

end LiftIffFactorization

section PsdSelfDualityAndFaceReduction

private lemma hermitianTraceInner_nonneg_of_posSemidef {d : ℕ}
    {A B : HermitianMat d} (hA : A.val.PosSemidef) (hB : B.val.PosSemidef) :
    0 ≤ hermitianTraceInner d A B := by
  simpa [hermitianTransposePairing_apply, hermitianTraceInner_apply] using
    (hermitianMat_posSemidef_iff_forall_pairing A).mp hA (HermitianMat.transpose d B) hB.transpose

private lemma exists_psd_re_trace_eq {d : ℕ}
    {g : Module.Dual ℝ (HermitianMat d)} (hg : g ∈ (Matrix.psdCone d).algDual) :
    ∃ G : HermitianMat d, G.val.PosSemidef ∧
      ∀ A : HermitianMat d, g A = hermitianTraceInner d G A := by
  let G₀ : HermitianMat d := (hermitianTransposePairingEquiv d).symm g
  have hG₀_eq : ∀ B : HermitianMat d, hermitianTransposePairing d G₀ B = g B := fun B ↦
    LinearMap.congr_fun ((hermitianTransposePairingEquiv d).apply_symm_apply g) B
  have hG₀ : G₀.val.PosSemidef := (hermitianMat_posSemidef_iff_forall_pairing G₀).mpr
    fun B hB ↦ hG₀_eq B ▸ hg B hB
  refine ⟨HermitianMat.transpose d G₀, hG₀.transpose, fun A ↦ ?_⟩
  rw [← hG₀_eq A, hermitianTransposePairing_apply, hermitianTraceInner_apply,
    HermitianMat.val_transpose, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

private lemma posDef_mem_interior_psdCone {d : ℕ} (A : HermitianMat d) (hA : A.val.PosDef) :
    A ∈ @interior (HermitianMat d)
      (TauCeti.finestLocallyConvexTopology _) (Matrix.psdCone d : Set _) := by
  open scoped Matrix.Norms.L2Operator in
  rw [mem_interior_finestLocallyConvexTopology_iff_algebraicCore (Matrix.psdCone d).convex]
  intro X
  by_cases hd : IsEmpty (Fin d)
  · exact ⟨1, one_pos, ⟨isHermitian_iff_isSelfAdjoint.mpr (A + (1 : ℝ) • X).2,
      fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩
  · rw [not_isEmpty_iff] at hd
    obtain ⟨r, hr_pos, hr_le⟩ : ∃ r > 0, algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) r ≤ A.val :=
      (CFC.exists_pos_algebraMap_le_iff A.val).2 fun x hx ↦
        hA.isStrictlyPositive.spectrum_pos hx
    let t : ℝ := r / (‖X.val‖ + 1)
    have ht : 0 < t := div_pos hr_pos (by positivity)
    refine ⟨t, ht, ?_⟩
    change (A.val + t • X.val).PosSemidef
    rw [← Matrix.nonneg_iff_posSemidef]
    have h1 : -(algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (t * ‖X.val‖)) ≤ t • X.val := by
      have hsm := smul_le_smul_of_nonneg_left X.2.neg_algebraMap_norm_le_self ht.le
      simpa [Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul] using hsm
    have h2 : t * ‖X.val‖ ≤ r := by
      have hden : (0 : ℝ) < ‖X.val‖ + 1 := by positivity
      rw [show t * ‖X.val‖ = r * (‖X.val‖ / (‖X.val‖ + 1)) by ring]
      nlinarith [div_le_one_of_le₀ (show ‖X.val‖ ≤ ‖X.val‖ + 1 by linarith) hden.le]
    have h3 : -(algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) r) ≤ t • X.val :=
      (neg_le_neg (algebraMap_mono (Matrix (Fin d) (Fin d) ℂ) h2)).trans h1
    simpa [add_comm] using add_le_add hr_le h3

private lemma exists_range_isometry_of_posSemidef {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀.PosSemidef) :
    ∃ Q : Matrix (Fin d) (Fin A₀.rank) ℂ,
      (Qᴴ * A₀ * Q).PosDef ∧
      ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian →
        LinearMap.ker A₀.mulVecLin ≤ LinearMap.ker A.mulVecLin →
        Q * (Qᴴ * A * Q) * Qᴴ = A := by
  classical
  let hH := hA₀.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary.1
  let ev : Fin d → ℝ := hH.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdiag : Uᴴ * A₀ * U = diagonal (RCLike.ofReal ∘ ev) := by
    simpa [U, ev, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, Matrix.mul_assoc]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  let e : Fin A₀.rank ≃ {i : Fin d // ev i ≠ 0} :=
    (Fintype.equivOfCardEq (by simpa [ev] using hH.rank_eq_card_non_zero_eigs.symm)).symm
  let ι : Fin A₀.rank → Fin d := fun j ↦ (e j).1
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  let Q : Matrix (Fin d) (Fin A₀.rank) ℂ := Matrix.of fun i j ↦ U i (ι j)
  have hQsub : ∀ M : Matrix (Fin d) (Fin d) ℂ, Qᴴ * M * Q = (Uᴴ * M * U).submatrix ι ι :=
    fun M ↦ by ext j k; simp [Q, Matrix.mul_apply, conjTranspose_apply]
  refine ⟨Q, ?_, ?_⟩
  · rw [hQsub A₀, hdiag]
    have hsub : (diagonal (RCLike.ofReal ∘ ev)).submatrix ι ι =
        diagonal (fun j ↦ (ev (ι j) : ℂ)) := by
      ext j k; simp [Matrix.diagonal_apply, hι_inj.eq_iff]
    rw [hsub, posDef_diagonal_iff]
    exact fun j ↦ Complex.pos_iff.mpr
      ⟨lt_of_le_of_ne (hA₀.eigenvalues_nonneg (ι j)) (e j).2.symm, rfl⟩
  · intro A hAherm hkerA
    let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * A * U
    have hBherm : B.IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hAherm.eq, ← Matrix.mul_assoc]
    have hBzero_col : ∀ i k : Fin d, ev k = 0 → B i k = 0 := fun i k hk ↦ by
      have hA0k : A₀ *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
        rw [hH.mulVec_eigenvectorBasis k]
        change ev k • (hH.eigenvectorBasis k).ofLp = 0
        rw [hk, zero_smul]
      have hAk : A *ᵥ (hH.eigenvectorBasis k).ofLp = 0 := by
        have := hkerA (show (hH.eigenvectorBasis k).ofLp ∈ LinearMap.ker A₀.mulVecLin from hA0k)
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this
      have hAUk : ∀ l : Fin d, (A * U) l k = 0 := fun l ↦ by
        simpa [mulVec, dotProduct, Matrix.mul_apply, U] using congrFun hAk l
      rw [show B = Uᴴ * (A * U) by simp [B, Matrix.mul_assoc], Matrix.mul_apply]
      simp [hAUk]
    have hBzero_row : ∀ i k : Fin d, ev i = 0 → B i k = 0 := fun i k hi ↦ by
      simpa [conjTranspose_apply, hBzero_col k i hi] using
        (congrFun (congrFun hBherm.eq i) k).symm
    have hUhQ : ∀ i j, (Uᴴ * Q) i j = if i = ι j then 1 else 0 := fun i j ↦ by
      simpa [Q, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hUhU i) (ι j)
    have hQhU : ∀ j k, (Qᴴ * U) j k = if ι j = k then 1 else 0 := fun j k ↦ by
      simpa [Q, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply] using
        congrFun (congrFun hUhU (ι j)) k
    let P : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦ if ev i ≠ 0 then 1 else 0
    have hQQ : (Uᴴ * Q) * (Qᴴ * U) = P := by
      ext i k
      simp only [Matrix.mul_apply, hUhQ, hQhU, P, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul]
      by_cases hi : ev i = 0
      · simp [hi, show ∀ j, i ≠ ι j from fun j h ↦ (e j).2 (show ev (ι j) = 0 by rw [← h, hi])]
      · rw [Finset.sum_eq_single (e.symm ⟨i, hi⟩)]
        · have hj : ι (e.symm ⟨i, hi⟩) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          simp [hi, hj]
        · intro j _ hne
          have hne' : i ≠ ι j := fun h ↦ hne (hι_inj (h.symm.trans
            (congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)).symm))
          simp [hne']
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hPBP : P * B * P = B := by
      ext i k
      simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hi : ev i = 0
      · simp [hi, hBzero_row i k hi]
      · by_cases hk : ev k = 0
        · simp [hi, hk, hBzero_col i k hk]
        · simp [hi, hk]
    have hconj : Uᴴ * (Q * (Qᴴ * A * Q) * Qᴴ) * U = B := by
      have hU1 : Qᴴ * (U * Uᴴ) * A * (U * Uᴴ) * Q = Qᴴ * A * Q := by
        rw [hUU, Matrix.mul_one, Matrix.mul_one]
      calc Uᴴ * (Q * (Qᴴ * A * Q) * Qᴴ) * U
          = Uᴴ * (Q * (Qᴴ * (U * Uᴴ) * A * (U * Uᴴ) * Q) * Qᴴ) * U := by rw [hU1]
        _ = ((Uᴴ * Q) * (Qᴴ * U)) * (Uᴴ * A * U) * ((Uᴴ * Q) * (Qᴴ * U)) := by
            simp [Matrix.mul_assoc]
        _ = P * B * P := by rw [hQQ]
        _ = B := hPBP
    calc Q * (Qᴴ * A * Q) * Qᴴ
        = U * (Uᴴ * (Q * (Qᴴ * A * Q) * Qᴴ) * U) * Uᴴ := by
            simp only [← Matrix.mul_assoc]; rw [hUU, Matrix.one_mul]
            simp only [Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]
      _ = U * B * Uᴴ := by rw [hconj]
      _ = A := by
          simp only [B, ← Matrix.mul_assoc]; rw [hUU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]; rw [hUU, Matrix.mul_one]

/-- Every `Psd_d(ℂ)`-lift automatically reduces to a proper `Psd_r(ℂ)`-lift for some `r ≤ d`,
obtained by restricting to the common range of a maximal-rank element of `H ∩ Psd_d(ℂ)`. -/
theorem exists_hasProperConeLift_psd_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : PointedCone ℝ V} {d : ℕ}
    (hlift : HasConeLift C (Matrix.psdCone d)) :
    ∃ r ≤ d, HasProperConeLift C (Matrix.psdCone r) := by
  classical
  obtain ⟨H, π, hCeq⟩ := hlift
  let S : Set H := {x : H | (x : HermitianMat d).val.PosSemidef}
  let ranks : Set ℕ := (fun x : H ↦ x.1.val.rank) '' S
  have hranks_ne : ranks.Nonempty := ⟨(0 : H).1.val.rank, 0, PosSemidef.zero, rfl⟩
  have hranks_bdd : BddAbove ranks := ⟨d, by
    rintro _ ⟨x, _, rfl⟩; exact (Matrix.rank_le_card_height x.1.val).trans (by simp)⟩
  obtain ⟨x₀, hx₀S, hr_eq⟩ := Nat.sSup_mem hranks_ne hranks_bdd
  dsimp only at hr_eq
  set r : ℕ := x₀.1.val.rank
  have hr_le : r ≤ d := (Matrix.rank_le_card_height x₀.1.val).trans (by simp)
  have hker_sub : ∀ x ∈ S,
      LinearMap.ker x₀.1.val.mulVecLin ≤ LinearMap.ker x.1.val.mulVecLin := fun x hxS ↦ by
    have hsum_rank_le : (x₀ + x).1.val.rank ≤ x₀.1.val.rank := by
      change (x₀ + x).1.val.rank ≤ r; rw [hr_eq]
      exact le_csSup hranks_bdd ⟨x₀ + x, hx₀S.add hxS, rfl⟩
    have hker_sum_le :
        LinearMap.ker (x₀ + x).1.val.mulVecLin ≤ LinearMap.ker x₀.1.val.mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      have h0 : star v ⬝ᵥ (x₀.1.val *ᵥ v) + star v ⬝ᵥ (x.1.val *ᵥ v) = 0 := by
        rw [← dotProduct_add, ← add_mulVec]
        change star v ⬝ᵥ ((x₀ + x).1.val *ᵥ v) = 0; rw [hv, dotProduct_zero]
      have hle0 : star v ⬝ᵥ (x₀.1.val *ᵥ v) ≤ 0 := by
        rw [eq_neg_of_add_eq_zero_left h0]; exact neg_nonpos.mpr (hxS.dotProduct_mulVec_nonneg v)
      exact hx₀S.dotProduct_mulVec_zero_iff.mp (le_antisymm hle0 (hx₀S.dotProduct_mulVec_nonneg v))
    have hker_eq : LinearMap.ker (x₀ + x).1.val.mulVecLin = LinearMap.ker x₀.1.val.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_le hker_sum_le ?_
      have h1 := LinearMap.finrank_range_add_finrank_ker x₀.1.val.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker (x₀ + x).1.val.mulVecLin
      change x₀.1.val.rank + Module.finrank ℂ (LinearMap.ker x₀.1.val.mulVecLin) = _ at h1
      change (x₀ + x).1.val.rank +
        Module.finrank ℂ (LinearMap.ker (x₀ + x).1.val.mulVecLin) = _ at h2
      omega
    intro v hv
    have hvsum : (x₀.1.val + x.1.val) *ᵥ v = 0 := by
      have := hker_eq.symm ▸ hv; rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rwa [add_mulVec, hv, zero_add] at hvsum
  obtain ⟨Q, hQposDef, hreconstruct⟩ := exists_range_isometry_of_posSemidef hx₀S
  let H₁ : Submodule ℝ H := Submodule.span ℝ S
  have hH₁_ker : ∀ x ∈ H₁, LinearMap.ker x₀.1.val.mulVecLin ≤ LinearMap.ker x.1.val.mulVecLin := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hker_sub y hy
    | zero => intro _ _; simp
    | add y z _ _ hy hz =>
      intro v hv
      have h1 := hy hv; have h2 := hz hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 h2 ⊢
      change (y.1.val + z.1.val) *ᵥ v = 0; rw [add_mulVec, h1, h2, add_zero]
    | smul a y _ hy =>
      intro v hv
      have h1 := hy hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1 ⊢
      change ((a : ℂ) • y.1.val) *ᵥ v = 0; rw [smul_mulVec, h1, smul_zero]
  let Φ : H₁ →ₗ[ℝ] HermitianMat r := (Matrix.hermitianCongr Q).comp (H.subtype.comp H₁.subtype)
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ by
    have h0 : Qᴴ * x.1.1.val * Q = 0 := congrArg Subtype.val hx
    have hrec := hreconstruct x.1.1.val (isHermitian_iff_isSelfAdjoint.mpr x.1.1.2)
      (hH₁_ker x.1 x.2)
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hrec
    exact Subtype.ext (Subtype.ext (Subtype.ext hrec.symm))
  have hΦ_psd_iff : ∀ x : H₁, (Φ x).val.PosSemidef ↔ x.1.1.val.PosSemidef := fun x ↦
    ⟨fun h ↦ (hreconstruct x.1.1.val (isHermitian_iff_isSelfAdjoint.mpr x.1.1.2)
        (hH₁_ker x.1 x.2)) ▸ h.mul_mul_conjTranspose_same Q,
     fun h ↦ h.conjTranspose_mul_mul_same Q⟩
  let H' : Submodule ℝ (HermitianMat r) := LinearMap.range Φ
  let eΦ : H₁ ≃ₗ[ℝ] H' := LinearEquiv.ofInjective Φ hΦ_inj
  let π' : H' →ₗ[ℝ] V := (π.comp H₁.subtype).comp eΦ.symm.toLinearMap
  refine ⟨r, hr_le, H', π', ?_, eΦ ⟨x₀, Submodule.subset_span hx₀S⟩,
    posDef_mem_interior_psdCone (Φ ⟨x₀, Submodule.subset_span hx₀S⟩) hQposDef⟩
  ext v; rw [← hCeq]
  simp only [PointedCone.mem_map, PointedCone.mem_comap, Submodule.coe_subtype, Matrix.mem_psdCone]
  refine ⟨fun ⟨h', hh'psd, hv⟩ ↦ ?_, fun ⟨x, hxpsd, hv⟩ ↦
    ⟨eΦ ⟨x, Submodule.subset_span hxpsd⟩, (hΦ_psd_iff _).mpr hxpsd, by simpa [π'] using hv⟩⟩
  let x : H₁ := eΦ.symm h'
  have hxΦ : Φ x = h'.1 := congrArg Subtype.val (eΦ.apply_symm_apply h')
  exact ⟨x.1, (hΦ_psd_iff x).mp (hxΦ.symm ▸ hh'psd), hv⟩

end PsdSelfDualityAndFaceReduction

section SumOfSquaresCharacterization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Sum-of-squares criterion (sufficiency):**
Let `C` be a proper convex cone with generating set `χC`, and let `W` be a finite-dimensional
subspace of real-valued functions on `C` such that every `f ∈ C^∨` can be written on `χC` as a
finite sum of squares of elements of `W`. Then `C` admits a `Psd_d(ℂ)`-lift for `d = dim(W)`. -/
theorem hasPsdLift_of_sos
    {C : PointedCone ℝ V} {χC : Set V}
    (hC : C.IsProperCone)
    (hχC : IsGeneratingSet C χC)
    (W : Submodule ℝ (C → ℝ)) [FiniteDimensional ℝ W]
    (hSOS : ∀ f ∈ C.algDual, ∃ (s : Finset W),
      ∀ (c : C), c.1 ∈ χC → f c.1 = ∑ h ∈ s, (h.1 c) ^ 2) :
    HasConeLift C (Matrix.psdCone (Module.finrank ℝ W)) := by
  classical
  set d := Module.finrank ℝ W
  let b := Module.finBasis ℝ W
  let vecOf : C → (Fin d → ℂ) := fun c i ↦ ((b i).1 c : ℂ)
  let αMat : C → Matrix (Fin d) (Fin d) ℂ := fun c ↦ Matrix.vecMulVec (vecOf c) (star (vecOf c))
  let α : C → Matrix.psdCone d := fun c ↦
    ⟨⟨αMat c, isHermitian_iff_isSelfAdjoint.mp
        (Matrix.posSemidef_vecMulVec_self_star (vecOf c)).isHermitian⟩,
     Matrix.posSemidef_vecMulVec_self_star (vecOf c)⟩
  let coeffVec : W → (Fin d → ℂ) := fun h i ↦ ((b.repr h i : ℝ) : ℂ)
  let rankOne : W → Matrix (Fin d) (Fin d) ℂ := fun h ↦
    Matrix.vecMulVec (coeffVec h) (star (coeffVec h))
  let Bmat : C.algDual → Matrix (Fin d) (Fin d) ℂ := fun f ↦
    ∑ h ∈ (hSOS f.1 f.2).choose, rankOne h
  have hBpsd : ∀ f : C.algDual, (Bmat f).PosSemidef := fun f ↦
    posSemidef_sum _ fun h _ ↦ Matrix.posSemidef_vecMulVec_self_star (coeffVec h)
  let β : C.algDual → (Matrix.psdCone d).algDual := fun f ↦
    ⟨hermitianTraceInner d ⟨Bmat f, isHermitian_iff_isSelfAdjoint.mp (hBpsd f).isHermitian⟩,
     fun _ hA ↦ hermitianTraceInner_nonneg_of_posSemidef (hBpsd f) hA⟩
  refine hasConeLift_of_hasConeFactorization hC hχC (isGeneratingSet_self C.algDual)
    ⟨α, β, fun c f hc _ ↦ Subtype.ext ?_⟩
  change f.1 c.1 = (Bmat f * αMat c).trace.re
  rw [(hSOS f.1 f.2).choose_spec c hc]
  simp only [Bmat, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hre_h : h.1 c = ∑ i : Fin d, b.repr h i * (b i).1 c := by
    rw [← congrArg (fun w : W ↦ w.1 c) (b.sum_repr h), Submodule.coe_sum, Finset.sum_apply]; rfl
  have htr_eq : (rankOne h * αMat c).trace =
      ((∑ i : Fin d, b.repr h i * (b i).1 c : ℝ) : ℂ) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOne, αMat, vecMulVec_apply,
      coeffVec, vecOf, RCLike.star_def, Pi.star_apply, Complex.conj_ofReal]
    rw [sq, Complex.ofReal_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr_eq, hre_h]; norm_cast

private lemma exists_finset_sum_sq_eq {α ι : Type*} (W : Submodule ℝ (α → ℝ))
    (g : ι → W) (s : Finset ι) :
    ∃ t : Finset W, ∀ x : α, ∑ i ∈ s, ((g i).1 x) ^ 2 = ∑ h ∈ t, (h.1 x) ^ 2 := by
  classical
  refine Finset.induction_on s ⟨∅, fun _ ↦ by simp⟩ fun a s' ha ⟨t, ht⟩ ↦ ?_
  by_cases hzero : g a = 0
  · exact ⟨t, fun x ↦ by rw [Finset.sum_insert ha, hzero]; simp [ht x]⟩
  · let tCol : Finset W := t.filter fun h ↦ ∃ r : ℝ, h = r • g a
    let tRest : Finset W := t.filter fun h ↦ ¬ ∃ r : ℝ, h = r • g a
    let coeff : W → ℝ := fun h ↦ if hh : ∃ r : ℝ, h = r • g a then hh.choose else 0
    have hcoeff_eq : ∀ h ∈ tCol, h = coeff h • g a := fun h hh ↦ by
      have hex : ∃ r : ℝ, h = r • g a := (Finset.mem_filter.mp hh).2
      dsimp only [coeff]; rw [dite_eq_left hex]; exact hex.choose_spec
    let M : ℝ := 1 + ∑ h ∈ tCol, (coeff h) ^ 2
    have hMpos : 0 < M := by
      have hnn : 0 ≤ ∑ h ∈ tCol, (coeff h) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    let wNew : W := Real.sqrt M • g a
    have hwNew : wNew ∉ tRest := fun hmem ↦ (Finset.mem_filter.mp hmem).2 ⟨Real.sqrt M, rfl⟩
    refine ⟨insert wNew tRest, fun x ↦ ?_⟩
    rw [Finset.sum_insert ha, ht x, Finset.sum_insert hwNew,
      (Finset.sum_filter_add_sum_filter_not t (fun h ↦ ∃ r : ℝ, h = r • g a) _).symm]
    have hcol : ∑ h ∈ tCol, (h.1 x) ^ 2 = (∑ h ∈ tCol, (coeff h) ^ 2) * ((g a).1 x) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      conv_lhs => rw [hcoeff_eq h hh]
      change (coeff h * (g a).1 x) ^ 2 = _; rw [mul_pow]
    have hwsq : (wNew.1 x) ^ 2 = M * ((g a).1 x) ^ 2 := by
      change (Real.sqrt M * (g a).1 x) ^ 2 = M * ((g a).1 x) ^ 2
      rw [mul_pow, Real.sq_sqrt hMpos.le]
    rw [hcol, hwsq]; dsimp only [M]; ring

/-- **Sum-of-squares criterion (necessity):**
If a cone `C` admits a `Psd_d(ℂ)`-lift (not assumed proper), then there exists a subspace
`W ⊆ (C → ℝ)` with `FiniteDimensional ℝ W` and `Module.finrank ℝ W ≤ d ^ 2` such that every
`f ∈ C^∨` admits a finite sum-of-squares representation `f(c) = ∑_{h ∈ s} h(c)^2` on all of
`C` (hence on any generating set `χC`). -/
theorem exists_sos_of_hasPsdLift {C : PointedCone ℝ V} {d : ℕ}
    (hlift : HasConeLift C (Matrix.psdCone d)) :
    ∃ (W : Submodule ℝ (C → ℝ)), FiniteDimensional ℝ W ∧ Module.finrank ℝ W ≤ d ^ 2 ∧
      ∀ f ∈ C.algDual, ∃ (s : Finset W), ∀ c : C, f c.1 = ∑ h ∈ s, (h.1 c) ^ 2 := by
  classical
  obtain ⟨r, hr_le, hproper⟩ := exists_hasProperConeLift_psd_le hlift
  obtain ⟨α, β, hαβ⟩ := hasConeFactorization_of_hasProperConeLift
    (χC := (C : Set V)) (χCd := (C.algDual : Set _)) hproper
  let Q : C → HermitianMat r := fun c ↦
    ⟨CFC.sqrt (α c).1.val,
     isHermitian_iff_isSelfAdjoint.mp (CFC.sqrt_nonneg _).posSemidef.isHermitian⟩
  let evalQ : Module.Dual ℝ (HermitianMat r) →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun ℓ c ↦ ℓ (Q c)
      map_add' := fun _ _ ↦ by ext c; simp
      map_smul' := fun _ _ ↦ by ext c; simp }
  let W : Submodule ℝ (C → ℝ) := LinearMap.range evalQ
  have hdimW : Module.finrank ℝ W ≤ d ^ 2 :=
    (LinearMap.finrank_range_le evalQ).trans <| by
      rw [Subspace.dual_finrank_eq, finrank_hermitianMat]
      exact Nat.pow_le_pow_left hr_le 2
  refine ⟨W, Module.Finite.range evalQ, hdimW, fun f hf ↦ ?_⟩
  obtain ⟨G, hGpsd, hGeq⟩ := exists_psd_re_trace_eq (β ⟨f, hf⟩).2
  let ev : Fin r → ℝ := hGpsd.isHermitian.eigenvalues
  let vec : Fin r → (Fin r → ℂ) := fun k ↦ (hGpsd.isHermitian.eigenvectorBasis k).ofLp
  let linCoord : (ℂ →ₗ[ℝ] ℝ) → Fin r × Fin r → Module.Dual ℝ (HermitianMat r) := fun φ kj ↦
    { toFun := fun X ↦ Real.sqrt (ev kj.1) * φ ((X.val *ᵥ vec kj.1) kj.2)
      map_add' := fun X Y ↦ by
        change Real.sqrt (ev kj.1) * φ (((X.val + Y.val) *ᵥ vec kj.1) kj.2) = _
        simp [add_mulVec, map_add, mul_add]
      map_smul' := fun a X ↦ by
        change Real.sqrt (ev kj.1) * φ ((((a : ℂ) • X.val) *ᵥ vec kj.1) kj.2) =
          a * (Real.sqrt (ev kj.1) * φ ((X.val *ᵥ vec kj.1) kj.2))
        have hsm : (((a : ℂ) • X.val) *ᵥ vec kj.1) kj.2 = a • ((X.val *ᵥ vec kj.1) kj.2) := by
          simp [smul_mulVec, Complex.real_smul]
        rw [hsm, map_smul, smul_eq_mul]; ring }
  let ι := (Fin r × Fin r) ⊕ (Fin r × Fin r)
  let hfun : ι → W := fun idx ↦ match idx with
    | Sum.inl kj => ⟨evalQ (linCoord Complex.reLm kj), ⟨linCoord Complex.reLm kj, rfl⟩⟩
    | Sum.inr kj => ⟨evalQ (linCoord Complex.imLm kj), ⟨linCoord Complex.imLm kj, rfl⟩⟩
  have hindexed : ∀ c : C, f c.1 = ∑ i : ι, ((hfun i).1 c) ^ 2 := fun c ↦ by
    have hfac : f c.1 = (β ⟨f, hf⟩).1 (α c).1 := congrArg Subtype.val (hαβ c ⟨f, hf⟩ c.2 hf)
    rw [hfac, hGeq (α c).1, hermitianTraceInner_apply]
    have hQsq : (Q c).val * (Q c).val = (α c).1.val :=
      CFC.sqrt_mul_sqrt_self (α c).1.val (α c).2.nonneg
    have hQherm : (Q c).val.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (Q c).2
    have hG_spec := hGpsd.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hG_spec
    let U : Matrix (Fin r) (Fin r) ℂ := hGpsd.isHermitian.eigenvectorUnitary.1
    have htr_re : (G.val * (α c).1.val).trace.re =
        ∑ k : Fin r, ev k * ∑ j : Fin r,
          ((((Q c).val *ᵥ vec k) j).re ^ 2 + (((Q c).val *ᵥ vec k) j).im ^ 2) := by
      have htr1 : (G.val * (α c).1.val).trace =
          (diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * (Q c).val * (Q c).val * U)).trace := by
        conv_lhs => rw [hG_spec, ← hQsq]
        change (U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ * ((Q c).val * (Q c).val)).trace = _
        rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
        simp [Matrix.mul_assoc]
      rw [htr1]
      have hdiag_tr : (diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * (Q c).val * (Q c).val * U)).trace =
          ∑ k : Fin r, (ev k : ℂ) * ((Uᴴ * (Q c).val * (Q c).val * U) k k) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hdiag_tr]
      have hkk : ∀ k : Fin r, ((Uᴴ * (Q c).val * (Q c).val * U) k k) =
          ((∑ j : Fin r,
            ((((Q c).val *ᵥ vec k) j).re ^ 2 + (((Q c).val *ᵥ vec k) j).im ^ 2) : ℝ) : ℂ) :=
        fun k ↦ by
          have hM : Uᴴ * (Q c).val * (Q c).val * U = ((Q c).val * U)ᴴ * ((Q c).val * U) := by
            rw [conjTranspose_mul, hQherm.eq, Matrix.mul_assoc, Matrix.mul_assoc]
          rw [hM, Matrix.mul_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hent : ((Q c).val * U) j k = ((Q c).val *ᵥ vec k) j := by
            simp [Matrix.mul_apply, mulVec, dotProduct, U, vec]
          rw [conjTranspose_apply, hent, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          push_cast; ring
      simp_rw [hkk, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
    rw [htr_re, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : (Real.sqrt (ev k)) ^ 2 = ev k := Real.sq_sqrt (hGpsd.eigenvalues_nonneg k)
    change ev k * ((((Q c).val *ᵥ vec k) j).re ^ 2 + (((Q c).val *ᵥ vec k) j).im ^ 2) =
      (Real.sqrt (ev k) * (((Q c).val *ᵥ vec k) j).re) ^ 2 +
      (Real.sqrt (ev k) * (((Q c).val *ᵥ vec k) j).im) ^ 2
    rw [mul_pow, mul_pow, hsq]; ring
  obtain ⟨t, ht⟩ := exists_finset_sum_sq_eq W hfun Finset.univ
  exact ⟨t, fun c ↦ (hindexed c).trans (ht c)⟩

end SumOfSquaresCharacterization

section NontrivialWitness

/-- The nonnegative orthant `ℝ≥0²` in `Fin 2 → ℝ`. -/
def nonnegOrthantTwo : PointedCone ℝ (Fin 2 → ℝ) := PointedCone.positive ℝ (Fin 2 → ℝ)

lemma nonnegOrthantTwo_def : nonnegOrthantTwo = PointedCone.positive ℝ (Fin 2 → ℝ) := rfl

@[simp, grind =]
lemma mem_nonnegOrthantTwo {x : Fin 2 → ℝ} : x ∈ nonnegOrthantTwo ↔ ∀ i : Fin 2, 0 ≤ x i := Iff.rfl

/-- Joint intended-domain non-vacuity witness: the 2-dimensional nonnegative orthant `ℝ≥0²` is a
proper convex cone that admits a proper `Psd_2(ℂ)`-realization (as diagonal `2 × 2` matrices),
hence is a spectrahedron and spectrahedrop, and its slack operator admits a
`Psd_2(ℂ)`-factorization. -/
theorem nonnegOrthant_two_witness :
    nonnegOrthantTwo.IsProperCone ∧
    HasProperConeRealization nonnegOrthantTwo (Matrix.psdCone 2) ∧
    IsSpectrahedron nonnegOrthantTwo ∧ IsSpectrahedrop nonnegOrthantTwo ∧
    HasConeFactorization nonnegOrthantTwo (Matrix.psdCone 2)
      (nonnegOrthantTwo : Set (Fin 2 → ℝ)) (nonnegOrthantTwo.algDual : Set _) := by
  obtain ⟨hproper, -⟩ := minimalOpSys_nonneg_finTwo_witness
  let diagMap : (Fin 2 → ℝ) →ₗ[ℝ] HermitianMat 2 :=
    { toFun := fun x ↦ ⟨Matrix.diagonal (fun i ↦ (x i : ℂ)), by
        rw [selfAdjoint.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
        ext i j; by_cases hij : i = j <;> simp [hij]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext i j; by_cases hij : i = j <;> simp [hij])
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i j; by_cases hij : i = j <;> simp [hij]) }
  have hdiag_inj : Function.Injective diagMap := fun _ _ hxy ↦ by
    ext i; simpa [diagMap] using congrFun (congrFun (congrArg Subtype.val hxy) i) i
  let H : Submodule ℝ (HermitianMat 2) := LinearMap.range diagMap
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] H := LinearEquiv.ofInjective diagMap hdiag_inj
  have hreal : HasProperConeRealization nonnegOrthantTwo (Matrix.psdCone 2) := by
    refine ⟨H, e, ?_, e (fun _ ↦ 1), ?_⟩
    · ext x
      simp only [PointedCone.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, Matrix.mem_psdCone, mem_nonnegOrthantTwo]
      change (Matrix.diagonal (fun i : Fin 2 ↦ (x i : ℂ))).PosSemidef ↔ ∀ i, 0 ≤ x i
      rw [posSemidef_diagonal_iff]; simp [Complex.nonneg_iff]
    · refine posDef_mem_interior_psdCone (diagMap (fun _ ↦ 1)) ?_
      change (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℂ))).PosDef
      rw [posDef_diagonal_iff]; exact fun _ ↦ zero_lt_one
  have hreal' : HasConeRealization nonnegOrthantTwo (Matrix.psdCone 2) :=
    let ⟨H', e', hC', _⟩ := hreal; ⟨H', e', hC'⟩
  exact ⟨hproper, hreal, ⟨2, hreal'⟩, ⟨2, hreal'.hasConeLift⟩,
    hasConeFactorization_of_hasProperConeLift hreal.hasProperConeLift⟩

end NontrivialWitness
end Papers.arxiv_2508_15348.ConvexConeLift
