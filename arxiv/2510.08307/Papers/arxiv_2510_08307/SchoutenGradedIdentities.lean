module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.GeneralizedPoissonCriteria

import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Graded Schouten–Nijenhuis Identities and Nambu–Poisson Hamiltonian Dynamics

Formalization of the graded Leibniz and graded Jacobi identities of the Schouten–Nijenhuis bracket
(`main.tex:195-204`), Lie-derivative invariance and closure of constants of motion for
Nambu–Poisson structures (`main.tex:277-320`), and the manifold-to-Weitzenböck quadratic
contraction identity from Section 2 of C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and
Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`).

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector.castDegree`
- `Papers.«arxiv-2510.08307».SmoothMultivector.smul_smooth_wedgeVectorFields`
- `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_congr_eventuallyEq`
- `Papers.«arxiv-2510.08307».SmoothMultivector.exists_eventuallyEq_sum_wedgeVectorFields`
- `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_wedge`
- `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_jacobi`
- `Papers.«arxiv-2510.08307».SmoothMultivector.isConstantOfMotion_hamiltonianVectorFieldOf_self`
- `SmoothMultivector.lieDeriv_hamiltonianVectorFieldOf_eq_zero_iff_derivation`
- `SmoothMultivector.isNambuPoisson_iff_forall_lieDeriv_hamiltonianVectorFieldOf_eq_zero`
- `Papers.«arxiv-2510.08307».SmoothMultivector.isConstantOfMotion_bracket_of_isNambuPoisson`
- `Papers.«arxiv-2510.08307».SmoothMultivector.hamiltonianVectorFieldOf_apply_eq_contract`
- `SmoothMultivector.IsNambuPoisson.contract_wedge_interiorCovector_add_eq_zero`

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, `main.tex:195-204`,
  `277-320`).

## Formalization notes

None.
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

namespace SmoothMultivector

/-! ### Degree-cast API for smooth multivector fields -/

section CastDegree

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Transport of a smooth multivector field along an equality of degrees `h : m₁ = m₂`. -/
def castDegree {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : SmoothMultivector I M m₁) :
    SmoothMultivector I M m₂ := h ▸ P

/-- Definitional unfolding of `SmoothMultivector.castDegree`. -/
theorem castDegree_def {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : SmoothMultivector I M m₁) :
    P.castDegree h = h ▸ P := by rfl

@[simp] theorem castDegree_rfl {m : ℕ} (P : SmoothMultivector I M m) :
    P.castDegree rfl = P := by rfl
@[simp] theorem castDegree_castDegree {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (P : SmoothMultivector I M m₁) :
    (P.castDegree h₁).castDegree h₂ = P.castDegree (h₁.trans h₂) := by subst h₁; subst h₂; rfl
@[simp] theorem castDegree_zero {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    (0 : SmoothMultivector I M m₁).castDegree h = 0 := by subst h; rfl
@[simp] theorem castDegree_add {m₁ m₂ : ℕ} (h : m₁ = m₂) (P Q : SmoothMultivector I M m₁) :
    (P + Q).castDegree h = P.castDegree h + Q.castDegree h := by subst h; rfl
@[simp] theorem castDegree_neg {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : SmoothMultivector I M m₁) :
    (-P).castDegree h = -(P.castDegree h) := by subst h; rfl
@[simp] theorem castDegree_sub {m₁ m₂ : ℕ} (h : m₁ = m₂) (P Q : SmoothMultivector I M m₁) :
    (P - Q).castDegree h = P.castDegree h - Q.castDegree h := by subst h; rfl
@[simp] theorem castDegree_smul {m₁ m₂ : ℕ} (h : m₁ = m₂) (c : ℝ) (P : SmoothMultivector I M m₁) :
    (c • P).castDegree h = c • P.castDegree h := by subst h; rfl
@[simp] theorem castDegree_smul_smooth {m₁ m₂ : ℕ} (h : m₁ = m₂) (g : C^∞⟮I, M; ℝ⟯)
    (P : SmoothMultivector I M m₁) :
    (g • P).castDegree h = g • P.castDegree h := by subst h; rfl
@[simp] theorem bracket_castDegree {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : SmoothMultivector I M m₁)
    (f : Fin m₂ → C^∞⟮I, M; ℝ⟯) :
    (P.castDegree h).bracket f = P.bracket (f ∘ finCongr h) := by subst h; rfl

private def toEA {m : ℕ} (P : SmoothMultivector I M m) (x : M) :
    ExteriorAlgebra ℝ (TangentSpace I x) := (P x : ExteriorAlgebra ℝ (TangentSpace I x))
private lemma ext_toEA {m : ℕ} {P Q : SmoothMultivector I M m} (h : ∀ x, toEA P x = toEA Q x) :
    P = Q := SmoothMultivector.ext (funext fun x ↦ Subtype.ext (h x))
private lemma toEA_congr_pt {m : ℕ} {P Q : SmoothMultivector I M m} {x : M} (h : P x = Q x) :
    toEA P x = toEA Q x := congrArg Subtype.val h
@[simp] private lemma toEA_zero {m : ℕ} (x : M) : toEA (0 : SmoothMultivector I M m) x = 0 := rfl
@[simp] private lemma toEA_add {m : ℕ} (P Q : SmoothMultivector I M m) (x : M) :
    toEA (P + Q) x = toEA P x + toEA Q x := rfl
@[simp] private lemma toEA_neg {m : ℕ} (P : SmoothMultivector I M m) (x : M) :
    toEA (-P) x = -toEA P x := rfl
@[simp] private lemma toEA_smul {m : ℕ} (c : ℝ) (P : SmoothMultivector I M m) (x : M) :
    toEA (c • P) x = c • toEA P x := rfl
@[simp] private lemma toEA_castDegree {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : SmoothMultivector I M m₁)
    (x : M) : toEA (P.castDegree h) x = toEA P x := by subst h; rfl
private lemma sum_apply_pt {α : Type*} {m : ℕ} (s : Finset α)
    (P : α → SmoothMultivector I M m) (x : M) : (∑ i ∈ s, P i) x = ∑ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add, ih]
@[simp] private lemma toEA_sum {α : Type*} {m : ℕ} (s : Finset α)
    (P : α → SmoothMultivector I M m) (x : M) :
    toEA (∑ i ∈ s, P i) x = ∑ i ∈ s, toEA (P i) x := by
  rw [toEA, sum_apply_pt, Submodule.coe_sum]; rfl

end CastDegree

/-! ### Locality and local pure-wedge decomposition -/

section Locality

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] in
/-- Multiplying a pure wedge `X₀ ∧ ⋯ ∧ X_p` by a smooth scalar function `c ∈ C^∞(M)` absorbs `c`
into the first vector field `c • X₀`. -/
theorem smul_smooth_wedgeVectorFields {p : ℕ} (c : C^∞⟮I, M; ℝ⟯)
    (X : Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    c • wedgeVectorFields X = wedgeVectorFields (Function.update X 0 (c • X 0)) := by
  refine ext_toEA fun x ↦ ?_
  rw [toEA, toEA, coe_smul_smooth, SetLike.val_smul, wedgeVectorFields_apply,
    wedgeVectorFields_apply]
  have hupd : (fun j : Fin (p + 1) ↦ Function.update X 0 (c • X 0) j x) =
      Function.update (fun j : Fin (p + 1) ↦ X j x) 0 (c x • X 0 x) := by
    ext j; by_cases hj : j = 0 <;> simp [hj]
  have hid : Function.update (fun j : Fin (p + 1) ↦ X j x) 0 (X 0 x) = fun j ↦ X j x := by
    ext j; by_cases hj : j = 0 <;> simp [hj]
  rw [hupd, (exteriorPower.ιMulti ℝ (p + 1)).map_update_smul, SetLike.val_smul, hid]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma eq_of_multivectorEval_eq {m : ℕ} {x₀ : M} {θ₁ θ₂ : ⋀[ℝ]^m (TangentSpace I x₀)}
    (h : ∀ γ : Fin m → Dual ℝ (TangentSpace I x₀),
      multivectorEval m θ₁ γ = multivectorEval m θ₂ γ) : θ₁ = θ₂ := by
  let bx : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x₀) := Module.finBasis ℝ E
  apply (bx.exteriorPower m).repr.injective; ext s
  rw [← Module.Basis.dualBasis_apply (bx.exteriorPower m) s θ₁,
    ← Module.Basis.dualBasis_apply (bx.exteriorPower m) s θ₂,
    ← exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, ← multivectorEval_def]
  exact h _

omit [BoundarylessManifold I M] in
private lemma exists_covectorOfFunction_eq {m : ℕ} (x₀ : M)
    (γ : Fin m → Dual ℝ (TangentSpace I x₀)) :
    ∃ g : Fin m → C^∞⟮I, M; ℝ⟯, (∀ i, g i x₀ = 0) ∧ ∀ i, covectorOfFunction (g i) x₀ = γ i := by
  have hex : ∀ i : Fin m, ∃ gi : C^∞⟮I, M; ℝ⟯, gi x₀ = 0 ∧ covectorOfFunction gi x₀ = γ i :=
    fun i ↦ by
      let L : E →L[ℝ] ℝ := (γ i : E →ₗ[ℝ] ℝ).toContinuousLinearMap
      obtain ⟨gi, hgi0, hgi⟩ := TauCeti.exists_contMDiffMap_mvfderiv_eq (I := I) x₀ (0 : ℝ) L
      exact ⟨gi, hgi0, LinearMap.ext fun v ↦ by
        simpa [covectorOfFunction_apply, L] using DFunLike.congr_fun hgi v⟩
  choose g hg0 hg using hex; exact ⟨g, hg0, hg⟩

omit [BoundarylessManifold I M] in
private lemma apply_eq_of_bracket_apply_eq {m : ℕ} {R₁ R₂ : SmoothMultivector I M m} {x₀ : M}
    (h : ∀ f : Fin m → C^∞⟮I, M; ℝ⟯, R₁.bracket f x₀ = R₂.bracket f x₀) : R₁ x₀ = R₂ x₀ := by
  refine eq_of_multivectorEval_eq fun γ ↦ ?_
  obtain ⟨g, -, hg⟩ := exists_covectorOfFunction_eq (I := I) x₀ γ
  simpa only [bracket_apply, hg] using h g

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma halfSchouten_congr_eventuallyEq {p q : ℕ}
    {P₁ P₂ : SmoothMultivector I M (p + 1)} {Q₁ Q₂ : SmoothMultivector I M (q + 1)} {x₀ : M}
    (hP : ∀ᶠ x in 𝓝 x₀, P₁ x = P₂ x) (hQ : ∀ᶠ x in 𝓝 x₀, Q₁ x = Q₂ x)
    (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) : halfSchouten P₁ Q₁ f x₀ = halfSchouten P₂ Q₂ f x₀ := by
  rw [halfSchouten_def, halfSchouten_def, ContMDiffMap.coe_sum, ContMDiffMap.coe_sum,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [halfSchoutenSummand_def, halfSchoutenSummand_def, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_smul, Pi.smul_apply, Pi.smul_apply]
  congr 1; rw [bracket_apply, bracket_apply, hQ.self_of_nhds]; congr 1; ext i v
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, covectorOfFunction_apply]
    have hev :
        (P₁.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) : M → ℝ) =ᶠ[𝓝 x₀]
        (P₂.bracket (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s)) : M → ℝ) := by
      filter_upwards [hP] with x hx; simp only [bracket_apply, hx]
    exact congr($(hev.mvfderiv_eq) v)
  | succ k => rfl

/-- Pointwise locality of the Schouten–Nijenhuis bracket: if `P₁ = P₂` and `Q₁ = Q₂` on a
neighborhood of `x₀`, then `[P₁, Q₁]_S` and `[P₂, Q₂]_S` agree at `x₀`. -/
theorem schoutenBracket_congr_eventuallyEq {p q : ℕ}
    {P₁ P₂ : SmoothMultivector I M (p + 1)} {Q₁ Q₂ : SmoothMultivector I M (q + 1)} {x₀ : M}
    (hP : ∀ᶠ x in 𝓝 x₀, P₁ x = P₂ x) (hQ : ∀ᶠ x in 𝓝 x₀, Q₁ x = Q₂ x) :
    (P₁.schoutenBracket Q₁) x₀ = (P₂.schoutenBracket Q₂) x₀ := by
  refine apply_eq_of_bracket_apply_eq fun f ↦ ?_
  rw [bracket_schoutenBracket, bracket_schoutenBracket]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
  rw [halfSchouten_congr_eventuallyEq hP hQ f,
    halfSchouten_congr_eventuallyEq hQ hP (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))]

omit [BoundarylessManifold I M] in
/-- Around every point `x₀ : M`, any smooth `(p + 1)`-multivector field agrees on a neighborhood
of `x₀` with a finite sum of pure wedges of smooth vector fields. -/
theorem exists_eventuallyEq_sum_wedgeVectorFields {p : ℕ}
    (P : SmoothMultivector I M (p + 1)) (x₀ : M) :
    ∃ (n : ℕ) (W : Fin n → Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      ∀ᶠ x in 𝓝 x₀, P x = (∑ i : Fin n, wedgeVectorFields (W i)) x := by
  let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x₀)
  let φ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ φ i (F y), (φ i).contMDiff.comp F.contMDiff⟩
  let Vsec (i : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨V i, hV_smooth i⟩
  let eIdx := (Fintype.equivFin (Set.powersetCard (Fin (Module.finrank ℝ E)) (p + 1))).symm
  let frameWedge (s : Set.powersetCard (Fin (Module.finrank ℝ E)) (p + 1)) :
      Fin (p + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    fun r ↦ Vsec (Set.powersetCard.ofFinEmbEquiv.symm s r)
  let coef (s : Set.powersetCard (Fin (Module.finrank ℝ E)) (p + 1)) : C^∞⟮I, M; ℝ⟯ :=
    P.bracket (fun r ↦ c (Set.powersetCard.ofFinEmbEquiv.symm s r))
  refine ⟨_, fun i ↦ Function.update (frameWedge (eIdx i)) 0
      (coef (eIdx i) • frameWedge (eIdx i) 0), ?_⟩
  filter_upwards [hF.eventuallyEq_nhds,
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
    Filter.eventually_all.mpr hV_eq] with y hFy hy hye hVy
  let by_ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
    b.map (e.linearEquivAt ℝ y hye).symm
  have hby_apply (i : Fin (Module.finrank ℝ E)) : by_ i = Vsec i y := by
    change (e.linearEquivAt ℝ y hye).symm (b i) = V i y
    simp [hVy i, Bundle.Trivialization.localFrame, Bundle.Trivialization.basisAt, hye]
  have hdual_apply (i : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
      by_.dualBasis i v = covectorOfFunction (c i) y v := by
    have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
    have hci' : mvfderiv I (φ i ∘ F) y v = b.coord i (mvfderiv I (extChartAt I x₀) y v) := by
      rw [← hFy.mvfderiv_eq, mvfderiv_comp y (φ i).mdifferentiableAt hFd,
        ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ i).fderiv,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        mvfderiv_apply_eq_mfderiv_apply, ContinuousLinearEquiv.coe_coe,
        NormedSpace.fromTangentSpace_apply]
    have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
    have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at ht'
    have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
      rw [mvfderiv_apply_eq_mfderiv_apply]; exact ht.trans ht'.symm
    rw [Module.Basis.dualBasis_apply, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply, ← ht]
    change b.repr (e.continuousLinearMapAt ℝ y v) i = mvfderiv I (c i) y v
    rw [show (c i : M → ℝ) = φ i ∘ F from rfl, hci', ← htriv, b.coord_apply]
  have hP : P y = ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) (p + 1),
      coef s y • by_.exteriorPower (p + 1) s := by
    rw [← (by_.exteriorPower (p + 1)).sum_repr (P y)]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; rw [← Module.Basis.dualBasis_apply (by_.exteriorPower (p + 1)) s (P y),
      ← exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, bracket_apply, multivectorEval_def]
    congr 3; ext r v; exact hdual_apply _ v
  rw [hP, sum_apply_pt, ← Equiv.sum_comp eIdx]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_smooth_wedgeVectorFields, coe_smul_smooth, wedgeVectorFields_apply,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 2; ext r; exact hby_apply _

end Locality

/-! ### Graded Leibniz rule and graded Jacobi identity for the Schouten–Nijenhuis bracket -/

section GradedIdentities

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

local notation "SmoothVF" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
open _root_.ExteriorAlgebra (ι ιMulti ιMulti_succ_apply ιMulti_mul_ιMulti)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma neg_one_pow_eq {a b k : ℕ} (h : a = b + 2 * k) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by rw [h, pow_add, pow_mul]; norm_num
omit [BoundarylessManifold I M] in
@[simp] private lemma toEA_wedge {k l : ℕ} (P : SmoothMultivector I M k)
    (Q : SmoothMultivector I M l) (x : M) : toEA (P.wedge Q) x = toEA P x * toEA Q x := by
  rw [toEA, wedge_apply, exteriorPower.coe_wedge]; rfl
omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
@[simp] private lemma toEA_wedgeVectorFields {m : ℕ} (U : Fin m → SmoothVF) (x : M) :
    toEA (wedgeVectorFields U) x = ιMulti ℝ m (fun j ↦ U j x) := by
  rw [toEA, wedgeVectorFields_apply, exteriorPower.ιMulti_apply_coe]
omit [BoundarylessManifold I M] in
private lemma wedge_sum_left {α : Type*} {k l : ℕ} (s : Finset α)
    (P : α → SmoothMultivector I M k) (Q : SmoothMultivector I M l) :
    (∑ i ∈ s, P i).wedge Q = ∑ i ∈ s, (P i).wedge Q := ext_toEA fun x ↦ by simp [Finset.sum_mul]
omit [BoundarylessManifold I M] in
private lemma wedge_sum_right {α : Type*} {k l : ℕ} (s : Finset α)
    (P : SmoothMultivector I M k) (Q : α → SmoothMultivector I M l) :
    P.wedge (∑ i ∈ s, Q i) = ∑ i ∈ s, P.wedge (Q i) := ext_toEA fun x ↦ by simp [Finset.mul_sum]
private lemma schoutenBracket_sum_left {α : Type*} {p q : ℕ} (s : Finset α)
    (P : α → SmoothMultivector I M (p + 1)) (Q : SmoothMultivector I M (q + 1)) :
    (∑ i ∈ s, P i).schoutenBracket Q = ∑ i ∈ s, (P i).schoutenBracket Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, schoutenBracket_add_left, ih]
private lemma schoutenBracket_sum_right {α : Type*} {p q : ℕ} (s : Finset α)
    (P : SmoothMultivector I M (p + 1)) (Q : α → SmoothMultivector I M (q + 1)) :
    P.schoutenBracket (∑ i ∈ s, Q i) = ∑ i ∈ s, P.schoutenBracket (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, schoutenBracket_add_right, ih]
private lemma toEA_schoutenBracket_castDegree_right {p m₁ m₂ : ℕ} (h : m₁ + 1 = m₂ + 1)
    (X : SmoothMultivector I M (p + 1)) (Q : SmoothMultivector I M (m₁ + 1)) (x : M) :
    toEA (X.schoutenBracket (Q.castDegree h)) x = toEA (X.schoutenBracket Q) x := by
  obtain rfl : m₁ = m₂ := by omega
  rfl
omit [BoundarylessManifold I M] in
private lemma wedge_wedgeVectorFields {k l : ℕ} (U : Fin k → SmoothVF) (V : Fin l → SmoothVF) :
    (wedgeVectorFields U).wedge (wedgeVectorFields V) = wedgeVectorFields (Fin.append U V) :=
  ext_toEA fun x ↦ by
    rw [toEA_wedge, toEA_wedgeVectorFields, toEA_wedgeVectorFields, toEA_wedgeVectorFields,
      ιMulti_mul_ιMulti]
    congr 1; ext i; cases i using Fin.addCases <;> simp

private lemma toEA_schoutenBracket_wedge_append {p q r : ℕ} (U : Fin (p + 1) → SmoothVF)
    (V : Fin (q + 1) → SmoothVF) (W : Fin (r + 1) → SmoothVF) (x : M) :
    toEA (SmoothMultivector.schoutenBracket (q := (q + 1) + r) (wedgeVectorFields U)
        ((wedgeVectorFields V).wedge (wedgeVectorFields W))) x =
      toEA ((wedgeVectorFields U).schoutenBracket (wedgeVectorFields V)) x *
        toEA (wedgeVectorFields W) x +
      ((-1 : ℝ) ^ (p * (q + 1))) • (toEA (wedgeVectorFields V) x *
        toEA ((wedgeVectorFields U).schoutenBracket (wedgeVectorFields W)) x) := by
  rw [wedge_wedgeVectorFields]
  have hcons1 {n : ℕ} (w : TangentSpace I x) (u : Fin n → TangentSpace I x) :
      ιMulti ℝ (n + 1) (Fin.cons w u) = ι ℝ w * ιMulti ℝ n u := by
    rw [ιMulti_succ_apply]; rfl
  have happ_pt {m₁ m₂ : ℕ} (u : Fin m₁ → SmoothVF) (v : Fin m₂ → SmoothVF) :
      (fun j ↦ Fin.append u v j x) = Fin.append (fun j ↦ u j x) (fun j ↦ v j x) := by
    ext j; cases j using Fin.addCases <;> simp
  have hcons_pt {n : ℕ} (w : SmoothVF) (u : Fin n → SmoothVF) :
      (fun j ↦ (Fin.cons w u : Fin (n + 1) → SmoothVF) j x) = Fin.cons (w x) (fun j ↦ u j x) := by
    ext j; cases j using Fin.cases <;> simp
  let VW := Fin.append V W
  simp only [schoutenBracket_wedgeVectorFields, toEA_sum, toEA_smul, toEA_wedgeVectorFields,
    Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (∑ i : Fin ((q + 1) + (r + 1)), _) = _; rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [smul_mul_assoc, Fin.append_left]
    have hrem : ((fun j ↦ (Fin.castAdd (r + 1) b).removeNth VW j x) ∘
          Fin.cast (by omega : q + (r + 1) = (q + 1) + r)) =
        Fin.append (fun k ↦ b.removeNth V k x) (fun m ↦ W m x) := by
      ext idx; cases idx using Fin.addCases with
      | left k =>
        simp only [Function.comp_apply, Fin.append_left, Fin.removeNth, Fin.succAbove]
        split_ifs with h1 h2 h2
        · exact congrArg (fun t ↦ VW t x) (Fin.ext rfl) |>.trans (Fin.append_left V W _ ▸ rfl)
        · exact (h2 h1).elim
        · exact (h1 h2).elim
        · exact congrArg (fun t ↦ VW t x) (Fin.ext rfl) |>.trans (Fin.append_left V W _ ▸ rfl)
      | right m =>
        rw [Fin.append_right]
        have hnot : ¬ ((Fin.cast (by omega : q + (r + 1) = (q + 1) + r)
            (Fin.natAdd q m)).castSucc < Fin.castAdd (r + 1) b) := by
          change ¬ (q + m.1 < b.1); have := b.2; omega
        simp only [Function.comp_apply, Fin.removeNth,
          Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hnot)]
        have hc : (Fin.cast (by omega : q + (r + 1) = (q + 1) + r) (Fin.natAdd q m)).succ =
            Fin.natAdd (q + 1) m := by apply Fin.ext; simp; omega
        change VW _ x = W m x; rw [hc]; exact congrArg (· x) (Fin.append_right V W m)
    rw [show (Fin.castAdd (r + 1) b : ℕ) = (b : ℕ) from rfl]; congr 1
    rw [hcons_pt, hcons_pt, hcons1, hcons1, happ_pt, happ_pt, ← ιMulti_mul_ιMulti,
      ← ιMulti_mul_ιMulti,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast (by omega : q + (r + 1) = (q + 1) + r)]
    change _ * (_ * ιMulti ℝ (q + (r + 1))
      ((fun j ↦ (Fin.castAdd (r + 1) b).removeNth VW j x) ∘ Fin.cast _)) = _
    rw [hrem, ← ιMulti_mul_ιMulti]; simp only [ContMDiffSection.coeFn_mk, mul_assoc]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [mul_smul_comm, smul_smul, Fin.append_right]
    have hrem : (fun idx : Fin ((q + 1) + r) ↦ (Fin.natAdd (q + 1) c).removeNth VW idx x) =
        Fin.append (fun k ↦ V k x) (fun m ↦ c.removeNth W m x) := by
      ext idx; cases idx using Fin.addCases with
      | left k =>
        rw [Fin.append_left]
        have hlt : (Fin.castAdd r k).castSucc < Fin.natAdd (q + 1) c := by
          change k.1 < (q + 1) + c.1; have := k.2; omega
        simp only [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hlt]
        exact congrArg (fun t ↦ VW t x) (Fin.ext rfl) |>.trans (Fin.append_left V W _ ▸ rfl)
      | right m =>
        rw [Fin.append_right]; simp only [Fin.removeNth, Fin.succAbove]
        split_ifs with h1 h2 h2
        · exact congrArg (fun t ↦ VW t x) (Fin.ext rfl) |>.trans (Fin.append_right V W _ ▸ rfl)
        · exfalso; change (q + 1) + m.1 < (q + 1) + c.1 at h1; change ¬ (m.1 < c.1) at h2; omega
        · exfalso; change ¬ ((q + 1) + m.1 < (q + 1) + c.1) at h1; change m.1 < c.1 at h2; omega
        · have hc : (Fin.natAdd (q + 1) m).succ = Fin.natAdd (q + 1) m.succ := by
            apply Fin.ext; simp; omega
          change VW _ x = W m.succ x; rw [hc]; exact congrArg (· x) (Fin.append_right V W m.succ)
    let Wac : SmoothVF := ⟨VectorField.mlieBracket I (U a) (W c),
      contMDiff_mlieBracket (U a).contMDiff (W c).contMDiff⟩
    rw [show (Fin.natAdd (q + 1) c : ℕ) = (q + 1) + (c : ℕ) from rfl, hcons_pt, hcons_pt, hcons1,
      hcons1, happ_pt, happ_pt, ← ιMulti_mul_ιMulti, ← ιMulti_mul_ιMulti]
    change _ • (_ * (_ * ιMulti ℝ ((q + 1) + r)
      (fun idx ↦ (Fin.natAdd (q + 1) c).removeNth VW idx x))) = _
    rw [hrem, ← ιMulti_mul_ιMulti]; simp only [ContMDiffSection.coeFn_mk]
    have hswap : (ι ℝ (Wac x) * ιMulti ℝ p (fun j ↦ a.removeNth U j x)) *
          ιMulti ℝ (q + 1) (fun k ↦ V k x) =
        ((-1 : ℝ) ^ ((q + 1) * (p + 1))) • (ιMulti ℝ (q + 1) (fun k ↦ V k x) *
          (ι ℝ (Wac x) * ιMulti ℝ p (fun j ↦ a.removeNth U j x))) := by
      rw [← hcons1]; exact TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul _ _
    have hassoc : ι ℝ (mlieBracket I (U a) (W c) x) *
          (ιMulti ℝ p (fun j ↦ a.removeNth U j x) *
            (ιMulti ℝ (q + 1) (fun k ↦ V k x) * ιMulti ℝ r (fun m ↦ c.removeNth W m x))) =
        ((ι ℝ (Wac x) * ιMulti ℝ p (fun j ↦ a.removeNth U j x)) *
          ιMulti ℝ (q + 1) (fun k ↦ V k x)) * ιMulti ℝ r (fun m ↦ c.removeNth W m x) := by
      simp only [mul_assoc, Wac, ContMDiffSection.coeFn_mk]
    rw [hassoc, hswap, smul_mul_assoc, smul_smul]; congr 1
    · rw [← pow_add, ← pow_add]; exact neg_one_pow_eq (k := q + 1) (by ring)
    · simp only [mul_assoc, Wac, ContMDiffSection.coeFn_mk]

/-- Graded Leibniz rule for the Schouten–Nijenhuis bracket:
`[X, Y ∧ Z]_S = [X, Y]_S ∧ Z + (-1)^{(k-1)l} Y ∧ [X, Z]_S` for `X ∈ 𝔛^k(M)` (`k = p + 1`),
`Y ∈ 𝔛^l(M)` (`l = q + 1`), and `Z ∈ 𝔛^m(M)` (`m = r + 1`). -/
theorem schoutenBracket_wedge {p q r : ℕ} (X : SmoothMultivector I M (p + 1))
    (Y : SmoothMultivector I M (q + 1)) (Z : SmoothMultivector I M (r + 1)) :
    (X.schoutenBracket
        ((Y.wedge Z).castDegree (by omega : (q + 1) + (r + 1) = (q + r + 1) + 1))).castDegree
      (by omega : p + (q + r + 1) + 1 = (p + q + 1) + (r + 1)) =
      (X.schoutenBracket Y).wedge Z + ((-1 : ℝ) ^ (p * (q + 1))) •
        (Y.wedge (X.schoutenBracket Z)).castDegree
          (by omega : (q + 1) + (p + r + 1) = (p + q + 1) + (r + 1)) := by
  refine ext_toEA fun x₀ ↦ ?_
  rw [toEA_castDegree,
    toEA_schoutenBracket_castDegree_right (m₁ := (q + 1) + r) _ X (Y.wedge Z) x₀]
  simp only [toEA_add, toEA_smul, toEA_castDegree, toEA_wedge]
  obtain ⟨nX, U, hX⟩ := exists_eventuallyEq_sum_wedgeVectorFields X x₀
  obtain ⟨nY, V, hY⟩ := exists_eventuallyEq_sum_wedgeVectorFields Y x₀
  obtain ⟨nZ, W, hZ⟩ := exists_eventuallyEq_sum_wedgeVectorFields Z x₀
  let X' := ∑ i : Fin nX, wedgeVectorFields (U i)
  let Y' := ∑ j : Fin nY, wedgeVectorFields (V j)
  let Z' := ∑ k : Fin nZ, wedgeVectorFields (W k)
  have hYZ : ∀ᶠ x in 𝓝 x₀, (Y.wedge Z) x = (Y'.wedge Z') x := by
    filter_upwards [hY, hZ] with x hxY hxZ; apply Subtype.ext
    change toEA (Y.wedge Z) x = toEA (Y'.wedge Z') x
    simp only [toEA_wedge, toEA_congr_pt hxY, toEA_congr_pt hxZ]; rfl
  rw [toEA_congr_pt (schoutenBracket_congr_eventuallyEq (q := (q + 1) + r) hX hYZ),
    toEA_congr_pt (schoutenBracket_congr_eventuallyEq hX hY),
    toEA_congr_pt (schoutenBracket_congr_eventuallyEq hX hZ),
    toEA_congr_pt hY.self_of_nhds, toEA_congr_pt hZ.self_of_nhds]
  dsimp only [X', Y', Z']
  simp_rw [wedge_sum_left, wedge_sum_right, schoutenBracket_sum_left (q := (q + 1) + r),
    schoutenBracket_sum_right (q := (q + 1) + r), schoutenBracket_sum_left,
    schoutenBracket_sum_right, toEA_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ toEA_schoutenBracket_wedge_append (U i) (V j) (W k) x₀

private lemma toEA_schoutenBracket_skew {p q : ℕ}
    (P : SmoothMultivector I M (p + 1)) (Q : SmoothMultivector I M (q + 1)) (x : M) :
    toEA (Q.schoutenBracket P) x = -((-1 : ℝ) ^ (p * q)) • toEA (P.schoutenBracket Q) x := by
  have hcast : (Q.schoutenBracket P).castDegree (by omega : q + p + 1 = p + q + 1) =
      -((-1 : ℝ) ^ (p * q) • (P.schoutenBracket Q)) := ext_of_bracket_eq fun f ↦ by
    rw [bracket_castDegree, schoutenBracket_skew_bracket, bracket_neg, bracket_smul_real, neg_smul,
      neg_one_pow_eq (b := p * q) (k := p + q + 2) (by ring)]
  simpa only [toEA_castDegree, toEA_neg, toEA_smul, neg_smul] using
    congrArg (fun R ↦ toEA R x) hcast
private lemma toEA_schoutenBracket_wedge {p q r m : ℕ} (hm : (q + 1) + (r + 1) = m + 1)
    (X : SmoothMultivector I M (p + 1)) (Y : SmoothMultivector I M (q + 1))
    (Z : SmoothMultivector I M (r + 1)) (x : M) :
    toEA (X.schoutenBracket ((Y.wedge Z).castDegree hm)) x =
      toEA (X.schoutenBracket Y) x * toEA Z x +
        ((-1 : ℝ) ^ (p * (q + 1))) • (toEA Y x * toEA (X.schoutenBracket Z) x) := by
  obtain rfl : m = q + r + 1 := by omega
  simpa only [toEA_castDegree, toEA_add, toEA_smul, toEA_wedge] using
    congrArg (fun R ↦ toEA R x) (schoutenBracket_wedge X Y Z)
private lemma toEA_wedge_schoutenBracket {p b c m : ℕ} (hm : (b + 1) + (c + 1) = m + 1)
    (B : SmoothMultivector I M (b + 1)) (C : SmoothMultivector I M (c + 1))
    (A : SmoothMultivector I M (p + 1)) (x : M) :
    toEA (((B.wedge C).castDegree hm).schoutenBracket A) x =
      toEA B x * toEA (C.schoutenBracket A) x +
        ((-1 : ℝ) ^ (p * (c + 1))) • (toEA (B.schoutenBracket A) x * toEA C x) := by
  obtain rfl : m = b + c + 1 := by omega
  rw [toEA_schoutenBracket_skew A ((B.wedge C).castDegree hm) x,
    toEA_schoutenBracket_wedge hm A B C x,
    toEA_schoutenBracket_skew B A x, toEA_schoutenBracket_skew C A x]
  simp only [smul_add, neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, neg_neg]
  have hs1 : (-1 : ℝ) ^ (p * (b + c + 1)) * (-1 : ℝ) ^ (b * p) = (-1 : ℝ) ^ (p * (c + 1)) := by
    rw [← pow_add]; exact neg_one_pow_eq (k := p * b) (by ring)
  have hs2 :
      (-1 : ℝ) ^ (p * (b + c + 1)) * ((-1 : ℝ) ^ (p * (b + 1)) * (-1 : ℝ) ^ (c * p)) = 1 := by
    rw [← pow_add, ← pow_add, show (1 : ℝ) = (-1 : ℝ) ^ 0 from rfl]
    exact neg_one_pow_eq (k := p * b + p * c + p) (by ring)
  rw [hs1, hs2, one_smul]; abel
private def jacobiEA {p q r : ℕ} (X : SmoothMultivector I M (p + 1))
    (Y : SmoothMultivector I M (q + 1)) (Z : SmoothMultivector I M (r + 1)) (x : M) :
    ExteriorAlgebra ℝ (TangentSpace I x) :=
  ((-1 : ℝ) ^ (p * r)) • toEA (X.schoutenBracket (Y.schoutenBracket Z)) x +
    ((-1 : ℝ) ^ (q * p)) • toEA (Y.schoutenBracket (Z.schoutenBracket X)) x +
    ((-1 : ℝ) ^ (r * q)) • toEA (Z.schoutenBracket (X.schoutenBracket Y)) x
private lemma jacobiEA_cyclic {p q r : ℕ} (X : SmoothMultivector I M (p + 1))
    (Y : SmoothMultivector I M (q + 1)) (Z : SmoothMultivector I M (r + 1)) (x : M) :
    jacobiEA Y Z X x = jacobiEA X Y Z x := by dsimp only [jacobiEA]; abel
private lemma jacobiEA_wedge_right {p q r₁ r₂ m : ℕ} (hm : (r₁ + 1) + (r₂ + 1) = m + 1)
    (X : SmoothMultivector I M (p + 1)) (Y : SmoothMultivector I M (q + 1))
    (Z₁ : SmoothMultivector I M (r₁ + 1)) (Z₂ : SmoothMultivector I M (r₂ + 1)) (x : M) :
    jacobiEA X Y ((Z₁.wedge Z₂).castDegree hm) x =
      ((-1 : ℝ) ^ (p * (r₂ + 1))) • (jacobiEA X Y Z₁ x * toEA Z₂ x) +
      ((-1 : ℝ) ^ (q * (r₁ + 1))) • (toEA Z₁ x * jacobiEA X Y Z₂ x) := by
  obtain rfl : m = r₁ + r₂ + 1 := by omega
  have hYZ : Y.schoutenBracket ((Z₁.wedge Z₂).castDegree hm) =
      (((Y.schoutenBracket Z₁).wedge Z₂).castDegree
        (by omega : (q + r₁ + 1) + (r₂ + 1) = (q + (r₁ + r₂ + 1)) + 1)) +
      ((-1 : ℝ) ^ (q * (r₁ + 1))) • ((Z₁.wedge (Y.schoutenBracket Z₂)).castDegree
        (by omega : (r₁ + 1) + (q + r₂ + 1) = (q + (r₁ + r₂ + 1)) + 1)) :=
    ext_toEA fun y ↦ by simp [toEA_schoutenBracket_wedge hm Y Z₁ Z₂ y]
  have hZX : ((Z₁.wedge Z₂).castDegree hm).schoutenBracket X =
      ((Z₁.wedge (Z₂.schoutenBracket X)).castDegree
        (by omega : (r₁ + 1) + (r₂ + p + 1) = ((r₁ + r₂ + 1) + p) + 1)) +
      ((-1 : ℝ) ^ (p * (r₂ + 1))) • (((Z₁.schoutenBracket X).wedge Z₂).castDegree
        (by omega : (r₁ + p + 1) + (r₂ + 1) = ((r₁ + r₂ + 1) + p) + 1)) :=
    ext_toEA fun y ↦ by simp [toEA_wedge_schoutenBracket hm Z₁ Z₂ X y]
  dsimp only [jacobiEA]; conv_rhs => arg 1; arg 2; rw [add_mul, add_mul]
  conv_rhs => arg 2; arg 2; rw [mul_add, mul_add]
  rw [hYZ, hZX, schoutenBracket_add_right, schoutenBracket_smul_right,
    schoutenBracket_add_right, schoutenBracket_smul_right, toEA_add, toEA_smul, toEA_add, toEA_smul,
    toEA_schoutenBracket_wedge _ X (Y.schoutenBracket Z₁) Z₂ x,
    toEA_schoutenBracket_wedge _ X Z₁ (Y.schoutenBracket Z₂) x,
    toEA_schoutenBracket_wedge _ Y Z₁ (Z₂.schoutenBracket X) x,
    toEA_schoutenBracket_wedge _ Y (Z₁.schoutenBracket X) Z₂ x,
    toEA_wedge_schoutenBracket _ Z₁ Z₂ (X.schoutenBracket Y) x,
    toEA_schoutenBracket_skew X Z₂ x, toEA_schoutenBracket_skew X Z₁ x]
  simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_neg, neg_smul, smul_smul,
    mul_neg, neg_mul]
  have ha1 : (-1 : ℝ) ^ (p * (r₁ + r₂ + 1)) =
      (-1 : ℝ) ^ (p * (r₂ + 1)) * (-1 : ℝ) ^ (p * r₁) := by rw [← pow_add]; congr 1; ring
  have ha3 : (-1 : ℝ) ^ ((r₁ + r₂ + 1) * q) * (-1 : ℝ) ^ ((p + q) * (r₂ + 1)) =
      (-1 : ℝ) ^ (p * (r₂ + 1)) * (-1 : ℝ) ^ (r₁ * q) := by
    rw [← pow_add, ← pow_add]; exact neg_one_pow_eq (k := q * (r₂ + 1)) (by ring)
  have hb1 :
      (-1 : ℝ) ^ (p * (r₁ + r₂ + 1)) * ((-1 : ℝ) ^ (q * (r₁ + 1)) * (-1 : ℝ) ^ (p * (r₁ + 1))) =
      (-1 : ℝ) ^ (q * (r₁ + 1)) * (-1 : ℝ) ^ (p * r₂) := by
    rw [← pow_add, ← pow_add, ← pow_add]; exact neg_one_pow_eq (k := p * (r₁ + 1)) (by ring)
  have hb3 : (-1 : ℝ) ^ ((r₁ + r₂ + 1) * q) =
      (-1 : ℝ) ^ (q * (r₁ + 1)) * (-1 : ℝ) ^ (r₂ * q) := by rw [← pow_add]; congr 1; ring
  have hc : (-1 : ℝ) ^ (p * (r₁ + r₂ + 1)) * (-1 : ℝ) ^ (p * (q + r₁ + 1)) =
      (-1 : ℝ) ^ (q * p) * (-1 : ℝ) ^ (p * r₂) := by
    rw [← pow_add, ← pow_add]; exact neg_one_pow_eq (k := p * (r₁ + 1)) (by ring)
  have hd : (-1 : ℝ) ^ (q * p) * ((-1 : ℝ) ^ (p * (r₂ + 1)) *
        ((-1 : ℝ) ^ (q * (r₁ + p + 1)) * (-1 : ℝ) ^ (p * r₁))) =
      (-1 : ℝ) ^ (p * (r₁ + r₂ + 1)) * (-1 : ℝ) ^ (q * (r₁ + 1)) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; exact neg_one_pow_eq (k := q * p) (by ring)
  rw [hc, hd, hb1, ha1, ha3, hb3]; module
private lemma jacobiEA_eq_zero_of_ofVectorField_right {p q : ℕ}
    (X : SmoothMultivector I M (p + 1)) (Y : SmoothMultivector I M (q + 1))
    (h1 : ∀ (w : SmoothVF) (x : M), jacobiEA X Y (ofVectorField w) x = 0) :
    ∀ {r : ℕ} (Z : SmoothMultivector I M (r + 1)) (x₀ : M), jacobiEA X Y Z x₀ = 0 := by
  have hwedge : ∀ (r : ℕ) (W : Fin (r + 1) → SmoothVF) (x : M),
      jacobiEA X Y (wedgeVectorFields W) x = 0 := by
    intro r; induction r with
    | zero =>
      intro W x
      have hW0 : wedgeVectorFields W = ofVectorField (W 0) :=
        SmoothMultivector.ext (funext fun y ↦ by
          rw [wedgeVectorFields_apply, ofVectorField_apply, exteriorPower.oneEquiv_symm_apply]
          congr 1; ext j; fin_cases j; rfl)
      rw [hW0]; exact h1 (W 0) x
    | succ r' ih =>
      intro W x
      have hW_split : wedgeVectorFields W =
          (((ofVectorField (W 0)).wedge (wedgeVectorFields (fun j : Fin (r' + 1) ↦ W j.succ)))
            |>.castDegree (by omega : 1 + (r' + 1) = (r' + 1) + 1)) := by
        have hof : ofVectorField (W 0) = wedgeVectorFields (fun _ : Fin 1 ↦ W 0) :=
          SmoothMultivector.ext (funext fun y ↦ by
            rw [ofVectorField_apply, wedgeVectorFields_apply, exteriorPower.oneEquiv_symm_apply])
        rw [hof, wedge_wedgeVectorFields]
        have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (T : Fin m₁ → SmoothVF),
            (wedgeVectorFields T).castDegree h = wedgeVectorFields (T ∘ finCongr h.symm) := by
          intro _ _ h _; subst h; rfl
        rw [hcast]; congr 1; refine funext fun j ↦ ?_; cases j using Fin.cases with
        | zero => rfl
        | succ k =>
          have hkc : finCongr (by omega : (r' + 1) + 1 = 1 + (r' + 1)) k.succ = Fin.natAdd 1 k := by
            apply Fin.ext; simp; omega
          simp only [Function.comp_apply, hkc, Fin.append_right]
      rw [hW_split, jacobiEA_wedge_right _ X Y (ofVectorField (W 0))
        (wedgeVectorFields (fun j : Fin (r' + 1) ↦ W j.succ)) x,
        h1 (W 0) x, ih (fun j ↦ W j.succ) x, zero_mul, mul_zero, smul_zero, smul_zero, add_zero]
  intro r Z x₀
  obtain ⟨nZ, W, hZ⟩ := exists_eventuallyEq_sum_wedgeVectorFields Z x₀
  let Z' := ∑ k : Fin nZ, wedgeVectorFields (W k)
  have hYZ : ∀ᶠ x in 𝓝 x₀, (Y.schoutenBracket Z) x = (Y.schoutenBracket Z') x := by
    filter_upwards [eventually_eventually_nhds.mpr hZ] with x hx
    exact schoutenBracket_congr_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) hx
  have hZX : ∀ᶠ x in 𝓝 x₀, (Z.schoutenBracket X) x = (Z'.schoutenBracket X) x := by
    filter_upwards [eventually_eventually_nhds.mpr hZ] with x hx
    exact schoutenBracket_congr_eventuallyEq hx (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcongr : jacobiEA X Y Z x₀ = jacobiEA X Y Z' x₀ := by
    dsimp only [jacobiEA, toEA]
    rw [schoutenBracket_congr_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) hYZ,
      schoutenBracket_congr_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) hZX,
      schoutenBracket_congr_eventuallyEq hZ (Filter.Eventually.of_forall fun _ ↦ rfl)]
  rw [hcongr]; dsimp only [Z', jacobiEA]
  simp only [schoutenBracket_sum_right, schoutenBracket_sum_left, toEA_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ ↦ hwedge r (W k) x₀
private lemma jacobiEA_ofVectorField (u v w : SmoothVF) (x : M) :
    jacobiEA (ofVectorField u) (ofVectorField v) (ofVectorField w) x = 0 := by
  have hlie_eval (a b : SmoothVF) (g : C^∞⟮I, M; ℝ⟯) :
      vectorFieldDerivation
        ⟨VectorField.mlieBracket I a b, contMDiff_mlieBracket a.contMDiff b.contMDiff⟩ g =
      vectorFieldDerivation a (vectorFieldDerivation b g) -
        vectorFieldDerivation b (vectorFieldDerivation a g) := by
    ext y; rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
    dsimp only [ContMDiffSection.coeFn_mk]
    have hl := Derivation.vectorField_lie (I := I) (vectorFieldDerivation a)
      (vectorFieldDerivation b) y
    rw [funext a.vectorField_vectorFieldDerivation,
      funext b.vectorField_vectorFieldDerivation] at hl
    rw [← hl, Derivation.mvfderiv_vectorField, Derivation.commutator_apply,
      ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hsum :
      (ofVectorField u).schoutenBracket ((ofVectorField v).schoutenBracket (ofVectorField w)) +
      (ofVectorField v).schoutenBracket ((ofVectorField w).schoutenBracket (ofVectorField u)) +
      (ofVectorField w).schoutenBracket ((ofVectorField u).schoutenBracket (ofVectorField v)) =
      0 := ext_of_bracket_eq fun f ↦ by
    simp only [bracket_add, bracket_zero, schoutenBracket_ofVectorField, bracket_ofVectorField,
      hlie_eval, map_sub]; abel
  simpa only [jacobiEA, Nat.zero_mul, pow_zero, one_smul, toEA_add, toEA_zero] using
    congrArg (fun R ↦ toEA R x) hsum

/-- Graded Jacobi identity for the Schouten–Nijenhuis bracket:
`(-1)^{(k-1)(m-1)} [X, [Y, Z]_S]_S + (-1)^{(l-1)(k-1)} [Y, [Z, X]_S]_S +`
`(-1)^{(m-1)(l-1)} [Z, [X, Y]_S]_S = 0` for `X ∈ 𝔛^k(M)` (`k = p + 1`),
`Y ∈ 𝔛^l(M)` (`l = q + 1`), and `Z ∈ 𝔛^m(M)` (`m = r + 1`). -/
theorem schoutenBracket_jacobi {p q r : ℕ} (X : SmoothMultivector I M (p + 1))
    (Y : SmoothMultivector I M (q + 1)) (Z : SmoothMultivector I M (r + 1)) :
    ((-1 : ℝ) ^ (p * r)) • (X.schoutenBracket (Y.schoutenBracket Z)).castDegree
        (by omega : p + (q + r) + 1 = p + q + r + 1) +
      ((-1 : ℝ) ^ (q * p)) • (Y.schoutenBracket (Z.schoutenBracket X)).castDegree
        (by omega : q + (r + p) + 1 = p + q + r + 1) +
      ((-1 : ℝ) ^ (r * q)) • (Z.schoutenBracket (X.schoutenBracket Y)).castDegree
        (by omega : r + (p + q) + 1 = p + q + r + 1) = 0 := by
  have step1 (u v : SmoothVF) {r' : ℕ} (Z' : SmoothMultivector I M (r' + 1)) (x : M) :
      jacobiEA (ofVectorField u) (ofVectorField v) Z' x = 0 :=
    jacobiEA_eq_zero_of_ofVectorField_right (ofVectorField u) (ofVectorField v)
      (fun w x ↦ jacobiEA_ofVectorField u v w x) Z' x
  have step2 {r' : ℕ} (Z' : SmoothMultivector I M (r' + 1)) (u : SmoothVF)
      {q' : ℕ} (Y' : SmoothMultivector I M (q' + 1)) (x : M) :
      jacobiEA Z' (ofVectorField u) Y' x = 0 :=
    jacobiEA_eq_zero_of_ofVectorField_right Z' (ofVectorField u)
      (fun v x ↦ (jacobiEA_cyclic Z' (ofVectorField u) (ofVectorField v) x).symm.trans
        (step1 u v Z' x)) Y' x
  have step3 {q' r' : ℕ} (Y' : SmoothMultivector I M (q' + 1)) (Z' : SmoothMultivector I M (r' + 1))
      {p' : ℕ} (X' : SmoothMultivector I M (p' + 1)) (x : M) : jacobiEA Y' Z' X' x = 0 :=
    jacobiEA_eq_zero_of_ofVectorField_right Y' Z'
      (fun u x ↦ (jacobiEA_cyclic Y' Z' (ofVectorField u) x).symm.trans (step2 Z' u Y' x)) X' x
  refine ext_toEA fun x ↦ ?_; simp only [toEA_add, toEA_smul, toEA_zero, toEA_castDegree]
  exact (jacobiEA_cyclic X Y Z x).symm.trans (step3 Y Z X x)

end GradedIdentities

/-! ### Nambu–Poisson Lie-derivative invariance, constants of motion, and Weitzenböck bridge -/

section NambuHamiltonian

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Each generating function `f_i` of the Hamiltonian vector field `X_{f₁, …, f_r}` is a constant
of motion. -/
theorem isConstantOfMotion_hamiltonianVectorFieldOf_self {r : ℕ}
    (𝒩 : SmoothMultivector I M (r + 1)) (f : Fin r → C^∞⟮I, M; ℝ⟯) (i : Fin r) :
    IsConstantOfMotion (𝒩.hamiltonianVectorFieldOf f) (f i) := by
  change vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) (f i) = 0
  rw [vectorFieldDerivation_hamiltonianVectorFieldOf]
  have hswap : Fin.snoc f (f i) ∘ Equiv.swap i.castSucc (Fin.last r) = Fin.snoc f (f i) := by
    ext k; by_cases hk1 : k = i.castSucc
    · subst hk1; simp
    · by_cases hk2 : k = Fin.last r
      · subst hk2; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have hp := 𝒩.bracket_comp_perm (Fin.snoc f (f i)) (Equiv.swap i.castSucc (Fin.last r))
  rw [hswap, Equiv.Perm.sign_swap (Fin.castSucc_ne_last i)] at hp
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hp
  ext x; have hx := DFunLike.congr_fun hp x
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.neg_apply, Pi.zero_apply] at hx ⊢
  linarith

/-- `L_{X_{f₁, …, f_r}} N = 0` holds if and only if `X_{f₁, …, f_r}` acts as a derivation of the
`(r + 1)`-ary bracket. -/
theorem lieDeriv_hamiltonianVectorFieldOf_eq_zero_iff_derivation {r : ℕ}
    (N : SmoothMultivector I M (r + 1)) (f : Fin r → C^∞⟮I, M; ℝ⟯) :
    N.lieDeriv (N.hamiltonianVectorFieldOf f) = 0 ↔
      ∀ g : Fin (r + 1) → C^∞⟮I, M; ℝ⟯,
        vectorFieldDerivation (N.hamiltonianVectorFieldOf f) (N.bracket g) =
          ∑ j : Fin (r + 1), N.bracket (Function.update g j
            (vectorFieldDerivation (N.hamiltonianVectorFieldOf f) (g j))) := by
  refine ⟨fun h0 g ↦ ?_, fun hder ↦ ext_of_bracket_eq fun g ↦ ?_⟩
  · have hg := congrArg (fun P ↦ P.bracket g) h0
    rw [bracket_lieDeriv, bracket_zero] at hg; exact sub_eq_zero.mp hg
  · rw [bracket_lieDeriv, bracket_zero, sub_eq_zero]; exact hder g

/-- Lie-derivative characterization of Nambu–Poisson tensors: `N ∈ 𝔛^{r+1}(M)` satisfies
Takhtajan's Fundamental Identity (`IsNambuPoisson`) if and only if `L_{X_{f₁, …, f_r}} N = 0` for
all `r`-tuples of smooth functions `f`. -/
theorem isNambuPoisson_iff_forall_lieDeriv_hamiltonianVectorFieldOf_eq_zero {r : ℕ}
    (N : SmoothMultivector I M (r + 1)) :
    N.IsNambuPoisson ↔
      ∀ f : Fin r → C^∞⟮I, M; ℝ⟯, N.lieDeriv (N.hamiltonianVectorFieldOf f) = 0 := by
  change (∀ (f : Fin r → C^∞⟮I, M; ℝ⟯) (g : Fin (r + 1) → C^∞⟮I, M; ℝ⟯),
      N.bracket (Fin.snoc f (N.bracket g)) =
        ∑ j : Fin (r + 1), N.bracket (Function.update g j (N.bracket (Fin.snoc f (g j))))) ↔ _
  simp only [lieDeriv_hamiltonianVectorFieldOf_eq_zero_iff_derivation,
    vectorFieldDerivation_hamiltonianVectorFieldOf]

/-- Closure of constants of motion under a Nambu–Poisson bracket: if `N` is a Nambu–Poisson
`(r + 1)`-tensor and `g₀, …, g_r` are constants of motion of `X_{f₁, …, f_r}`, then
`{g₀, …, g_r}` is also a constant of motion of `X_{f₁, …, f_r}`. -/
theorem isConstantOfMotion_bracket_of_isNambuPoisson {r : ℕ}
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson)
    (f : Fin r → C^∞⟮I, M; ℝ⟯) {g : Fin (r + 1) → C^∞⟮I, M; ℝ⟯}
    (hg : ∀ j : Fin (r + 1), IsConstantOfMotion (N.hamiltonianVectorFieldOf f) (g j)) :
    IsConstantOfMotion (N.hamiltonianVectorFieldOf f) (N.bracket g) := by
  change vectorFieldDerivation (N.hamiltonianVectorFieldOf f) (N.bracket g) = 0
  have hlie := (isNambuPoisson_iff_forall_lieDeriv_hamiltonianVectorFieldOf_eq_zero N).mp hN f
  rw [(lieDeriv_hamiltonianVectorFieldOf_eq_zero_iff_derivation N f).mp hlie g]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hgj : vectorFieldDerivation (N.hamiltonianVectorFieldOf f) (g j) = (0 : ℝ) • g j := by
    rw [zero_smul]; exact hg j
  rw [hgj, N.bracket_update_smul, zero_smul]

/-- Pointwise identification of `X_{f₁, …, f_r}(x)` with the algebraic contraction
`exteriorPower.contract ℝ (TangentSpace I x) r (df₁(x) ∧ ⋯ ∧ df_r(x)) (𝒩 x)`. -/
theorem hamiltonianVectorFieldOf_apply_eq_contract {r : ℕ}
    (𝒩 : SmoothMultivector I M (r + 1)) (f : Fin r → C^∞⟮I, M; ℝ⟯) (x : M) :
    𝒩.hamiltonianVectorFieldOf f x =
      exteriorPower.contract ℝ (TangentSpace I x) r
        (exteriorPower.ιMulti ℝ r (fun i ↦ covectorOfFunction (f i) x)) (𝒩 x) := by
  let bx : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  apply bx.repr.injective; ext a
  rw [← Module.Basis.dualBasis_apply, ← Module.Basis.dualBasis_apply,
    exteriorPower.apply_contract_ιMulti]
  obtain ⟨g, -, hg⟩ := exists_covectorOfFunction_eq (I := I) (m := 1) x (fun _ ↦ bx.dualBasis a)
  rw [← hg 0, covectorOfFunction_apply, 𝒩.mvfderiv_hamiltonianVectorFieldOf f (g 0) x,
    bracket_apply, multivectorEval_def]
  congr 3; refine funext fun k ↦ ?_; cases k using Fin.lastCases <;> simp

private lemma multivectorEval_wedge_oneEquiv_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ℕ} (w : V) (θ : ⋀[ℝ]^r V) (γ : Fin (r + 1) → Dual ℝ V) :
    multivectorEval (1 + r) (exteriorPower.wedge ℝ V 1 r ((exteriorPower.oneEquiv ℝ V).symm w) θ)
        (γ ∘ finCongr (Nat.add_comm 1 r)) =
      ∑ j : Fin (r + 1), (-1 : ℝ) ^ (j : ℕ) * γ j w * multivectorEval r θ (γ ∘ j.succAbove) := by
  have hθ : θ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ r)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.wedge_ιMulti, multivectorEval_ιMulti]
    let e : Fin (r + 1) ≃ Fin (1 + r) := finCongr (Nat.add_comm r 1)
    rw [← Matrix.det_reindex_self e.symm]
    have hmat : (Matrix.reindex e.symm e.symm
          (Matrix.of fun i k : Fin (1 + r) ↦
            (γ ∘ finCongr (Nat.add_comm 1 r)) i (Fin.append (fun _ : Fin 1 ↦ w) u k))) =
        Matrix.of fun i k : Fin (r + 1) ↦ γ i ((Fin.cons w u : Fin (r + 1) → V) k) := by
      ext i k; simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.of_apply, Function.comp_apply]
      rw [show finCongr (Nat.add_comm 1 r) (e i) = i from Fin.ext rfl]
      cases k using Fin.cases with
      | zero =>
        rw [show e 0 = Fin.castAdd r (0 : Fin 1) from Fin.ext rfl, Fin.append_left, Fin.cons_zero]
      | succ m =>
        have hm : e m.succ = Fin.natAdd 1 m := by apply Fin.ext; simp [e]; omega
        rw [hm, Fin.append_right, Fin.cons_succ]
    rw [hmat, Matrix.det_succ_column_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [multivectorEval_ιMulti]; simp only [Matrix.of_apply, Fin.cons_zero, Matrix.submatrix]; rfl
  | zero => rw [map_zero, multivectorEval_zero]; simp
  | add x y _ _ hx hy =>
    rw [map_add, multivectorEval_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [multivectorEval_add, mul_add]
  | smul c x _ hx =>
    rw [map_smul, multivectorEval_smul, hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [multivectorEval_smul]; ring
private lemma multivectorEval_update_eq_interiorCovector {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : ℕ} (θ : ⋀[ℝ]^(r + 1) V) (α : Dual ℝ V) (γ : Fin (r + 1) → Dual ℝ V) (j : Fin (r + 1)) :
    multivectorEval (r + 1) θ (Function.update γ j α) =
      (-1 : ℝ) ^ (j : ℕ) * multivectorEval r (interiorCovector α θ) (γ ∘ j.succAbove) := by
  have hθ : θ ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ (r + 1))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [multivectorEval_ιMulti, interiorCovector_ιMulti, Matrix.det_succ_row _ j,
      multivectorEval_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← multivectorEval_def, multivectorEval_ιMulti, pow_add]
    have hsub : (Matrix.of fun i m : Fin (r + 1) ↦ Function.update γ j α i (u m)).submatrix
          j.succAbove k.succAbove =
        Matrix.of fun a b : Fin r ↦ (γ ∘ j.succAbove) a (k.removeNth u b) := by
      ext a b; simp only [Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
        Fin.removeNth, Function.update_of_ne (Fin.succAbove_ne j a)]
    simp only [Matrix.of_apply, Function.update_self] at hsub ⊢; rw [hsub]; ring
  | zero =>
    rw [show interiorCovector α (0 : ⋀[ℝ]^(r + 1) V) = 0 from Subtype.ext (by simp),
      multivectorEval_zero, multivectorEval_zero, mul_zero]
  | add x y _ _ hx hy =>
    rw [show interiorCovector α (x + y) = interiorCovector α x + interiorCovector α y from
      Subtype.ext (by simp), multivectorEval_add, multivectorEval_add, hx, hy, mul_add]
  | smul c x _ hx =>
    rw [show interiorCovector α (c • x) = c • interiorCovector α x from Subtype.ext (by simp),
      multivectorEval_smul, multivectorEval_smul, hx]; ring
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma snoc_update_zero {α : Type*} {r : ℕ} [NeZero r] (f : Fin r → α) (a b : α) :
    (Fin.snoc (Function.update f 0 a) b : Fin (r + 1) → α) =
      Function.update (Fin.snoc f b : Fin (r + 1) → α) 0 a := by
  ext k; cases k using Fin.lastCases with
  | last =>
    have hne : Fin.last r ≠ (0 : Fin (r + 1)) := fun h ↦ NeZero.ne r (congrArg Fin.val h)
    simp [hne]
  | cast m =>
    by_cases hm : m = 0
    · subst hm; have h0c : (0 : Fin r).castSucc = (0 : Fin (r + 1)) := rfl
      rw [h0c, Function.update_self, ← h0c, Fin.snoc_castSucc, Function.update_self]
    · have hmc : m.castSucc ≠ (0 : Fin (r + 1)) :=
        fun h' ↦ hm (Fin.ext (by simpa using congrArg Fin.val h'))
      rw [Function.update_of_ne hmc, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.update_of_ne hm]

/-- Manifold-to-Weitzenböck quadratic contraction identity: for every Nambu–Poisson
`(r + 1)`-multivector field `N` (`r ≥ 1`), point `x₀ : M`, covector `α ∈ T^*_{x₀} M`, and
`r`-tuple `δ : Fin r → T^*_{x₀} M`,
`(contract (δ₀ ∧ ⋯ ∧ δ_{r-1}) (N x₀)) ∧ (i(α) (N x₀)) +`
`(contract (α ∧ δ₁ ∧ ⋯ ∧ δ_{r-1}) (N x₀)) ∧ (i(δ₀) (N x₀)) = 0`. -/
theorem IsNambuPoisson.contract_wedge_interiorCovector_add_eq_zero {r : ℕ} [NeZero r]
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) (x₀ : M)
    (α : Dual ℝ (TangentSpace I x₀)) (δ : Fin r → Dual ℝ (TangentSpace I x₀)) :
    exteriorPower.wedge ℝ (TangentSpace I x₀) 1 r
        ((exteriorPower.oneEquiv ℝ (TangentSpace I x₀)).symm
          (exteriorPower.contract ℝ (TangentSpace I x₀) r (exteriorPower.ιMulti ℝ r δ) (N x₀)))
        (interiorCovector α (N x₀)) +
      exteriorPower.wedge ℝ (TangentSpace I x₀) 1 r
        ((exteriorPower.oneEquiv ℝ (TangentSpace I x₀)).symm
          (exteriorPower.contract ℝ (TangentSpace I x₀) r
            (exteriorPower.ιMulti ℝ r (Function.update δ 0 α)) (N x₀)))
        (interiorCovector (δ 0) (N x₀)) = 0 := by
  obtain ⟨uF, hu0', hdu'⟩ := exists_covectorOfFunction_eq (I := I) (m := 1) x₀ (fun _ ↦ α)
  obtain ⟨f, hf0, hdf⟩ := exists_covectorOfFunction_eq (I := I) x₀ δ
  let u : C^∞⟮I, M; ℝ⟯ := uF 0; let v : C^∞⟮I, M; ℝ⟯ := f 0
  have hu0 : u x₀ = 0 := hu0' 0; have hdu : covectorOfFunction u x₀ = α := hdu' 0
  have hv0 : v x₀ = 0 := hf0 0; have hdv : covectorOfFunction v x₀ = δ 0 := hdf 0
  let f_uv : Fin r → C^∞⟮I, M; ℝ⟯ := Function.update f 0 (u * v)
  let Y := N.hamiltonianVectorFieldOf f; let Z := N.hamiltonianVectorFieldOf (Function.update f 0 u)
  let X_uv := N.hamiltonianVectorFieldOf f_uv
  have hX_leib (h : C^∞⟮I, M; ℝ⟯) :
      vectorFieldDerivation X_uv h =
        u * vectorFieldDerivation Y h + v * vectorFieldDerivation Z h := by
    dsimp only [X_uv, Y, Z, f_uv, v]
    rw [vectorFieldDerivation_hamiltonianVectorFieldOf,
      vectorFieldDerivation_hamiltonianVectorFieldOf,
      vectorFieldDerivation_hamiltonianVectorFieldOf,
      snoc_update_zero, N.bracket_update_mul, ← snoc_update_zero, ← snoc_update_zero,
      Function.update_eq_self 0 f]
  have hX_zero (h : C^∞⟮I, M; ℝ⟯) : vectorFieldDerivation X_uv h x₀ = 0 := by
    rw [hX_leib h, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
      Pi.add_apply, Pi.mul_apply, Pi.mul_apply, hu0, hv0, zero_mul, zero_mul, add_zero]
  have hlie := (isNambuPoisson_iff_forall_lieDeriv_hamiltonianVectorFieldOf_eq_zero N).mp hN f_uv
  have hder := (lieDeriv_hamiltonianVectorFieldOf_eq_zero_iff_derivation N f_uv).mp hlie
  have hYx : Y x₀ =
      exteriorPower.contract ℝ (TangentSpace I x₀) r (exteriorPower.ιMulti ℝ r δ) (N x₀) := by
    dsimp only [Y]; rw [hamiltonianVectorFieldOf_apply_eq_contract]; congr 3; exact funext hdf
  have hZx : Z x₀ = exteriorPower.contract ℝ (TangentSpace I x₀) r
        (exteriorPower.ιMulti ℝ r (Function.update δ 0 α)) (N x₀) := by
    dsimp only [Z]; rw [hamiltonianVectorFieldOf_apply_eq_contract]; congr 3
    refine funext fun i ↦ ?_; by_cases hi : i = 0
    · subst hi; simp [hdu]
    · simp [hi, hdf i]
  rw [← hYx, ← hZx]; refine eq_of_multivectorEval_eq (I := I) fun γ' ↦ ?_
  let γ : Fin (r + 1) → Dual ℝ (TangentSpace I x₀) := γ' ∘ finCongr (Nat.add_comm r 1)
  rw [show γ' = γ ∘ finCongr (Nat.add_comm 1 r) by ext k; rfl, multivectorEval_add,
    multivectorEval_zero, multivectorEval_wedge_oneEquiv_symm, multivectorEval_wedge_oneEquiv_symm,
    ← Finset.sum_add_distrib]
  obtain ⟨g, -, hdg⟩ := exists_covectorOfFunction_eq (I := I) x₀ γ
  have hsum0 := DFunLike.congr_fun (hder g) x₀
  change vectorFieldDerivation X_uv (N.bracket g) x₀ = _ at hsum0
  rw [hX_zero (N.bracket g), ContMDiffMap.coe_sum, Finset.sum_apply] at hsum0
  rw [← hsum0.symm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hX_leib (g j), N.bracket_update_add, N.bracket_update_mul, N.bracket_update_mul]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    hu0, hv0, zero_mul, zero_add]
  have hYgj : vectorFieldDerivation Y (g j) x₀ = γ j (Y x₀) := by
    rw [← hdg j, covectorOfFunction_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hZgj : vectorFieldDerivation Z (g j) x₀ = γ j (Z x₀) := by
    rw [← hdg j, covectorOfFunction_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
  have hN_upd (w : C^∞⟮I, M; ℝ⟯) (β : Dual ℝ (TangentSpace I x₀))
      (hw : covectorOfFunction w x₀ = β) :
      N.bracket (Function.update g j w) x₀ =
        (-1 : ℝ) ^ (j : ℕ) * multivectorEval r (interiorCovector β (N x₀)) (γ ∘ j.succAbove) := by
    rw [bracket_apply]
    have hupd : (fun k ↦ covectorOfFunction (Function.update g j w k) x₀) =
        Function.update γ j β := by
      ext k; by_cases hk : k = j
      · subst hk; simp [hw]
      · simp [hk, hdg k]
    rw [hupd, multivectorEval_update_eq_interiorCovector]
  rw [hYgj, hZgj, hN_upd u α hdu, hN_upd v (δ 0) hdv]; ring

end NambuHamiltonian

end SmoothMultivector

end

end Papers.arxiv_2510_08307
