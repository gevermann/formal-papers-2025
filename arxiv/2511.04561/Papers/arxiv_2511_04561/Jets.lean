module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Conformal
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Deriv

/-!
# Higher-Order Jets on `ℙ¹_ℂ` (`Section 3.1`)

Formalization of `r`-jets `J^r(ℝ₀, ℙ¹)` as a quotient of smooth curves `ℝ → ℙ¹` modulo
agreement of value and chart derivatives up to order `r` at `0`, coordinate charts `ℙ¹ × ℂ^r`,
first-order tangent bundle identification `J¹(ℝ₀, ℙ¹) ≃ Tℙ¹`, and the smooth `PGL₂(ℂ)` action
(`Section 3.1`, Definition 3.2 and Remark 3.5) in Lean with standard axioms.

## Main declarations

- `SmoothCurveP1`, `rJetSetoid`, `RJetOnP1`, `rJetMk`, `RJetOnP1.basePoint`,
  `RJetOnP1.chartCoords`
- `rJetChartEquiv`, `rJetOneEquivTangentBundle`, `rJetZeroAt`, `rJetOneAt`
- `instMulActionPGLRJetOnP1`, `smul_rJetMk`, `smul_rJetZeroAt`, `rJetOne_smul_snd`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 3.1 (`\label{secirrcurv}`, Definition 3.2 lines 770–772, Remark 3.5 lines 780–782):
    `RJetOnP1`, `rJetChartEquiv`, `rJetOneEquivTangentBundle`, `instMulActionPGLRJetOnP1`,
    `smul_rJetMk`.

## Formalization notes

None.
-/

public section

open Bundle Complex Filter Function Polynomial Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

/-- Smooth `ℝ`-manifold structure on `OnePoint ℂ` obtained by restricting scalars from `ℂ`. -/
scoped instance instIsManifoldRealOnePointComplex :
    IsManifold 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ) ∞ (OnePoint ℂ))

/-- Smooth `ℝ`-manifold action of `PGL(2, ℂ)` on `OnePoint ℂ`. -/
scoped instance instContMDiffConstSMulPGLReal {n : WithTop ℕ∞} :
    ContMDiffConstSMul 𝓘(ℝ, ℂ) n PGL(2, ℂ) (OnePoint ℂ) where
  contMDiff_const_smul g := by
    induction g using Matrix.ProjGenLinGroup.induction_on with
    | mk A =>
      have h : (fun x : OnePoint ℂ ↦ Matrix.ProjGenLinGroup.mk A • x) =
          (fun x : OnePoint ℂ ↦ A • x) := funext fun x ↦ OnePoint.pglMk_smul A x
      simpa only [h] using contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := n) A

open scoped Papers.arxiv_2511_04561

private theorem contMDiff_chartAt_symm_real (p : OnePoint ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p).symm := by
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.chartAt_infty]
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top
  | coe z₀ =>
    rw [OnePoint.chartAt_coe]
    have hsymm : ⇑(OnePoint.affineChart.symm : OpenPartialHomeomorph ℂ (OnePoint ℂ)) = (↑) :=
      funext OnePoint.affineChart_symm_apply
    rw [hsymm]
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top

/-- Smooth curves `γ : ℝ → ℙ¹` representing germs/jets at `0 ∈ ℝ`. -/
@[expose]
def SmoothCurveP1 : Type :=
  { γ : ℝ → OnePoint ℂ // ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ }

/-- Equivalence relation identifying smooth curves `γ : ℝ → ℙ¹` with the same value `γ(0)` and
the same chart derivatives `γ^(1)(0), ..., γ^(r)(0)` in the preferred chart around `γ(0)`. -/
@[expose]
def rJetSetoid (r : ℕ) : Setoid SmoothCurveP1 where
  r γ₁ γ₂ :=
    γ₁.1 0 = γ₂.1 0 ∧
      ∀ k : Fin r,
        iteratedDeriv (k.1 + 1) (chartAt ℂ (γ₁.1 0) ∘ γ₁.1) 0 =
          iteratedDeriv (k.1 + 1) (chartAt ℂ (γ₂.1 0) ∘ γ₂.1) 0
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩,
     fun h ↦ ⟨h.1.symm, fun k ↦ (h.2 k).symm⟩,
     fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun k ↦ (h₁.2 k).trans (h₂.2 k)⟩⟩

@[simp]
theorem rJetSetoid_iff (r : ℕ) (γ₁ γ₂ : SmoothCurveP1) :
    (rJetSetoid r).r γ₁ γ₂ ↔
      γ₁.1 0 = γ₂.1 0 ∧
        ∀ k : Fin r,
          iteratedDeriv (k.1 + 1) (chartAt ℂ (γ₁.1 0) ∘ γ₁.1) 0 =
            iteratedDeriv (k.1 + 1) (chartAt ℂ (γ₂.1 0) ∘ γ₂.1) 0 := by rfl

/-- **Definition 3.2 (Jets `J^r(ℝ₀, ℙ¹)`).** An `r`-jet of coordinates over `ℙ¹` is an
equivalence class `j^r γ` of smooth curves `γ : ℝ → ℙ¹` modulo agreement of `γ(0)` and
the chart derivatives `(γ^(1)(0), ..., γ^(r)(0))` around `γ(0)`. -/
@[expose]
def RJetOnP1 (r : ℕ) : Type :=
  Quotient (rJetSetoid r)

/-- Construct an `r`-jet `j^r γ` from a smooth curve `γ : ℝ → OnePoint ℂ`. -/
@[expose]
def rJetMk (r : ℕ) (γ : ℝ → OnePoint ℂ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    RJetOnP1 r :=
  Quotient.mk (rJetSetoid r) ⟨γ, hγ⟩

/-- Base point projection `J^r(ℝ₀, ℙ¹) → ℙ¹` sending `j^r γ` to `γ(0)`. -/
def RJetOnP1.basePoint {r : ℕ} (q : RJetOnP1 r) : OnePoint ℂ :=
  Quotient.lift (fun γ : SmoothCurveP1 ↦ γ.1 0)
    (fun γ₁ γ₂ h ↦ ((rJetSetoid_iff r γ₁ γ₂).mp h).1) q

@[simp, grind =]
theorem basePoint_rJetMk (r : ℕ) (γ : ℝ → OnePoint ℂ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    (rJetMk r γ hγ).basePoint = γ 0 := by rfl

/-- Local chart coordinates `(γ(0), γ'(0), ..., γ^(r)(0))` of an `r`-jet `q ∈ J^r(ℝ₀, ℙ¹)` in
the preferred chart `chartAt ℂ q.basePoint`. -/
noncomputable def RJetOnP1.chartCoords {r : ℕ} (q : RJetOnP1 r) :
    OnePoint ℂ × (Fin r → ℂ) :=
  Quotient.lift
    (fun γ : SmoothCurveP1 ↦
      (γ.1 0, fun k : Fin r ↦ iteratedDeriv (k.1 + 1) (chartAt ℂ (γ.1 0) ∘ γ.1) 0))
    (fun γ₁ γ₂ h ↦ by
      have h' := (rJetSetoid_iff r γ₁ γ₂).mp h
      exact Prod.ext h'.1 (funext h'.2))
    q

theorem RJetOnP1.chartCoords_rJetMk (r : ℕ) (γ : ℝ → OnePoint ℂ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    (rJetMk r γ hγ).chartCoords =
      (γ 0, fun k : Fin r ↦ iteratedDeriv (k.1 + 1) (chartAt ℂ (γ 0) ∘ γ) 0) := by rfl

@[simp]
theorem RJetOnP1.chartCoords_fst {r : ℕ} (q : RJetOnP1 r) :
    q.chartCoords.1 = q.basePoint := by
  induction q using Quotient.ind with
  | _ γ => rfl

/-- Local chart expression `(γ(0), γ'(0), ..., γ^(r)(0))` on `ℂ ⊆ OnePoint ℂ`. -/
theorem RJetOnP1.chartCoords_coe {r : ℕ} (γ : ℝ → OnePoint ℂ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) {z₀ : ℂ} (hz : γ 0 = (z₀ : OnePoint ℂ)) :
    (rJetMk r γ hγ).chartCoords =
      ((z₀ : OnePoint ℂ), fun k : Fin r ↦
        iteratedDeriv (k.1 + 1) (OnePoint.affineChart ∘ γ) 0) := by
  rw [RJetOnP1.chartCoords_rJetMk, hz, OnePoint.chartAt_coe]

@[ext]
theorem RJetOnP1.ext {r : ℕ} {q₁ q₂ : RJetOnP1 r}
    (hb : q₁.basePoint = q₂.basePoint) (hc : q₁.chartCoords.2 = q₂.chartCoords.2) :
    q₁ = q₂ := by
  induction q₁ using Quotient.ind with
  | _ γ₁ =>
    induction q₂ using Quotient.ind with
    | _ γ₂ =>
      exact Quotient.sound ⟨hb, fun k ↦ congrFun hc k⟩

theorem RJetOnP1.ext_basePoint {q₁ q₂ : RJetOnP1 0}
    (hb : q₁.basePoint = q₂.basePoint) : q₁ = q₂ :=
  RJetOnP1.ext hb (funext fun k ↦ Fin.elim0 k)

private noncomputable def taylorCurveOnP1 (r : ℕ) (p : OnePoint ℂ) (v : Fin r → ℂ)
    (s : ℝ) : OnePoint ℂ :=
  (chartAt ℂ p).symm
    (chartAt ℂ p p + ∑ k : Fin r, (v k / ((k.1 + 1).factorial : ℂ)) * (s : ℂ) ^ (k.1 + 1))

private theorem contMDiff_taylorCurveOnP1 (r : ℕ) (p : OnePoint ℂ) (v : Fin r → ℂ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (taylorCurveOnP1 r p v) := by
  have hpoly : ContDiff ℝ ∞ (fun s : ℝ ↦
      chartAt ℂ p p + ∑ k : Fin r, (v k / ((k.1 + 1).factorial : ℂ)) * (s : ℂ) ^ (k.1 + 1)) := by
    refine contDiff_const.add (ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const ?_)
    exact (Complex.ofRealCLM.contDiff.pow (k.1 + 1))
  exact (contMDiff_chartAt_symm_real p).comp hpoly.contMDiff

private theorem iteratedDeriv_eval_ofReal (Q : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ Q.eval (s : ℂ)) 0 = (n.factorial : ℂ) * Q.coeff n := by
  induction n generalizing Q with
  | zero =>
    simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ n ih =>
    have hd : deriv (fun s : ℝ ↦ Q.eval (s : ℂ)) =
        fun s : ℝ ↦ Q.derivative.eval (s : ℂ) := by
      funext s
      exact (Q.hasDerivAt (s : ℂ)).comp_ofReal.deriv
    rw [iteratedDeriv_succ', hd, ih Q.derivative, Polynomial.coeff_derivative,
      Nat.factorial_succ]
    push_cast
    ring

private theorem chartCoords_taylorCurveOnP1 (r : ℕ) (p : OnePoint ℂ) (v : Fin r → ℂ) :
    (rJetMk r (taylorCurveOnP1 r p v) (contMDiff_taylorCurveOnP1 r p v)).chartCoords = (p, v) := by
  have h0 : taylorCurveOnP1 r p v 0 = p := by
    simp [taylorCurveOnP1, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  rw [RJetOnP1.chartCoords_rJetMk, h0]
  ext
  · rfl
  · rename_i m
    dsimp only
    let Q : ℂ[X] := Polynomial.C (chartAt ℂ p p) +
      ∑ k : Fin r, Polynomial.C (v k / ((k.1 + 1).factorial : ℂ)) * Polynomial.X ^ (k.1 + 1)
    have hcont : Continuous (fun s : ℝ ↦ Q.eval (s : ℂ)) := by fun_prop
    have hQeval : ∀ z : ℂ, Q.eval z = chartAt ℂ p p +
        ∑ k : Fin r, (v k / ((k.1 + 1).factorial : ℂ)) * z ^ (k.1 + 1) := fun z ↦ by
      change Polynomial.evalRingHom z Q = _
      dsimp only [Q]
      rw [map_add, map_sum]
      simp
    have hQ0 : Q.eval ((0 : ℝ) : ℂ) = chartAt ℂ p p := by
      simp [hQeval]
    have hev : (chartAt ℂ p ∘ taylorCurveOnP1 r p v) =ᶠ[𝓝 0] fun s : ℝ ↦ Q.eval (s : ℂ) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (hQ0 ▸ (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))] with s hs
      simp only [Function.comp_apply, taylorCurveOnP1, ← hQeval (s : ℂ)]
      exact (chartAt ℂ p).right_inv hs
    rw [hev.iteratedDeriv_eq, iteratedDeriv_eval_ofReal]
    have hcoeff : Q.coeff (m.1 + 1) = v m / ((m.1 + 1).factorial : ℂ) := by
      have hlin : Q.coeff (m.1 + 1) = Polynomial.lcoeff ℂ (m.1 + 1) Q := rfl
      rw [hlin]
      simp only [Q, map_add, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        have hne : m.1 ≠ k.1 := fun h ↦ hkm (Fin.ext h.symm)
        simp [hne]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hcoeff]
    have hfac : ((m.1 + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

/-- Canonical bijection identifying `J^r(ℝ₀, ℙ¹)` with `ℙ¹ × ℂ^r` via preferred charts. -/
noncomputable def rJetChartEquiv (r : ℕ) : RJetOnP1 r ≃ OnePoint ℂ × (Fin r → ℂ) where
  toFun := RJetOnP1.chartCoords
  invFun pv := rJetMk r (taylorCurveOnP1 r pv.1 pv.2) (contMDiff_taylorCurveOnP1 r pv.1 pv.2)
  left_inv q := by
    have hch := chartCoords_taylorCurveOnP1 r q.chartCoords.1 q.chartCoords.2
    apply RJetOnP1.ext
    · rw [← RJetOnP1.chartCoords_fst, congrArg Prod.fst hch, RJetOnP1.chartCoords_fst]
    · exact congrArg Prod.snd hch
  right_inv pv := chartCoords_taylorCurveOnP1 r pv.1 pv.2

/-- Canonical equivalence identifying first-order jets `J¹(ℝ₀, ℙ¹)` with the real tangent bundle
`T ℙ¹`. -/
noncomputable def rJetOneEquivTangentBundle :
    RJetOnP1 1 ≃ TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) where
  toFun := Quotient.lift
    (fun γ : SmoothCurveP1 ↦
      TotalSpace.mk' ℂ (γ.1 0) (deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0))
    (fun γ₁ γ₂ h ↦ by
      have h' := (rJetSetoid_iff 1 γ₁ γ₂).mp h
      have h1 : deriv (chartAt ℂ (γ₁.1 0) ∘ γ₁.1) 0 =
          deriv (chartAt ℂ (γ₂.1 0) ∘ γ₂.1) 0 := by
        simpa only [Fin.val_zero, zero_add, iteratedDeriv_one] using h'.2 0
      exact TotalSpace.ext h'.1 (by refine heq_of_eq ?_; exact h1))
  invFun v :=
    let w : ℂ := v.2
    rJetMk 1 (taylorCurveOnP1 1 v.proj (fun _ ↦ w))
      (contMDiff_taylorCurveOnP1 1 v.proj (fun _ ↦ w))
  left_inv q := by
    induction q using Quotient.ind with
    | _ γ =>
      have hch := chartCoords_taylorCurveOnP1 1 (γ.1 0)
        (fun _ ↦ deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0)
      have hfst : taylorCurveOnP1 1 (γ.1 0)
          (fun _ ↦ deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0) 0 = γ.1 0 := by
        have h := congrArg Prod.fst hch
        rw [RJetOnP1.chartCoords_rJetMk] at h
        exact h
      have hsnd : iteratedDeriv 1 (chartAt ℂ (γ.1 0) ∘ taylorCurveOnP1 1 (γ.1 0)
          (fun _ ↦ deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0)) 0 =
          deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0 := by
        have h := congrFun (congrArg Prod.snd hch) 0
        rw [RJetOnP1.chartCoords_rJetMk, hfst] at h
        exact h
      apply RJetOnP1.ext
      · exact hfst
      · funext k
        obtain rfl := Fin.fin_one_eq_zero k
        change iteratedDeriv 1 (chartAt ℂ (taylorCurveOnP1 1 (γ.1 0)
            (fun _ ↦ deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0) 0) ∘ taylorCurveOnP1 1 (γ.1 0)
            (fun _ ↦ deriv (chartAt ℂ (γ.1 0) ∘ γ.1) 0)) 0 =
          iteratedDeriv 1 (chartAt ℂ (γ.1 0) ∘ γ.1) 0
        rw [hfst, hsnd, iteratedDeriv_one]
  right_inv v := by
    rcases v with ⟨p, w⟩
    have hch := chartCoords_taylorCurveOnP1 1 p (fun _ ↦ (w : ℂ))
    have h0 : taylorCurveOnP1 1 p (fun _ ↦ (w : ℂ)) 0 = p := by
      have hfst := congrArg Prod.fst hch
      rw [RJetOnP1.chartCoords_rJetMk] at hfst
      exact hfst
    refine TotalSpace.ext h0 (heq_of_eq ?_)
    have hsnd := congrFun (congrArg Prod.snd hch) 0
    rw [RJetOnP1.chartCoords_rJetMk] at hsnd
    change (deriv (chartAt ℂ (taylorCurveOnP1 1 p (fun _ ↦ (w : ℂ)) 0) ∘
      taylorCurveOnP1 1 p (fun _ ↦ (w : ℂ))) 0 : ℂ) = (w : ℂ)
    simpa only [h0, Fin.val_zero, zero_add, iteratedDeriv_one] using hsnd

@[simp]
theorem rJetOneEquivTangentBundle_proj (q : RJetOnP1 1) :
    (rJetOneEquivTangentBundle q).proj = q.basePoint := by
  induction q using Quotient.ind with
  | _ γ => rfl

@[simp]
theorem rJetOneEquivTangentBundle_rJetMk (γ : ℝ → OnePoint ℂ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    rJetOneEquivTangentBundle (rJetMk 1 γ hγ) =
      TotalSpace.mk' ℂ (γ 0) (deriv (chartAt ℂ (γ 0) ∘ γ) 0) := by rfl

/-- Zero-order jet sitting over `p : OnePoint ℂ`. -/
def rJetZeroAt (p : OnePoint ℂ) : RJetOnP1 0 :=
  rJetMk 0 (fun _ ↦ p) contMDiff_const

@[simp]
theorem basePoint_rJetZeroAt (p : OnePoint ℂ) : (rJetZeroAt p).basePoint = p := by rfl

/-- First-order jet `(p, v) ∈ Tℙ¹` represented inside `RJetOnP1 1`. -/
noncomputable def rJetOneAt (p : OnePoint ℂ) (v : ℂ) : RJetOnP1 1 :=
  rJetOneEquivTangentBundle.symm (TotalSpace.mk' ℂ p v)

@[simp]
theorem rJetOneEquivTangentBundle_rJetOneAt (p : OnePoint ℂ) (v : ℂ) :
    rJetOneEquivTangentBundle (rJetOneAt p v) = TotalSpace.mk' ℂ p v :=
  rJetOneEquivTangentBundle.apply_symm_apply (TotalSpace.mk' ℂ p v)

@[simp]
theorem basePoint_rJetOneAt (p : OnePoint ℂ) (v : ℂ) :
    (rJetOneAt p v).basePoint = p := by
  rw [← rJetOneEquivTangentBundle_proj, rJetOneEquivTangentBundle_rJetOneAt]

private theorem iteratedDeriv_prodMk_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (j : ℕ) :
    iteratedDeriv j (fun u ↦ (f u, g u)) 0 = (iteratedDeriv j f 0, iteratedDeriv j g 0) := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    have hfd : ContDiffAt ℝ ∞ (deriv f) 0 := hf.derivWithin (m := ∞) (by simp)
    have hgd : ContDiffAt ℝ ∞ (deriv g) 0 := hg.derivWithin (m := ∞) (by simp)
    have hev : deriv (fun u ↦ (f u, g u)) =ᶠ[𝓝 0] fun u ↦ (deriv f u, deriv g u) := by
      filter_upwards [(hf.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp),
        (hg.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)] with u hfu hgu
      exact ((hfu.differentiableAt one_ne_zero).hasDerivAt.prodMk
        (hgu.differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih hfd hgd, ← iteratedDeriv_succ',
      ← iteratedDeriv_succ']

private theorem iteratedDeriv_comp_eq_of_iteratedDeriv_eq :
    ∀ (n : ℕ) {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F'] [NormedSpace ℝ F']
      {Φ : E → F'} {f₁ f₂ : ℝ → E},
      ContDiffAt ℝ ∞ Φ (f₁ 0) →
      ContDiffAt ℝ ∞ f₁ 0 →
      ContDiffAt ℝ ∞ f₂ 0 →
      (∀ j ≤ n, iteratedDeriv j f₁ 0 = iteratedDeriv j f₂ 0) →
      iteratedDeriv n (Φ ∘ f₁) 0 = iteratedDeriv n (Φ ∘ f₂) 0
  | 0, _, _, _, _, _, _, Φ, f₁, f₂, _, _, _, hj => by
    have h0 := hj 0 le_rfl
    simpa only [iteratedDeriv_zero, Function.comp_apply] using congrArg Φ h0
  | n + 1, E, F', _, _, _, _, Φ, f₁, f₂, hΦ, hf₁, hf₂, hj => by
    have h0 : f₁ 0 = f₂ 0 := by simpa only [iteratedDeriv_zero] using hj 0 (Nat.zero_le _)
    let Ψ : E × E → F' := fun p ↦ fderiv ℝ Φ p.1 p.2
    let g₁ : ℝ → E × E := fun u ↦ (f₁ u, deriv f₁ u)
    let g₂ : ℝ → E × E := fun u ↦ (f₂ u, deriv f₂ u)
    have hΦ_nhds : ∀ᶠ x in 𝓝 (f₁ 0), ContDiffAt ℝ 1 Φ x :=
      (hΦ.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)
    have hf₁_nhds : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ 1 f₁ u :=
      (hf₁.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)
    have hf₂_nhds : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ 1 f₂ u :=
      (hf₂.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)
    have hev₁ : deriv (Φ ∘ f₁) =ᶠ[𝓝 0] Ψ ∘ g₁ := by
      filter_upwards [hf₁.continuousAt.eventually hΦ_nhds, hf₁_nhds] with u hΦu hfu
      have dΦ : HasFDerivAt Φ (fderiv ℝ Φ (f₁ u)) (f₁ u) :=
        (hΦu.differentiableAt one_ne_zero).hasFDerivAt
      have df : HasDerivAt f₁ (deriv f₁ u) u :=
        (hfu.differentiableAt one_ne_zero).hasDerivAt
      exact (dΦ.comp_hasDerivAt u df).deriv
    have hev₂ : deriv (Φ ∘ f₂) =ᶠ[𝓝 0] Ψ ∘ g₂ := by
      filter_upwards [hf₂.continuousAt.eventually (h0 ▸ hΦ_nhds), hf₂_nhds] with u hΦu hfu
      have dΦ : HasFDerivAt Φ (fderiv ℝ Φ (f₂ u)) (f₂ u) :=
        (hΦu.differentiableAt one_ne_zero).hasFDerivAt
      have df : HasDerivAt f₂ (deriv f₂ u) u :=
        (hfu.differentiableAt one_ne_zero).hasDerivAt
      exact (dΦ.comp_hasDerivAt u df).deriv
    have hΨ : ContDiffAt ℝ ∞ Ψ (g₁ 0) := by
      have hdf : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (f₁ 0) := hΦ.fderiv_right (m := ∞) (by simp)
      exact (hdf.comp (g₁ 0) contDiffAt_fst).clm_apply contDiffAt_snd
    have hg₁ : ContDiffAt ℝ ∞ g₁ 0 :=
      hf₁.prodMk (hf₁.derivWithin (m := ∞) (by simp))
    have hg₂ : ContDiffAt ℝ ∞ g₂ 0 :=
      hf₂.prodMk (hf₂.derivWithin (m := ∞) (by simp))
    have hgj : ∀ j ≤ n, iteratedDeriv j g₁ 0 = iteratedDeriv j g₂ 0 := by
      intro j hjn
      rw [iteratedDeriv_prodMk_of_contDiffAt hf₁ (hf₁.derivWithin (m := ∞) (by simp)) j,
        iteratedDeriv_prodMk_of_contDiffAt hf₂ (hf₂.derivWithin (m := ∞) (by simp)) j]
      refine Prod.ext (hj j (by omega)) ?_
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      exact hj (j + 1) (by omega)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev₁.iteratedDeriv_eq, hev₂.iteratedDeriv_eq]
    exact iteratedDeriv_comp_eq_of_iteratedDeriv_eq n hΨ hg₁ hg₂ hgj

private theorem rJetSetoid_smul_respects (r : ℕ) (φ : PGL(2, ℂ)) {γ₁ γ₂ : SmoothCurveP1}
    (h : (rJetSetoid r).r γ₁ γ₂) :
    (rJetSetoid r).r
      ⟨fun s ↦ φ • γ₁.1 s, (contMDiff_const_smul φ).comp γ₁.2⟩
      ⟨fun s ↦ φ • γ₂.1 s, (contMDiff_const_smul φ).comp γ₂.2⟩ := by
  have h' := (rJetSetoid_iff r γ₁ γ₂).mp h
  refine ⟨congrArg (φ • ·) h'.1, fun k ↦ ?_⟩
  set p := γ₁.1 0
  have hp2 : γ₂.1 0 = p := h'.1.symm
  let Φ : ℂ → ℂ := writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (fun x : OnePoint ℂ ↦ φ • x)
  have hΦ : ContDiffAt ℝ ∞ Φ ((chartAt ℂ p ∘ γ₁.1) 0) := by
    have hφ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : OnePoint ℂ ↦ φ • x) p :=
      (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) φ).contMDiffAt
    have h0 : (chartAt ℂ p ∘ γ₁.1) 0 = extChartAt 𝓘(ℝ, ℂ) p p := by
      simp [p]
    rw [h0]
    exact hφ.contDiffAt_writtenInExtChartAt
  have hf₁ : ContDiffAt ℝ ∞ (chartAt ℂ p ∘ γ₁.1) 0 := by
    have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (extChartAt 𝓘(ℝ, ℂ) p ∘ γ₁.1) 0 :=
      (contMDiffAt_extChartAt' (x := p) (mem_chart_source ℂ p)).comp 0 (γ₁.2 0)
    have hcomp : extChartAt 𝓘(ℝ, ℂ) p ∘ γ₁.1 = chartAt ℂ p ∘ γ₁.1 := by
      ext s; simp
    rw [← hcomp]
    exact contMDiffAt_iff_contDiffAt.mp hc
  have hf₂ : ContDiffAt ℝ ∞ (chartAt ℂ p ∘ γ₂.1) 0 := by
    have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (extChartAt 𝓘(ℝ, ℂ) p ∘ γ₂.1) 0 :=
      (contMDiffAt_extChartAt' (x := p) (hp2 ▸ mem_chart_source ℂ p)).comp 0 (γ₂.2 0)
    have hcomp : extChartAt 𝓘(ℝ, ℂ) p ∘ γ₂.1 = chartAt ℂ p ∘ γ₂.1 := by
      ext s; simp
    rw [← hcomp]
    exact contMDiffAt_iff_contDiffAt.mp hc
  have hev₁ : (chartAt ℂ (φ • p) ∘ fun s ↦ φ • γ₁.1 s) =ᶠ[𝓝 0] Φ ∘ (chartAt ℂ p ∘ γ₁.1) := by
    have hU : γ₁.1 ⁻¹' (chartAt ℂ p).source ∈ 𝓝 0 :=
      (γ₁.2.continuous.isOpen_preimage _ (chartAt ℂ p).open_source).mem_nhds
        (mem_chart_source ℂ p)
    filter_upwards [hU] with s hs
    simp only [Function.comp_apply, Φ, writtenInExtChartAt,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply,
      TauCeti.extChartAt_model_symm_eq_chartAt_symm, (chartAt ℂ p).left_inv hs]
  have hev₂ : (chartAt ℂ (φ • γ₂.1 0) ∘ fun s ↦ φ • γ₂.1 s) =ᶠ[𝓝 0]
      Φ ∘ (chartAt ℂ p ∘ γ₂.1) := by
    have hU : γ₂.1 ⁻¹' (chartAt ℂ p).source ∈ 𝓝 0 :=
      (γ₂.2.continuous.isOpen_preimage _ (chartAt ℂ p).open_source).mem_nhds
        (hp2 ▸ mem_chart_source ℂ p)
    filter_upwards [hU] with s hs
    simp only [hp2, Function.comp_apply, Φ, writtenInExtChartAt,
      TauCeti.extChartAt_model_apply_eq_chartAt_apply,
      TauCeti.extChartAt_model_symm_eq_chartAt_symm, (chartAt ℂ p).left_inv hs]
  have hj : ∀ j ≤ k.1 + 1,
      iteratedDeriv j (chartAt ℂ p ∘ γ₁.1) 0 = iteratedDeriv j (chartAt ℂ p ∘ γ₂.1) 0 := by
    intro j hjk
    rcases j with _ | j
    · simp only [iteratedDeriv_zero, Function.comp_apply, p, h'.1]
    · have hjr : j < r := by omega
      simpa only [p, hp2] using h'.2 ⟨j, hjr⟩
  rw [hev₁.iteratedDeriv_eq, hev₂.iteratedDeriv_eq]
  exact iteratedDeriv_comp_eq_of_iteratedDeriv_eq (k.1 + 1) hΦ hf₁ hf₂ hj

/-- Möbius action of `φ ∈ PGL₂(ℂ)` on an `r`-jet in `RJetOnP1 r`. -/
noncomputable def RJetOnP1.smul {r : ℕ} (φ : PGL(2, ℂ)) (q : RJetOnP1 r) : RJetOnP1 r :=
  Quotient.map
    (fun γ : SmoothCurveP1 ↦ ⟨fun s ↦ φ • γ.1 s, (contMDiff_const_smul φ).comp γ.2⟩)
    (fun _ _ h ↦ rJetSetoid_smul_respects r φ h)
    q

/-- Action of `PGL₂(ℂ)` on `r`-jets `J^r(ℝ₀, ℙ¹)` (Remark 3.5: `φ • (j^r γ) = j^r (φ • γ)`). -/
noncomputable instance instMulActionPGLRJetOnP1 (r : ℕ) : MulAction PGL(2, ℂ) (RJetOnP1 r) where
  smul := RJetOnP1.smul
  one_smul q := by
    induction q using Quotient.ind with
    | _ γ =>
      exact congrArg (Quotient.mk (rJetSetoid r))
        (Subtype.ext (funext fun s ↦ one_smul PGL(2, ℂ) (γ.1 s)))
  mul_smul φ ψ q := by
    induction q using Quotient.ind with
    | _ γ =>
      exact congrArg (Quotient.mk (rJetSetoid r))
        (Subtype.ext (funext fun s ↦ mul_smul φ ψ (γ.1 s)))

@[simp]
theorem basePoint_smul_rJet {r : ℕ} (φ : PGL(2, ℂ)) (q : RJetOnP1 r) :
    (φ • q).basePoint = φ • q.basePoint := by
  induction q using Quotient.ind with
  | _ γ => rfl

@[simp]
theorem smul_rJetZeroAt (φ : PGL(2, ℂ)) (p : OnePoint ℂ) :
    φ • rJetZeroAt p = rJetZeroAt (φ • p) :=
  RJetOnP1.ext_basePoint (by simp)

/-- **Remark 3.5 (Jet transformation law).** Under `φ ∈ PGL₂(ℂ)`, the `r`-jet of a smooth curve
`γ` transforms to `rJetMk r (φ • γ) _`, and for `r = 1` its tangent vector transforms by
`mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ • ·) q.basePoint`. -/
theorem smul_rJetMk (r : ℕ) (φ : PGL(2, ℂ)) (γ : ℝ → OnePoint ℂ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ) :
    φ • rJetMk r γ hγ = rJetMk r (fun s ↦ φ • γ s) ((contMDiff_const_smul φ).comp hγ) := by rfl

theorem rJetOne_smul_snd (φ : PGL(2, ℂ)) (q : RJetOnP1 1) :
    (rJetOneEquivTangentBundle (φ • q)).2 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) q.basePoint
        (rJetOneEquivTangentBundle q).2 := by
  induction q using Quotient.ind with
  | _ γ =>
    have hγ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ.1 0 := (γ.2.mdifferentiable (by simp)) 0
    have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) (γ.1 0) :=
      (contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := ∞) φ).mdifferentiableAt (by simp)
    have h1 := hγ_md.mfderiv_apply_one_eq_deriv_writtenInExtChartAt
    have h2 := (hφ_md.comp 0 hγ_md).mfderiv_apply_one_eq_deriv_writtenInExtChartAt
    have hw1 : (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 0 γ.1) = chartAt ℂ (γ.1 0) ∘ γ.1 := by
      ext s
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, Function.comp_apply,
        TauCeti.extChartAt_model_apply_eq_chartAt_apply]
    have hw2 : (writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 0 ((fun x : OnePoint ℂ ↦ φ • x) ∘ γ.1)) =
        chartAt ℂ (φ • γ.1 0) ∘ ((fun x : OnePoint ℂ ↦ φ • x) ∘ γ.1) := by
      ext s
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, Function.comp_apply,
        TauCeti.extChartAt_model_apply_eq_chartAt_apply]
    have hx0 : extChartAt 𝓘(ℝ) (0 : ℝ) (0 : ℝ) = 0 := by
      rw [extChartAt_model_space_eq_id]; rfl
    rw [hw1, hx0] at h1
    rw [hw2, hx0] at h2
    have hcomp : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ((fun x : OnePoint ℂ ↦ φ • x) ∘ γ.1) 0 (1 : ℝ) : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) (γ.1 0)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ.1 0 (1 : ℝ)) : ℂ) := by
      rw [mfderiv_comp 0 hφ_md hγ_md]
      rfl
    exact h2.symm.trans (hcomp.trans (congrArg
      (fun u : TangentSpace 𝓘(ℝ, ℂ) (γ.1 0) ↦
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x : OnePoint ℂ ↦ φ • x) (γ.1 0) u : ℂ)) h1))

end Papers.arxiv_2511_04561
