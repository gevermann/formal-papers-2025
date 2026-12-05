module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.ConstantRank
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.LocalFlow

/-!
# Nonlinear Lie-Derivative Observability

Formalization of nonlinear continuous-time observability on `EuclideanSpace ℝ (Fin n)`:
1. Lie derivatives (`Papers.arxiv_2507_04898.lieDeriv`,
   `Papers.arxiv_2507_04898.iteratedLieDeriv`), observation span
   (`Papers.arxiv_2507_04898.obsSpan`, `Papers.arxiv_2507_04898.lieDeriv_mem_obsSpan`,
   `Papers.arxiv_2507_04898.isSmallest_obsSpan`), and differential observability subspace
   (`Papers.arxiv_2507_04898.gradAt`, `Papers.arxiv_2507_04898.diffObsSubspace`).
2. Weak observability (`Papers.arxiv_2507_04898.IsWeaklyObservableAt`,
   `Papers.arxiv_2507_04898.IsLocallyWeaklyObservableOn`).
3. Erratum 3 counterexample
   (`Papers.arxiv_2507_04898.not_finrank_diffObsSubspace_of_weaklyObservable_witness`).
4. Repaired Theorem `\label{thm:nonlinObservability}` (`A_2.tex` lines 22–61): sufficiency
   (`Papers.arxiv_2507_04898.isWeaklyObservableAt_of_finrank_diffObsSubspace`) and open-dense
   necessity for analytic systems
   (`Papers.arxiv_2507_04898.open_dense_finrank_diffObsSubspace_of_weaklyObservable`).

## Source correspondence

Corresponds to `arXiv:2507.04898`:
* `Content/Appendix/A_2.tex`, Appendix A.2 (lines 22–61), `\label{thm:nonlinObservability}`:
  `Papers.arxiv_2507_04898.lieDeriv`, `Papers.arxiv_2507_04898.obsSpan`,
  `Papers.arxiv_2507_04898.diffObsSubspace`, `Papers.arxiv_2507_04898.IsWeaklyObservableAt`,
  `Papers.arxiv_2507_04898.IsLocallyWeaklyObservableOn`,
  `Papers.arxiv_2507_04898.isWeaklyObservableAt_of_finrank_diffObsSubspace`,
  `Papers.arxiv_2507_04898.open_dense_finrank_diffObsSubspace_of_weaklyObservable`, and
  `Papers.arxiv_2507_04898.not_finrank_diffObsSubspace_of_weaklyObservable_witness`.

## Formalization Notes

* Statement discrepancy in `Content/Appendix/A_2.tex`, lines 48–55: the appendix states "if the
  dynamical system (1) is
  analytic, then it is weakly observable at `x₀` if and only if `dim dG(x₀) = n`", claiming a
  pointwise equivalence. Without an open-dense qualification on the necessity direction, the
  pointwise necessity claim fails at isolated degenerate points even for globally observable
  real-analytic tangential systems on compact domains, as witnessed by
  `Papers.arxiv_2507_04898.not_finrank_diffObsSubspace_of_weaklyObservable_witness`
  (`f x = sin(π x)`, `h x = x^3` on `|x| ≤ 1` at `x₀ = 0`). The repaired theorem proves
  pointwise sufficiency (`isWeaklyObservableAt_of_finrank_diffObsSubspace`) and the
  Hermann–Krener open-dense necessity theorem
  (`open_dense_finrank_diffObsSubspace_of_weaklyObservable`).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_04898

/-! ### 1. Lie Derivatives, Observation Span, and Differential Subspace -/

section LieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lie derivative `L_f φ(x) = Dφ(x)(f(x))` of `φ : E → ℝ` along `f : E → E`. -/
@[expose] def lieDeriv (f : E → E) (φ : E → ℝ) (x : E) : ℝ := fderiv ℝ φ x (f x)

theorem lieDeriv_def (f : E → E) (φ : E → ℝ) (x : E) :
    lieDeriv f φ x = fderiv ℝ φ x (f x) := rfl

@[simp] theorem lieDeriv_const (f : E → E) (c : ℝ) (x : E) :
    lieDeriv f (fun _ ↦ c) x = 0 := by simp [lieDeriv]

theorem lieDeriv_add {f : E → E} {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDeriv f (fun y ↦ φ y + ψ y) x = lieDeriv f φ x + lieDeriv f ψ x := by
  simp only [lieDeriv, fderiv_fun_add hφ hψ, add_apply]

theorem lieDeriv_smul {f : E → E} (c : ℝ) {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) :
    lieDeriv f (fun y ↦ c • φ y) x = c * lieDeriv f φ x := by
  have hhas : HasFDerivAt (c • φ) (c • fderiv ℝ φ x) x := hφ.hasFDerivAt.const_smul c
  change HasFDerivAt (fun y ↦ c • φ y) (c • fderiv ℝ φ x) x at hhas
  rw [lieDeriv_def, hhas.fderiv]; rfl

theorem contDiffAt_lieDeriv {r : ℕ∞ω} {f : E → E} {φ : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ r f x) (hφ : ContDiffAt ℝ (r + 1) φ x) :
    ContDiffAt ℝ r (lieDeriv f φ) x := (hφ.fderiv_right le_rfl).clm_apply hf

theorem analyticAt_lieDeriv {f : E → E} {φ : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hφ : AnalyticAt ℝ φ x) : AnalyticAt ℝ (lieDeriv f φ) x :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).analyticAt_bilinear (fderiv ℝ φ x, f x)).comp_of_eq
    (hφ.fderiv.prod hf) rfl

/-- Iterated Lie derivative `(lieDeriv f)^[l] φ`. -/
@[expose] def iteratedLieDeriv (f : E → E) (l : ℕ) (φ : E → ℝ) : E → ℝ := (lieDeriv f)^[l] φ

theorem iteratedLieDeriv_def (f : E → E) (l : ℕ) (φ : E → ℝ) :
    iteratedLieDeriv f l φ = (lieDeriv f)^[l] φ := rfl

@[simp, grind =] theorem iteratedLieDeriv_zero (f : E → E) (φ : E → ℝ) :
    iteratedLieDeriv f 0 φ = φ := rfl

theorem iteratedLieDeriv_succ (f : E → E) (l : ℕ) (φ : E → ℝ) :
    iteratedLieDeriv f (l + 1) φ = iteratedLieDeriv f l (lieDeriv f φ) :=
  Function.iterate_succ_apply (lieDeriv f) l φ

theorem iteratedLieDeriv_succ' (f : E → E) (l : ℕ) (φ : E → ℝ) :
    iteratedLieDeriv f (l + 1) φ = lieDeriv f (iteratedLieDeriv f l φ) :=
  Function.iterate_succ_apply' (lieDeriv f) l φ

theorem contDiffAt_iteratedLieDeriv_nat {r l : ℕ} {f : E → E} {φ : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ((r + l : ℕ) : ℕ∞ω) f x) (hφ : ContDiffAt ℝ ((r + l : ℕ) : ℕ∞ω) φ x) :
    ContDiffAt ℝ (r : ℕ∞ω) (iteratedLieDeriv f l φ) x := by
  induction l generalizing r φ with
  | zero => simpa using hφ
  | succ l ih =>
    rw [iteratedLieDeriv_succ]
    have hle : ((r + l : ℕ) : ℕ∞ω) ≤ ((r + (l + 1) : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ _
    rw [show ((r + (l + 1) : ℕ) : ℕ∞ω) = ((r + l : ℕ) : ℕ∞ω) + 1 by push_cast; ring] at hφ
    exact ih (hf.of_le hle) (contDiffAt_lieDeriv (hf.of_le hle) hφ)

theorem contDiffAt_iteratedLieDeriv {f : E → E} {φ : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hφ : ContDiffAt ℝ ∞ φ x) (l : ℕ) :
    ContDiffAt ℝ ∞ (iteratedLieDeriv f l φ) x := by
  induction l generalizing φ with
  | zero => exact hφ
  | succ l ih =>
    rw [iteratedLieDeriv_succ]; exact ih (contDiffAt_lieDeriv hf (by simpa using hφ))

theorem contDiffOn_iteratedLieDeriv {f : E → E} {φ : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hφ : ContDiffOn ℝ ∞ φ s) (l : ℕ) :
    ContDiffOn ℝ ∞ (iteratedLieDeriv f l φ) s := fun _ hx ↦
  (contDiffAt_iteratedLieDeriv (hf.contDiffAt (hs.mem_nhds hx))
    (hφ.contDiffAt (hs.mem_nhds hx)) l).contDiffWithinAt

theorem analyticAt_iteratedLieDeriv {f : E → E} {φ : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hφ : AnalyticAt ℝ φ x) (l : ℕ) :
    AnalyticAt ℝ (iteratedLieDeriv f l φ) x := by
  induction l generalizing φ with
  | zero => exact hφ
  | succ l ih => rw [iteratedLieDeriv_succ]; exact ih (analyticAt_lieDeriv hf hφ)

theorem analyticOnNhd_iteratedLieDeriv {f : E → E} {φ : E → ℝ}
    {s : Set E} (hf : AnalyticOnNhd ℝ f s) (hφ : AnalyticOnNhd ℝ φ s) (l : ℕ) :
    AnalyticOnNhd ℝ (iteratedLieDeriv f l φ) s :=
  fun x hx ↦ analyticAt_iteratedLieDeriv (hf x hx) (hφ x hx) l

/-- Finite-order chain rule along an ODE curve `γ` on an open interval `I` in open `U`. -/
theorem iteratedDeriv_comp_eq_iteratedLieDeriv_on_of_le {f : E → E} {φ : E → ℝ} {U : Set E}
    {I : Set ℝ} {γ : ℝ → E} {N : ℕ} (hU : IsOpen U) (hI : IsOpen I)
    (hf : ContDiffOn ℝ (N : ℕ∞ω) f U) (hφ : ContDiffOn ℝ (N : ℕ∞ω) φ U)
    (hγ : ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t) : ∀ {l : ℕ}, l ≤ N → ∀ t ∈ I,
      iteratedDeriv l (fun s ↦ φ (γ s)) t = iteratedLieDeriv f l φ (γ t) := by
  intro l; induction l generalizing N φ with
  | zero => intro _ t _; simp
  | succ l ih =>
    intro hlN t ht; obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hM_le : (M : ℕ∞ω) ≤ ((M + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ M
    have hderiv_eq : deriv (fun s ↦ φ (γ s)) =ᶠ[𝓝 t] fun s ↦ lieDeriv f φ (γ s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact (((hφ.contDiffAt (hU.mem_nhds (hγ s hs).1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ s hs).2).deriv
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, iteratedLieDeriv_succ]
    exact ih (hf.of_le hM_le) (fun x hx ↦ (contDiffAt_lieDeriv
      ((hf.contDiffAt (hU.mem_nhds hx)).of_le hM_le)
      (by exact_mod_cast hφ.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt) (by omega) t ht

/-- Smooth chain rule along an integral curve `γ` on open `I` inside open `U`. -/
theorem iteratedDeriv_comp_eq_iteratedLieDeriv_on {f : E → E} {φ : E → ℝ} {U : Set E}
    {I : Set ℝ} {γ : ℝ → E} (hU : IsOpen U) (hI : IsOpen I)
    (hf : ContDiffOn ℝ ∞ f U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hγ : ∀ t ∈ I, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t) :
    ∀ l : ℕ, ∀ t ∈ I, iteratedDeriv l (fun s ↦ φ (γ s)) t = iteratedLieDeriv f l φ (γ t) :=
  fun l t ht ↦ iteratedDeriv_comp_eq_iteratedLieDeriv_on_of_le hU hI
    (hf.of_le (by simp)) (hφ.of_le (by simp)) hγ le_rfl t ht

/-- At an equilibrium `f x₀ = 0`, `fderiv ℝ φ x₀ = 0` propagates to `iteratedLieDeriv f l φ`. -/
theorem fderiv_iteratedLieDeriv_eq_zero_of_eq_zero {f : E → E} {φ : E → ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) (hφ : ContDiffAt ℝ ∞ φ x₀) (hf0 : f x₀ = 0)
    (hφ0 : fderiv ℝ φ x₀ = 0) : ∀ l : ℕ, fderiv ℝ (iteratedLieDeriv f l φ) x₀ = 0 := by
  intro l; induction l generalizing φ with
  | zero => simpa using hφ0
  | succ l ih =>
    rw [iteratedLieDeriv_succ]; refine ih (contDiffAt_lieDeriv hf (by simpa using hφ)) ?_
    have hcomp := (((hφ.fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (lieDeriv f φ) x₀ =
      (fderiv ℝ φ x₀).comp (fderiv ℝ f x₀) + (fderiv ℝ (fderiv ℝ φ) x₀).flip (f x₀) at hcomp
    rw [hcomp, hf0, hφ0]; ext w; simp

/-- Observation space `obsSpan f h` generated by `(h ·).ofLp i` under `lieDeriv f`. -/
@[expose] def obsSpan {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m)) :
    Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {fun x ↦ iteratedLieDeriv f l (fun y ↦ (h y).ofLp i) x | (i : Fin m) (l : ℕ)}

theorem obsSpan_def {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m)) : obsSpan f h =
    Submodule.span ℝ
      {fun x ↦ iteratedLieDeriv f l (fun y ↦ (h y).ofLp i) x | (i : Fin m) (l : ℕ)} := rfl

theorem iteratedLieDeriv_mem_obsSpan {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (l : ℕ) : iteratedLieDeriv f l (fun y ↦ (h y).ofLp i) ∈ obsSpan f h :=
  Submodule.subset_span ⟨i, l, rfl⟩

private lemma contDiffAt_coord_of_contDiffAt {m : ℕ} {h : E → EuclideanSpace ℝ (Fin m)}
    {x : E} {r : ℕ∞ω} (hh : ContDiffAt ℝ r h x) (i : Fin m) :
    ContDiffAt ℝ r (fun y ↦ (h y).ofLp i) x := by
  simpa [Function.comp_def] using
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).contDiff.contDiffAt.comp x hh

private lemma analyticAt_coord_of_analyticAt {m : ℕ}
    {h : E → EuclideanSpace ℝ (Fin m)} {x : E} (hh : AnalyticAt ℝ h x) (i : Fin m) :
    AnalyticAt ℝ (fun y ↦ (h y).ofLp i) x := by
  simpa [Function.comp_def] using
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).analyticAt (h x)).comp hh

theorem contDiffAt_of_mem_obsSpan {m : ℕ} {f : E → E} {h : E → EuclideanSpace ℝ (Fin m)}
    {x : E} (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    {φ : E → ℝ} (hφ : φ ∈ obsSpan f h) : ContDiffAt ℝ ∞ φ x := by
  induction hφ using Submodule.span_induction with
  | mem _ hψ =>
    rcases hψ with ⟨i, l, rfl⟩
    exact contDiffAt_iteratedLieDeriv hf (contDiffAt_coord_of_contDiffAt hh i) l
  | zero => exact contDiffAt_const
  | add _ _ _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul _ _ _ ih => exact contDiffAt_const.smul ih

/-- Closure of `obsSpan f h` under `lieDeriv f` for `C^∞` `(f, h)`. -/
theorem lieDeriv_mem_obsSpan {m : ℕ} {f : E → E} {h : E → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) {φ : E → ℝ} (hφ : φ ∈ obsSpan f h) :
    lieDeriv f φ ∈ obsSpan f h := by
  induction hφ using Submodule.span_induction with
  | mem _ hψ =>
    rcases hψ with ⟨i, l, rfl⟩; rw [← iteratedLieDeriv_succ']
    exact iteratedLieDeriv_mem_obsSpan f h i (l + 1)
  | zero =>
    rw [show lieDeriv f (0 : E → ℝ) = 0 from funext fun x ↦ lieDeriv_const f 0 x]
    exact Submodule.zero_mem _
  | add φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    rw [show lieDeriv f (φ₁ + φ₂) = lieDeriv f φ₁ + lieDeriv f φ₂ from funext fun x ↦
      lieDeriv_add
        ((contDiffAt_of_mem_obsSpan hf.contDiffAt hh.contDiffAt h₁).differentiableAt (by simp))
        ((contDiffAt_of_mem_obsSpan hf.contDiffAt hh.contDiffAt h₂).differentiableAt (by simp))]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c φ₁ h₁ ih =>
    rw [show lieDeriv f (c • φ₁) = c • lieDeriv f φ₁ from funext fun x ↦
      lieDeriv_smul c
        ((contDiffAt_of_mem_obsSpan hf.contDiffAt hh.contDiffAt h₁).differentiableAt (by simp))]
    exact Submodule.smul_mem _ c ih

/-- Minimality of `obsSpan f h`. -/
theorem isSmallest_obsSpan {m : ℕ} {f : E → E} {h : E → EuclideanSpace ℝ (Fin m)}
    {S : Submodule ℝ (E → ℝ)} (hcoord : ∀ i : Fin m, (fun y ↦ (h y).ofLp i) ∈ S)
    (hlie : ∀ φ ∈ S, lieDeriv f φ ∈ S) : obsSpan f h ≤ S := by
  rw [obsSpan_def, Submodule.span_le]; rintro _ ⟨i, l, rfl⟩
  induction l with
  | zero => simpa using hcoord i
  | succ _ ih => rw [iteratedLieDeriv_succ']; exact hlie _ ih

end LieDeriv

section DiffObsSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean gradient `(toDual ℝ E).symm (fderiv ℝ φ x)` of `φ : E → ℝ` at `x : E`. -/
@[expose] def gradAt (φ : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)

theorem gradAt_def (φ : E → ℝ) (x : E) :
    gradAt φ x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x) := rfl

@[simp] theorem inner_gradAt_left (φ : E → ℝ) (x v : E) :
    ⟪gradAt φ x, v⟫ = fderiv ℝ φ x v := by simp [gradAt]

/-- Differential observability subspace `dG(x)` spanned by `{gradAt φ x | φ ∈ obsSpan f h}`. -/
@[expose] def diffObsSubspace {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    Submodule ℝ E := Submodule.span ℝ {gradAt φ x | φ ∈ obsSpan f h}

theorem diffObsSubspace_def {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    diffObsSubspace f h x = Submodule.span ℝ {gradAt φ x | φ ∈ obsSpan f h} := rfl

theorem gradAt_mem_diffObsSubspace {m : ℕ} {f : E → E} {h : E → EuclideanSpace ℝ (Fin m)}
    {x : E} {φ : E → ℝ} (hφ : φ ∈ obsSpan f h) : gradAt φ x ∈ diffObsSubspace f h x :=
  Submodule.subset_span ⟨φ, hφ, rfl⟩

theorem gradAt_iteratedLieDeriv_mem_diffObsSubspace {m : ℕ} {f : E → E}
    {h : E → EuclideanSpace ℝ (Fin m)} (x : E) (i : Fin m) (l : ℕ) :
    gradAt (iteratedLieDeriv f l (fun y ↦ (h y).ofLp i)) x ∈ diffObsSubspace f h x :=
  gradAt_mem_diffObsSubspace (iteratedLieDeriv_mem_obsSpan f h i l)

/-- When `(f, h)` are `C^∞` at `x`, `diffObsSubspace f h x` is spanned by the gradients of the
generating iterated Lie derivatives. -/
theorem diffObsSubspace_eq_span_iteratedLieDeriv {m : ℕ} {f : E → E}
    {h : E → EuclideanSpace ℝ (Fin m)} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x) :
    diffObsSubspace f h x = Submodule.span ℝ
      {gradAt (iteratedLieDeriv f l (fun y ↦ (h y).ofLp i)) x | (i : Fin m) (l : ℕ)} := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [diffObsSubspace_def, Submodule.span_le]; rintro _ ⟨φ, hφ, rfl⟩
    induction hφ using Submodule.span_induction with
    | mem _ hψ => rcases hψ with ⟨i, l, rfl⟩; exact Submodule.subset_span ⟨i, l, rfl⟩
    | zero => rw [show gradAt (0 : E → ℝ) x = 0 by simp [gradAt]]; exact Submodule.zero_mem _
    | add φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
      rw [show gradAt (φ₁ + φ₂) x = gradAt φ₁ x + gradAt φ₂ x from TauCeti.gradient_add
        ((contDiffAt_of_mem_obsSpan hf hh h₁).differentiableAt (by simp))
        ((contDiffAt_of_mem_obsSpan hf hh h₂).differentiableAt (by simp))]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c φ₁ _ ih =>
      rw [show gradAt (c • φ₁) x = c • gradAt φ₁ x from TauCeti.gradient_const_smul (f := φ₁) c]
      exact Submodule.smul_mem _ c ih
  · rintro _ ⟨i, l, rfl⟩
    exact ⟨iteratedLieDeriv f l (fun y ↦ (h y).ofLp i), iteratedLieDeriv_mem_obsSpan f h i l, rfl⟩

end DiffObsSubspace

/-! ### 2. Continuous-Time Weak Observability Predicates -/

section ObservabilityPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous-time weak observability of `(f, h)` at `x₀` relative to `X`. -/
@[expose] def IsWeaklyObservableAt {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m))
    (X : Set E) (x₀ : E) : Prop :=
  ∃ U ∈ 𝓝 x₀, ∃ T > 0, ∀ x₁ ∈ U ∩ X, ∀ γ₀ γ₁ : ℝ → E, γ₀ 0 = x₀ → γ₁ 0 = x₁ →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₀ (f (γ₀ t)) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, h (γ₀ t) = h (γ₁ t)) → x₁ = x₀

@[grind =] theorem isWeaklyObservableAt_iff {m : ℕ} {f : E → E}
    {h : E → EuclideanSpace ℝ (Fin m)} {X : Set E} {x₀ : E} : IsWeaklyObservableAt f h X x₀ ↔
      ∃ U ∈ 𝓝 x₀, ∃ T > 0, ∀ x₁ ∈ U ∩ X, ∀ γ₀ γ₁ : ℝ → E, γ₀ 0 = x₀ → γ₁ 0 = x₁ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₀ (f (γ₀ t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, h (γ₀ t) = h (γ₁ t)) → x₁ = x₀ := Iff.rfl

/-- Local weak observability on `M`: every `x₀ ∈ M` has an open neighborhood `U ⊆ M` and `T > 0`
where `[0, T]`-solutions in `M` exist on `U` and are uniquely determined by `[0, T]` outputs. -/
@[expose] def IsLocallyWeaklyObservableOn {m : ℕ} (f : E → E) (h : E → EuclideanSpace ℝ (Fin m))
    (M : Set E) : Prop :=
  ∀ x₀ ∈ M, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ M ∧ ∃ T > 0,
    (∀ x ∈ U, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Icc 0 T,
      γ t ∈ M ∧ HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t) ∧
    (∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ γ₁ γ₂ : ℝ → E, γ₁ 0 = x₁ → γ₂ 0 = x₂ →
      (∀ t ∈ Icc 0 T, γ₁ t ∈ M ∧ HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, γ₂ t ∈ M ∧ HasDerivWithinAt γ₂ (f (γ₂ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, h (γ₁ t) = h (γ₂ t)) → x₁ = x₂)

@[grind =] theorem isLocallyWeaklyObservableOn_iff {m : ℕ} {f : E → E}
    {h : E → EuclideanSpace ℝ (Fin m)} {M : Set E} : IsLocallyWeaklyObservableOn f h M ↔
      ∀ x₀ ∈ M, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ M ∧ ∃ T > 0, (∀ x ∈ U, ∃ γ : ℝ → E,
        γ 0 = x ∧ ∀ t ∈ Icc 0 T, γ t ∈ M ∧ HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t) ∧
      (∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ γ₁ γ₂ : ℝ → E, γ₁ 0 = x₁ → γ₂ 0 = x₂ →
        (∀ t ∈ Icc 0 T, γ₁ t ∈ M ∧ HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, γ₂ t ∈ M ∧ HasDerivWithinAt γ₂ (f (γ₂ t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, h (γ₁ t) = h (γ₂ t)) → x₁ = x₂) := Iff.rfl

end ObservabilityPredicates

/-! ### 3. Counterexample to Unqualified Pointwise Necessity -/

section Counterexample

private lemma analyticOnNhd_toLp_fin1 {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![g (x.ofLp 0)])
      Set.univ := fun x _ ↦ by
  let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let E_to := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap
  rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![g (y.ofLp 0)]) =
      fun y ↦ (E_to.comp L) (g (y.ofLp 0)) from funext fun y ↦ by ext i; fin_cases i; rfl]
  exact ((E_to.comp L).analyticAt _).comp ((hg (x.ofLp 0) (mem_univ _)).comp_of_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).analyticAt x) rfl)

/-- **Counterexample to unqualified pointwise necessity**: on `EuclideanSpace ℝ (Fin 1)`,
`f x = sin (π x₀)`, `h x = x₀ ^ 3` on `|x₀| ≤ 1` is globally observable yet has
`diffObsSubspace f h 0 = ⊥` (`finrank = 0 ≠ 1`). -/
theorem not_finrank_diffObsSubspace_of_weaklyObservable_witness :
    let E := EuclideanSpace ℝ (Fin 1); let X : Set E := {x | |x.ofLp 0| ≤ 1}
    let f : E → E := fun x ↦ WithLp.toLp 2 ![Real.sin (Real.pi * x.ofLp 0)]
    let h : E → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![(x.ofLp 0) ^ 3]
    AnalyticOnNhd ℝ f Set.univ ∧ AnalyticOnNhd ℝ h Set.univ ∧
    LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ f ∧
    (∀ x ∈ frontier X, ⟪f x, id x⟫ = 0) ∧
    IsWeaklyObservableAt f h X 0 ∧
    (∀ (x₀ x₁ : E) (T : ℝ), 0 < T → ∀ γ₀ γ₁ : ℝ → E, γ₀ 0 = x₀ → γ₁ 0 = x₁ →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₀ (f (γ₀ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, h (γ₀ t) = h (γ₁ t)) → x₁ = x₀) ∧
    diffObsSubspace f h 0 = ⊥ ∧ Module.finrank ℝ (diffObsSubspace f h 0) = 0 ∧
    Module.finrank ℝ (diffObsSubspace f h 0) ≠ 1 := by
  intro E X f h
  have hnorm : ∀ z : E, ‖z‖ = |z.ofLp 0| := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hf_an : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_toLp_fin1
    fun u _ ↦ Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)
  have hh_an : AnalyticOnNhd ℝ h Set.univ :=
    analyticOnNhd_toLp_fin1 fun u _ ↦ analyticAt_id.pow 3
  have hfl : LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ f :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, hnorm, hnorm]
      calc |Real.sin (Real.pi * x.ofLp 0) - Real.sin (Real.pi * y.ofLp 0)|
          ≤ |Real.pi * x.ofLp 0 - Real.pi * y.ofLp 0| := Real.abs_sin_sub_sin_le _ _
        _ = Real.pi * |x.ofLp 0 - y.ofLp 0| := by rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have htan : ∀ x ∈ frontier X, ⟪f x, id x⟫ = 0 := fun x hx ↦ by
    have hX_ball : X = Metric.closedBall (0 : E) 1 := by
      ext z; simp [X, Metric.mem_closedBall, dist_zero_right, hnorm]
    rw [hX_ball, frontier_closedBall (0 : E) one_ne_zero, Metric.mem_sphere, dist_zero_right,
      hnorm] at hx
    have hfx0 : f x = 0 := by
      ext i; fin_cases i
      rcases abs_eq zero_le_one |>.mp hx with h1 | h1 <;> simp [f, h1, Real.sin_pi]
    simp [hfx0]
  have hglob : ∀ (x₀ x₁ : E) (T : ℝ), 0 < T → ∀ γ₀ γ₁ : ℝ → E, γ₀ 0 = x₀ → γ₁ 0 = x₁ →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₀ (f (γ₀ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, h (γ₀ t) = h (γ₁ t)) → x₁ = x₀ := fun x₀ x₁ T hT γ₀ γ₁ h0 h1 _ _ hh_eq ↦ by
    have heq0 := hh_eq 0 ⟨le_rfl, hT.le⟩; rw [h0, h1] at heq0
    have hpow := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) heq0
    change (x₀.ofLp 0) ^ 3 = (x₁.ofLp 0) ^ 3 at hpow
    ext i; fin_cases i; exact (Odd.strictMono_pow (by decide : Odd 3)).injective hpow.symm
  have hbot : diffObsSubspace f h 0 = ⊥ := by
    rw [diffObsSubspace_eq_span_iteratedLieDeriv (hf_an 0 (mem_univ _)).contDiffAt
      (hh_an 0 (mem_univ _)).contDiffAt, Submodule.span_eq_bot]
    rintro _ ⟨i, l, rfl⟩; fin_cases i
    have hderiv0 : fderiv ℝ (fun y : E ↦ (h y).ofLp 0) 0 = 0 := by
      have hhas := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := (0 : E))).pow 3
      change HasFDerivAt (fun y : E ↦ (h y).ofLp 0) _ 0 at hhas; rw [hhas.fderiv]; simp
    have hfd_l := fderiv_iteratedLieDeriv_eq_zero_of_eq_zero (hf_an 0 (mem_univ _)).contDiffAt
      (analyticAt_coord_of_analyticAt (hh_an 0 (mem_univ _)) 0).contDiffAt
      (by ext j; fin_cases j; simp [f]) hderiv0 l
    simp [gradAt, hfd_l]
  exact ⟨hf_an, hh_an, hfl, htan,
    ⟨Set.univ, univ_mem, 1, one_pos, fun x₁ _ γ₀ γ₁ h0 h1 hg₀ hg₁ hh_eq ↦
      hglob 0 x₁ 1 one_pos γ₀ γ₁ h0 h1 hg₀ hg₁ hh_eq⟩, hglob, hbot,
    by rw [hbot, finrank_bot], by rw [hbot, finrank_bot]; omega⟩

end Counterexample

/-! ### 4. Pointwise Sufficiency for Nonlinear Observability -/

section PointwiseSufficiency

private lemma exists_fin_linearIndependent_gradAt_of_finrank {n m d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ ∞ f x₀) (hh : ContDiffAt ℝ ∞ h x₀)
    (hd : Module.finrank ℝ (diffObsSubspace f h x₀) = d) :
    ∃ p : Fin d → Fin m × ℕ, LinearIndependent ℝ
      (fun k ↦ gradAt (iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1)) x₀) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S := {gradAt (iteratedLieDeriv f l (fun y ↦ (h y).ofLp i)) x₀ | (i : Fin m) (l : ℕ)}
  obtain ⟨b, hb_sub, hsp, hli⟩ := exists_linearIndependent ℝ S
  have hfin : b.Finite := hli.finite; let _ : Fintype b := hfin.fintype
  have hspan_eq : Submodule.span ℝ (Set.range ((↑) : b → E)) = diffObsSubspace f h x₀ := by
    rw [Subtype.range_coe, hsp, diffObsSubspace_eq_span_iteratedLieDeriv hf hh]
  let e : Fin d ≃ b :=
    (Fintype.equivFinOfCardEq (by rw [← hd, ← hspan_eq, finrank_span_eq_card hli])).symm
  choose i_fn l_fn hspec using fun k : Fin d ↦ hb_sub (e k).2
  refine ⟨fun k ↦ (i_fn k, l_fn k), ?_⟩
  rw [show (fun k ↦ gradAt (iteratedLieDeriv f (l_fn k) (fun y ↦ (h y).ofLp (i_fn k))) x₀) =
      ((↑) : b → E) ∘ e from funext hspec]
  exact hli.comp e e.injective

private lemma ker_pi_fderiv_eq_orthogonal {n d : ℕ}
    {φ : Fin d → EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    LinearMap.ker (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀).toLinearMap =
      (Submodule.span ℝ (Set.range fun k ↦ gradAt (φ k) x₀))ᗮ := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_orthogonal]; simp only [ContinuousLinearMap.coe_coe]
  refine ⟨fun hv w hw ↦ ?_, fun hv ↦ ?_⟩
  · induction hw using Submodule.span_induction with
    | mem _ hm => rcases hm with ⟨k, rfl⟩; rw [inner_gradAt_left]; exact congrFun hv k
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
  · ext k; simp only [ContinuousLinearMap.pi_apply]; rw [← inner_gradAt_left]
    exact hv _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma bijective_pi_fderiv_of_linearIndependent_gradAt {n : ℕ}
    {φ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hli : LinearIndependent ℝ (fun k ↦ gradAt (φ k) x₀)) :
    Function.Bijective (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀) := by
  let L := ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀
  have hB_top : Submodule.span ℝ (Set.range fun k ↦ gradAt (φ k) x₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, ker_pi_fderiv_eq_orthogonal, hB_top, Submodule.eq_bot_iff]
    intro v hv
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hv v Submodule.mem_top)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun])).mp hinj⟩

/-- **Local injectivity and arbitrary-horizon distinguishability under full rank**: if `(f, h)` are
`C^∞` at `x₀` and `Module.finrank ℝ (diffObsSubspace f h x₀) = n`, then there exist `n` iterated
Lie derivatives injective on an open neighborhood `U ∋ x₀`, and for every `T > 0`, solutions on
`[0, T]` starting in `U` are uniquely determined by their `[0, T]` outputs. -/
theorem injOn_and_distinguish_of_finrank_diffObsSubspace_of_contDiffAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ ∞ f x₀) (hh : ContDiffAt ℝ ∞ h x₀)
    (hrank : Module.finrank ℝ (diffObsSubspace f h x₀) = n) :
    ∃ (p : Fin n → Fin m × ℕ) (U : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ x₀ ∈ U ∧
      InjOn (fun x k ↦ iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1) x) U ∧
      ∀ T > 0, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin n),
        γ₁ 0 = x₁ → γ₂ 0 = x₂ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₁ (f (γ₁ t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt γ₂ (f (γ₂ t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, h (γ₁ t) = h (γ₂ t)) → x₁ = x₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨p, hli⟩ := exists_fin_linearIndependent_gradAt_of_finrank hf hh hrank
  let φ : Fin n → E → ℝ := fun k x ↦ iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1) x
  let Φ : E → (Fin n → ℝ) := fun x k ↦ φ k x
  let L : ℕ := Finset.univ.sup fun k : Fin n ↦ (p k).2
  obtain ⟨Wf, hWf_nhds, hWf_cd⟩ :=
    (hf.of_le (by simp : ((L + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
  obtain ⟨Wh, hWh_nhds, hWh_cd⟩ :=
    (hh.of_le (by simp : ((L + 1 : ℕ) : ℕ∞ω) ≤ ∞)).contDiffOn le_rfl (by simp)
  let W := interior (Wf ∩ Wh); have hW_open : IsOpen W := isOpen_interior
  have hWf_on : ContDiffOn ℝ ((L + 1 : ℕ) : ℕ∞ω) f W :=
    hWf_cd.mono (interior_subset.trans inter_subset_left)
  have hWh_on : ContDiffOn ℝ ((L + 1 : ℕ) : ℕ∞ω) h W :=
    hWh_cd.mono (interior_subset.trans inter_subset_right)
  have hφ_at : ∀ k, ContDiffAt ℝ ∞ (φ k) x₀ :=
    fun k ↦ contDiffAt_iteratedLieDeriv hf (contDiffAt_coord_of_contDiffAt hh (p k).1) (p k).2
  let eL : E ≃L[ℝ] (Fin n → ℝ) := (LinearEquiv.ofBijective
    (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀).toLinearMap
    (bijective_pi_fderiv_of_linearIndependent_gradAt hli)).toContinuousLinearEquiv
  obtain ⟨U₀, hU₀_nhds, hU₀_inj⟩ := ((contDiffAt_pi.mpr fun k ↦ (hφ_at k).of_le
    (by simp)).hasStrictFDerivAt (hasFDerivAt_pi.mpr fun k ↦
      ((hφ_at k).differentiableAt (by simp)).hasFDerivAt) one_ne_zero :
    HasStrictFDerivAt Φ (eL : E →L[ℝ] (Fin n → ℝ)) x₀).exists_mem_nhds_injOn
  refine ⟨p, interior U₀ ∩ W, isOpen_interior.inter hW_open,
    ⟨mem_interior_iff_mem_nhds.mpr hU₀_nhds, mem_interior_iff_mem_nhds.mpr
      (inter_mem hWf_nhds hWh_nhds)⟩, hU₀_inj.mono (inter_subset_left.trans interior_subset),
    fun T hT x₁ hx₁ x₂ hx₂ γ₁ γ₂ h0₁ h0₂ hγ₁ hγ₂ hh_eq ↦ ?_⟩
  apply hU₀_inj.mono (inter_subset_left.trans interior_subset) hx₁ hx₂; ext k
  have hc₁ := (hγ₁ 0 ⟨le_rfl, hT.le⟩).continuousWithinAt
  have hc₂ := (hγ₂ 0 ⟨le_rfl, hT.le⟩).continuousWithinAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp ((hc₁.eventually
    (hW_open.mem_nhds (h0₁.symm ▸ hx₁.2))).and (hc₂.eventually
      (hW_open.mem_nhds (h0₂.symm ▸ hx₂.2))))
  have hsub : Ioo (0 : ℝ) (min T δ) ⊆ Icc 0 T :=
    fun t ht ↦ ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  have hW_mem : ∀ t ∈ Ioo (0 : ℝ) (min T δ), γ₁ t ∈ W ∧ γ₂ t ∈ W := fun t ht ↦ hδ_ball
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_right _ _), hsub ht⟩
  have hcomp_on : ContDiffOn ℝ ((L + 1 : ℕ) : ℕ∞ω) (fun y ↦ (h y).ofLp (p k).1) W :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) (p k).1).contDiff.contDiffOn.comp
      hWh_on (mapsTo_univ h W)
  have hk_le : (p k).2 ≤ L + 1 :=
    (Finset.le_sup (f := fun j : Fin n ↦ (p j).2) (Finset.mem_univ k)).trans (Nat.le_succ L)
  have hid (γ : ℝ → E) (hw : ∀ t ∈ Ioo (0 : ℝ) (min T δ), γ t ∈ W)
      (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t) :=
    iteratedDeriv_comp_eq_iteratedLieDeriv_on_of_le hW_open isOpen_Ioo hWf_on hcomp_on
      (fun t ht ↦ ⟨hw t ht, (hd t (hsub ht)).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le (min_le_left _ _)))⟩) hk_le
  have hle_L1 : ((0 + (p k).2 : ℕ) : ℕ∞ω) ≤ ((L + 1 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by omega : 0 + (p k).2 ≤ L + 1)
  have hφ_cont : ∀ x ∈ interior U₀ ∩ W, ContinuousAt (φ k) x := fun x hx ↦
    (contDiffAt_iteratedLieDeriv_nat ((hWf_on.contDiffAt (hW_open.mem_nhds hx.2)).of_le hle_L1)
      ((contDiffAt_coord_of_contDiffAt (hWh_on.contDiffAt (hW_open.mem_nhds hx.2))
        (p k).1).of_le hle_L1)).continuousAt
  have hnhds_le := nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT (lt_min hT hδ)) hsub)
  rw [ContinuousWithinAt, h0₁] at hc₁; rw [ContinuousWithinAt, h0₂] at hc₂
  have hev_gt : (fun t ↦ φ k (γ₁ t)) =ᶠ[𝓝[>] 0] (fun t ↦ φ k (γ₂ t)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hT hδ)] with t ht
    have hev : (fun s ↦ (h (γ₁ s)).ofLp (p k).1) =ᶠ[𝓝 t] (fun s ↦ (h (γ₂ s)).ofLp (p k).1) :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp (p k).1) (hh_eq s (hsub hs))
    dsimp only [φ]
    rw [← hid γ₁ (fun s hs ↦ (hW_mem s hs).1) hγ₁ t ht,
      ← hid γ₂ (fun s hs ↦ (hW_mem s hs).2) hγ₂ t ht, hev.iteratedDeriv_eq]
  exact tendsto_nhds_unique (((hφ_cont x₁ hx₁).tendsto.comp (hc₁.mono_left hnhds_le)).congr' hev_gt)
    ((hφ_cont x₂ hx₂).tendsto.comp (hc₂.mono_left hnhds_le))

/-- **Pointwise sufficiency (`C^∞` form)**: if `f` and `h` are `C^∞` at `x₀` and
`Module.finrank ℝ (diffObsSubspace f h x₀) = n`, then `IsWeaklyObservableAt f h X x₀`. -/
theorem isWeaklyObservableAt_of_finrank_diffObsSubspace_of_contDiffAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ ∞ f x₀) (hh : ContDiffAt ℝ ∞ h x₀)
    (hrank : Module.finrank ℝ (diffObsSubspace f h x₀) = n) : IsWeaklyObservableAt f h X x₀ :=
  let ⟨_, U, hU_open, hx₀_U, _, hdist⟩ :=
    injOn_and_distinguish_of_finrank_diffObsSubspace_of_contDiffAt hf hh hrank
  ⟨U, hU_open.mem_nhds hx₀_U, 1, one_pos, fun x₁ hx₁ γ₀ γ₁ h0 h1 hg₀ hg₁ hh_eq ↦
    (hdist 1 one_pos x₀ hx₀_U x₁ hx₁.1 γ₀ γ₁ h0 h1 hg₀ hg₁ hh_eq).symm⟩

/-- **Pointwise sufficiency (`thm:nonlinObservability`)**: if `f` and `h` are real-analytic at `x₀`
and `Module.finrank ℝ (diffObsSubspace f h x₀) = n`, then `IsWeaklyObservableAt f h X x₀`. -/
theorem isWeaklyObservableAt_of_finrank_diffObsSubspace {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hf : AnalyticAt ℝ f x₀) (hh : AnalyticAt ℝ h x₀)
    (hrank : Module.finrank ℝ (diffObsSubspace f h x₀) = n) : IsWeaklyObservableAt f h X x₀ :=
  isWeaklyObservableAt_of_finrank_diffObsSubspace_of_contDiffAt
    (hf.contDiffAt.of_le le_top) (hh.contDiffAt.of_le le_top) hrank

/-- **Full rank on an open set implies local weak observability**: if `M` is open, `(f, h)` are
`C^∞` on `M`, and `Module.finrank ℝ (diffObsSubspace f h x) = n` on `M`, then
`IsLocallyWeaklyObservableOn f h M`. -/
theorem isLocallyWeaklyObservableOn_of_finrank_diffObsSubspace {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsOpen M)
    (hf : ContDiffOn ℝ ∞ f M) (hh : ContDiffOn ℝ ∞ h M)
    (hrank : ∀ x ∈ M, Module.finrank ℝ (diffObsSubspace f h x) = n) :
    IsLocallyWeaklyObservableOn f h M := fun x₀ hx₀ ↦ by
  obtain ⟨_, U₀, hU₀_open, hx₀_U₀, _, hdist⟩ :=
    injOn_and_distinguish_of_finrank_diffObsSubspace_of_contDiffAt
      (hf.contDiffAt (hM.mem_nhds hx₀)) (hh.contDiffAt (hM.mem_nhds hx₀)) (hrank x₀ hx₀)
  obtain ⟨Φ, hΦ_cd, hΦ_zero, _, hΦ_ode⟩ :=
    ODE.exists_contDiffAt_localFlow (n := 0) f (hf.of_le (by simp)) (hM.mem_nhds hx₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hΦ_cd.continuousAt.eventually (hM.mem_nhds (by simpa [hΦ_zero] using hx₀))).and hΦ_ode)
  refine ⟨U₀ ∩ M ∩ Metric.ball x₀ (r / 2), (hU₀_open.inter hM).inter Metric.isOpen_ball,
    ⟨⟨hx₀_U₀, hx₀⟩, Metric.mem_ball_self (half_pos hr)⟩, fun _ hx ↦ hx.1.2, r / 2, half_pos hr,
    fun x hx ↦ ⟨Φ x, hΦ_zero x, fun t ht ↦ ?_⟩,
    fun x₁ hx₁ x₂ hx₂ γ₁ γ₂ h0₁ h0₂ hγ₁ hγ₂ hh_eq ↦ hdist (r / 2) (half_pos hr) x₁ hx₁.1.1
      x₂ hx₂.1.1 γ₁ γ₂ h0₁ h0₂ (fun t ht ↦ (hγ₁ t ht).2) (fun t ht ↦ (hγ₂ t ht).2) hh_eq⟩
  have hdp : dist (x, t) (x₀, (0 : ℝ)) < r := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ⟨(Metric.mem_ball.mp hx.2).trans (half_lt_self hr), ht.2.trans_lt (half_lt_self hr)⟩
  exact ⟨(hball hdp).1, (hball hdp).2.hasDerivWithinAt⟩

end PointwiseSufficiency

/-! ### 5. Hermann–Krener Open-Dense Necessity -/

section OpenDenseNecessity

private lemma linearIndependent_gradAt_of_det_ne_zero {n d : ℕ}
    {φ : Fin d → EuclideanSpace ℝ (Fin n) → ℝ} (w : Fin d → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hdet : (Matrix.of fun k j ↦ fderiv ℝ (φ k) x (w j)).det ≠ 0) :
    LinearIndependent ℝ (fun k ↦ gradAt (φ k) x) := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k j ↦ fderiv ℝ (φ k) x (w j)
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : A.transpose *ᵥ c = 0 := by
    ext j; have hinner := congrArg (fun u ↦ ⟪u, w j⟫) hc
    simp only [sum_inner, inner_smul_left, inner_zero_left, inner_gradAt_left] at hinner
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hinner
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hmul)

private lemma exists_dual_probe_det_ne_zero {n d : ℕ}
    {φ : Fin d → EuclideanSpace ℝ (Fin n) → ℝ} {M : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hM : IsOpen M) (hx₀ : x₀ ∈ M)
    (hφ_on : ∀ k, ContDiffOn ℝ ∞ (φ k) M)
    (hsurj : Function.Surjective (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀)) :
    ∃ w : Fin d → EuclideanSpace ℝ (Fin n),
      (Matrix.of fun k j ↦ fderiv ℝ (φ k) x₀ (w j)).det ≠ 0 ∧
      ContinuousAt (fun x ↦ (Matrix.of fun k j ↦ fderiv ℝ (φ k) x (w j)).det) x₀ := by
  choose w hw using fun j : Fin d ↦ hsurj (Pi.single j (1 : ℝ))
  let A := fun x ↦ Matrix.of fun k j ↦ fderiv ℝ (φ k) x (w j)
  have hAx₀ : A x₀ = 1 := by
    ext k j; simpa [A, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hw j) k
  refine ⟨w, by change (A x₀).det ≠ 0; rw [hAx₀, Matrix.det_one]; exact one_ne_zero, ?_⟩
  rw [show (fun x ↦ (A x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin d, A x (σ k) k from funext fun x ↦ by
    rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  exact tendsto_finsetSum _ fun σ _ ↦ continuousAt_const.mul (tendsto_finsetProd _ fun k _ ↦
    ((ContinuousLinearMap.apply ℝ ℝ (w k)).continuous.continuousAt).comp
      ((((hφ_on (σ k)).contDiffAt (hM.mem_nhds hx₀)).fderiv_right (m := 1) (by simp)).continuousAt))

private lemma finrank_diffObsSubspace_eq_of_linearIndependent {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (p : Fin n → Fin m × ℕ) (x : EuclideanSpace ℝ (Fin n))
    (hli : LinearIndependent ℝ
      (fun k ↦ gradAt (iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1)) x)) :
    Module.finrank ℝ (diffObsSubspace f h x) = n := by
  let φ := fun k y ↦ iteratedLieDeriv f (p k).2 (fun z ↦ (h z).ofLp (p k).1) y
  have hle₁ : n ≤ Module.finrank ℝ (diffObsSubspace f h x) := calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun k ↦ gradAt (φ k) x)) :=
      (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℝ (diffObsSubspace f h x) := Submodule.finrank_mono (Submodule.span_le.mpr
      (by rintro _ ⟨k, rfl⟩; exact gradAt_iteratedLieDeriv_mem_diffObsSubspace x (p k).1 (p k).2))
  exact le_antisymm ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) hle₁

/-- Openness of the full-rank observability locus on an open `C^∞` domain `M`. -/
theorem isOpen_setOf_finrank_diffObsSubspace_eq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : IsOpen M)
    (hf : ContDiffOn ℝ ∞ f M) (hh : ContDiffOn ℝ ∞ h M) :
    IsOpen {x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n} := by
  rw [isOpen_iff_mem_nhds]; rintro x₀ ⟨hx₀M, hrank₀⟩
  obtain ⟨p, hli⟩ := exists_fin_linearIndependent_gradAt_of_finrank
    (hf.contDiffAt (hM.mem_nhds hx₀M)) (hh.contDiffAt (hM.mem_nhds hx₀M)) hrank₀
  let φ := fun k x ↦ iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1) x
  have hφ_on : ∀ k, ContDiffOn ℝ ∞ (φ k) M := fun k ↦ contDiffOn_iteratedLieDeriv hM hf
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) (p k).1).contDiff.contDiffOn.comp
      hh (mapsTo_univ h M)) (p k).2
  obtain ⟨w, hdet₀, hcont_det⟩ := exists_dual_probe_det_ne_zero hM hx₀M hφ_on
    (bijective_pi_fderiv_of_linearIndependent_gradAt hli).surjective
  exact Filter.mem_of_superset (inter_mem (hM.mem_nhds hx₀M) (hcont_det.eventually_ne hdet₀))
    fun x hx ↦ ⟨hx.1, finrank_diffObsSubspace_eq_of_linearIndependent p x
      (linearIndependent_gradAt_of_det_ne_zero w hx.2)⟩

private lemma eventuallyEq_of_analyticAt_iteratedDeriv_eq {g₁ g₂ : ℝ → ℝ} {t₀ : ℝ}
    (hg₁ : AnalyticAt ℝ g₁ t₀) (hg₂ : AnalyticAt ℝ g₂ t₀)
    (hderiv : ∀ l : ℕ, iteratedDeriv l g₁ t₀ = iteratedDeriv l g₂ t₀) : g₁ =ᶠ[𝓝 t₀] g₂ := by
  obtain ⟨p, r, hp⟩ := hg₁.sub hg₂
  have hp0 : ∀ l : ℕ, p l = 0 := fun l ↦ by
    have hfac : (l.factorial : ℝ) * p l (fun _ ↦ 1) = 0 := calc
      (l.factorial : ℝ) * p l (fun _ ↦ (1 : ℝ)) = ∑ _σ : Equiv.Perm (Fin l), p l (fun _ ↦ 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin]
      _ = iteratedFDeriv ℝ l (g₁ - g₂) t₀ (fun _ ↦ 1) :=
        (hp.iteratedFDeriv_eq_sum_of_completeSpace (n := l) (fun _ ↦ (1 : ℝ))).symm
      _ = 0 := by
        change iteratedDeriv l (g₁ - g₂) t₀ = 0
        rw [iteratedDeriv_sub (hg₁.contDiffAt.of_le (by simp : (l : ℕ∞ω) ≤ ω))
          (hg₂.contDiffAt.of_le (by simp : (l : ℕ∞ω) ≤ ω)), hderiv l, sub_self]
    have h1 := (mul_eq_zero.mp hfac).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
    ext; rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p l), h1]; simp
  refine (Filter.eventually_of_mem (Metric.eball_mem_nhds t₀ hp.r_pos) fun y hy ↦ ?_).mono
    fun y hy ↦ sub_eq_zero.mp (by simpa using hy)
  have hsum := hp.hasSum (by simpa [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero] using hy)
  rw [show (fun l : ℕ ↦ p l (fun _ ↦ y - t₀)) = 0 from funext fun l ↦ by simp [hp0 l]] at hsum
  simpa [add_sub_cancel] using hsum.unique hasSum_zero

private lemma exists_indistinguishable_point_of_finrank_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM : IsOpen M) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hUM : U ⊆ M)
    (hf : ContDiffOn ℝ ∞ f M) (hh : ContDiffOn ℝ ∞ h M)
    (hmax : ∀ x ∈ M, Module.finrank ℝ (diffObsSubspace f h x) ≤ 0) (hn : 0 < n) :
    ∃ x₁ ∈ U, x₁ ≠ x₀ ∧ ∀ ψ ∈ obsSpan f h, ψ x₁ = ψ x₀ := by
  let E := EuclideanSpace ℝ (Fin n); obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let e₀ : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ); let x₁ := x₀ + (r / 2) • e₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 ⟨0, hn⟩ (1 : ℝ) from rfl, PiLp.norm_single]; simp
  have hx₁_ball : x₁ ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), he₀, mul_one]; exact half_lt_self hr
  have hx₁_ne : x₁ ≠ x₀ := fun heq ↦ by
    have hnorm : ‖(r / 2) • e₀‖ = 0 := by rw [add_eq_left.mp heq, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), he₀, mul_one] at hnorm; linarith
  refine ⟨x₁, hball hx₁_ball, hx₁_ne, fun ψ hψ ↦ ?_⟩
  have hψ_diff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ ψ z := fun z hz ↦
    (contDiffAt_of_mem_obsSpan (hf.contDiffAt (hM.mem_nhds (hUM (hball hz))))
      (hh.contDiffAt (hM.mem_nhds (hUM (hball hz)))) hψ).differentiableAt (by simp)
  exact (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hψ_diff z hz).differentiableWithinAt) (fun z hz ↦ by
      have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hmax z (hUM (hball hz))))
      have hgrad0 : gradAt ψ z = 0 := by
        have := gradAt_mem_diffObsSubspace (x := z) hψ; rwa [hbot, Submodule.mem_bot] at this
      rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz) (hψ_diff z hz)]
      ext v; rw [← inner_gradAt_left, hgrad0, inner_zero_left]; rfl)
    hx₁_ball (Metric.mem_ball_self hr)

private lemma surj_and_ker_ne_bot_of_linearIndependent_gradAt {n d : ℕ}
    {φ : Fin d → EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hdn : d < n)
    (hli : LinearIndependent ℝ (fun k ↦ gradAt (φ k) x₀)) :
    let L₀ := ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀
    Function.Surjective L₀ ∧ Module.finrank ℝ (LinearMap.range L₀.toLinearMap) = d ∧
      LinearMap.ker L₀.toLinearMap ≠ ⊥ := by
  let L₀ := ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀
  have hker_fin : Module.finrank ℝ (LinearMap.ker L₀.toLinearMap) = n - d := by
    rw [ker_pi_fderiv_eq_orthogonal]
    have := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range fun k ↦ gradAt (φ k) x₀))
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin] at this; omega
  have hrange_fin : Module.finrank ℝ (LinearMap.range L₀.toLinearMap) = d := by
    have := LinearMap.finrank_range_add_finrank_ker L₀.toLinearMap
    rw [hker_fin, finrank_euclideanSpace_fin] at this; omega
  refine ⟨fun _ ↦ LinearMap.mem_range.mp ((Submodule.eq_top_of_finrank_eq
    (by rw [hrange_fin, Module.finrank_fin_fun])).symm ▸ Submodule.mem_top), hrange_fin,
    fun hbot ↦ by
      have h0 : Module.finrank ℝ (LinearMap.ker L₀.toLinearMap) = 0 := by rw [hbot, finrank_bot]
      omega⟩

private lemma exists_indistinguishable_point_of_finrank_pos {n m d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hM : IsOpen M) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hUM : U ⊆ M)
    (hf : ContDiffOn ℝ ∞ f M) (hh : ContDiffOn ℝ ∞ h M)
    (hmax : ∀ x ∈ M, Module.finrank ℝ (diffObsSubspace f h x) ≤ d)
    (hx₀_rank : Module.finrank ℝ (diffObsSubspace f h x₀) = d) (hdn : d < n) :
    ∃ x₁ ∈ U, x₁ ≠ x₀ ∧ ∀ ψ ∈ obsSpan f h, ψ x₁ = ψ x₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨p, hli⟩ := exists_fin_linearIndependent_gradAt_of_finrank
    (hf.contDiffAt (hM.mem_nhds (hUM hx₀U))) (hh.contDiffAt (hM.mem_nhds (hUM hx₀U))) hx₀_rank
  let φ : Fin d → E → ℝ := fun k x ↦ iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1) x
  let Φ : E → (Fin d → ℝ) := fun x k ↦ φ k x
  have hφ_on : ∀ k, ContDiffOn ℝ ∞ (φ k) M := fun k ↦ contDiffOn_iteratedLieDeriv hM hf
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) (p k).1).contDiff.contDiffOn.comp
      hh (mapsTo_univ h M)) (p k).2
  have hΦ_on : ContDiffOn ℝ ∞ Φ M := contDiffOn_pi.mpr hφ_on
  have hL₀_eq : fderiv ℝ Φ x₀ = ContinuousLinearMap.pi fun k ↦ fderiv ℝ (φ k) x₀ :=
    (hasFDerivAt_pi.mpr fun k ↦ (((hφ_on k).contDiffAt (hM.mem_nhds (hUM hx₀U))).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  obtain ⟨hsurj, hrange_fin, hker_ne⟩ := surj_and_ker_ne_bot_of_linearIndependent_gradAt hdn hli
  obtain ⟨w, hdet₀, hcont_det⟩ := exists_dual_probe_det_ne_zero hM (hUM hx₀U) hφ_on hsurj
  obtain ⟨V₀, hV₀_nhds, hV₀_ne⟩ :=
    Filter.eventually_iff_exists_mem.mp (hcont_det.eventually_ne hdet₀)
  let V := interior V₀ ∩ U; have hVM : V ⊆ M := fun _ hx ↦ hUM hx.2
  have hspan_V : ∀ x ∈ V,
      Submodule.span ℝ (Set.range fun k ↦ gradAt (φ k) x) = diffObsSubspace f h x := fun x hx ↦
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr
        (by rintro _ ⟨k, rfl⟩; exact gradAt_iteratedLieDeriv_mem_diffObsSubspace x _ _))
      (by rw [finrank_span_eq_card (linearIndependent_gradAt_of_det_ne_zero w
            (hV₀_ne x (interior_subset hx.1))), Fintype.card_fin]; exact hmax x (hVM hx))
  obtain ⟨χ, hx₀_χ, hχ_sub, hχ_x₀, _, _, hχ_symm_cd, hχ_iff⟩ :=
    (hΦ_on.mono hVM).exists_openPartialHomeomorph_apply_eq_iff_mem_ker
      (isOpen_interior.inter hU) ⟨mem_interior_iff_mem_nhds.mpr hV₀_nhds, hx₀U⟩
      (by simp : (1 : ℕ∞ω) ≤ ∞) fun x _ ↦ by
        rw [hL₀_eq, hrange_fin]; exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hL₀_eq ▸ hker_ne)
  obtain ⟨r, hr, hball_t⟩ := Metric.isOpen_iff.mp χ.open_target 0 (hχ_x₀ ▸ χ.map_source hx₀_χ)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let t₀ := r / (2 * ‖v₀‖); have ht₀_pos : 0 < t₀ := div_pos hr (mul_pos two_pos hv₀_pos)
  let c : ℝ → E := fun t ↦ χ.symm (t • v₀)
  have hc_target : ∀ t ∈ Ioo (-2 * t₀) (2 * t₀), t • v₀ ∈ χ.target := fun t ht ↦ hball_t (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖v₀‖ < (2 * t₀) * ‖v₀‖ :=
          mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hv₀_pos
      _ = r := by dsimp [t₀]; field_simp [hv₀_pos.ne'])
  have hx₁_ne : c t₀ ≠ x₀ := fun heq ↦ hv₀_ne ((smul_eq_zero.mp (by
    have hleft := congrArg χ heq
    rwa [hχ_x₀, χ.right_inv (hc_target t₀ ⟨by linarith, by linarith⟩)] at hleft)).resolve_left
    ht₀_pos.ne')
  refine ⟨c t₀, (hχ_sub (χ.map_target (hc_target t₀ ⟨by linarith, by linarith⟩))).2,
    hx₁_ne, fun ψ hψ ↦ ?_⟩
  have hderiv_ψ : ∀ t ∈ Icc 0 t₀, HasDerivAt (fun s ↦ ψ (c s)) 0 t := fun t ht ↦ by
    have ht_open : t ∈ Ioo (-2 * t₀) (2 * t₀) :=
      ⟨by linarith [ht.1, ht₀_pos], by linarith [ht.2, ht₀_pos]⟩
    have hc_diff : DifferentiableAt ℝ c t := ((hχ_symm_cd.contDiffAt (χ.open_target.mem_nhds
      (hc_target t ht_open))).differentiableAt (by simp)).comp t
      ((differentiableAt_id).smul_const v₀)
    have hct_V : c t ∈ V := hχ_sub (χ.map_target (hc_target t ht_open))
    have hc'_Φ : fderiv ℝ Φ (c t) (deriv c t) = 0 :=
      (((hΦ_on.contDiffAt (hM.mem_nhds (hVM hct_V))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t hc_diff.hasDerivAt).unique
        ((hasDerivAt_const t (Φ x₀)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioo_mem_nhds ht_open.1 ht_open.2) fun s hs ↦ by
            change Φ (c s) = Φ x₀
            rw [hχ_iff (c s) (χ.map_target (hc_target s hs)), χ.right_inv (hc_target s hs)]
            exact Submodule.smul_mem _ s hv₀_mem))
    have hc'_span : ∀ u ∈ Submodule.span ℝ (Set.range fun k ↦ gradAt (φ k) (c t)),
        ⟪u, deriv c t⟫ = 0 := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨k, rfl⟩; have hk := congrFun hc'_Φ k
        have hpi := (hasFDerivAt_pi.mpr fun j ↦ (((hφ_on j).contDiffAt
          (hM.mem_nhds (hVM hct_V))).differentiableAt (by simp)).hasFDerivAt).fderiv
        have hfk : fderiv ℝ Φ (c t) (deriv c t) k = fderiv ℝ (φ k) (c t) (deriv c t) := by
          simp [Φ, hpi]
        rwa [hfk, ← inner_gradAt_left] at hk
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
    have hd_ψ := (contDiffAt_of_mem_obsSpan (hf.contDiffAt (hM.mem_nhds (hVM hct_V)))
      (hh.contDiffAt (hM.mem_nhds (hVM hct_V))) hψ).differentiableAt
        (by simp) |>.hasFDerivAt.comp_hasDerivAt t hc_diff.hasDerivAt
    rwa [← inner_gradAt_left, hc'_span _ (hspan_V (c t) hct_V ▸ gradAt_mem_diffObsSubspace hψ)]
      at hd_ψ
  have hconst_ψ := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Icc
    (fun t ht ↦ (hderiv_ψ t ht).hasDerivWithinAt)
    (right_mem_Icc.mpr ht₀_pos.le) (left_mem_Icc.mpr ht₀_pos.le)
  simpa [c, ← hχ_x₀, χ.left_inv hx₀_χ] using hconst_ψ

private lemma exists_analytic_extension_in_open {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hM_open : IsOpen M) (hT : 0 < T) (hf : AnalyticOnNhd ℝ f M)
    (hγ : ∀ t ∈ Icc 0 T, γ t ∈ M ∧ HasDerivWithinAt γ (f (γ t)) (Icc 0 T) t) :
    ∃ δ > 0, ∃ γ_ext : ℝ → EuclideanSpace ℝ (Fin n),
      AnalyticOnNhd ℝ γ_ext (Ioo (-δ) (T + δ)) ∧ EqOn γ_ext γ (Icc 0 T) ∧
      ∀ t ∈ Ioo (-δ) (T + δ), γ_ext t ∈ M ∧ HasDerivAt γ_ext (f (γ_ext t)) t := by
  obtain ⟨ε, hε, γ_ext, hγ_an, hγ_ext_eq, hγ_ode⟩ :=
    ODE.exists_analyticOnNhd_Ioo_sub_add_of_hasDerivWithinAt_Icc hT
      (fun t ht ↦ (hγ t ht).2.continuousWithinAt) (fun t ht ↦ (hγ t ht).2)
      (fun t ht ↦ hf (γ t) (hγ t ht).1)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp ((hγ_an 0 ⟨by linarith, by linarith⟩
    ).continuousAt.eventually
      (hM_open.mem_nhds (hγ_ext_eq ⟨le_rfl, hT.le⟩ ▸ (hγ 0 ⟨le_rfl, hT.le⟩).1)))
  obtain ⟨δT, hδT, hballT⟩ := Metric.mem_nhds_iff.mp ((hγ_an T ⟨by linarith, by linarith⟩
    ).continuousAt.eventually
      (hM_open.mem_nhds (hγ_ext_eq ⟨hT.le, le_rfl⟩ ▸ (hγ T ⟨hT.le, le_rfl⟩).1)))
  let δ := min ε (min δ₀ δT)
  have hsub : Ioo (-δ) (T + δ) ⊆ Ioo (0 - ε) (T + ε) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left ε (min δ₀ δT)], by linarith [ht.2, min_le_left ε (min δ₀ δT)]⟩
  refine ⟨δ, lt_min hε (lt_min hδ₀ hδT), γ_ext, fun t ht ↦ hγ_an t (hsub ht), hγ_ext_eq,
    fun t ht ↦ ⟨?_, hγ_ode t (hsub ht)⟩⟩
  by_cases h0 : t < 0
  · exact hball₀ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]
                     linarith [ht.1, min_le_right ε (min δ₀ δT), min_le_left δ₀ δT])
  · by_cases h1 : t ≤ T
    · rw [hγ_ext_eq ⟨not_lt.mp h0, h1⟩]; exact (hγ t ⟨not_lt.mp h0, h1⟩).1
    · exact hballT (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
                       linarith [ht.2, min_le_right ε (min δ₀ δT), min_le_right δ₀ δT])

/-- On a nonempty open analytic domain `M`, local weak observability forces
`Module.finrank ℝ (diffObsSubspace f h x₀) = n` at some point `x₀ ∈ M`. -/
theorem exists_finrank_diffObsSubspace_eq_of_weaklyObservable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M) (hM_ne : M.Nonempty)
    (hf : AnalyticOnNhd ℝ f M) (hh : AnalyticOnNhd ℝ h M)
    (hobs : IsLocallyWeaklyObservableOn f h M) :
    ∃ x₀ ∈ M, Module.finrank ℝ (diffObsSubspace f h x₀) = n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn_pos
  · obtain ⟨x₀, hx₀⟩ := hM_ne
    exact ⟨x₀, hx₀, Nat.eq_zero_of_le_zero
      ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)⟩
  by_contra hlt_all; push Not at hlt_all
  have hlt_M : ∀ x ∈ M, Module.finrank ℝ (diffObsSubspace f h x) < n := fun x hx ↦
    lt_of_le_of_ne ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin) (hlt_all x hx)
  let Rfin := (Finset.range n).filter fun d ↦ ∃ x ∈ M, Module.finrank ℝ (diffObsSubspace f h x) = d
  obtain ⟨x_ne, hx_ne⟩ := hM_ne
  have hR_ne : Rfin.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hlt_M x_ne hx_ne), x_ne, hx_ne, rfl⟩⟩
  let d := Rfin.max' hR_ne
  obtain ⟨hd_range, x₀, hx₀M, hx₀_rank⟩ := Finset.mem_filter.mp (Finset.max'_mem Rfin hR_ne)
  have hmax : ∀ x ∈ M, Module.finrank ℝ (diffObsSubspace f h x) ≤ d := fun x hx ↦
    Finset.le_max' Rfin _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_M x hx), x, hx, rfl⟩)
  obtain ⟨U, hU_open, hx₀U, hUM, T, hT, hex_sol, hdist⟩ := hobs x₀ hx₀M
  have hf_cd : ContDiffOn ℝ ∞ f M := fun x hx ↦ ((hf x hx).contDiffAt.of_le le_top).contDiffWithinAt
  have hh_cd : ContDiffOn ℝ ∞ h M := fun x hx ↦ ((hh x hx).contDiffAt.of_le le_top).contDiffWithinAt
  obtain ⟨x₁, hx₁U, hx₁_ne, hψ_eq⟩ : ∃ x₁ ∈ U, x₁ ≠ x₀ ∧ ∀ ψ ∈ obsSpan f h, ψ x₁ = ψ x₀ := by
    by_cases hd0 : d = 0
    · exact exists_indistinguishable_point_of_finrank_zero hM_open hU_open hx₀U hUM hf_cd hh_cd
        (fun x hx ↦ (hmax x hx).trans_eq hd0) (Nat.pos_of_ne_zero hn_pos)
    · exact exists_indistinguishable_point_of_finrank_pos hM_open hU_open hx₀U hUM hf_cd hh_cd
        hmax hx₀_rank (Finset.mem_range.mp hd_range)
  obtain ⟨γ₀, hγ₀0, hγ₀⟩ := hex_sol x₀ hx₀U; obtain ⟨γ₁, hγ₁0, hγ₁⟩ := hex_sol x₁ hx₁U
  obtain ⟨δ₀, hδ₀, γ₀_ext, hγ₀_an, hγ₀_eq, hγ₀_ode⟩ :=
    exists_analytic_extension_in_open hM_open hT hf hγ₀
  obtain ⟨δ₁, hδ₁, γ₁_ext, hγ₁_an, hγ₁_eq, hγ₁_ode⟩ :=
    exists_analytic_extension_in_open hM_open hT hf hγ₁
  let I := Ioo (-(min δ₀ δ₁)) (T + min δ₀ δ₁)
  have hI_sub₀ : I ⊆ Ioo (-δ₀) (T + δ₀) :=
    fun t ht ↦ ⟨by linarith [ht.1, min_le_left δ₀ δ₁], by linarith [ht.2, min_le_left δ₀ δ₁]⟩
  have hI_sub₁ : I ⊆ Ioo (-δ₁) (T + δ₁) :=
    fun t ht ↦ ⟨by linarith [ht.1, min_le_right δ₀ δ₁], by linarith [ht.2, min_le_right δ₀ δ₁]⟩
  have h0_I : (0 : ℝ) ∈ I := ⟨by linarith [lt_min hδ₀ hδ₁], by linarith [lt_min hδ₀ hδ₁]⟩
  have hh_eq : ∀ t ∈ Icc 0 T, h (γ₀ t) = h (γ₁ t) := fun t ht ↦ by
    ext i; let y₀ := fun s ↦ (h (γ₀_ext s)).ofLp i; let y₁ := fun s ↦ (h (γ₁_ext s)).ofLp i
    have hy₀_an : AnalyticOnNhd ℝ y₀ I := fun s hs ↦
      (analyticAt_coord_of_analyticAt (hh _ (hγ₀_ode s (hI_sub₀ hs)).1) i).comp
        (hγ₀_an s (hI_sub₀ hs))
    have hy₁_an : AnalyticOnNhd ℝ y₁ I := fun s hs ↦
      (analyticAt_coord_of_analyticAt (hh _ (hγ₁_ode s (hI_sub₁ hs)).1) i).comp
        (hγ₁_an s (hI_sub₁ hs))
    have hhi_cd : ContDiffOn ℝ ∞ (fun y ↦ (h y).ofLp i) M :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).contDiff.contDiffOn.comp
        hh_cd (mapsTo_univ h M)
    have hderiv_eq : ∀ l : ℕ, iteratedDeriv l y₀ 0 = iteratedDeriv l y₁ 0 := fun l ↦ by
      rw [iteratedDeriv_comp_eq_iteratedLieDeriv_on hM_open isOpen_Ioo hf_cd hhi_cd
          (fun s hs ↦ hγ₀_ode s (hI_sub₀ hs)) l 0 h0_I,
        iteratedDeriv_comp_eq_iteratedLieDeriv_on hM_open isOpen_Ioo hf_cd hhi_cd
          (fun s hs ↦ hγ₁_ode s (hI_sub₁ hs)) l 0 h0_I,
        hγ₀_eq ⟨le_rfl, hT.le⟩, hγ₁_eq ⟨le_rfl, hT.le⟩, hγ₀0, hγ₁0]
      exact (hψ_eq _ (iteratedLieDeriv_mem_obsSpan f h i l)).symm
    have hval := (hy₀_an.eqOn_of_preconnected_of_eventuallyEq hy₁_an isPreconnected_Ioo h0_I
      (eventuallyEq_of_analyticAt_iteratedDeriv_eq (hy₀_an 0 h0_I) (hy₁_an 0 h0_I) hderiv_eq))
      (x := t) ⟨by linarith [ht.1, lt_min hδ₀ hδ₁], by linarith [ht.2, lt_min hδ₀ hδ₁]⟩
    dsimp only [y₀, y₁] at hval; rwa [hγ₀_eq ht, hγ₁_eq ht] at hval
  exact hx₁_ne (hdist x₁ hx₁U x₀ hx₀U γ₁ γ₀ hγ₁0 hγ₀0 hγ₁ hγ₀ (fun t ht ↦ (hh_eq t ht).symm))

/-- **Connected propagation of full rank**: if `M` is open and preconnected, `(f, h)` are
real-analytic on `M`, and `Module.finrank ℝ (diffObsSubspace f h x₀) = n` at one point `x₀ ∈ M`,
then `{x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n}` is open and dense in `M`. -/
theorem open_dense_finrank_diffObsSubspace_of_exists_finrank_eq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M) (hM_conn : IsPreconnected M)
    (hf : AnalyticOnNhd ℝ f M) (hh : AnalyticOnNhd ℝ h M)
    (hex : ∃ x₀ ∈ M, Module.finrank ℝ (diffObsSubspace f h x₀) = n) :
    IsOpen {x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n} ∧
      M ⊆ closure {x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n} := by
  let E := EuclideanSpace ℝ (Fin n)
  have hf_cd : ContDiffOn ℝ ∞ f M := fun x hx ↦ ((hf x hx).contDiffAt.of_le le_top).contDiffWithinAt
  have hh_cd : ContDiffOn ℝ ∞ h M := fun x hx ↦ ((hh x hx).contDiffAt.of_le le_top).contDiffWithinAt
  refine ⟨isOpen_setOf_finrank_diffObsSubspace_eq hM_open hf_cd hh_cd, ?_⟩
  obtain ⟨x₀, hx₀M, hrank₀⟩ := hex
  obtain ⟨p, hli⟩ := exists_fin_linearIndependent_gradAt_of_finrank
    (hf x₀ hx₀M).contDiffAt (hh x₀ hx₀M).contDiffAt hrank₀
  let φ : Fin n → E → ℝ := fun k x ↦ iteratedLieDeriv f (p k).2 (fun y ↦ (h y).ofLp (p k).1) x
  have hφ_an : ∀ k, AnalyticOnNhd ℝ (φ k) M := fun k ↦ analyticOnNhd_iteratedLieDeriv hf
    (fun x hx ↦ analyticAt_coord_of_analyticAt (hh x hx) (p k).1) (p k).2
  have hφ_on : ∀ k, ContDiffOn ℝ ∞ (φ k) M :=
    fun k x hx ↦ ((hφ_an k x hx).contDiffAt.of_le le_top).contDiffWithinAt
  obtain ⟨w, hdet₀, _⟩ := exists_dual_probe_det_ne_zero hM_open hx₀M hφ_on
    (bijective_pi_fderiv_of_linearIndependent_gradAt hli).surjective
  let A : E → Matrix (Fin n) (Fin n) ℝ := fun x ↦ Matrix.of fun k j ↦ fderiv ℝ (φ k) x (w j)
  let Δ : E → ℝ := fun x ↦ (A x).det
  have hΔ_an : AnalyticOnNhd ℝ Δ M := by
    rw [show Δ = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin n, A x (σ k) k from funext fun x ↦ by
      dsimp only [Δ]; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
    exact Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod Finset.univ fun k _ x hx ↦
        ((ContinuousLinearMap.apply ℝ ℝ (w k)).analyticAt _).comp (hφ_an (σ k) x hx).fderiv)
  have hinterior_empty := hΔ_an.interior_setOf_eq_zero_eq_empty hM_conn ⟨x₀, hx₀M, hdet₀⟩
  have hsub_full : {x ∈ M | Δ x ≠ 0} ⊆ {x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n} :=
    fun x ⟨hxM, hxΔ⟩ ↦ ⟨hxM, finrank_diffObsSubspace_eq_of_linearIndependent p x
      (linearIndependent_gradAt_of_det_ne_zero w hxΔ)⟩
  intro x hxM; refine mem_closure_iff.mpr fun V hV_open hxV ↦ ?_; by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hdisj
  have hsub_int := interior_maximal (t := V ∩ M) (s := {y ∈ M | Δ y = 0})
    (fun y hy ↦ ⟨hy.2, by_contra fun hn ↦ hdisj y ⟨hy.1, hsub_full ⟨hy.2, hn⟩⟩⟩)
    (hV_open.inter hM_open)
  rw [hinterior_empty, subset_empty_iff] at hsub_int
  exact (hsub_int ▸ ⟨hxV, hxM⟩ : x ∈ (∅ : Set E))

/-- **Hermann–Krener open-dense necessity (`thm:nonlinObservability`)**: if `M` is open and
preconnected, `f` and `h` are real-analytic on `M`, and `IsLocallyWeaklyObservableOn f h M`, then
the full-rank locus `{x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n}` is open and dense in
`M`. -/
theorem open_dense_finrank_diffObsSubspace_of_weaklyObservable {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM_open : IsOpen M) (hM_conn : IsPreconnected M)
    (hf : AnalyticOnNhd ℝ f M) (hh : AnalyticOnNhd ℝ h M)
    (hobs : IsLocallyWeaklyObservableOn f h M) :
    IsOpen {x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n} ∧
      M ⊆ closure {x ∈ M | Module.finrank ℝ (diffObsSubspace f h x) = n} := by
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · simp [isOpen_empty]
  · exact open_dense_finrank_diffObsSubspace_of_exists_finrank_eq hM_open hM_conn hf hh
      (exists_finrank_diffObsSubspace_eq_of_weaklyObservable hM_open hM_ne hf hh hobs)

end OpenDenseNecessity
end Papers.arxiv_2507_04898
end
end
