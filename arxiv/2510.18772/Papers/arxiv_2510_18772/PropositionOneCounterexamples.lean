module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18772.VoronoiErrorEstimates

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Genuine-Carrier Counterexamples for Appendix A Proposition 1

Formalization under standard Lean axioms of two genuine-carrier counterexamples on canonical
polyharmonic spline RBF-FD operators (`globalPhsInterp`, `phsSaddleMatrix`, `iteratedLaplacian`)
and Sobolev spaces (`TauCeti.Wkp volume Ω ⊤`) illustrating the two hypotheses needed in Appendix A
Proposition 1 (`\label{eq:invers_inequality}`) of Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and
Gregor Kosec, *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving
advection-dominated transport equations* (`arXiv:2510.18772`):

1. **Stencil neighborhood vs. Voronoi cell $K_i$** (`prop1_voronoiCell_locality_counterexample`):
   for $d = 1, \alpha = 1, k = 3, m = 1$ on $\Omega = B(0, 2)$, a $C^\infty$ function $f$ supported
   in $(0, \infty)$ vanishes identically with all derivatives on the closed Voronoi cell
   $K_1 \subseteq (-\infty, 0]$ of $X_1 = -h / 2$, yet stencil node $X_2 = h / 2 \in (0, \infty)$
   produces $|\Delta^1(I_h f - f)(X_1)| = \frac{3}{2} h^{-2} f(h / 2) > 0$.
2. **Two-seminorm necessity for $u$-independent constants when $m < 2\alpha$**
   (`prop1_uniform_single_seminorm_counterexample`): for $d = 1, \alpha = 2, k = 5, m = 2$ on
   $\Omega = B(0, 4)$ with $X_h = \{-h, 0, h\}$, for every $C \in \mathbb{R}$ there exists a
   $C^\infty$ cosine mode $f$ representing $u \in W^{5,\infty}(\Omega)$ with
   $|u|_{W^{3,\infty}(\Omega)} \le 1$ whose nodal values on $X_h$ are constant (so $I_h f$ is
   constant) while $|\Delta^2(I_h f - f)(X_1)| > C h^{2 + 1 - 4} |u|_{W^{3,\infty}(\Omega)}$.

## Main declarations

- `prop1_voronoiCell_locality_counterexample`: genuine-carrier counterexample to purely
  Voronoi-cell-local Sobolev seminorm control in Eq. `\eqref{eq:errorEst}` /
  `\eqref{eq:invers_inequality}`.
- `prop1_uniform_single_seminorm_counterexample`: genuine-carrier counterexample to
  $u$-independent single-seminorm $\Delta^\alpha$ bounds under reduced augmentation $m < 2\alpha$.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`):
  Subsection 3.2 `\label{eq:errorEst}` (lines 398–406) and Appendix A Proposition 1
  `\label{eq:invers_inequality}` (lines 678–719); paired with the sharp repairs
  `abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt` and
  `exists_const_iteratedLaplacian_globalPhsInterp_sub_le_of_ne_zero` in
  `Papers.«arxiv-2510.18772».VoronoiErrorEstimates`.
-/

public section

namespace Papers.arxiv_2510_18772

open Set Filter Function MeasureTheory TopologicalSpace Laplacian InnerProductSpace RadialBasis
open scoped InnerProductSpace Topology ENNReal Matrix

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Counterexamples

private noncomputable def e₀1 : Euc 1 := EuclideanSpace.single 0 1
@[simp] private lemma e₀1_apply : e₀1 0 = 1 := by simp [e₀1]
private lemma neg_e₀1_apply : (-e₀1) 0 = -1 := by simp [e₀1]
private lemma norm_e₀1 : ‖e₀1‖ = 1 := by simp [e₀1]
private lemma norm_euc1 (w : Euc 1) : ‖w‖ = |w 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
private def fin3UnivEquiv : (Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
  ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩

private noncomputable def symStencil3 (i : Fin 3) : Euc 1 :=
  if i = 0 then -e₀1 else if i = 1 then 0 else e₀1
@[simp] private lemma symStencil3_zero : symStencil3 0 = -e₀1 := rfl
@[simp] private lemma symStencil3_one : symStencil3 1 = 0 := rfl
@[simp] private lemma symStencil3_two : symStencil3 2 = e₀1 := rfl

private lemma symStencil3_injective : Function.Injective symStencil3 := fun i j hij ↦ by
  have h0 := congrArg (· 0) hij
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp at h0 ⊢ <;> norm_num at h0

private lemma symStencil3_homothety_injective (x₀ : Euc 1) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (fun i ↦ x₀ + h • symStencil3 i) := fun _ _ hij ↦
  symStencil3_injective (smul_right_injective _ hh (add_left_cancel hij))

private lemma firstNeighborSpacing_symStencil3 : firstNeighborSpacing symStencil3 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [firstNeighborSpacing_le_iff]; intro i; rcases fin3_cases i with rfl | rfl | rfl
    · exact ⟨1, by decide, by simp [norm_e₀1]⟩
    · exact ⟨2, by decide, by simp [norm_e₀1]⟩
    · exact ⟨1, by decide, by simp [norm_e₀1]⟩
  · refine le_trans ?_ (nodeNearestNeighborDist_le_firstNeighborSpacing symStencil3 1)
    have hne : ((Finset.univ : Finset (Fin 3)).erase 1).Nonempty := ⟨0, by decide⟩
    rw [nodeNearestNeighborDist_def]; simp only [hne, ↓reduceDIte, Finset.le_inf'_iff]
    intro j hj; rcases fin3_cases j with rfl | rfl | rfl
    · simp [norm_e₀1]
    · exact absurd rfl (Finset.mem_erase.mp hj).1
    · simp [norm_e₀1]

private lemma quad_decomp_one {p : Euc 1 → ℝ} (hp : p ∈ euclideanPolySubspace 1 2) :
    ∃ a b c : ℝ, ∀ z : Euc 1, p z = a + b * z 0 + c * (z 0) ^ 2 := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨β, rfl⟩ := hu; have hβ : β.1 0 ≤ 2 := by simpa using β.2
    rcases (show β.1 0 = 0 ∨ β.1 0 = 1 ∨ β.1 0 = 2 by omega) with h0 | h1 | h2
    · exact ⟨1, 0, 0, fun z ↦ by simp [euclideanMonomial_def, h0]⟩
    · exact ⟨0, 1, 0, fun z ↦ by simp [euclideanMonomial_def, h1]⟩
    · exact ⟨0, 0, 1, fun z ↦ by simp [euclideanMonomial_def, h2]⟩
  | zero => exact ⟨0, 0, 0, fun _ ↦ by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    rcases h₁ with ⟨a₁, b₁, c₁, h₁⟩; rcases h₂ with ⟨a₂, b₂, c₂, h₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun z ↦ by simp only [Pi.add_apply, h₁ z, h₂ z]; ring⟩
  | smul r _ _ h₁ =>
    rcases h₁ with ⟨a₁, b₁, c₁, h₁⟩
    exact ⟨r * a₁, r * b₁, r * c₁, fun z ↦ by simp only [Pi.smul_apply, smul_eq_mul, h₁ z]; ring⟩

private lemma isPolyUnisolventOn_symStencil3_two : IsPolyUnisolventOn 1 2 symStencil3 :=
  isPolyUnisolventOn_iff.mpr fun p hp hvan ↦ by
    obtain ⟨a, b, c, hp_eq⟩ := quad_decomp_one hp
    have h0 : a - b + c = 0 := by have := hvan 0; rw [hp_eq] at this; simp at this; linarith
    have h1 : a = 0 := by simpa [hp_eq] using hvan 1
    have h2 : a + b + c = 0 := by have := hvan 2; rw [hp_eq] at this; simp at this; linarith
    ext z; rw [hp_eq z]; simp [h1, show b = 0 by linarith, show c = 0 by linarith]

private lemma phsMinMonomialOrder_three : phsMinMonomialOrder 3 = 1 := by
  simpa using phsMinMonomialOrder_two_mul_add_one 1

private lemma phsMinMonomialOrder_five : phsMinMonomialOrder 5 = 2 := by
  simpa using phsMinMonomialOrder_two_mul_add_one 2

private lemma isUnit_phsSaddleMatrix_symStencil3_cubic_one :
    IsUnit (phsSaddleMatrix 1 3 1 symStencil3) := by
  rw [isUnit_phsSaddleMatrix_iff_of_phsMinMonomialOrder_le (by decide : Odd 3)
    phsMinMonomialOrder_three.le symStencil3_injective, isPolyUnisolventOn_iff]
  exact fun p hp hvan ↦ isPolyUnisolventOn_iff.mp isPolyUnisolventOn_symStencil3_two p
    (monotone_euclideanPolySubspace 1 (by decide : 1 ≤ 2) hp) hvan

private lemma iterLap_one_cubicKernel_zero :
    iteratedLaplacian 1 (fun z : Euc 1 ↦ polyharmonicKernel 3 z 0) 0 = 0 := by
  let g : Euc 1 → ℝ := fun z ↦ polyharmonicKernel 3 z 0
  have hg_cd : ContDiff ℝ (2 : ℕ) g := contDiff_polyharmonicKernel_of_odd (by decide : Odd 3) 0
  have hscale : (fun z : Euc 1 ↦ g ((2 : ℝ) • z)) = (8 : ℝ) • g := by
    ext z; simp only [g, polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide : Odd 3),
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Pi.smul_apply,
      smul_eq_mul]; ring
  have h₁ := congrFun (iteratedLaplacian_comp_smul_right 1 (2 : ℝ) g) 0
  simp only [smul_zero, smul_eq_mul] at h₁
  rw [hscale, (iteratedLaplacian_smul_nhds (m := 1) (x := (0 : Euc 1)) (8 : ℝ)
    hg_cd.contDiffAt).eq_of_nhds] at h₁
  dsimp only [Pi.smul_apply, smul_eq_mul] at h₁; norm_num at h₁
  rw [iteratedLaplacian_one]; exact h₁

private lemma iterLap_one_phsNodalInterpolant_symStencil3 (v : ℝ) :
    iteratedLaplacian 1 (phsNodalInterpolant 1 3 1 symStencil3 ![0, 0, v]) 0 = 3 * v / 2 := by
  let α₀ : MvPolynomial.PrincipalLattice 1 1 := ⟨0, by simp⟩
  let α₁ : MvPolynomial.PrincipalLattice 1 1 := ⟨fun _ ↦ 1, by simp⟩
  have hlat : ∀ α : MvPolynomial.PrincipalLattice 1 1, α = α₀ ∨ α = α₁ := fun α ↦ by
    have hle : α.1 0 ≤ 1 := by simpa using α.2
    rcases (show α.1 0 = 0 ∨ α.1 0 = 1 by omega) with h0 | h1
    · left; ext j; fin_cases j; exact h0
    · right; ext j; fin_cases j; exact h1
  have hne_α : α₀ ≠ α₁ := fun h ↦ by simpa [α₀, α₁] using congrArg (fun β ↦ β.1 0) h
  have huniv_lat : (Finset.univ : Finset (MvPolynomial.PrincipalLattice 1 1)) = {α₀, α₁} := by
    ext α; simp [hlat α]
  let c : Fin 3 → ℝ := fun i ↦ if i = 0 then v / 8 else if i = 1 then -v / 4 else v / 8
  let a : MvPolynomial.PrincipalLattice 1 1 → ℝ := fun α ↦ if α = α₀ then -v / 4 else v / 2
  have hk_eval : ∀ z w : Euc 1, polyharmonicKernel 3 z w = |z 0 - w 0| ^ 3 := fun z w ↦ by
    rw [polyharmonicKernel_def, polyharmonicProfile_of_odd (by decide : Odd 3), norm_euc1]; rfl
  have hsol : phsSaddleMatrix 1 3 1 symStencil3 *ᵥ Sum.elim c a = Sum.elim ![0, 0, v] 0 := by
    rw [phsSaddleMatrix_mulVec_iff]; refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
    · rw [Fin.sum_univ_three, huniv_lat, Finset.sum_pair hne_α]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        change c 0 * _ + c 1 * _ + c 2 * _ + (a α₀ * _ + a α₁ * _) = _ <;>
        simp [c, a, hne_α.symm, hk_eval, euclideanMonomial_def, α₀, α₁] <;> norm_num <;> ring
    · rw [Fin.sum_univ_three]; rcases hlat α with rfl | rfl
      · simp [c, euclideanMonomial_def, α₀]; ring
      · simp [c, euclideanMonomial_def, α₁]
  have hcoeffs := phsNodalCoeffs_eq_of_mulVec_eq isUnit_phsSaddleMatrix_symStencil3_cubic_one hsol
  let g₁ : Euc 1 → ℝ := (3 * v / 4) • fun z : Euc 1 ↦ ‖z‖ ^ 2
  let g₂ : Euc 1 → ℝ := fun z ↦ (v / 2) * z 0
  let g₃ : Euc 1 → ℝ := (-v / 4) • fun z : Euc 1 ↦ polyharmonicKernel 3 z 0
  have hev : phsNodalInterpolant 1 3 1 symStencil3 ![0, 0, v] =ᶠ[𝓝 0] g₁ + (g₂ + g₃) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 1) zero_lt_one] with z hz
    obtain ⟨hz_neg, hz_pos⟩ := abs_lt.mp (by rw [← norm_euc1]; simpa [Metric.mem_ball] using hz)
    rw [phsNodalInterpolant_def, ← hcoeffs, Fin.sum_univ_three, huniv_lat, Finset.sum_pair hne_α]
    have hk0 : polyharmonicKernel 3 z (-e₀1) = (z 0 + 1) ^ 3 := by
      rw [hk_eval, neg_e₀1_apply, sub_neg_eq_add, abs_of_pos (by linarith)]
    have hk2 : polyharmonicKernel 3 z e₀1 = (1 - z 0) ^ 3 := by
      rw [hk_eval, e₀1_apply, abs_sub_comm, abs_of_pos (by linarith)]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 := by rw [norm_euc1, sq_abs]
    simp only [Sum.elim_inl, Sum.elim_inr, c, a, ↓reduceIte, Fin.isValue,
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
      hne_α.symm, symStencil3_zero, symStencil3_one, symStencil3_two, hk0, hk2,
      euclideanMonomial_def, α₀, α₁, Fin.prod_univ_one, Pi.zero_apply, pow_zero, pow_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₁, g₂, g₃, hsq]; ring
  have hcd_nsq : ContDiffAt ℝ (2 : ℕ) (fun z : Euc 1 ↦ ‖z‖ ^ 2) 0 := (contDiff_norm_sq ℝ).contDiffAt
  have hmem_lin : g₂ ∈ euclideanPolySubspace 1 1 := by
    rw [show g₂ = (v / 2) • euclideanMonomial 1 (fun _ ↦ 1) by
      ext z; simp [g₂, euclideanMonomial_def]]
    exact Submodule.smul_mem _ _ (euclideanMonomial_mem_euclideanPolySubspace (by simp))
  have hcd₂ : ContDiffAt ℝ (2 : ℕ) g₂ 0 :=
    (contDiff_of_mem_euclideanPolySubspace hmem_lin (2 : ℕ)).contDiffAt
  have hcd_ker : ContDiffAt ℝ (2 : ℕ) (fun z : Euc 1 ↦ polyharmonicKernel 3 z 0) 0 :=
    (contDiff_polyharmonicKernel_of_odd (by decide : Odd 3) 0).contDiffAt
  have hcd₁ : ContDiffAt ℝ (2 : ℕ) g₁ 0 := hcd_nsq.const_smul (3 * v / 4)
  have hcd₃ : ContDiffAt ℝ (2 : ℕ) g₃ 0 := hcd_ker.const_smul (-v / 4)
  have hcd₂₃ : ContDiffAt ℝ (2 : ℕ) (g₂ + g₃) 0 := hcd₂.add hcd₃
  rw [(iteratedLaplacian_congr_nhds 1 hev).eq_of_nhds,
    (iteratedLaplacian_add_nhds (m := 1) hcd₁ hcd₂₃).eq_of_nhds, Pi.add_apply,
    (iteratedLaplacian_add_nhds (m := 1) hcd₂ hcd₃).eq_of_nhds, Pi.add_apply,
    (iteratedLaplacian_smul_nhds (m := 1) (3 * v / 4) hcd_nsq).eq_of_nhds,
    (iteratedLaplacian_smul_nhds (m := 1) (-v / 4) hcd_ker).eq_of_nhds]
  have hlin0 : iteratedLaplacian 1 g₂ 0 = 0 := congrFun
    (iteratedLaplacian_eq_zero_of_mem_euclideanPolySubspace (deg := 1) (α := 1) (by decide)
      hmem_lin) 0
  have hnorm2 : iteratedLaplacian 1 (fun z : Euc 1 ↦ ‖z‖ ^ 2) 0 = 2 := by
    rw [iteratedLaplacian_one, TauCeti.laplacian_norm_sq]; simp
  simp only [Pi.smul_apply, smul_eq_mul, hnorm2, hlin0, iterLap_one_cubicKernel_zero]; ring

private lemma iterFDeriv_zero_eq : ∀ (r : ℕ) (z : Euc 1),
    iteratedFDeriv ℝ r (0 : Euc 1 → ℝ) z = 0
  | 0, _ => by ext; simp
  | r + 1, _ => by
    ext m; rw [iteratedFDeriv_succ_apply_left,
      show iteratedFDeriv ℝ r (0 : Euc 1 → ℝ) = 0 from funext (iterFDeriv_zero_eq r), fderiv_zero]
    simp

/-- **Counterexample to purely Voronoi-cell-local seminorm control for global PHS interpolation**
($d = 1, \alpha = 1, k = 3, m = 1$, $\Omega = B(0, 2)$). -/
theorem prop1_voronoiCell_locality_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (u : TauCeti.Wkp volume Ω ⊤ 3),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (TauCeti.Wkp.value 3 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] f ∧
      ∀ ⦃h : ℝ⦄, 0 < h → h < 1 / 2 →
        let X_h : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
          ![(-3 * h / 2 : ℝ) • e₀, (-h / 2 : ℝ) • e₀, (h / 2 : ℝ) • e₀]
        Function.Injective X_h ∧ (∀ i : Fin 3, X_h i ∈ Ω) ∧ firstNeighborSpacing X_h = h ∧
        phsMinMonomialOrder 3 ≤ 1 ∧ IsUnit (phsSaddleMatrix 1 3 1 X_h) ∧
        Metric.voronoiCell (Set.range X_h) (X_h 1) ⊆ {z | z 0 ≤ 0} ∧
        (∀ x ∈ Metric.voronoiCell (Set.range X_h) (X_h 1),
          f x = 0 ∧ ∀ r : ℕ, iteratedFDeriv ℝ r f x = 0) ∧
        0 < |iteratedLaplacian 1
          (globalPhsInterp 1 3 1 X_h (fun _ ↦ Finset.univ) (nearestNode X_h) f - f) (X_h 1)| ∧
        ¬ ∃ C₁ : ℝ, |iteratedLaplacian 1
          (globalPhsInterp 1 3 1 X_h (fun _ ↦ Finset.univ) (nearestNode X_h) f - f) (X_h 1)| ≤
          C₁ * h ^ ((1 : ℤ) + 1 - (2 * 1 : ℤ)) * 0 := by
  intro e₀ Ω; have he₀ : e₀ = e₀1 := rfl
  let proj₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let f : Euc 1 → ℝ := fun z ↦ expNegInvGlue (z 0)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := expNegInvGlue.contDiff.comp proj₀.contDiff
  have hf_le : ∀ n : ℕ, ContDiff ℝ (n : ℕ) f := fun _ ↦ hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := ⊤) 3 isOpen_univ (hf_le 3).contDiffOn
    (isCompact_closedBall (0 : Euc 1) 2) Metric.ball_subset_closedBall (subset_univ _)
  have hvan_nonpos : ∀ {x : Euc 1}, x 0 ≤ 0 → f x = 0 ∧ ∀ r : ℕ, iteratedFDeriv ℝ r f x = 0 := by
    intro x hx; refine ⟨expNegInvGlue.zero_of_nonpos hx, fun r ↦ ?_⟩
    have hU_open : IsOpen {z : Euc 1 | z 0 < 0} := isOpen_lt proj₀.continuous continuous_const
    let γ : ℝ → Euc 1 := fun t ↦ x - t • e₀1
    have hcont : Continuous γ := continuous_const.sub (continuous_id.smul continuous_const)
    have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
      simpa [γ] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((((hf_le r).continuous_iteratedFDeriv le_rfl).tendsto x).comp
      hγ_tend) (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall
        fun t ht ↦ ?_))
    have ht_neg : (γ t) 0 < 0 := by
      change x 0 - t * e₀1 0 < 0; rw [e₀1_apply, mul_one]; linarith [Set.mem_Ioi.mp ht]
    have hev : f =ᶠ[𝓝 (γ t)] 0 := eventuallyEq_of_mem (hU_open.mem_nhds ht_neg)
      fun _ hw ↦ expNegInvGlue.zero_of_nonpos hw.le
    dsimp only [Function.comp_apply]; rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds, iterFDeriv_zero_eq]
  refine ⟨f, u, hf_cd, hu, fun {h} hh hh_half ↦ ?_⟩; intro X_h
  have hX_hom : X_h = fun i ↦ (-h / 2 : ℝ) • e₀1 + h • symStencil3 i := by
    ext i j; fin_cases j; rcases fin3_cases i with rfl | rfl | rfl <;>
      change _ = ((-h / 2 : ℝ) • e₀1 + h • symStencil3 _) 0 <;> simp [X_h, he₀] <;> ring
  have hX_coord : X_h 0 0 = -3 * h / 2 ∧ X_h 1 0 = -h / 2 ∧ X_h 2 0 = h / 2 := by
    rw [hX_hom]; simp; constructor <;> linarith
  have hX_inj : Function.Injective X_h := hX_hom ▸ symStencil3_homothety_injective _ hh.ne'
  have hX_mem : ∀ i : Fin 3, X_h i ∈ Ω := fun i ↦ by
    change ‖X_h i - 0‖ < 2; rw [sub_zero, norm_euc1]; rcases fin3_cases i with rfl | rfl | rfl
    · rw [hX_coord.1, abs_of_neg (by linarith)]; linarith
    · rw [hX_coord.2.1, abs_of_neg (by linarith)]; linarith
    · rw [hX_coord.2.2, abs_of_pos (by linarith)]; linarith
  have hspacing : firstNeighborSpacing X_h = h := by
    rw [hX_hom, firstNeighborSpacing_homothety, firstNeighborSpacing_symStencil3,
      abs_of_pos hh, mul_one]
  have hunit : IsUnit (phsSaddleMatrix 1 3 1 X_h) := by
    rw [hX_hom]; exact (isUnit_phsSaddleMatrix_homothety_iff (by decide : Odd 3) hh.ne'
      _ symStencil3).mpr isUnit_phsSaddleMatrix_symStencil3_cubic_one
  have hvor : Metric.voronoiCell (Set.range X_h) (X_h 1) ⊆ {z | z 0 ≤ 0} := fun x hx ↦ by
    have hdist := Metric.mem_voronoiCell_iff.mp hx (X_h 2) ⟨2, rfl⟩
    rw [Metric.dist_le_dist_iff_mem_bisectorHalfSpace, Metric.mem_bisectorHalfSpace_iff] at hdist
    have hnorm_eq : ‖X_h 2‖ ^ 2 - ‖X_h 1‖ ^ 2 = 0 := by
      rw [norm_euc1, norm_euc1, sq_abs, sq_abs, hX_coord.2.2, hX_coord.2.1]; ring
    have hdiff : X_h 2 - X_h 1 = h • e₀1 := by
      ext j; fin_cases j; simp [hX_coord.2.2, hX_coord.2.1]; ring
    have hinner : ⟪x, X_h 2 - X_h 1⟫_ℝ = h * x 0 := by
      rw [hdiff]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hnorm_eq, hinner] at hdist; change x 0 ≤ 0; nlinarith
  let v : ℝ := expNegInvGlue (h / 2)
  have hv_pos : 0 < v := expNegInvGlue.pos_of_pos (by linarith)
  have hnodal : (fun i : Fin 3 ↦ f (X_h i)) = ![0, 0, v] := by
    ext i; rcases fin3_cases i with rfl | rfl | rfl
    · change expNegInvGlue (X_h 0 0) = 0; rw [hX_coord.1]
      exact expNegInvGlue.zero_of_nonpos (by linarith)
    · change expNegInvGlue (X_h 1 0) = 0; rw [hX_coord.2.1]
      exact expNegInvGlue.zero_of_nonpos (by linarith)
    · change expNegInvGlue (X_h 2 0) = v; rw [hX_coord.2.2]
  have hlap_val : iteratedLaplacian 1
      (globalPhsInterp 1 3 1 X_h (fun _ ↦ Finset.univ) (nearestNode X_h) f - f) (X_h 1) =
      (h⁻¹) ^ 2 * (3 * v / 2) := by
    rw [iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell 1 3 1 1 hX_inj
      (fun _ ↦ Finset.univ) f (Metric.self_mem_openVoronoiCell (Set.range X_h) (X_h 1)),
      show (fun r : (Finset.univ : Finset (Fin 3)) ↦ X_h r.1) = X_h ∘ fin3UnivEquiv from rfl,
      polyharmonicInterpolant_comp_equiv fin3UnivEquiv hunit f]
    have hI_cd : ContDiffAt ℝ (2 : ℕ) (polyharmonicInterpolant 1 3 1 X_h f) (X_h 1) :=
      (contDiff_polyharmonicInterpolant_of_odd (by decide : Odd 3) X_h f).contDiffAt
    have hf_cd2 : ContDiffAt ℝ (2 : ℕ) f (X_h 1) := (hf_le 2).contDiffAt
    rw [(iteratedLaplacian_sub_nhds (m := 1) hI_cd hf_cd2).eq_of_nhds, Pi.sub_apply]
    have hf_lap0 : iteratedLaplacian 1 f (X_h 1) = 0 := by
      have h0 := (hvan_nonpos (hvor (Metric.self_mem_voronoiCell (Set.range X_h) (X_h 1)))).2 2
      have hle := abs_iteratedLaplacian_le_norm_iteratedFDeriv (α := 1) hf_cd2
      rw [h0, norm_zero, mul_zero] at hle; exact abs_nonpos_iff.mp hle
    rw [hf_lap0, sub_zero]
    let g_hat := phsNodalInterpolant 1 3 1 symStencil3 ![0, 0, v]
    have hpull : polyharmonicInterpolant 1 3 1 X_h f =
        fun z ↦ (fun w ↦ g_hat (h⁻¹ • w)) (z + -(X_h 1)) := by
      ext z; rw [polyharmonicInterpolant_eq_phsNodalInterpolant, hnodal]
      have hx1 : X_h 1 = (-h / 2 : ℝ) • e₀1 := by ext j; fin_cases j; simp [hX_coord.2.1]
      have hz_eq : z = (-h / 2 : ℝ) • e₀1 + h • (h⁻¹ • (z + -(X_h 1))) := by
        rw [hx1, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
      conv_lhs => rw [hX_hom, hz_eq]
      exact phsNodalInterpolant_homothety (by decide : Odd 3) hh.ne' _
        isUnit_phsSaddleMatrix_symStencil3_cubic_one ![0, 0, v] _
    rw [hpull, congrFun (iteratedLaplacian_comp_add_right 1 (fun w ↦ g_hat (h⁻¹ • w))
        (-(X_h 1))) (X_h 1), add_neg_cancel,
      congrFun (iteratedLaplacian_comp_smul_right 1 h⁻¹ g_hat) 0, smul_zero, smul_eq_mul,
      iterLap_one_phsNodalInterpolant_symStencil3]
  have hpos : 0 < |iteratedLaplacian 1
      (globalPhsInterp 1 3 1 X_h (fun _ ↦ Finset.univ) (nearestNode X_h) f - f) (X_h 1)| := by
    rw [hlap_val, abs_of_pos (by positivity)]; positivity
  refine ⟨hX_inj, hX_mem, hspacing, phsMinMonomialOrder_three.le, hunit, hvor,
    fun x hx ↦ hvan_nonpos (hvor hx), hpos, ?_⟩
  rintro ⟨C₁, hC₁⟩; simp only [mul_zero] at hC₁; linarith

private lemma oneDim_fderiv2_and_laplacian {F F₁ F₂ : ℝ → ℝ} (hF₁ : ∀ t, HasDerivAt F (F₁ t) t)
    (hF₂ : ∀ t, HasDerivAt F₁ (F₂ t) t) :
    let p₁ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let p₂ : Euc 1 →L[ℝ] (Euc 1 →L[ℝ] ℝ) := p₁.smulRight p₁
    (∀ z : Euc 1, fderiv ℝ (fderiv ℝ (fun y : Euc 1 ↦ F (y 0))) z = (F₂ (z 0)) • p₂) ∧
    (∀ z : Euc 1, Δ (fun y : Euc 1 ↦ F (y 0)) z = F₂ (z 0)) := by
  intro p₁ p₂
  have hf1 : fderiv ℝ (fun y : Euc 1 ↦ F (y 0)) = fun y ↦ (F₁ (p₁ y)) • p₁ := by
    ext y v
    exact DFunLike.congr_fun (((hF₁ (p₁ y)).comp_hasFDerivAt y p₁.hasFDerivAt).fderiv) v
  have hf2 : ∀ z : Euc 1, fderiv ℝ (fderiv ℝ (fun y : Euc 1 ↦ F (y 0))) z = (F₂ (z 0)) • p₂ := by
    intro z
    have hd : HasFDerivAt (fun y : Euc 1 ↦ (F₁ (p₁ y)) • p₁) (((F₂ (p₁ z)) • p₁).smulRight p₁) z :=
      ((hF₂ (p₁ z)).comp_hasFDerivAt z p₁.hasFDerivAt).smul_const p₁
    rw [hf1, hd.fderiv]; ext v w; simp [p₁, p₂, mul_assoc]
  refine ⟨hf2, fun z ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y : Euc 1 ↦ F (y 0))) z := by
    rw [hf1]
    exact (((hF₂ (p₁ z)).comp_hasFDerivAt z p₁.hasFDerivAt).smul_const p₁).differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Fin.sum_univ_one]
  have hb0 : (b 0) 0 = 1 := by simp [b]
  have hsub : (fun y : Euc 1 ↦ fderiv ℝ (fun w : Euc 1 ↦ F (w 0)) y (b 0)) = F₁ ∘ p₁ := by
    ext y; rw [hf1]; simp [p₁, hb0]
  rw [hsub, ((hF₂ (p₁ z)).comp_hasFDerivAt z p₁.hasFDerivAt).fderiv]; simp [p₁, hb0]

/-- **Counterexample to $u$-independent single-seminorm $\Delta^\alpha$ bounds under reduced
augmentation** ($d = 1, \alpha = 2, k = 5, m = 2$, $\Omega = B(0, 4)$). -/
theorem prop1_uniform_single_seminorm_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩
    ∀ ⦃h : ℝ⦄, 0 < h → h ≤ 1 →
      let X_h : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![-h • e₀, 0, h • e₀]
      Function.Injective X_h ∧ (∀ i : Fin 3, X_h i ∈ Ω) ∧ firstNeighborSpacing X_h = h ∧
      phsMinMonomialOrder 5 = 2 ∧ IsUnit (phsSaddleMatrix 1 5 2 X_h) ∧
      ∀ C : ℝ, ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (u : TauCeti.Wkp volume Ω ⊤ 5),
        ContDiff ℝ (⊤ : ℕ∞) f ∧
        (TauCeti.Wkp.value 5 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] f ∧
        ‖TauCeti.Wkp.iteratedGradient 2 (wkpDropOrder (by decide : 3 ≤ 5) u)‖ ≤ 1 ∧
        C * h ^ ((2 : ℤ) + 1 - (2 * 2 : ℤ)) *
          ‖TauCeti.Wkp.iteratedGradient 2 (wkpDropOrder (by decide : 3 ≤ 5) u)‖ <
          |iteratedLaplacian 2
            (globalPhsInterp 1 5 2 X_h (fun _ ↦ Finset.univ) (nearestNode X_h) f - f) (X_h 1)| := by
  intro e₀ Ω h hh hh1 X_h; have he₀ : e₀ = e₀1 := rfl
  have hX_hom : X_h = fun i ↦ (0 : Euc 1) + h • symStencil3 i := by
    ext i j; fin_cases j; rcases fin3_cases i with rfl | rfl | rfl <;>
      change _ = ((0 : Euc 1) + h • symStencil3 _) 0 <;> simp [X_h, he₀]
  have hX_coord : X_h 0 0 = -h ∧ X_h 1 0 = 0 ∧ X_h 2 0 = h := by rw [hX_hom]; simp
  have hX_inj : Function.Injective X_h := hX_hom ▸ symStencil3_homothety_injective _ hh.ne'
  have hX_mem : ∀ i : Fin 3, X_h i ∈ Ω := fun i ↦ by
    change ‖X_h i - 0‖ < 4; rw [sub_zero, norm_euc1]; rcases fin3_cases i with rfl | rfl | rfl
    · rw [hX_coord.1, abs_of_neg (by linarith)]; linarith
    · rw [hX_coord.2.1, abs_zero]; norm_num
    · rw [hX_coord.2.2, abs_of_pos hh]; linarith
  have hspacing : firstNeighborSpacing X_h = h := by
    rw [hX_hom, firstNeighborSpacing_homothety, firstNeighborSpacing_symStencil3,
      abs_of_pos hh, mul_one]
  have hunit : IsUnit (phsSaddleMatrix 1 5 2 X_h) := by
    rw [hX_hom, isUnit_phsSaddleMatrix_homothety_iff (by decide : Odd 5) hh.ne' 0,
      isUnit_phsSaddleMatrix_iff_of_phsMinMonomialOrder_le (by decide : Odd 5)
        phsMinMonomialOrder_five.le symStencil3_injective]
    exact isPolyUnisolventOn_symStencil3_two
  refine ⟨hX_inj, hX_mem, hspacing, phsMinMonomialOrder_five, hunit, fun C ↦ ?_⟩
  obtain ⟨ℓ, hℓ_gt⟩ := exists_nat_gt (max C 0 + 1)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith [le_max_right C 0]
  let ω : ℝ := 2 * Real.pi * (ℓ : ℝ) / h
  have hω_pos : 0 < ω := by positivity [Real.pi_pos]
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  let p₁ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let p₂ : Euc 1 →L[ℝ] (Euc 1 →L[ℝ] ℝ) := p₁.smulRight p₁
  let p₃ : Euc 1 →L[ℝ] (Euc 1 →L[ℝ] (Euc 1 →L[ℝ] ℝ)) := p₁.smulRight p₂
  let F : ℝ → ℝ := fun t ↦ ω⁻¹ ^ 3 * Real.cos (ω * t)
  let F₁ : ℝ → ℝ := fun t ↦ -(ω⁻¹ ^ 2 * Real.sin (ω * t))
  let F₂ : ℝ → ℝ := fun t ↦ -(ω⁻¹ * Real.cos (ω * t))
  let F₃ : ℝ → ℝ := fun t ↦ Real.sin (ω * t)
  let F₄ : ℝ → ℝ := fun t ↦ ω * Real.cos (ω * t)
  let f : Euc 1 → ℝ := fun z ↦ F (z 0)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul p₁.contDiff))
  have hf_le : ∀ n : ℕ, ContDiff ℝ (n : ℕ) f := fun _ ↦ hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := ⊤) 5 isOpen_univ (hf_le 5).contDiffOn
    (isCompact_closedBall (0 : Euc 1) 4) Metric.ball_subset_closedBall (subset_univ _)
  have hdF₁ : ∀ t, HasDerivAt F (F₁ t) t := fun t ↦
    (((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
      (ω⁻¹ ^ 3)).congr_deriv (by dsimp [F₁]; field_simp [hω_ne])
  have hdF₂ : ∀ t, HasDerivAt F₁ (F₂ t) t := fun t ↦
    ((((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
      (ω⁻¹ ^ 2)).neg).congr_deriv (by dsimp [F₂]; field_simp [hω_ne])
  have hdF₃ : ∀ t, HasDerivAt F₂ (F₃ t) t := fun t ↦
    ((((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul
      ω⁻¹).neg).congr_deriv (by dsimp [F₃]; field_simp [hω_ne])
  have hdF₄ : ∀ t, HasDerivAt F₃ (F₄ t) t := fun t ↦
    ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv
      (by dsimp [F₄]; ring)
  obtain ⟨hf2_eq, hlap1⟩ := oneDim_fderiv2_and_laplacian hdF₁ hdF₂
  obtain ⟨_, hlap2⟩ := oneDim_fderiv2_and_laplacian hdF₃ hdF₄
  have hf3_eq : ∀ z : Euc 1, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z = (F₃ (z 0)) • p₃ := fun z ↦ by
    have hd : HasFDerivAt (fun y : Euc 1 ↦ (F₂ (p₁ y)) • p₂) (((F₃ (p₁ z)) • p₁).smulRight p₂) z :=
      ((hdF₃ (p₁ z)).comp_hasFDerivAt z p₁.hasFDerivAt).smul_const p₂
    rw [show fderiv ℝ (fderiv ℝ f) = fun y : Euc 1 ↦ (F₂ (p₁ y)) • p₂ from funext hf2_eq,
      hd.fderiv]
    ext u₁ u₂ u₃; simp [p₁, p₃, p₂, mul_assoc]
  have hp₁_apply : ∀ v : Euc 1, ‖p₁ v‖ = ‖v‖ := fun v ↦ by simp [p₁, norm_euc1]
  have hp₁_norm : ‖p₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound p₁ zero_le_one fun v ↦ by rw [hp₁_apply, one_mul]
  have hp₂_norm : ‖p₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound p₂ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, hp₁_apply, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg v) hp₁_norm
  have hp₃_norm : ‖p₃‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound p₃ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, hp₁_apply, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg v) hp₂_norm
  have hf_it3_le : ∀ z : Euc 1, ‖iteratedFDeriv ℝ 3 f z‖ ≤ 1 := fun z ↦ by
    rw [show (3 : ℕ) = ((0 + 1) + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
      ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
      hf3_eq z, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_sin_le_one _) hp₃_norm (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  let u_m := wkpDropOrder (by decide : 3 ≤ 5) u
  have hgrad_le : ‖TauCeti.Wkp.iteratedGradient 2 u_m‖ ≤ 1 := by
    have hu_m : (TauCeti.Wkp.value 3 u_m : Euc 1 → ℝ) =ᵐ[volume.restrict Ω] f := by
      rwa [value_wkpDropOrder]
    refine MeasureTheory.Lp.norm_top_le_of_ae_bound zero_le_one ?_
    filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 2 u_m
      (hf_le 3).contDiffOn hu_m] with z hz
    rw [hz, TauCeti.norm_iteratedGradientChain]; exact hf_it3_le z
  have hnodes_const : ∀ i : Fin 3, f (X_h i) = ω⁻¹ ^ 3 := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · have harg : ω * (X_h 0 0) = ((-ℓ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hX_coord.1]; dsimp [ω]; push_cast; field_simp [hh.ne']
      change ω⁻¹ ^ 3 * Real.cos (ω * (X_h 0 0)) = ω⁻¹ ^ 3
      rw [harg, Real.cos_int_mul_two_pi, mul_one]
    · change ω⁻¹ ^ 3 * Real.cos (ω * (X_h 1 0)) = ω⁻¹ ^ 3
      rw [hX_coord.2.1, mul_zero, Real.cos_zero, mul_one]
    · have harg : ω * (X_h 2 0) = ((ℓ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hX_coord.2.2]; dsimp [ω]; push_cast; field_simp [hh.ne']
      change ω⁻¹ ^ 3 * Real.cos (ω * (X_h 2 0)) = ω⁻¹ ^ 3
      rw [harg, Real.cos_int_mul_two_pi, mul_one]
  have hI_const : polyharmonicInterpolant 1 5 2 X_h f = fun _ ↦ ω⁻¹ ^ 3 := by
    ext z; rw [polyharmonicInterpolant_congr_nodes (g := fun _ ↦ ω⁻¹ ^ 3) hnodes_const,
      polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit
        (const_mem_euclideanPolySubspace 1 2 (ω⁻¹ ^ 3))]
  have hlap_err : |iteratedLaplacian 2
      (globalPhsInterp 1 5 2 X_h (fun _ ↦ Finset.univ) (nearestNode X_h) f - f) (X_h 1)| = ω := by
    rw [iteratedLaplacian_globalPhsInterp_sub_eq_of_mem_openVoronoiCell 1 5 2 2 hX_inj
      (fun _ ↦ Finset.univ) f (Metric.self_mem_openVoronoiCell (Set.range X_h) (X_h 1)),
      show (fun r : (Finset.univ : Finset (Fin 3)) ↦ X_h r.1) = X_h ∘ fin3UnivEquiv from rfl,
      polyharmonicInterpolant_comp_equiv fin3UnivEquiv hunit f, hI_const]
    have hf_cd4 : ContDiffAt ℝ (4 : ℕ) f (X_h 1) := (hf_le 4).contDiffAt
    rw [(iteratedLaplacian_sub_nhds (m := 2) contDiffAt_const hf_cd4).eq_of_nhds, Pi.sub_apply,
      iteratedLaplacian_const (by decide : 1 ≤ 2), Pi.zero_apply, zero_sub, abs_neg,
      iteratedLaplacian_succ, iteratedLaplacian_one,
      show Δ f = fun z : Euc 1 ↦ F₂ (z 0) from funext hlap1, hlap2 (X_h 1)]
    simp [F₄, hX_coord.2.1, abs_of_pos hω_pos]
  refine ⟨f, u, hf_cd, hu, hgrad_le, ?_⟩
  rw [hlap_err, show (2 : ℤ) + 1 - (2 * 2 : ℤ) = -1 by decide, zpow_neg_one]
  have hlhs_le : C * h⁻¹ * ‖TauCeti.Wkp.iteratedGradient 2 u_m‖ ≤ max C 0 / h := by
    rw [div_eq_mul_inv]; rcases le_total C 0 with hC | hC
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hC (inv_nonneg.mpr hh.le)) (norm_nonneg _)) (by positivity)
    · exact (mul_le_mul_of_nonneg_left hgrad_le (by positivity)).trans_eq
        (by rw [max_eq_left hC, mul_one])
  have hpi_gt : max C 0 < 2 * Real.pi * (ℓ : ℝ) := by
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith [le_max_right C 0]
  exact hlhs_le.trans_lt (div_lt_div_of_pos_right hpi_gt hh)

end Counterexamples

end Papers.arxiv_2510_18772
