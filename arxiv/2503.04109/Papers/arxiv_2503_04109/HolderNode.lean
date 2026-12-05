module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Counterexample
public import Papers.arxiv_2503_04109.Definitions

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2503_04109.DistinctNodeFocus
import Papers.arxiv_2503_04109.DistinctSaddle
import Papers.arxiv_2503_04109.HolderDiagonal
import Papers.arxiv_2503_04109.HolderJordan
import Papers.arxiv_2503_04109.NormalForms
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Poincaré's Criterion for `C^{1,α}` Planar Systems Including Repeated Eigenvalues

Complete proof of the `C^{1,α}` (`α > 0`) equilibrium classification theorem (including repeated
eigenvalues `lam₁ = lam₂`), sharpness of the Hölder exponent against the `C¹` logarithmic focus
counterexample, mutual exclusivity of equilibrium shapes (`IsNode`, `IsFocus`, `IsSaddle`), and
nonlinear intended-domain benchmarks for Kenzi Odani's preprint *"Repeated Eigenvalues Imply Nodes?
A Problem of Planar Differential Equations"* (`arXiv:2503.04109v1`). All results are proved under
standard Lean axioms.

## Main declarations

* `theorem_2_repeated_neg`, `theorem_2_repeated_pos`, `theorem_2_repeated`: repeated real nonzero
  eigenvalues of a `C^{1,α}` (`α > 0`) planar system yield an attracting, repelling, or general
  node.
* `theorem_2_i`, `theorem_2_ii`, `theorem_2_iii`, `theorem_2`: full Poincaré criterion for `C^{1,α}`
  (`α > 0`) planar systems without assuming `lam₁ ≠ lam₂`.
* `not_isC1AlphaAt_odaniCounterexampleField`: `odaniCounterexampleField ε` (`0 ≤ ε < 2`) is not of
  class `C^{1,α}` at `0` for any `α > 0`.
* `not_isFocus_of_isNode`, `not_isSaddle_of_isNode`, `not_isSaddle_of_isFocus`: mutual exclusivity
  of node, focus, and saddle equilibria.
* `nonlinearJordanNodeField`, `nonlinearJordanNodeField_benchmark`,
  `nonlinear_c1Alpha_benchmarks`: concrete nonlinear `C^{1,α}` planar systems inhabiting every
  branch of the classification, including the non-diagonalizable repeated-eigenvalue Jordan case.

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 1, lines 257–266, and
  Section 2, lines 328–570, `\label{eqn:5}`–`\label{eqn:20}`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology WithLp
open scoped NNReal

namespace Papers.arxiv_2503_04109

/-! ### 1. Repeated Real Eigenvalues and the Full `C^{1,α}` Poincaré Criterion -/

/-- For a `C^{1,α}` (`α > 0`) planar system at an equilibrium `p ∈ U` whose Jacobian has a repeated
negative real eigenvalue `l < 0` (either scalar or non-diagonalizable Jordan form), `p` is an
attracting node. -/
theorem theorem_2_repeated_neg {f : E2 → E2} {U : Set E2} {p : E2} {l α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hα : 0 < α) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) l l) (hl : l < 0) :
    IsAttractingNode f U p := by
  rcases exists_conj_jordan_of_repeated_real (jacobianMatrix f p) heig hl.ne with
      hscal | ⟨P, hP, hconj⟩
  · have hP1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp
    have hconj1 :
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * jacobianMatrix f p * 1 =
          l • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [hscal]
    obtain ⟨hV, h0V, _, hg0, hg'⟩ := conj_prep hU hp hf.1 hfp 1 (l • 1) hP1 hconj1
    let Pe : E2 ≃L[ℝ] E2 := Matrix.toEuclideanCLE 1 hP1
    rw [← isAttractingNode_conj_iff Pe]
    exact isAttractingNode_of_c1Alpha_scalar_neg hV h0V hα (isC1AlphaAt_conj hf Pe) hg0 hg' hl
  · obtain ⟨hV, h0V, _, hg0, hg'⟩ := conj_prep hU hp hf.1 hfp P !![l, 0; -l, l] hP hconj
    let Pe : E2 ≃L[ℝ] E2 := Matrix.toEuclideanCLE P hP
    rw [← isAttractingNode_conj_iff Pe]
    exact isAttractingNode_of_c1Alpha_jordan_neg hV h0V hα (isC1AlphaAt_conj hf Pe) hg0 hg' hl

/-- For a `C^{1,α}` (`α > 0`) planar system at an equilibrium `p ∈ U` whose Jacobian has a repeated
positive real eigenvalue `0 < l`, `p` is a repelling node. -/
theorem theorem_2_repeated_pos {f : E2 → E2} {U : Set E2} {p : E2} {l α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hα : 0 < α) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) l l) (hl : 0 < l) :
    IsRepellingNode f U p := by
  rw [isRepellingNode_iff]
  exact theorem_2_repeated_neg hU hp hα hf.neg
    (by rw [isEquilibrium_iff, Pi.neg_apply, isEquilibrium_iff.mp hfp, neg_zero])
    (by rw [jacobianMatrix_neg]; simpa [Complex.ofReal_neg] using hasEigenvalues_neg heig)
    (neg_lt_zero.mpr hl)

/-- For a `C^{1,α}` (`α > 0`) planar system at an equilibrium `p ∈ U` whose Jacobian has a repeated
nonzero real eigenvalue `l ≠ 0`, `p` is a node. -/
theorem theorem_2_repeated {f : E2 → E2} {U : Set E2} {p : E2} {l α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hα : 0 < α) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) l l) (hl : l ≠ 0) :
    IsNode f U p :=
  (lt_or_gt_of_ne hl).elim
    (fun h ↦ Or.inl (theorem_2_repeated_neg hU hp hα hf hfp heig h))
    (fun h ↦ Or.inr (theorem_2_repeated_pos hU hp hα hf hfp heig h))

/-- **Poincaré's criterion for `C^{1,α}` systems (real same-sign eigenvalues)**: at an equilibrium
`p ∈ U` of a `C^{1,α}` (`α > 0`) planar system whose Jacobian eigenvalues are real with the same
nonzero sign (distinct or repeated), `p` is a node. -/
theorem theorem_2_i {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ} {α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hα : 0 < α) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) :
    HasRealSameSignEigs lam₁ lam₂ → IsNode f U p := by
  by_cases hne : lam₁ ≠ lam₂
  · exact theorem_1_i hU hp hf.1 hfp heig hne
  · push Not at hne; subst hne
    rintro ⟨him, _, hsign⟩
    have hl_ne : lam₁.re ≠ 0 := by rcases hsign with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have heig' : HasEigenvalues (jacobianMatrix f p) lam₁.re lam₁.re := by
      simpa [← (Complex.ext rfl him : lam₁ = (lam₁.re : ℂ))] using heig
    exact theorem_2_repeated hU hp hα hf hfp heig' hl_ne

/-- **Poincaré's criterion for `C^{1,α}` systems (real opposite-sign eigenvalues)**: at an
equilibrium `p ∈ U` of a `C^{1,α}` planar system whose Jacobian eigenvalues are real with opposite
signs, `p` is a saddle. -/
theorem theorem_2_ii {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ} {α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) :
    HasRealOppositeSignEigs lam₁ lam₂ → IsSaddle f U p := by
  intro hopp
  have hne : lam₁ ≠ lam₂ := by
    rintro rfl
    rcases hopp.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  exact theorem_1_ii hU hp hf.1 hfp heig hne hopp

/-- **Poincaré's criterion for `C^{1,α}` systems (non-real eigenvalues with nonzero real part)**:
at an equilibrium `p ∈ U` of a `C^{1,α}` planar system whose Jacobian eigenvalues are non-real with
nonzero real part, `p` is a focus. -/
theorem theorem_2_iii {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ} {α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) :
    HasNonRealNonzeroReEigs lam₁ lam₂ → IsFocus f U p :=
  theorem_1_iii hU hp hf.1 hfp heig

/-- **Poincaré's criterion for `C^{1,α}` planar systems (including repeated eigenvalues)**: if `f`
is of class `C^{1,α}` (`α > 0`) near an equilibrium `p ∈ U` and `lam₁, lam₂` are the eigenvalues of
`jacobianMatrix f p`, then:
1. real eigenvalues of the same nonzero sign imply `IsNode f U p`,
2. real eigenvalues of opposite signs imply `IsSaddle f U p`, and
3. non-real eigenvalues with nonzero real part imply `IsFocus f U p`. -/
theorem theorem_2 {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ} {α : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hα : 0 < α) (hf : IsC1AlphaAt f U p α)
    (hfp : IsEquilibrium f p) (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) :
    (HasRealSameSignEigs lam₁ lam₂ → IsNode f U p) ∧
    (HasRealOppositeSignEigs lam₁ lam₂ → IsSaddle f U p) ∧
    (HasNonRealNonzeroReEigs lam₁ lam₂ → IsFocus f U p) :=
  ⟨theorem_2_i hU hp hα hf hfp heig,
   theorem_2_ii hU hp hf hfp heig,
   theorem_2_iii hU hp hf hfp heig⟩

/-! ### 2. Sharpness Against the `C¹` Counterexample and Mutual Exclusivity of Shapes -/

/-- For `0 ≤ ε < 2` and every `α > 0`, the `C¹` vector field `odaniCounterexampleField ε` is **not**
of class `C^{1,α}` near `0` on `Metric.ball 0 1`, demonstrating both that `C^{1,α}` is strictly
stronger than `C¹` and that `α > 0` cannot be dropped in `theorem_2`. -/
theorem not_isC1AlphaAt_odaniCounterexampleField {ε α : ℝ}
    (hε0 : 0 ≤ ε) (hε2 : ε < 2) (hα : 0 < α) :
    ¬ IsC1AlphaAt (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 α := by
  intro hc1a
  have hsame : HasRealSameSignEigs (-1 : ℂ) (-1 : ℂ) := by
    simp [hasRealSameSignEigs_iff]
  have hnode : IsNode (odaniCounterexampleField ε) (Metric.ball (0 : E2) 1) 0 :=
    theorem_2_i Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) hα hc1a
      (isEquilibrium_odaniCounterexampleField ε)
      (hasEigenvalues_jacobianMatrix_odaniCounterexampleField ε) hsame
  exact not_isNode_odaniCounterexampleField hε0 hε2 hnode

private lemma time_reverse_localSol {f : E2 → E2} {U : Set E2} {x : ℝ → E2} {T : ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsGlobalForwardODESol f U (x 0) x) :
    ODE.IsLocalForwardODESol (-f) U (x (T - 0)) T (fun s ↦ x (T - s)) := by
  refine ⟨hT, rfl, fun s hs ↦ hx.mem_domain (sub_nonneg.mpr hs.2), fun s hs ↦ ?_⟩
  have hmaps : Set.MapsTo (fun u : ℝ ↦ T - u) (Set.Icc 0 T) (Set.Ici 0) :=
    fun _ hu ↦ sub_nonneg.mpr hu.2
  have hcomp := (hx.hasDerivWithinAt (sub_nonneg.mpr hs.2)).scomp s
    ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt hmaps
  simpa only [Function.comp_def, neg_smul, one_smul, Pi.neg_apply] using hcomp

private lemma norm_pair_zero_pos {ρ : ℝ} (hρ : 0 < ρ) :
    ‖WithLp.toLp 2 ![ρ, (0 : ℝ)]‖ = ρ := by
  have hsq : ‖WithLp.toLp 2 ![ρ, (0 : ℝ)]‖ ^ 2 = ρ ^ 2 := by
    rw [norm_sq_e2]; simp
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hρ.le] at hsqrt

/-- An equilibrium cannot be simultaneously attracting and repelling. -/
theorem not_isRepellingEquilibrium_of_isAttractingEquilibrium {f : E2 → E2} {U : Set E2} {p : E2}
    (hattr : IsAttractingEquilibrium f U p) :
    ¬ IsRepellingEquilibrium f U p := by
  rintro ⟨_, _, hstab, _⟩
  rcases hattr with ⟨_, _, _, r, hr, _, hglob⟩
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let x₀ : E2 := p + WithLp.toLp 2 ![ρ, 0]
  have hx₀_dist : ‖x₀ - p‖ = ρ := by simpa [x₀] using norm_pair_zero_pos hρ
  have hx₀_ball : x₀ ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, hx₀_dist]; exact half_lt_self hr
  obtain ⟨⟨x, hx⟩, hconv⟩ := hglob x₀ hx₀_ball
  obtain ⟨htend, _⟩ := hconv x hx
  obtain ⟨δ, hδ, hδstab⟩ := hstab (ρ / 2) (half_pos hρ)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds p hδ))
  let T : ℝ := max T₀ 0
  have hT : 0 ≤ T := le_max_right _ _
  have hxT : ‖x T - p‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hT₀ T (le_max_left _ _)
  have hy := time_reverse_localSol hT (hx.apply_zero ▸ hx)
  have hlt := hδstab T hT (fun s ↦ x (T - s)) hy (by simpa only [sub_zero] using hxT) T
    ⟨hT, le_rfl⟩
  simp only [sub_self, hx.apply_zero, hx₀_dist] at hlt
  linarith

private lemma not_isAttractingFocus_of_isAttractingNode {f : E2 → E2} {U : Set E2} {p : E2}
    (hnode : IsAttractingNode f U p) :
    ¬ IsAttractingFocus f U p := by
  rintro ⟨_, r₂, hr₂, _, hfocus⟩
  rcases hnode with ⟨⟨_, _, _, r₀, hr₀, _, hglob⟩, r₁, hr₁, _, hdir⟩
  let ρ : ℝ := min r₀ (min r₁ r₂) / 2
  have hρ : 0 < ρ := half_pos (lt_min hr₀ (lt_min hr₁ hr₂))
  let x₀ : E2 := p + WithLp.toLp 2 ![ρ, 0]
  have hx₀_dist : ‖x₀ - p‖ = ρ := by simpa [x₀] using norm_pair_zero_pos hρ
  have hx₀_ne : x₀ ≠ p := fun h ↦ by rw [h, sub_self, norm_zero] at hx₀_dist; linarith
  have hmem : ∀ R : ℝ, min r₀ (min r₁ r₂) ≤ R → x₀ ∈ Metric.ball p R := fun R hR ↦ by
    rw [Metric.mem_ball, dist_eq_norm, hx₀_dist]
    have : ρ < min r₀ (min r₁ r₂) := half_lt_self (lt_min hr₀ (lt_min hr₁ hr₂))
    linarith
  obtain ⟨⟨x, hx⟩, _⟩ := hglob x₀ (hmem r₀ (min_le_left _ _))
  obtain ⟨u, hu_norm, hu_tend⟩ := hdir x₀
    (hmem r₁ ((min_le_right _ _).trans (min_le_left _ _))) hx₀_ne x hx
  obtain ⟨θ, hθ, hθ_tend⟩ := hfocus x₀
    (hmem r₂ ((min_le_right _ _).trans (min_le_right _ _))) hx₀_ne x hx
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  have hu_unit : unitDir u = u := by simp [unitDir_def, hu_norm]
  let α₀ : ℝ := Complex.arg (e2EquivComplex u)
  have hconst : IsAngleLiftOn (fun _ : ℝ ↦ u) (fun _ : ℝ ↦ α₀) (Set.Ici 0) := by
    refine ⟨continuousOn_const, fun _ _ ↦ ⟨hu_ne, ?_⟩⟩
    rw [hu_unit]
    have harg := Complex.norm_mul_exp_arg_mul_I (e2EquivComplex u)
    rw [e2EquivComplex.norm_map, hu_norm, Complex.ofReal_one, one_mul] at harg
    exact harg.symm
  have hdiff : Filter.Tendsto (fun t ↦ ‖unitDir (f (x t)) - unitDir u‖) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hu_tend ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hu_tend δ hδ
    refine ⟨N, fun t ht ↦ ?_⟩
    simpa [Real.dist_eq, dist_eq_norm, abs_of_nonneg (norm_nonneg _), hu_unit] using hN t ht
  have hconst_tend :=
    (tendsto_abs_angleLift_iff_of_tendsto_unitDir_sub hconst hθ hdiff).mpr hθ_tend
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hconst_tend

/-- A node equilibrium cannot also be a focus equilibrium. -/
theorem not_isFocus_of_isNode {f : E2 → E2} {U : Set E2} {p : E2} (hnode : IsNode f U p) :
    ¬ IsFocus f U p := by
  rcases hnode with hn | hn <;> rintro (hf | hf)
  · exact not_isAttractingFocus_of_isAttractingNode hn hf
  · exact not_isRepellingEquilibrium_of_isAttractingEquilibrium hn.1 hf.1
  · exact not_isRepellingEquilibrium_of_isAttractingEquilibrium hf.1 hn.1
  · exact not_isAttractingFocus_of_isAttractingNode hn hf

private lemma not_isSaddle_of_isAttractingEquilibrium {f : E2 → E2} {U : Set E2} {p : E2}
    (hattr : IsAttractingEquilibrium f U p) :
    ¬ IsSaddle f U p := by
  rintro ⟨_, _, _, _, xOut₀, _, _, _, _, _, _, _, _, _, _, _, hsO₀, _, _, _, hnO₀, _, _, _,
    htO₀, _, _⟩
  rcases hattr with ⟨_, _, hstab, _⟩
  have hne0 : xOut₀ 0 ≠ p := (hnO₀ 0 le_rfl).1
  have hpos : 0 < ‖xOut₀ 0 - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne0)
  obtain ⟨δ, hδ, hδstab⟩ := hstab (‖xOut₀ 0 - p‖ / 2) (half_pos hpos)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htO₀.eventually (Metric.ball_mem_nhds p hδ))
  let T : ℝ := max T₀ 0
  have hT : 0 ≤ T := le_max_right _ _
  have hxT : ‖xOut₀ T - p‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hT₀ T (le_max_left _ _)
  have hy : ODE.IsLocalForwardODESol f U (xOut₀ (T - 0)) T (fun s ↦ xOut₀ (T - s)) := by
    simpa only [neg_neg] using time_reverse_localSol hT hsO₀
  have hlt := hδstab T hT (fun s ↦ xOut₀ (T - s)) hy (by simpa only [sub_zero] using hxT) T
    ⟨hT, le_rfl⟩
  simp only [sub_self] at hlt
  linarith

/-- A node equilibrium cannot also be a saddle equilibrium. -/
theorem not_isSaddle_of_isNode {f : E2 → E2} {U : Set E2} {p : E2} (hnode : IsNode f U p) :
    ¬ IsSaddle f U p := by
  rcases hnode with hn | hn
  · exact not_isSaddle_of_isAttractingEquilibrium hn.1
  · intro hs
    exact not_isSaddle_of_isAttractingEquilibrium hn.1 (isSaddle_neg_iff.mpr hs)

/-- A focus equilibrium cannot also be a saddle equilibrium. -/
theorem not_isSaddle_of_isFocus {f : E2 → E2} {U : Set E2} {p : E2} (hfocus : IsFocus f U p) :
    ¬ IsSaddle f U p := by
  rcases hfocus with hf | hf
  · exact not_isSaddle_of_isAttractingEquilibrium hf.1
  · intro hs
    exact not_isSaddle_of_isAttractingEquilibrium hf.1 (isSaddle_neg_iff.mpr hs)

/-! ### 3. Concrete Nonlinear Intended-Domain Benchmarks -/

/-- Concrete nonlinear quadratic planar system `(-x + x², x - y + y²)` with a non-diagonalizable
repeated eigenvalue `-1` at `0`. -/
noncomputable def nonlinearJordanNodeField (v : E2) : E2 :=
  e2EquivProd.symm (-v 0 + v 0 ^ 2, v 0 - v 1 + v 1 ^ 2)

private noncomputable def quadField (A : Matrix (Fin 2) (Fin 2) ℝ) (v : E2) : E2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A v + e2EquivProd.symm (v 0 ^ 2, v 1 ^ 2)

private lemma contDiff_quadField (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ 2 (quadField A) := by
  let p₀ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hq : ContDiff ℝ 2 (fun v : E2 ↦ e2EquivProd.symm (p₀ v ^ 2, p₁ v ^ 2)) :=
    (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2).contDiff.comp
      ((p₀.contDiff.pow 2).prodMk (p₁.contDiff.pow 2))
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff.add hq

private lemma hasFDerivAt_quadField_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (quadField A) (Matrix.toEuclideanCLM (𝕜 := ℝ) A) 0 := by
  let p₀ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun v : E2 ↦ p₀ v ^ 2) (0 : E2 →L[ℝ] ℝ) 0 := by
    simpa using (p₀.hasFDerivAt (x := 0)).pow 2
  have hp1 : HasFDerivAt (fun v : E2 ↦ p₁ v ^ 2) (0 : E2 →L[ℝ] ℝ) 0 := by
    simpa using (p₁.hasFDerivAt (x := 0)).pow 2
  have hq : HasFDerivAt (fun v : E2 ↦ e2EquivProd.symm (v 0 ^ 2, v 1 ^ 2))
      (0 : E2 →L[ℝ] E2) 0 := by
    have hcomp := (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2).hasFDerivAt.comp 0 (hp0.prodMk hp1)
    exact hcomp.congr_fderiv (by ext u i; fin_cases i <;> simp)
  exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt (x := 0)).fun_add hq).congr_fderiv
    (add_zero _)

private lemma nonlinearJordanNodeField_eq_quadField :
    nonlinearJordanNodeField = quadField !![-1, 0; 1, -1] := by
  ext v i
  fin_cases i
  · simp [nonlinearJordanNodeField, quadField]; rfl
  · simp [nonlinearJordanNodeField, quadField]; dsimp [Matrix.vecHead, Matrix.vecTail]; ring

/-- Joint non-vacuity and intended-domain benchmark for `theorem_2`: `nonlinearJordanNodeField` is
genuinely nonlinear, `C^{1,α}` for every `0 < α ≤ 1`, has equilibrium `0` with non-diagonalizable
Jacobian `!![-1, 0; 1, -1]` and repeated eigenvalues `-1, -1`, and `0` is an attracting node (and
neither a focus nor a saddle). -/
theorem nonlinearJordanNodeField_benchmark {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    nonlinearJordanNodeField (WithLp.toLp 2 ![2, 0]) ≠
        (2 : ℝ) • nonlinearJordanNodeField (WithLp.toLp 2 ![1, 0]) ∧
      IsC1AlphaAt nonlinearJordanNodeField Set.univ 0 α ∧
      IsEquilibrium nonlinearJordanNodeField 0 ∧
      jacobianMatrix nonlinearJordanNodeField 0 = !![-1, 0; 1, -1] ∧
      jacobianMatrix nonlinearJordanNodeField 0 ≠ (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      HasEigenvalues (jacobianMatrix nonlinearJordanNodeField 0) (-1) (-1) ∧
      HasRealSameSignEigs (-1) (-1) ∧
      IsAttractingNode nonlinearJordanNodeField Set.univ 0 ∧
      IsNode nonlinearJordanNodeField Set.univ 0 ∧
      ¬ IsFocus nonlinearJordanNodeField Set.univ 0 ∧
      ¬ IsSaddle nonlinearJordanNodeField Set.univ 0 := by
  have hne_lin : nonlinearJordanNodeField (WithLp.toLp 2 ![2, 0]) ≠
      (2 : ℝ) • nonlinearJordanNodeField (WithLp.toLp 2 ![1, 0]) := by
    intro h
    have h0 := congrArg (fun w : E2 ↦ w 0) h
    simp [nonlinearJordanNodeField] at h0
    norm_num at h0
  have hc2 : ContDiffOn ℝ 2 nonlinearJordanNodeField Set.univ := by
    rw [nonlinearJordanNodeField_eq_quadField]
    exact (contDiff_quadField !![-1, 0; 1, -1]).contDiffOn
  have hc1a : IsC1AlphaAt nonlinearJordanNodeField Set.univ 0 α :=
    isC1AlphaAt_of_contDiffOn_two isOpen_univ (Set.mem_univ 0) hα0 hα1 hc2
  have heq0 : IsEquilibrium nonlinearJordanNodeField 0 := by
    rw [isEquilibrium_iff]; ext i; fin_cases i <;> simp [nonlinearJordanNodeField]
  have hjac : jacobianMatrix nonlinearJordanNodeField 0 = !![-1, 0; 1, -1] := by
    rw [nonlinearJordanNodeField_eq_quadField, jacobianMatrix_def,
      (hasFDerivAt_quadField_zero !![-1, 0; 1, -1]).fderiv]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply _
  have hnonscal :
      jacobianMatrix nonlinearJordanNodeField 0 ≠ (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hjac]; intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
    simp at h10
  have heig : HasEigenvalues (jacobianMatrix nonlinearJordanNodeField 0) (-1) (-1) := by
    rw [hjac, hasEigenvalues_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    constructor <;> norm_num
  have hsame : HasRealSameSignEigs (-1) (-1) := by simp [hasRealSameSignEigs_iff]
  have hattr_node : IsAttractingNode nonlinearJordanNodeField Set.univ 0 :=
    theorem_2_repeated_neg (l := -1) isOpen_univ (Set.mem_univ 0) hα0 hc1a heq0
      (by simpa using heig) (by norm_num)
  have hnode : IsNode nonlinearJordanNodeField Set.univ 0 :=
    (theorem_2 isOpen_univ (Set.mem_univ 0) hα0 hc1a heq0 heig).1 hsame
  exact ⟨hne_lin, hc1a, heq0, hjac, hnonscal, heig, hsame, hattr_node, hnode,
    not_isFocus_of_isNode hnode, not_isSaddle_of_isNode hnode⟩

/-- Concrete nonlinear `C^{1,α}` planar systems simultaneously inhabiting all three branches
(node with repeated diagonalizable eigenvalues, saddle with opposite-sign eigenvalues, and focus
with complex conjugate eigenvalues) of `theorem_2`. -/
theorem nonlinear_c1Alpha_benchmarks {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ f : E2 → E2, IsC1AlphaAt f Set.univ 0 α ∧ IsEquilibrium f 0 ∧
      jacobianMatrix f 0 = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsNode f Set.univ 0) ∧
    (∃ f : E2 → E2, IsC1AlphaAt f Set.univ 0 α ∧ IsEquilibrium f 0 ∧
      HasEigenvalues (jacobianMatrix f 0) (-1) 1 ∧ HasRealOppositeSignEigs (-1) 1 ∧
      IsSaddle f Set.univ 0) ∧
    (∃ f : E2 → E2, IsC1AlphaAt f Set.univ 0 α ∧ IsEquilibrium f 0 ∧
      HasEigenvalues (jacobianMatrix f 0) (-1 + Complex.I) (-1 - Complex.I) ∧
      HasNonRealNonzeroReEigs (-1 + Complex.I) (-1 - Complex.I) ∧
      IsFocus f Set.univ 0) := by
  have mk_quad : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsC1AlphaAt (quadField A) Set.univ 0 α ∧ IsEquilibrium (quadField A) 0 ∧
        jacobianMatrix (quadField A) 0 = A := fun A ↦ by
    have hc1a : IsC1AlphaAt (quadField A) Set.univ 0 α :=
      isC1AlphaAt_of_contDiffOn_two isOpen_univ (Set.mem_univ 0) hα0 hα1
        (contDiff_quadField A).contDiffOn
    have heq0 : IsEquilibrium (quadField A) 0 := by
      rw [isEquilibrium_iff]; ext i; fin_cases i <;> simp [quadField]
    have hjac : jacobianMatrix (quadField A) 0 = A := by
      rw [jacobianMatrix_def, (hasFDerivAt_quadField_zero A).fderiv]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply A
    exact ⟨hc1a, heq0, hjac⟩
  refine ⟨?_, ?_, ?_⟩
  · let A₀ : Matrix (Fin 2) (Fin 2) ℝ := (-1 : ℝ) • 1
    obtain ⟨hc1a, heq0, hjac⟩ := mk_quad A₀
    have heig : HasEigenvalues (jacobianMatrix (quadField A₀) 0) (-1) (-1) := by
      rw [hjac, hasEigenvalues_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
      constructor <;> norm_num [A₀]
    exact ⟨quadField A₀, hc1a, heq0, hjac,
      (theorem_2 isOpen_univ (Set.mem_univ 0) hα0 hc1a heq0 heig).1
        (by simp [hasRealSameSignEigs_iff])⟩
  · let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]
    obtain ⟨hc1a, heq0, hjac⟩ := mk_quad A₁
    have heig : HasEigenvalues (jacobianMatrix (quadField A₁) 0) (-1) 1 := by
      rw [hjac, hasEigenvalues_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
      constructor <;> norm_num [A₁]
    have hopp : HasRealOppositeSignEigs (-1) 1 := by simp [hasRealOppositeSignEigs_iff]
    exact ⟨quadField A₁, hc1a, heq0, heig, hopp,
      (theorem_2 isOpen_univ (Set.mem_univ 0) hα0 hc1a heq0 heig).2.1 hopp⟩
  · let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, -1]
    obtain ⟨hc1a, heq0, hjac⟩ := mk_quad A₂
    have heig : HasEigenvalues (jacobianMatrix (quadField A₂) 0)
        (-1 + Complex.I) (-1 - Complex.I) := by
      rw [hjac, hasEigenvalues_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
      constructor <;> · apply Complex.ext <;> norm_num [A₂]
    have hnr : HasNonRealNonzeroReEigs (-1 + Complex.I) (-1 - Complex.I) := by
      simp [hasNonRealNonzeroReEigs_iff]
    exact ⟨quadField A₂, hc1a, heq0, heig, hnr,
      (theorem_2 isOpen_univ (Set.mem_univ 0) hα0 hc1a heq0 heig).2.2 hnr⟩

/-- Fractional-power nonlinear planar system `(-x + x |x|^α, x - y)` with non-diagonalizable
repeated eigenvalue `-1` at `0`, lying in `C^{1,α} \ C²` for `0 < α < 1`. -/
noncomputable def strictC1AlphaJordanField (α : ℝ) (v : E2) : E2 :=
  e2EquivProd.symm (-v 0 + v 0 * |v 0| ^ α, v 0 - v 1)

private noncomputable def signedPow (α t : ℝ) : ℝ := t * |t| ^ α

private lemma hasDerivAt_signedPow {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (signedPow α) ((1 + α) * |t| ^ α) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have hd_pos : HasDerivAt (fun u : ℝ ↦ u ^ (1 + α))
        ((1 + α) * (-t) ^ (1 + α - 1)) (-t) := by
      simpa using Real.hasDerivAt_rpow_const (p := 1 + α) (x := -t) (Or.inl hpos.ne')
    have hd_comp : HasDerivAt (fun s : ℝ ↦ -((-s) ^ (1 + α)))
        ((1 + α) * |t| ^ α) t := by
      have hc := (hd_pos.comp t (hasDerivAt_neg t)).neg
      refine hc.congr_deriv ?_
      rw [abs_of_neg ht, add_sub_cancel_left]
      ring
    refine hd_comp.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    have hs_pos : 0 < -s := neg_pos.mpr hs
    simp only [signedPow, abs_of_neg hs, Real.rpow_add hs_pos, Real.rpow_one]
    ring
  · rw [abs_zero, Real.zero_rpow hα.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun u : ℝ ↦ |u| ^ α) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hα.le
    have hlim : Filter.Tendsto (fun u : ℝ ↦ |u| ^ α) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [signedPow, smul_eq_mul, inv_mul_cancel_left₀ hu]
  · have hd_pos : HasDerivAt (fun u : ℝ ↦ u ^ (1 + α)) ((1 + α) * t ^ (1 + α - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (p := 1 + α) (x := t) (Or.inl ht.ne')
    have hd_pos' : HasDerivAt (fun u : ℝ ↦ u ^ (1 + α)) ((1 + α) * |t| ^ α) t :=
      hd_pos.congr_deriv (by rw [abs_of_pos ht, add_sub_cancel_left])
    refine hd_pos'.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [signedPow, abs_of_pos hs, Real.rpow_add hs, Real.rpow_one]

private lemma contDiff_signedPow {α : ℝ} (hα : 0 < α) : ContDiff ℝ 1 (signedPow α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_signedPow hα t).differentiableAt, ?_⟩
  have hder : deriv (signedPow α) = fun t ↦ (1 + α) * |t| ^ α :=
    funext fun t ↦ (hasDerivAt_signedPow hα t).deriv
  rw [hder]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le)

private lemma hasFDerivAt_strictC1AlphaJordanField {α : ℝ} (hα : 0 < α) (v : E2) :
    HasFDerivAt (strictC1AlphaJordanField α)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1 + (1 + α) * |v 0| ^ α, 0; 1, -1]) v := by
  let p₀ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hsp : HasFDerivAt (fun w : E2 ↦ signedPow α (p₀ w))
      (((1 + α) * |v 0| ^ α) • p₀) v :=
    (hasDerivAt_signedPow hα (p₀ v)).comp_hasFDerivAt v p₀.hasFDerivAt
  have h0 : HasFDerivAt (fun w : E2 ↦ -p₀ w + signedPow α (p₀ w))
      (-p₀ + ((1 + α) * |v 0| ^ α) • p₀) v := p₀.hasFDerivAt.neg.add hsp
  have h1 : HasFDerivAt (fun w : E2 ↦ p₀ w - p₁ w) (p₀ - p₁) v :=
    p₀.hasFDerivAt.sub p₁.hasFDerivAt
  have hcomp := (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2).hasFDerivAt.comp v (h0.prodMk h1)
  refine hcomp.congr_fderiv ?_
  ext u i
  fin_cases i <;> · simp [p₀, p₁]; dsimp [Matrix.vecHead, Matrix.vecTail]; ring

/-- For every `0 < α < 1`, `strictC1AlphaJordanField α` is of class `C^{1,α}` near `0` on
`Set.univ`, has non-diagonalizable repeated eigenvalues `-1, -1` at `0` making `0` an attracting
node, and is **not** `C²` at `0` (hence not `C²` on any open neighborhood of `0`), demonstrating
that `C^{1,α}` (`0 < α < 1`) is strictly weaker than `C²`. -/
theorem strictC1AlphaJordanField_benchmark {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsC1AlphaAt (strictC1AlphaJordanField α) Set.univ 0 α ∧
      ¬ ContDiffAt ℝ 2 (strictC1AlphaJordanField α) 0 ∧
      IsEquilibrium (strictC1AlphaJordanField α) 0 ∧
      jacobianMatrix (strictC1AlphaJordanField α) 0 = !![-1, 0; 1, -1] ∧
      HasEigenvalues (jacobianMatrix (strictC1AlphaJordanField α) 0) (-1) (-1) ∧
      IsAttractingNode (strictC1AlphaJordanField α) Set.univ 0 := by
  let p₀ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc1_glob : ContDiff ℝ 1 (strictC1AlphaJordanField α) := by
    have heq : strictC1AlphaJordanField α = fun v : E2 ↦
        e2EquivProd.symm (-p₀ v + signedPow α (p₀ v), p₀ v - p₁ v) := rfl
    rw [heq]
    exact (e2EquivProd.symm : (ℝ × ℝ) →L[ℝ] E2).contDiff.comp
      ((p₀.contDiff.neg.add ((contDiff_signedPow hα0).comp p₀.contDiff)).prodMk
        (p₀.contDiff.sub p₁.contDiff))
  have hjac_all : ∀ v : E2, jacobianMatrix (strictC1AlphaJordanField α) v =
      !![-1 + (1 + α) * |v 0| ^ α, 0; 1, -1] := fun v ↦ by
    rw [jacobianMatrix_def, (hasFDerivAt_strictC1AlphaJordanField hα0 v).fderiv]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply _
  have hc1a : IsC1AlphaAt (strictC1AlphaJordanField α) Set.univ 0 α := by
    rw [isC1AlphaAt_iff_jacobianMatrix_entries]
    refine ⟨hc1_glob.contDiffOn, 1, zero_lt_one, Set.subset_univ _, fun i j ↦ ?_⟩
    let K : ℝ≥0 := ⟨1 + α, by positivity⟩
    refine ⟨K, HolderOnWith.of_dist_le fun x _ y _ ↦ ?_⟩
    rw [Real.dist_eq, hjac_all x, hjac_all y, Real.coe_toNNReal α hα0.le]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val_zero]
      have hsub : |-1 + (1 + α) * |x 0| ^ α - (-1 + (1 + α) * |y 0| ^ α)| =
          (1 + α) * |(|x 0| ^ α - |y 0| ^ α)| := by
        rw [show -1 + (1 + α) * |x 0| ^ α - (-1 + (1 + α) * |y 0| ^ α) =
            (1 + α) * (|x 0| ^ α - |y 0| ^ α) by ring,
          abs_mul, abs_of_pos (by positivity)]
      rw [hsub]
      have h1 : |(|x 0| ^ α - |y 0| ^ α)| ≤ |(|x 0| - |y 0|)| ^ α :=
        Real.abs_rpow_sub_rpow_le (abs_nonneg _) (abs_nonneg _) hα0.le hα1.le
      have h2 : |(|x 0| - |y 0|)| ≤ dist x y :=
        (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans
          (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) 0)
      exact mul_le_mul_of_nonneg_left
        (h1.trans (Real.rpow_le_rpow (abs_nonneg _) h2 hα0.le)) (by positivity)
    · simpa using mul_nonneg K.2 (Real.rpow_nonneg dist_nonneg α)
    · simpa using mul_nonneg K.2 (Real.rpow_nonneg dist_nonneg α)
    · simpa using mul_nonneg K.2 (Real.rpow_nonneg dist_nonneg α)
  have hnot_c2 : ¬ ContDiffAt ℝ 2 (strictC1AlphaJordanField α) 0 := by
    intro hc2
    obtain ⟨L, s, hs, hL⟩ := (hc2.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
    have h0_mem : (0 : E2) ∈ s := hr_sub (Metric.mem_ball_self hr)
    have hcont : Continuous (fun t : ℝ ↦ (L : ℝ) * |t| ^ (1 - α)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (L : ℝ) * |t| ^ (1 - α)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_ne_zero.mpr hα1.ne')] using hcont.tendsto 0
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hlim (1 + α) (by positivity)
    let ρ : ℝ := min r δ / 2
    have hρ : 0 < ρ := half_pos (lt_min hr hδ)
    let v : E2 := WithLp.toLp 2 ![ρ, 0]
    have hv_norm : ‖v‖ = ρ := norm_pair_zero_pos hρ
    have hv_mem : v ∈ s := hr_sub (by
      rw [Metric.mem_ball, dist_zero_right, hv_norm]
      exact (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _))
    have hlip := hL.dist_le_mul v hv_mem 0 h0_mem
    rw [dist_eq_norm, dist_zero_right, hv_norm] at hlip
    let e₀ : E2 := WithLp.toLp 2 ![1, 0]
    have he₀_norm : ‖e₀‖ = 1 := norm_pair_zero_pos zero_lt_one
    have he1_le : |(fderiv ℝ (strictC1AlphaJordanField α) v e₀) 0 -
        (fderiv ℝ (strictC1AlphaJordanField α) 0 e₀) 0| ≤ (L : ℝ) * ρ := by
      have hsub_eq : (fderiv ℝ (strictC1AlphaJordanField α) v e₀) 0 -
          (fderiv ℝ (strictC1AlphaJordanField α) 0 e₀) 0 =
          ((fderiv ℝ (strictC1AlphaJordanField α) v -
            fderiv ℝ (strictC1AlphaJordanField α) 0) e₀) 0 := rfl
      rw [hsub_eq, ← Real.norm_eq_abs]
      refine ((PiLp.norm_apply_le _ 0).trans ?_).trans hlip
      simpa [he₀_norm] using
        (fderiv ℝ (strictC1AlphaJordanField α) v -
          fderiv ℝ (strictC1AlphaJordanField α) 0).le_opNorm e₀
    have hval : |(fderiv ℝ (strictC1AlphaJordanField α) v e₀) 0 -
        (fderiv ℝ (strictC1AlphaJordanField α) 0 e₀) 0| = (1 + α) * ρ ^ α := by
      rw [(hasFDerivAt_strictC1AlphaJordanField hα0 v).fderiv,
        (hasFDerivAt_strictC1AlphaJordanField hα0 0).fderiv]
      have hv0 : v 0 = ρ := rfl
      have h00 : (0 : E2) 0 = 0 := rfl
      have he00 : e₀ 0 = 1 := rfl
      have he01 : e₀ 1 = 0 := rfl
      simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Fin.isValue,
        he00, he01, mul_one, mul_zero, add_zero, of_apply, cons_val_zero, hv0, h00,
        abs_of_pos hρ, abs_zero, Real.zero_rpow hα0.ne']
      rw [show -1 + (1 + α) * ρ ^ α - -1 = (1 + α) * ρ ^ α by ring,
        abs_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hρ α))]
    rw [hval] at he1_le
    have hsmall : (L : ℝ) * ρ ^ (1 - α) < 1 + α := by
      have hd := hδ_lt (x := ρ) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
        exact (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_pos hρ] at hd
      exact (le_abs_self _).trans_lt hd
    have hgt : (L : ℝ) * ρ < (1 + α) * ρ ^ α := by
      have hsplit : (L : ℝ) * ρ = ((L : ℝ) * ρ ^ (1 - α)) * ρ ^ α := by
        rw [mul_assoc, ← Real.rpow_add hρ, sub_add_cancel, Real.rpow_one]
      rw [hsplit]
      exact mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hρ α)
    linarith
  have heq0 : IsEquilibrium (strictC1AlphaJordanField α) 0 := by
    rw [isEquilibrium_iff]
    ext i
    fin_cases i <;> simp [strictC1AlphaJordanField, Real.zero_rpow hα0.ne']
  have hjac0 : jacobianMatrix (strictC1AlphaJordanField α) 0 = !![-1, 0; 1, -1] := by
    rw [hjac_all 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.zero_rpow hα0.ne']
  have heig0 : HasEigenvalues (jacobianMatrix (strictC1AlphaJordanField α) 0) (-1) (-1) := by
    rw [hjac0, hasEigenvalues_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    constructor <;> norm_num
  have hattr : IsAttractingNode (strictC1AlphaJordanField α) Set.univ 0 :=
    theorem_2_repeated_neg (l := -1) isOpen_univ (Set.mem_univ 0) hα0 hc1a heq0
      (by simpa using heig0) (by norm_num)
  exact ⟨hc1a, hnot_c2, heq0, hjac0, heig0, hattr⟩

end Papers.arxiv_2503_04109

end
