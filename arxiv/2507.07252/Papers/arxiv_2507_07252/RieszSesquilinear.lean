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

public import PaperLib.Analysis.OperatorDilation.QIsometry
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Dense-Range Riesz Representation and $Q$-Isometries for Expansive $m$-Concave Operators

This module formalizes the dense-range Riesz representation helper for bounded sesquilinear forms
and the $Q$-isometric majorant lemma for expansive $m$-concave operators from Buchała
(arXiv:2507.07252), under standard Lean axioms:

1. **Codomain restriction to closed range (`codRestrictClosureRange`)**: the continuous linear map
   `H →L[ℂ] P.range.closure` induced by `P : H →L[ℂ] H`, together with its definitional,
   coercion, subtype-composition, dense-range, and norm API.
2. **Dense-range Riesz representation (`riesz_bounded_sesquilinear_of_dense_range`)**: given a
   continuous linear map `D : H →L[ℂ] H'` with dense range and `M : H →L[ℂ] H` satisfying
   `‖⟪M f, g⟫_ℂ‖ ≤ C * ‖D f‖ * ‖D g‖`, constructs the unique `A : H' →L[ℂ] H'` with
   `⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ` and `‖A‖ ≤ C` via two applications of
   `LinearMap.extendOfNorm` and the Fréchet–Riesz equivalence `InnerProductSpace.toDual`. This
   helper is also reused in the proofs of the dilation theorems (`ThmDilationOfMConcave` and
   `ThmDilationOf3ConcaveWithoutExpansivity`).
3. **Transfer of self-adjointness and nonpositivity**:
   `isSelfAdjoint_of_denseRange_inner_eq` and `nonpos_of_denseRange_inner_eq`.
4. **Contraction on closed range of $\Delta^{1/2}$ (`contraction_on_closure_range_of_mConcave`)**
   and **$Q$-isometric majorant lemma (`LemMConcaveAreQIsometries`)**: constructs the intertwining
   contraction $T_1$ on $\overline{\mathcal{R}(\Delta^{1/2})}$ for $\Delta = \beta_{m-1}(T)$ and
   establishes the existence of a $Q$-isometry $Q \ge \beta_{m-1}(T)$ for every expansive
   $m$-concave operator $T$.

## Main declarations

* `Papers.arxiv_2507_07252.codRestrictClosureRange`,
  `Papers.arxiv_2507_07252.codRestrictClosureRange_def`,
  `Papers.arxiv_2507_07252.coe_codRestrictClosureRange_apply`,
  `Papers.arxiv_2507_07252.subtypeL_comp_codRestrictClosureRange`,
  `Papers.arxiv_2507_07252.denseRange_codRestrictClosureRange`,
  `Papers.arxiv_2507_07252.norm_codRestrictClosureRange_apply`.
* `Papers.arxiv_2507_07252.riesz_bounded_sesquilinear_of_dense_range`.
* `Papers.arxiv_2507_07252.isSelfAdjoint_of_denseRange_inner_eq`,
  `Papers.arxiv_2507_07252.nonpos_of_denseRange_inner_eq`.
* `Papers.arxiv_2507_07252.contraction_on_closure_range_of_mConcave`,
  `Papers.arxiv_2507_07252.LemMConcaveAreQIsometries`.

## Source correspondence

Corresponds to `dilations.tex`:
* `\label{LemMConcaveAreQIsometries}`: `contraction_on_closure_range_of_mConcave` and
  `LemMConcaveAreQIsometries`.
* Dense-range Riesz representation helper (used in `\label{LemMConcaveAreQIsometries}`, and
  `\label{ThmDilationOf3ConcaveWithoutExpansivity}`):
  `codRestrictClosureRange`, `riesz_bounded_sesquilinear_of_dense_range`,
  `isSelfAdjoint_of_denseRange_inner_eq`, `nonpos_of_denseRange_inner_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_07252

open ContinuousLinearMap
open scoped ComplexOrder InnerProduct InnerProductSpace

section CodRestrictClosureRange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Restrict the codomain of a bounded operator `P : H →L[ℂ] H` to the closure of its range. -/
noncomputable def codRestrictClosureRange (P : H →L[ℂ] H) : H →L[ℂ] P.range.closure :=
  P.codRestrict P.range.closure.toSubmodule
    (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩)

/-- Definitional characterization of `codRestrictClosureRange`. -/
theorem codRestrictClosureRange_def (P : H →L[ℂ] H) :
    codRestrictClosureRange P =
      P.codRestrict P.range.closure.toSubmodule
        (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩) := by
  rw [codRestrictClosureRange]

/-- Coercion of `codRestrictClosureRange P x` to the ambient Hilbert space equals `P x`. -/
@[simp, grind =]
theorem coe_codRestrictClosureRange_apply (P : H →L[ℂ] H) (x : H) :
    (codRestrictClosureRange P x : H) = P x := by
  rw [codRestrictClosureRange]
  rfl

/-- Composing the subtype inclusion of `P.range.closure` with `codRestrictClosureRange P` recovers
`P`. -/
theorem subtypeL_comp_codRestrictClosureRange (P : H →L[ℂ] H) :
    P.range.closure.toSubmodule.subtypeL ∘L codRestrictClosureRange P = P := by
  rw [codRestrictClosureRange]
  rfl

/-- `codRestrictClosureRange P` has dense range in `P.range.closure`. -/
theorem denseRange_codRestrictClosureRange (P : H →L[ℂ] H) :
    DenseRange (codRestrictClosureRange P) := by
  rw [Metric.denseRange_iff]
  intro y r hr
  have hy : (y : H) ∈ closure (P.range : Set H) := y.2
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hy r hr
  obtain ⟨x, hx⟩ := hz
  refine ⟨x, ?_⟩
  simpa only [Subtype.dist_eq, coe_codRestrictClosureRange_apply, coe_coe, ← hx] using hdist

/-- The norm of `codRestrictClosureRange P x` in `P.range.closure` equals `‖P x‖`. -/
theorem norm_codRestrictClosureRange_apply (P : H →L[ℂ] H) (x : H) :
    ‖codRestrictClosureRange P x‖ = ‖P x‖ := by
  rw [codRestrictClosureRange]
  rfl

end CodRestrictClosureRange

section RieszRepresentation

/-- **Dense-range Riesz representation theorem for bounded sesquilinear forms.** Given a
dense-range operator `D : H →L[ℂ] H'` and `M : H →L[ℂ] H` satisfying
`‖⟪M f, g⟫_ℂ‖ ≤ C * ‖D f‖ * ‖D g‖` with `0 ≤ C`, there exists a unique `A : H' →L[ℂ] H'`
satisfying `⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ` for all `f, g : H`, and moreover `‖A‖ ≤ C`. -/
theorem riesz_bounded_sesquilinear_of_dense_range
    {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {D : H →L[ℂ] H'} (hD : DenseRange D) (M : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ f g : H, ‖⟪M f, g⟫_ℂ‖ ≤ C * ‖D f‖ * ‖D g‖) :
    ∃ A : H' →L[ℂ] H',
      (∀ f g : H, ⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ) ∧ ‖A‖ ≤ C ∧
        ∀ B : H' →L[ℂ] H', (∀ f g : H, ⟪B (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ) → B = A := by
  have h_g_bound (f g : H) : ‖(innerSL ℂ (M f)).toLinearMap g‖ ≤ (C * ‖D f‖) * ‖D g‖ := by
    change ‖⟪M f, g⟫_ℂ‖ ≤ (C * ‖D f‖) * ‖D g‖
    simpa only [mul_assoc] using hbdd f g
  let ψ₀ : H → StrongDual ℂ H' := fun f ↦ (innerSL ℂ (M f)).toLinearMap.extendOfNorm D.toLinearMap
  have hψ₀_apply (f g : H) : ψ₀ f (D g) = ⟪M f, g⟫_ℂ :=
    LinearMap.extendOfNorm_eq (e := D.toLinearMap) hD ⟨C * ‖D f‖, h_g_bound f⟩ g
  have hψ₀_norm (f : H) : ‖ψ₀ f‖ ≤ C * ‖D f‖ :=
    LinearMap.opNorm_extendOfNorm_le (e := D.toLinearMap) hD
      (mul_nonneg hC (norm_nonneg (D f))) (h_g_bound f)
  let Ffun : H → H' := fun f ↦ (InnerProductSpace.toDual ℂ H').symm (ψ₀ f)
  have hF_inner (f g : H) : ⟪Ffun f, D g⟫_ℂ = ⟪M f, g⟫_ℂ := by
    simp only [Ffun, InnerProductSpace.toDual_symm_apply, hψ₀_apply]
  have hF_add (f₁ f₂ : H) : Ffun (f₁ + f₂) = Ffun f₁ + Ffun f₂ := by
    refine ext_inner_right ℂ fun y ↦ ?_
    refine hD.induction (fun w hw ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
    obtain ⟨g, rfl⟩ := hw
    rw [inner_add_left, hF_inner, hF_inner, hF_inner, map_add, inner_add_left]
  have hF_smul (c : ℂ) (f : H) : Ffun (c • f) = c • Ffun f := by
    refine ext_inner_right ℂ fun y ↦ ?_
    refine hD.induction (fun w hw ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
    obtain ⟨g, rfl⟩ := hw
    rw [inner_smul_left, hF_inner, hF_inner, map_smul, inner_smul_left]
  let F : H →ₗ[ℂ] H' :=
    { toFun := Ffun
      map_add' := hF_add
      map_smul' := hF_smul }
  have hF_norm (f : H) : ‖F f‖ ≤ C * ‖D f‖ := by
    change ‖(InnerProductSpace.toDual ℂ H').symm (ψ₀ f)‖ ≤ C * ‖D f‖
    rw [LinearIsometryEquiv.norm_map]
    exact hψ₀_norm f
  let A : H' →L[ℂ] H' := F.extendOfNorm D.toLinearMap
  have hA_apply (f : H) : A (D f) = F f :=
    LinearMap.extendOfNorm_eq (e := D.toLinearMap) hD ⟨C, hF_norm⟩ f
  have hA_inner (f g : H) : ⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ := by
    rw [hA_apply]
    exact hF_inner f g
  have hA_norm : ‖A‖ ≤ C :=
    LinearMap.opNorm_extendOfNorm_le (e := D.toLinearMap) hD hC hF_norm
  refine ⟨A, hA_inner, hA_norm, fun B hB ↦ ?_⟩
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine hD.induction (fun w hw ↦ ?_) (isClosed_eq B.continuous A.continuous) x
  obtain ⟨f, rfl⟩ := hw
  refine ext_inner_right ℂ fun y ↦ ?_
  refine hD.induction (fun v hv ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
  obtain ⟨g, rfl⟩ := hv
  rw [hB f g, hA_inner f g]

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Self-adjointness transfers across a dense-range intertwining identity
`⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ`. -/
theorem isSelfAdjoint_of_denseRange_inner_eq
    {D : H →L[ℂ] H'} (hD : DenseRange D) {A : H' →L[ℂ] H'} {M : H →L[ℂ] H}
    (hinner : ∀ f g : H, ⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ)
    (hM : IsSelfAdjoint M) : IsSelfAdjoint A := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  refine hD.induction (fun u hu ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) x
  obtain ⟨f, rfl⟩ := hu
  refine hD.induction (fun v hv ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
  obtain ⟨g, rfl⟩ := hv
  have hMsym : ⟪M f, g⟫_ℂ = ⟪f, M g⟫_ℂ := isSelfAdjoint_iff_isSymmetric.mp hM f g
  change ⟪A (D f), D g⟫_ℂ = ⟪D f, A (D g)⟫_ℂ
  rw [hinner f g, hMsym, ← inner_conj_symm, ← hinner g f, inner_conj_symm]

/-- Loewner nonpositivity transfers across a dense-range intertwining identity
`⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ`. -/
theorem nonpos_of_denseRange_inner_eq
    {D : H →L[ℂ] H'} (hD : DenseRange D) {A : H' →L[ℂ] H'} {M : H →L[ℂ] H}
    (hinner : ∀ f g : H, ⟪A (D f), D g⟫_ℂ = ⟪M f, g⟫_ℂ)
    (hM : M ≤ 0) : A ≤ 0 := by
  have hnegM : (-M).IsPositive := by
    simpa only [le_def, zero_sub] using hM
  have hMsa : IsSelfAdjoint M := by
    simpa only [neg_neg] using hnegM.isSelfAdjoint.neg
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_of_denseRange_inner_eq hD hinner hMsa
  rw [le_def, zero_sub, isPositive_def']
  refine ⟨hAsa.neg, fun x ↦ ?_⟩
  simp only [reApplyInnerSelf_apply]
  refine hD.induction (fun u hu ↦ ?_) (isClosed_le continuous_const (by fun_prop)) x
  obtain ⟨f, rfl⟩ := hu
  have hM_re : 0 ≤ RCLike.re ⟪(-M) f, f⟫_ℂ := hnegM.re_inner_nonneg_left f
  simpa only [neg_apply, inner_neg_left, map_neg, hinner f f] using hM_re

end RieszRepresentation

section MConcaveQIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Contraction on `closure (range Δ^{1/2})` intertwining `Δ^{1/2}` and `Δ^{1/2} ∘ T` for an
$m$-concave operator `T` with `Δ := T.betaOp (m - 1)`. -/
theorem contraction_on_closure_range_of_mConcave
    {T : H →L[ℂ] H} {m : ℕ} (hm : T.IsMConcave m) :
    let Δ := T.betaOp (m - 1)
    let D := codRestrictClosureRange Δ.posSqrt
    ∃ T₁ : Δ.posSqrt.range.closure →L[ℂ] Δ.posSqrt.range.closure,
      (∀ f g : H, ⟪T₁ (D f), D g⟫_ℂ = ⟪Δ.posSqrt (T f), Δ.posSqrt g⟫_ℂ) ∧
        T₁ ∘L D = D ∘L T ∧ ‖T₁‖ ≤ 1 := by
  let Δ := T.betaOp (m - 1)
  let D := codRestrictClosureRange Δ.posSqrt
  have hΔ : 0 ≤ Δ := hm.betaOp_pred_nonneg
  have hconj : T† ∘L Δ ∘L T ≤ Δ := hm.betaOp_pred_conj_le
  have hnorm_le (h : H) : ‖Δ.posSqrt (T h)‖ ≤ ‖Δ.posSqrt h‖ := by
    have hsq : ‖Δ.posSqrt (T h)‖ ^ 2 ≤ ‖Δ.posSqrt h‖ ^ 2 := by
      rw [norm_posSqrt_apply_sq hΔ (T h), norm_posSqrt_apply_sq hΔ h]
      have hpos : 0 ≤ RCLike.re ⟪(Δ - T† ∘L Δ ∘L T) h, h⟫_ℂ :=
        (le_def.mp hconj).re_inner_nonneg_left h
      simp only [sub_apply, comp_apply, inner_sub_left, map_sub, adjoint_inner_left,
        sub_nonneg] at hpos
      exact hpos
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinner_Δ (f g : H) : ⟪(Δ ∘L T) f, g⟫_ℂ = ⟪Δ.posSqrt (T f), Δ.posSqrt g⟫_ℂ := by
    rw [comp_apply, ← posSqrt_posSqrt_apply hΔ (T f)]
    nth_rw 1 [← adjoint_posSqrt Δ]
    rw [adjoint_inner_left]
  have hbdd (f g : H) : ‖⟪(Δ ∘L T) f, g⟫_ℂ‖ ≤ 1 * ‖D f‖ * ‖D g‖ := by
    rw [hinner_Δ, one_mul, norm_codRestrictClosureRange_apply, norm_codRestrictClosureRange_apply]
    exact (norm_inner_le_norm (Δ.posSqrt (T f)) (Δ.posSqrt g)).trans
      (mul_le_mul_of_nonneg_right (hnorm_le f) (norm_nonneg _))
  obtain ⟨T₁, hT₁_inner, hT₁_norm, -⟩ :=
    riesz_bounded_sesquilinear_of_dense_range (denseRange_codRestrictClosureRange Δ.posSqrt)
      (Δ ∘L T) zero_le_one hbdd
  have hT₁_inner' (f g : H) : ⟪T₁ (D f), D g⟫_ℂ = ⟪Δ.posSqrt (T f), Δ.posSqrt g⟫_ℂ := by
    rw [hT₁_inner f g, hinner_Δ f g]
  have hcomm : T₁ ∘L D = D ∘L T := by
    refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
    have hker_eq : (Δ.posSqrt (T f) - (T₁ (D f) : H)) ∈ Δ.posSqrt.ker := by
      rw [LinearMap.mem_ker, coe_coe]
      refine ext_inner_right ℂ fun g ↦ ?_
      rw [inner_zero_left, map_sub, inner_sub_left]
      have hL : ⟪Δ.posSqrt (Δ.posSqrt (T f)), g⟫_ℂ = ⟪Δ.posSqrt (T f), Δ.posSqrt g⟫_ℂ := by
        nth_rw 1 [← adjoint_posSqrt Δ]
        rw [adjoint_inner_left]
      have hR : ⟪Δ.posSqrt (T₁ (D f) : H), g⟫_ℂ = ⟪Δ.posSqrt (T f), Δ.posSqrt g⟫_ℂ := by
        nth_rw 1 [← adjoint_posSqrt Δ]
        rw [adjoint_inner_left]
        change ⟪(T₁ (D f) : H), (D g : H)⟫_ℂ = _
        rw [← Submodule.coe_inner]
        exact hT₁_inner' f g
      rw [hL, hR, sub_self]
    have hcl : (Δ.posSqrt (T f) - (T₁ (D f) : H)) ∈ Δ.posSqrt.range.topologicalClosure :=
      Δ.posSqrt.range.topologicalClosure.sub_mem
        (Submodule.le_topologicalClosure _ ⟨T f, rfl⟩) (T₁ (D f)).2
    have hdisj : Δ.posSqrt.range.topologicalClosure ⊓ Δ.posSqrt.ker = ⊥ := by
      rw [topologicalClosure_range_posSqrt hΔ, ← ker_posSqrt hΔ]
      simpa only [inf_comm] using Δ.posSqrt.ker.orthogonal_disjoint.eq_bot
    have hbot : (Δ.posSqrt (T f) - (T₁ (D f) : H)) ∈ (⊥ : Submodule ℂ H) := by
      rw [← hdisj]
      exact ⟨hcl, hker_eq⟩
    rw [Submodule.mem_bot, sub_eq_zero] at hbot
    change (T₁ (D f) : H) = (D (T f) : H)
    rw [coe_codRestrictClosureRange_apply, hbot]
  exact ⟨T₁, hT₁_inner', hcomm, hT₁_norm⟩

/-- Every expansive $m$-concave operator on a complex Hilbert space admits a $Q$-isometry majorant
`Q ≥ T.betaOp (m - 1)`. -/
theorem LemMConcaveAreQIsometries {T : H →L[ℂ] H} {m : ℕ}
    (hexp : T.IsExpansive) (hm : T.IsMConcave m) :
    ∃ Q : H →L[ℂ] H, T.IsQIsometry Q ∧ T.betaOp (m - 1) ≤ Q := by
  let Δ := T.betaOp (m - 1)
  have hΔ : 0 ≤ Δ := hm.betaOp_pred_nonneg
  obtain ⟨T₁, -, hcomm, hT₁⟩ := contraction_on_closure_range_of_mConcave hm
  have hconj : T† ∘L Δ ∘L T ≤ Δ := by
    have hsa : IsSelfAdjoint (Δ - T† ∘L Δ ∘L T) := by
      have h1 : IsSelfAdjoint Δ := (isSelfAdjoint_betaOp T (m - 1))
      have h2 : IsSelfAdjoint (T† ∘L Δ ∘L T) := by
        rw [IsSelfAdjoint, ← mul_def, ← mul_def, star_mul, star_mul, star_eq_adjoint,
          star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, h1.adjoint_eq]
        simp only [mul_def, comp_assoc]
      exact h1.sub h2
    rw [le_def, isPositive_def']
    refine ⟨hsa, fun x ↦ ?_⟩
    have hnorm : ‖Δ.posSqrt (T x)‖ ≤ ‖Δ.posSqrt x‖ := by
      calc ‖Δ.posSqrt (T x)‖ = ‖codRestrictClosureRange Δ.posSqrt (T x)‖ :=
            (norm_codRestrictClosureRange_apply Δ.posSqrt (T x)).symm
        _ = ‖T₁ (codRestrictClosureRange Δ.posSqrt x)‖ := by
            rw [← comp_apply T₁, hcomm, comp_apply]
        _ ≤ ‖T₁‖ * ‖codRestrictClosureRange Δ.posSqrt x‖ := T₁.le_opNorm _
        _ ≤ 1 * ‖codRestrictClosureRange Δ.posSqrt x‖ :=
            mul_le_mul_of_nonneg_right hT₁ (norm_nonneg _)
        _ = ‖Δ.posSqrt x‖ := by rw [one_mul, norm_codRestrictClosureRange_apply]
    have hsq : ‖Δ.posSqrt (T x)‖ ^ 2 ≤ ‖Δ.posSqrt x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    rw [norm_posSqrt_apply_sq hΔ (T x), norm_posSqrt_apply_sq hΔ x] at hsq
    simpa only [reApplyInnerSelf_apply, sub_apply, comp_apply, inner_sub_left, map_sub,
      adjoint_inner_left, sub_nonneg] using hsq
  obtain ⟨Q, hQiso, hΔQ, -⟩ :=
    ContinuousLinearMap.exists_qIsometry_ge_of_expansive hexp.norm_le hΔ hconj
  exact ⟨Q, hQiso, hΔQ⟩

end MConcaveQIsometry

end Papers.arxiv_2507_07252
