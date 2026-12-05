module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.RelaxedSmoothness

import Mathlib.Algebra.Order.Chebyshev

/-!
# Objective Lower-Boundedness, Global $(L_0, L_1)$-Smoothness, and Normalized Consensus

Formalization of the objective/smoothness foundations, bounded gradient dissimilarity
composition, local quadratic descent, non-closure averaging counterexample, and vector-mean /
normalized-consensus inequalities from Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen,
*Decentralized Stochastic Nonconvex Optimization under the $(L_0,L_1)$-Smoothness*
(`arXiv:2509.08726`, `sample-sigconf.tex`).

## Main declarations

- **Objective & lower-boundedness**: `Papers.arxiv_2509_08726.globalObj`,
  `Papers.arxiv_2509_08726.globalObj_def`, `Papers.arxiv_2509_08726.globalObj_apply`,
  `Papers.arxiv_2509_08726.IsLowerBounded`, `Papers.arxiv_2509_08726.isLowerBounded_def`,
  `Papers.arxiv_2509_08726.isLowerBounded_iff`, `Papers.arxiv_2509_08726.objInf`,
  `Papers.arxiv_2509_08726.objInf_def`, `Papers.arxiv_2509_08726.objInf_le`,
  `Papers.arxiv_2509_08726.le_objInf`.
- **Bounded gradient dissimilarity**: `Papers.arxiv_2509_08726.HasBoundedGradDissimilarity`,
  `Papers.arxiv_2509_08726.hasBoundedGradDissimilarity_def`,
  `Papers.arxiv_2509_08726.hasBoundedGradDissimilarity_iff`,
  `Papers.arxiv_2509_08726.hasBoundedGradDissimilarity_zero_of_all_eq`.
- **Global smoothness, quadratic descent & counterexample**:
  `Papers.arxiv_2509_08726.hasGradientAt_globalObj`,
  `Papers.arxiv_2509_08726.gradient_globalObj`,
  `Papers.arxiv_2509_08726.prop_global_l0l1`, `Papers.arxiv_2509_08726.lem_sym_smooth`,
  `Papers.arxiv_2509_08726.lem_sym_smooth_of_le_div`,
  `Papers.arxiv_2509_08726.prop_example_l0l1_separation`.
- **Vector mean & normalized consensus helpers**:
  `Papers.arxiv_2509_08726.norm_sub_finiteMean_sq_add`,
  `Papers.arxiv_2509_08726.lem_vector_mean`,
  `Papers.arxiv_2509_08726.norm_sub_finiteMean_le`,
  `Papers.arxiv_2509_08726.finiteMean_norm_le_div_sqrt_card_piLp`,
  `Papers.arxiv_2509_08726.norm_finiteMean_le_piLp`,
  `Papers.arxiv_2509_08726.norm_finiteMean_sq_le_piLp`,
  `Papers.arxiv_2509_08726.normalizedVec`, `Papers.arxiv_2509_08726.normalizedVec_def`,
  `Papers.arxiv_2509_08726.normalizedVec_zero`,
  `Papers.arxiv_2509_08726.norm_normalizedVec_of_ne_zero`,
  `Papers.arxiv_2509_08726.norm_normalizedVec_le_one`,
  `Papers.arxiv_2509_08726.norm_smul_normalizedVec`,
  `Papers.arxiv_2509_08726.real_inner_self_normalizedVec`,
  `Papers.arxiv_2509_08726.lem_normalized_consensus_mul_le`,
  `Papers.arxiv_2509_08726.lem_inner_normalized_sub_ge`,
  `Papers.arxiv_2509_08726.lem_normalized_consensus_error`.

## Source correspondence

`sample-sigconf.tex`:
- `\label{asm:lower}` (lines 188--193): `globalObj`, `IsLowerBounded`, `objInf`, `objInf_le`,
  `le_objInf`.
- `\label{asm:heterogeneous}` (lines 212--218): `HasBoundedGradDissimilarity`,
  `hasBoundedGradDissimilarity_zero_of_all_eq`.
- `\label{prop:global-l0l1}` (lines 222--229, 880--893): `gradient_globalObj`, `prop_global_l0l1`.
- `\label{prop:example}` (lines 556--607): `prop_example_l0l1_separation`.
- `\label{lem:vector-mean}` (lines 822--828): `norm_sub_finiteMean_sq_add`, `lem_vector_mean`,
  `norm_sub_finiteMean_le`, `finiteMean_norm_le_div_sqrt_card_piLp`, `norm_finiteMean_le_piLp`,
  `norm_finiteMean_sq_le_piLp`.
- `\label{eq:consensus-error-1}` / Lemma B.5 (lines 830--854): `normalizedVec`,
  `lem_normalized_consensus_mul_le`, `lem_inner_normalized_sub_ge`,
  `lem_normalized_consensus_error`.
- `\label{lem:sym-smooth}` (lines 868--878): `lem_sym_smooth`, `lem_sym_smooth_of_le_div`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2509_08726

/-! ### Global objective and lower-boundedness -/

section Objective

/-- The global objective `x ↦ (1 / card ι) ∑ i, f i x` obtained by averaging the local
objectives `f i : E → ℝ` over a finite agent index type `ι`. -/
noncomputable def globalObj {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) : ℝ :=
  TauCeti.finiteMean ℝ (fun i ↦ f i x)

/-- Function-level definitional unfolding of `Optimization.DNSGD.globalObj`. -/
theorem globalObj_def {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) :
    globalObj f = fun x ↦ TauCeti.finiteMean ℝ (fun i ↦ f i x) := rfl

@[simp, grind =]
theorem globalObj_apply {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    globalObj f x = TauCeti.finiteMean ℝ (fun i ↦ f i x) := rfl

/-- Lower-boundedness of a real-valued objective `h : E → ℝ`: `Set.range h` is bounded below. -/
class IsLowerBounded {E : Type*} (h : E → ℝ) : Prop where
  /-- The range of `h` admits a finite lower bound. -/
  bddBelow : BddBelow (Set.range h)

/-- Definitional unfolding of `Optimization.DNSGD.IsLowerBounded`. -/
theorem isLowerBounded_def {E : Type*} (h : E → ℝ) :
    IsLowerBounded h = BddBelow (Set.range h) :=
  propext ⟨fun ⟨hb⟩ ↦ hb, fun hb ↦ ⟨hb⟩⟩

@[simp, grind =]
theorem isLowerBounded_iff {E : Type*} (h : E → ℝ) :
    IsLowerBounded h ↔ BddBelow (Set.range h) :=
  ⟨fun ⟨hb⟩ ↦ hb, fun hb ↦ ⟨hb⟩⟩

/-- Global infimum `inf_{x ∈ E} h x` of an objective `h : E → ℝ`. -/
noncomputable def objInf {E : Type*} (h : E → ℝ) : ℝ :=
  sInf (Set.range h)

/-- Definitional unfolding of `Optimization.DNSGD.objInf`. -/
theorem objInf_def {E : Type*} (h : E → ℝ) :
    objInf h = sInf (Set.range h) := rfl

/-- Every value `h x` of a lower-bounded objective dominates `objInf h`. -/
theorem objInf_le {E : Type*} (h : E → ℝ) [IsLowerBounded h] (x : E) :
    objInf h ≤ h x :=
  csInf_le IsLowerBounded.bddBelow ⟨x, rfl⟩

/-- Any uniform pointwise lower bound `∀ x, b ≤ h x` on a nonempty domain bounds `objInf h` from
below. -/
theorem le_objInf {E : Type*} [Nonempty E] {h : E → ℝ} {b : ℝ} (hb : ∀ x : E, b ≤ h x) :
    b ≤ objInf h :=
  le_csInf (Set.range_nonempty h) fun _ ⟨x, hx⟩ ↦ hx ▸ hb x

end Objective

/-! ### Bounded gradient dissimilarity -/

section BoundedGradDissimilarity

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Bounded gradient dissimilarity with parameter `ζ ≥ 0`: every local gradient `∇ (f i) x` lies
within distance `ζ` of the global gradient `∇ (globalObj f) x`. -/
class HasBoundedGradDissimilarity (f : ι → E → ℝ) (ζ : ℝ) : Prop where
  /-- The gradient dissimilarity bound `ζ` is nonnegative. -/
  nonneg : 0 ≤ ζ
  /-- Pointwise uniform bound `‖∇ (f i) x - ∇ (globalObj f) x‖ ≤ ζ`. -/
  norm_gradient_sub_le : ∀ (i : ι) (x : E), ‖gradient (f i) x - gradient (globalObj f) x‖ ≤ ζ

/-- Definitional unfolding of `Optimization.DNSGD.HasBoundedGradDissimilarity`. -/
theorem hasBoundedGradDissimilarity_def (f : ι → E → ℝ) (ζ : ℝ) :
    HasBoundedGradDissimilarity f ζ =
      (0 ≤ ζ ∧ ∀ (i : ι) (x : E), ‖gradient (f i) x - gradient (globalObj f) x‖ ≤ ζ) :=
  propext ⟨fun ⟨h0, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨h0, hle⟩⟩

@[simp, grind =]
theorem hasBoundedGradDissimilarity_iff (f : ι → E → ℝ) (ζ : ℝ) :
    HasBoundedGradDissimilarity f ζ ↔
      0 ≤ ζ ∧ ∀ (i : ι) (x : E), ‖gradient (f i) x - gradient (globalObj f) x‖ ≤ ζ :=
  ⟨fun ⟨h0, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨h0, hle⟩⟩

/-- Identical local objectives over a nonempty finite index set have zero gradient dissimilarity. -/
theorem hasBoundedGradDissimilarity_zero_of_all_eq [Nonempty ι] {f : ι → E → ℝ}
    (hall : ∀ i j x, f i x = f j x) : HasBoundedGradDissimilarity f 0 := by
  refine ⟨le_rfl, fun i x ↦ ?_⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have heq : globalObj f = f i := by
    ext y
    rw [globalObj_apply, TauCeti.finiteMean_eq_inv_smul_sum]
    calc (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, f j y
        = (Fintype.card ι : ℝ)⁻¹ • ∑ _j : ι, f i y := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ hall j i y
      _ = (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * f i y) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
      _ = f i y := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  rw [heq, sub_self, norm_zero]

end BoundedGradDissimilarity

/-! ### Global smoothness, local quadratic descent, and separation witness -/

section GlobalSmoothness

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The gradient of `globalObj f` at `x` equals the finite mean of the local gradients
`gradient (f i) x` whenever each `f i` is differentiable at `x`. -/
theorem hasGradientAt_globalObj {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    HasGradientAt (globalObj f) (TauCeti.finiteMean ℝ (fun i ↦ gradient (f i) x)) x := by
  rw [globalObj_def]
  exact Optimization.hasGradientAt_finiteMean hf

/-- Exact gradient formula for `globalObj f` whenever each local objective `f i` is
differentiable at `x`. -/
theorem gradient_globalObj {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    gradient (globalObj f) x = TauCeti.finiteMean ℝ (fun i ↦ gradient (f i) x) :=
  (hasGradientAt_globalObj hf).gradient

/-- **Global local `(L₀ + L₁ * ζ, L₁)`-smoothness:** if each local objective `f i` over a
nonempty finite index set is locally `(L₀, L₁)`-smooth and the family satisfies bounded gradient
dissimilarity with parameter `ζ`, then `globalObj f` is locally `(L₀ + L₁ * ζ, L₁)`-smooth. -/
theorem prop_global_l0l1 [Nonempty ι] {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [hζ : HasBoundedGradDissimilarity f ζ] :
    Optimization.IsLocalL0L1Smooth (L₀ + L₁ * ζ) L₁ (globalObj f) := by
  rw [globalObj_def]
  exact Optimization.isLocalL0L1Smooth_finiteMean hf fun i x ↦ by
    simpa only [← globalObj_def] using hζ.norm_gradient_sub_le i x

/-- **Local quadratic descent for the global objective:** under local `(L₀, L₁)`-smoothness of
each `f i` and bounded gradient dissimilarity `ζ`, for all `x, y` satisfying `L₁ * ‖y - x‖ ≤ 1`,
`globalObj f y` is bounded above by the local quadratic Taylor majorant anchored at `x` with
additive smoothness constant `L₀ + L₁ * ζ`. -/
theorem lem_sym_smooth [Nonempty ι] {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ] {x y : E} (hxy : L₁ * ‖y - x‖ ≤ 1) :
    globalObj f y ≤ globalObj f x + ⟪gradient (globalObj f) x, y - x⟫_ℝ +
      ((L₀ + L₁ * ζ + L₁ * ‖gradient (globalObj f) x‖) / 2) * ‖y - x‖ ^ 2 :=
  (prop_global_l0l1 hf).apply_le_add_inner_add_div_norm_sq hxy

/-- Quotient-radius variant of `Optimization.DNSGD.lem_sym_smooth` when `0 < L₁` and
`‖y - x‖ ≤ 1 / L₁`. -/
theorem lem_sym_smooth_of_le_div [Nonempty ι] {L₀ L₁ ζ : ℝ} {f : ι → E → ℝ}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ] (hL₁ : 0 < L₁) {x y : E} (hxy : ‖y - x‖ ≤ 1 / L₁) :
    globalObj f y ≤ globalObj f x + ⟪gradient (globalObj f) x, y - x⟫_ℝ +
      ((L₀ + L₁ * ζ + L₁ * ‖gradient (globalObj f) x‖) / 2) * ‖y - x‖ ^ 2 :=
  lem_sym_smooth hf ((le_div_iff₀' hL₁).1 hxy)

end GlobalSmoothness

/-- **Averaging counterexample for `(0, L₁)`-smoothness:** for every `L > 0`, the functions
`x ↦ exp (L * x)` and `x ↦ exp (-L * x)` are each locally `(0, L / log 2)`-smooth on `ℝ`, while
their mean `(f₀ + f₁) / 2` fails to be locally `(0, L / log 2)`-smooth. -/
theorem prop_example_l0l1_separation {L : ℝ} (hL : 0 < L) :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then Real.exp (L * x) else Real.exp (-L * x)
    let L₁ : ℝ := L / Real.log 2
    (∀ i, Optimization.IsLocalL0L1Smooth 0 L₁ (f i)) ∧
      ¬ Optimization.IsLocalL0L1Smooth 0 L₁ (globalObj f) := by
  intro f L₁
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa [f, L₁] using Optimization.isLocalL0L1Smooth_exp_mul hL
    · simpa [f, L₁] using Optimization.isLocalL0L1Smooth_exp_neg_mul hL
  · have hmean : globalObj f = fun x : ℝ ↦ (Real.exp (L * x) + Real.exp (-L * x)) / 2 := by
      ext x
      rw [globalObj_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fin.sum_univ_two]
      simp only [f, Fin.isValue, ↓reduceIte, one_ne_zero, Fintype.card_fin, Nat.cast_ofNat,
        smul_eq_mul]
      ring
    rw [hmean]
    exact Optimization.not_isLocalL0L1Smooth_cosh_mul hL

/-! ### Vector mean and normalized consensus helpers -/

section VectorMean

/-- **Centered Pythagoras identity on `PiLp 2`:** for any finite family `G` in `PiLp 2`,
`‖G - toLp 2 (fun _ ↦ finiteMean ℝ G)‖² + card ι * ‖finiteMean ℝ G‖² = ‖G‖²`. -/
theorem norm_sub_finiteMean_sq_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : PiLp 2 fun _ : ι ↦ E) :
    ‖G - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ G)‖ ^ 2 +
        (Fintype.card ι : ℝ) * ‖TauCeti.finiteMean ℝ G‖ ^ 2 = ‖G‖ ^ 2 := by
  set m : E := TauCeti.finiteMean ℝ G
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hsub : ∀ i : ι,
      ‖(G - WithLp.toLp 2 (fun _ ↦ m) : PiLp 2 fun _ : ι ↦ E).ofLp i‖ ^ 2 =
        ‖G.ofLp i‖ ^ 2 - 2 * ⟪G.ofLp i, m⟫_ℝ + ‖m‖ ^ 2 := fun i ↦ by
    change ‖(G - WithLp.toLp 2 (fun _ ↦ m) : PiLp 2 fun _ : ι ↦ E) i‖ ^ 2 =
      ‖G i‖ ^ 2 - 2 * ⟪G i, m⟫_ℝ + ‖m‖ ^ 2
    rw [PiLp.sub_apply, PiLp.toLp_apply, norm_sub_sq_real]
  simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← sum_inner, TauCeti.sum_eq_card_smul_finiteMean (R := ℝ) (G.ofLp)]
  change (∑ i : ι, ‖G.ofLp i‖ ^ 2 - 2 * ⟪(Fintype.card ι : ℝ) • m, m⟫_ℝ +
      ∑ _i : ι, ‖m‖ ^ 2) + (Fintype.card ι : ℝ) * ‖m‖ ^ 2 = ∑ i : ι, ‖G.ofLp i‖ ^ 2
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Centering a finite family `G` in `PiLp 2` around its mean does not increase its `L²` norm
squared: `‖G - toLp 2 (fun _ ↦ finiteMean ℝ G)‖² ≤ ‖G‖²`. -/
theorem lem_vector_mean {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : PiLp 2 fun _ : ι ↦ E) :
    ‖G - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ G)‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ‖TauCeti.finiteMean ℝ G‖ ^ 2 := by positivity
  linarith [norm_sub_finiteMean_sq_add G]

/-- Centering a finite family `G` in `PiLp 2` around its mean does not increase its `L²` norm:
`‖G - toLp 2 (fun _ ↦ finiteMean ℝ G)‖ ≤ ‖G‖`. -/
theorem norm_sub_finiteMean_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : PiLp 2 fun _ : ι ↦ E) :
    ‖G - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ G)‖ ≤ ‖G‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (lem_vector_mean G)

/-- AM–QM inequality on `PiLp 2`: for a nonempty finite family `X`, the mean of the coordinate
norms satisfies `finiteMean ℝ (fun i ↦ ‖X i‖) ≤ ‖X‖ / √(card ι)`. -/
theorem finiteMean_norm_le_div_sqrt_card_piLp {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] (X : PiLp 2 fun _ : ι ↦ E) :
    TauCeti.finiteMean ℝ (fun i ↦ ‖X i‖) ≤ ‖X‖ / Real.sqrt (Fintype.card ι) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.2 hcard_pos
  have hmean_nonneg : 0 ≤ TauCeti.finiteMean ℝ (fun i ↦ ‖X i‖) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hcard_pos.le) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  refine (sq_le_sq₀ hmean_nonneg (div_nonneg (norm_nonneg _) hsqrt_pos.le)).1 ?_
  rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, mul_pow, div_pow,
    Real.sq_sqrt hcard_pos.le, PiLp.norm_sq_eq_of_L2]
  have hcs : (∑ i : ι, ‖X i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖X i‖ ^ 2 := by
    simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i ↦ ‖X i‖)
  calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, ‖X i‖) ^ 2
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ((Fintype.card ι : ℝ) * ∑ i : ι, ‖X i‖ ^ 2) := by
        gcongr
    _ = (∑ i : ι, ‖X i‖ ^ 2) / (Fintype.card ι : ℝ) := by
        field_simp [hcard_pos.ne']

/-- For any nonempty finite family `X` in `PiLp 2`, the norm of the mean satisfies
`‖finiteMean ℝ X‖ ≤ ‖X‖ / √(card ι)`. -/
theorem norm_finiteMean_le_piLp {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (X : PiLp 2 fun _ : ι ↦ E) :
    ‖TauCeti.finiteMean ℝ X‖ ≤ ‖X‖ / Real.sqrt (Fintype.card ι) := by
  refine le_trans ?_ (finiteMean_norm_le_div_sqrt_card_piLp X)
  rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, norm_smul,
    smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Squared AM–QM bound for `TauCeti.finiteMean`: `‖finiteMean ℝ X‖² ≤ (card ι)⁻¹ * ‖X‖²`. -/
theorem norm_finiteMean_sq_le_piLp {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (X : PiLp 2 fun _ : ι ↦ E) :
    ‖TauCeti.finiteMean ℝ X‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ‖X‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [TauCeti.finiteMean_of_isEmpty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, zero_mul,
      le_refl]
  · have hcard_nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_finiteMean_le_piLp X)
    rw [div_pow, Real.sq_sqrt hcard_nonneg, div_eq_inv_mul] at hsq
    exact hsq

/-- Totalized unit normalization `v ↦ ‖v‖⁻¹ • v`, mapping `0` to `0`. -/
noncomputable def normalizedVec {E : Type*} [NormedAddCommGroup E] [SMul ℝ E] (v : E) : E :=
  (‖v‖⁻¹) • v

/-- Definitional unfolding of `Optimization.DNSGD.normalizedVec`. -/
theorem normalizedVec_def {E : Type*} [NormedAddCommGroup E] [SMul ℝ E] (v : E) :
    normalizedVec v = (‖v‖⁻¹) • v := rfl

@[simp]
theorem normalizedVec_zero {E : Type*} [NormedAddCommGroup E] [SMulZeroClass ℝ E] :
    normalizedVec (0 : E) = 0 := by
  rw [normalizedVec_def, smul_zero]

/-- Any nonzero vector `v` normalizes to unit norm `‖normalizedVec v‖ = 1`. -/
theorem norm_normalizedVec_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) :
    ‖normalizedVec v‖ = 1 := by
  rw [normalizedVec_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Every normalized vector has norm at most `1`. -/
theorem norm_normalizedVec_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖normalizedVec v‖ ≤ 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (norm_normalizedVec_of_ne_zero hv).le

@[simp]
theorem norm_smul_normalizedVec {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (v : E) :
    ‖v‖ • normalizedVec v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [normalizedVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

@[simp]
theorem real_inner_self_normalizedVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : ⟪v, normalizedVec v⟫_ℝ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [normalizedVec_def, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_mul]

/-- Unconditional scaled normalized-consensus bound: for any finite family `v : ι → E` in a real
normed space (including cases where some `v i = 0` or `finiteMean ℝ v = 0`),
`‖‖finiteMean ℝ v‖ • finiteMean ℝ (fun i ↦ normalizedVec (v i)) - finiteMean ℝ v‖` is at most
`finiteMean ℝ (fun i ↦ ‖finiteMean ℝ v - v i‖)`. -/
theorem lem_normalized_consensus_mul_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) :
    ‖‖TauCeti.finiteMean ℝ v‖ • TauCeti.finiteMean ℝ (fun i ↦ normalizedVec (v i)) -
        TauCeti.finiteMean ℝ v‖ ≤
      TauCeti.finiteMean ℝ (fun i ↦ ‖TauCeti.finiteMean ℝ v - v i‖) := by
  set vbar : E := TauCeti.finiteMean ℝ v
  have hlin : ‖vbar‖ • TauCeti.finiteMean ℝ (fun i ↦ normalizedVec (v i)) - vbar =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (‖vbar‖ • normalizedVec (v i) - v i) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_comm,
      ← TauCeti.finiteMean_eq_inv_smul_sum, ← TauCeti.finiteMean_eq_inv_smul_sum]
  have hterm : ∀ i : ι, ‖‖vbar‖ • normalizedVec (v i) - v i‖ ≤ ‖vbar - v i‖ := fun i ↦ by
    rcases eq_or_ne (v i) 0 with hvi | hvi
    · simp [hvi]
    · calc ‖‖vbar‖ • normalizedVec (v i) - v i‖
          = ‖(‖vbar‖ - ‖v i‖) • normalizedVec (v i)‖ := by
            rw [sub_smul, norm_smul_normalizedVec]
        _ = |‖vbar‖ - ‖v i‖| := by
            rw [norm_smul, Real.norm_eq_abs, norm_normalizedVec_of_ne_zero hvi, mul_one]
        _ ≤ ‖vbar - v i‖ := abs_norm_sub_norm_le vbar (v i)
  rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
    TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i))
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Unconditional inner-product lower bound for averaged normalized vectors: for any finite
family `v : ι → E` in a real inner product space,
`‖finiteMean ℝ v‖ - finiteMean ℝ (fun i ↦ ‖finiteMean ℝ v - v i‖)` is at most
`⟪finiteMean ℝ v, finiteMean ℝ (fun i ↦ normalizedVec (v i))⟫_ℝ`. -/
theorem lem_inner_normalized_sub_ge {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) :
    ‖TauCeti.finiteMean ℝ v‖ - TauCeti.finiteMean ℝ (fun i ↦ ‖TauCeti.finiteMean ℝ v - v i‖) ≤
      ⟪TauCeti.finiteMean ℝ v, TauCeti.finiteMean ℝ (fun i ↦ normalizedVec (v i))⟫_ℝ := by
  set vbar : E := TauCeti.finiteMean ℝ v
  set ubar : E := TauCeti.finiteMean ℝ (fun i ↦ normalizedVec (v i))
  rcases eq_or_ne vbar 0 with hv | hv
  · rw [hv, norm_zero, inner_zero_left, zero_sub]
    have hmean_nonneg : 0 ≤ TauCeti.finiteMean ℝ (fun i ↦ ‖(0 : E) - v i‖) := by
      rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    linarith
  · have h1 : ⟪normalizedVec vbar, vbar⟫_ℝ = ‖vbar‖ :=
      (real_inner_comm _ _).trans (real_inner_self_normalizedVec vbar)
    have h2 : ⟪normalizedVec vbar, ‖vbar‖ • ubar⟫_ℝ = ⟪vbar, ubar⟫_ℝ := by
      rw [normalizedVec_def, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_mul]
    have hinner_eq : ⟪normalizedVec vbar, vbar - ‖vbar‖ • ubar⟫_ℝ =
        ‖vbar‖ - ⟪vbar, ubar⟫_ℝ := by
      rw [inner_sub_right, h1, h2]
    have hcs : ⟪normalizedVec vbar, vbar - ‖vbar‖ • ubar⟫_ℝ ≤
        TauCeti.finiteMean ℝ (fun i ↦ ‖vbar - v i‖) := by
      calc ⟪normalizedVec vbar, vbar - ‖vbar‖ • ubar⟫_ℝ
          ≤ ‖normalizedVec vbar‖ * ‖vbar - ‖vbar‖ • ubar‖ := real_inner_le_norm _ _
        _ = ‖‖vbar‖ • ubar - vbar‖ := by
            rw [norm_normalizedVec_of_ne_zero hv, one_mul, norm_sub_rev]
        _ ≤ TauCeti.finiteMean ℝ (fun i ↦ ‖vbar - v i‖) :=
            lem_normalized_consensus_mul_le v
    linarith

/-- Normalized-consensus error bound: for any finite family `v : ι → E` whose mean
`vbar = finiteMean ℝ v` is nonzero,
`‖finiteMean ℝ (fun i ↦ normalizedVec (v i)) - normalizedVec vbar‖` is at most
`finiteMean ℝ (fun i ↦ ‖vbar - v i‖ / ‖vbar‖)`. -/
theorem lem_normalized_consensus_error {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) (hv : TauCeti.finiteMean ℝ v ≠ 0) :
    ‖TauCeti.finiteMean ℝ (fun i ↦ normalizedVec (v i)) -
        normalizedVec (TauCeti.finiteMean ℝ v)‖ ≤
      TauCeti.finiteMean ℝ (fun i ↦ ‖TauCeti.finiteMean ℝ v - v i‖ / ‖TauCeti.finiteMean ℝ v‖) := by
  set vbar : E := TauCeti.finiteMean ℝ v
  set ubar : E := TauCeti.finiteMean ℝ (fun i ↦ normalizedVec (v i))
  have hvnorm : ‖vbar‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hvec : ubar - normalizedVec vbar =
      (‖vbar‖⁻¹) • (‖vbar‖ • ubar - vbar) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hvnorm, one_smul, normalizedVec_def]
  have hrhs : ‖vbar‖⁻¹ * TauCeti.finiteMean ℝ (fun i ↦ ‖vbar - v i‖) =
      TauCeti.finiteMean ℝ (fun i ↦ ‖vbar - v i‖ / ‖vbar‖) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, mul_comm (‖vbar‖⁻¹), mul_assoc, Finset.mul_sum]
    simp_rw [div_eq_mul_inv, mul_comm (‖vbar‖⁻¹)]
  calc ‖ubar - normalizedVec vbar‖
      = ‖vbar‖⁻¹ * ‖‖vbar‖ • ubar - vbar‖ := by
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
    _ ≤ ‖vbar‖⁻¹ * TauCeti.finiteMean ℝ (fun i ↦ ‖vbar - v i‖) :=
        mul_le_mul_of_nonneg_left (lem_normalized_consensus_mul_le v)
          (inv_nonneg.2 (norm_nonneg _))
    _ = TauCeti.finiteMean ℝ (fun i ↦ ‖vbar - v i‖ / ‖vbar‖) := hrhs

end VectorMean

end Papers.arxiv_2509_08726
