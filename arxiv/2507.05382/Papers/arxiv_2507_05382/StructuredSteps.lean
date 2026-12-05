module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Marques Alves, J. E. Navarro Caballero, R. T. Marcavillaca, "An inexact inertial projective
splitting algorithm with strong convergence", arXiv:2507.05382 (v1),
https://arxiv.org/abs/2507.05382. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2507_05382/README.md.
-/

public import Papers.arxiv_2507_05382.Defs

/-!
# Forward-Backward and Tseng Projective Splitting Variants

Structured operator-splitting specializations of the inexact double-inertial projective splitting
framework from M. Marques Alves, J. E. Navarro Caballero, and R. T. Marcavillaca, *"An inexact
inertial projective splitting algorithm with strong convergence"* (`arXiv:2507.05382v1`):
- **Structured monotone inclusions**: `splitOp` ($T_i = F_i|_{D_i} + B_i$), Monteiro–Svaiter
  maximal monotonicity (`isMaximalMonotone_splitOp`), domain-restricted Lipschitz continuity
  (`IsLipschitzOnWithConst`), and extremal parameter aggregates (`maxParam`, `minParam`).
- **Forward-Backward projective splitting**: single-block operators (`fbStepSize`, `fbProxX`,
  `fbDualY`, `fbTolEps`), relative-error verification (`fbStep_spec`), pair-state iteration
  (`fbPSPair`, `fbPSSeq`, `fbXSeq`, `fbYSeq`, `fbEpsSeq`, `fbXLastSeq`, `fbYLastSeq`,
  `fbEpsLastSeq`), `IsInertialPSRun` realization (`fbPSSeq_isInertialPSRun`), finite-termination
  optimality (`mem_extendedSolSet_of_fb_stopping`), and stepsize interval / complexity constants
  (`fbStepSize_mem_Icc`, `inv_min_fbStepSize_eq`).
- **Tseng Forward-Backward-Forward projective splitting**: single-block operators (`tsengStepSize`,
  `tsengProxX`, `tsengDualY`), exact-enlargement relative-error verification (`tsengStep_spec`),
  pair-state iteration (`tsengPSPair`, `tsengPSSeq`, `tsengXSeq`, `tsengYSeq`, `tsengXLastSeq`,
  `tsengYLastSeq`), `IsInertialPSRun` realization (`tsengPSSeq_isInertialPSRun`),
  finite-termination optimality (`mem_extendedSolSet_of_tseng_stopping`), and stepsize interval /
  complexity constants (`tsengStepSize_mem_Icc`, `inv_min_tsengStepSize_eq`).

## Main declarations

`splitOp`, `mem_splitOp_iff`, `isSetMonotone_splitOp`, `isMaximalMonotone_splitOp`,
`IsLipschitzOnWithConst`, `IsLipschitzOnWithConst.lipschitzOnWith`,
`IsLipschitzOnWithConst.continuousOn`, `isLipschitzOnWithConst_of_isCocoerciveOn`,
`isMaximalMonotone_splitOp_of_isCocoerciveOn`,
`isMaximalMonotone_splitOp_of_isLipschitzOnWithConst`, `maxParam`, `minParam`, `le_maxParam`,
`le_maxParam_last`, `minParam_le`, `minParam_le_last`, `minParam_le_maxParam`, `minParam_pos`,
`maxParam_pos`, `fbStepSize`, `fbStepSize_pos`, `fbProxX`, `fbDualY`, `fbTolEps`, `fbStep_spec`,
`fbPSPair`, `fbPSSeq`, `snd_fbPSPair`, `inertialHat_fbPSSeq`, `inertialTilde_fbPSSeq`, `fbXSeq`,
`fbYSeq`, `fbEpsSeq`, `fbXLastSeq`, `fbYLastSeq`, `fbEpsLastSeq`, `fbPSSeq_succ`,
`fbPSSeq_isInertialPSRun`, `mem_extendedSolSet_of_fb_stopping`, `fbStepSize_mem_Icc`,
`inv_min_fbStepSize_eq`, `tsengStepSize`, `tsengStepSize_pos`, `tsengProxX`, `tsengDualY`,
`tsengStep_spec`, `tsengPSPair`, `tsengPSSeq`, `snd_tsengPSPair`, `inertialHat_tsengPSSeq`,
`inertialTilde_tsengPSSeq`, `tsengXSeq`, `tsengYSeq`, `tsengXLastSeq`, `tsengYLastSeq`,
`tsengPSSeq_succ`, `tsengPSSeq_isInertialPSRun`, `mem_extendedSolSet_of_tseng_stopping`,
`tsengStepSize_mem_Icc`, `inv_min_tsengStepSize_eq`.

## Source correspondence

Anchored to `ACM25_PS.tex` (`arXiv:2507.05382v1`):
- `\label{sec:FB-TFB}`, `\label{eq:def.Lb}`: `splitOp`, `mem_splitOp_iff`,
  `isSetMonotone_splitOp`, `isMaximalMonotone_splitOp`, `IsLipschitzOnWithConst`,
  `IsLipschitzOnWithConst.lipschitzOnWith`, `IsLipschitzOnWithConst.continuousOn`,
  `isLipschitzOnWithConst_of_isCocoerciveOn`, `isMaximalMonotone_splitOp_of_isCocoerciveOn`,
  `isMaximalMonotone_splitOp_of_isLipschitzOnWithConst`, `maxParam`, `minParam`, `le_maxParam`,
  `le_maxParam_last`, `minParam_le`, `minParam_le_last`, `minParam_le_maxParam`, `minParam_pos`,
  `maxParam_pos`.
- `\label{subsec:F-B}`, `\label{eq:def.up}`: `fbStepSize`, `fbStepSize_pos`, `fbProxX`, `fbDualY`,
  `fbTolEps`, `fbStep_spec`, `fbPSPair`, `fbPSSeq`, `snd_fbPSPair`, `inertialHat_fbPSSeq`,
  `inertialTilde_fbPSSeq`, `fbXSeq`, `fbYSeq`, `fbEpsSeq`, `fbXLastSeq`, `fbYLastSeq`,
  `fbEpsLastSeq`, `fbPSSeq_succ`, `fbPSSeq_isInertialPSRun`, `mem_extendedSolSet_of_fb_stopping`,
  `fbStepSize_mem_Icc`, `inv_min_fbStepSize_eq`.
- `\label{subsec:TF-B}`, `\label{eq:def.upb}`: `tsengStepSize`,
  `tsengStepSize_pos`, `tsengProxX`, `tsengDualY`, `tsengStep_spec`, `tsengPSPair`, `tsengPSSeq`,
  `snd_tsengPSPair`, `inertialHat_tsengPSSeq`, `inertialTilde_tsengPSSeq`, `tsengXSeq`, `tsengYSeq`,
  `tsengXLastSeq`, `tsengYLastSeq`, `tsengPSSeq_succ`, `tsengPSSeq_isInertialPSRun`,
  `mem_extendedSolSet_of_tseng_stopping`, `tsengStepSize_mem_Icc`, `inv_min_tsengStepSize_eq`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2507_05382

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### 1. Structured Inclusion Setup, Maximal Monotone Adapter, and Parameter Bounds -/

section StructuredSetup

section SplitOp
variable {E : Type*} [Add E]
/-- Domain-restricted operator splitting sum $T = F|_D + B$. -/
def splitOp (D : Set E) (F : E → E) (B : E → Set E) : E → Set E := opAdd (ofFunOn D F) B
theorem splitOp_def (D : Set E) (F : E → E) (B : E → Set E) :
    splitOp D F B = opAdd (ofFunOn D F) B := rfl
/-- Membership characterization for `Papers.arxiv_2507_05382.splitOp`. -/
@[simp, grind =] theorem mem_splitOp_iff {D : Set E} {F : E → E} {B : E → Set E} {x w : E} :
    w ∈ splitOp D F B x ↔ x ∈ D ∧ ∃ v ∈ B x, F x + v = w := by
  rw [splitOp_def, mem_opAdd_iff]; simp only [mem_ofFunOn_iff]; constructor
  · rintro ⟨_, ⟨hx, rfl⟩, v, hv, rfl⟩; exact ⟨hx, v, hv, rfl⟩
  · rintro ⟨hx, v, hv, rfl⟩; exact ⟨F x, ⟨hx, rfl⟩, v, hv, rfl⟩
end SplitOp

section LipschitzOnWithConst
variable {E : Type*} [SeminormedAddCommGroup E]
/-- Domain-restricted Lipschitz continuity with real constant $L$:
$\|F(x) - F(y)\| \le L \|x - y\|$ for all $x, y \in D$. -/
def IsLipschitzOnWithConst (D : Set E) (L : ℝ) (F : E → E) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖
theorem isLipschitzOnWithConst_def (D : Set E) (L : ℝ) (F : E → E) :
    IsLipschitzOnWithConst D L F ↔
      ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖ := Iff.rfl
@[simp, grind =] theorem isLipschitzOnWithConst_iff {D : Set E} {L : ℝ} {F : E → E} :
    IsLipschitzOnWithConst D L F ↔
      ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → ‖F x - F y‖ ≤ L * ‖x - y‖ := Iff.rfl
/-- Bridge from `IsLipschitzOnWithConst D L F` with $L \ge 0$ to `LipschitzOnWith`. -/
theorem IsLipschitzOnWithConst.lipschitzOnWith {D : Set E} {L : ℝ} {F : E → E}
    (hF : IsLipschitzOnWithConst D L F) (hL : 0 ≤ L) :
    LipschitzOnWith (Real.toNNReal L) F D := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]; exact hF hx hy
/-- Every `IsLipschitzOnWithConst D L F` map with $L \ge 0$ is continuous on $D$. -/
theorem IsLipschitzOnWithConst.continuousOn {D : Set E} {L : ℝ} {F : E → E}
    (hF : IsLipschitzOnWithConst D L F) (hL : 0 ≤ L) : ContinuousOn F D :=
  (hF.lipschitzOnWith hL).continuousOn
end LipschitzOnWithConst

section MonotoneAdapter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- `splitOp D F B` is set-monotone whenever `F` is monotone on `D` and `B` is set-monotone. -/
theorem isSetMonotone_splitOp {D : Set E} {F : E → E} {B : E → Set E}
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hB : IsSetMonotone B) :
    IsSetMonotone (splitOp D F B) := by
  rw [splitOp_def]; exact isSetMonotone_opAdd (isSetMonotone_ofFunOn_iff.mpr hF_mono) hB
/-- Every $L^{-1}$-cocoercive operator on $D$ with $L > 0$ satisfies `IsLipschitzOnWithConst`. -/
theorem isLipschitzOnWithConst_of_isCocoerciveOn {D : Set E} {L : ℝ} {F : E → E}
    (hL : 0 < L) (hF : IsCocoerciveOn D L⁻¹ F) : IsLipschitzOnWithConst D L F :=
  fun _ _ hx hy ↦ by simpa only [inv_inv] using hF.norm_sub_le (inv_pos.mpr hL) hx hy

section HilbertAdapter
variable [CompleteSpace E]
/-- Maximal monotonicity of `splitOp D F B` on a real Hilbert space when $B$ is maximally monotone
with $\mathrm{dom}(B) \subseteq C \subseteq D$, $C$ is closed, and $F$ is monotone and continuous
on $D$. -/
theorem isMaximalMonotone_splitOp {C D : Set E} {F : E → E} {B : E → Set E}
    (hB : IsMaximalMonotone B) (hC_closed : IsClosed C) (hdom : effectiveDomain B ⊆ C)
    (hCD : C ⊆ D) (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hF_cont : ContinuousOn F D) :
    IsMaximalMonotone (splitOp D F B) := by
  rw [splitOp_def]; exact hB.opAdd_ofFunOn_of_continuousOn hC_closed hCD hF_mono hF_cont hdom
/-- Maximal monotonicity of `splitOp D F B` when $F$ is $L^{-1}$-cocoercive on $D$ ($L > 0$). -/
theorem isMaximalMonotone_splitOp_of_isCocoerciveOn {C D : Set E} {L : ℝ} {F : E → E}
    {B : E → Set E} (hL : 0 < L) (hB : IsMaximalMonotone B) (hC_closed : IsClosed C)
    (hdom : effectiveDomain B ⊆ C) (hCD : C ⊆ D) (hF : IsCocoerciveOn D L⁻¹ F) :
    IsMaximalMonotone (splitOp D F B) :=
  isMaximalMonotone_splitOp hB hC_closed hdom hCD
    (hF.isMonotoneOperatorOn (inv_nonneg.mpr hL.le)) (hF.continuousOn (inv_pos.mpr hL))
/-- Maximal monotonicity of `splitOp D F B` when $F$ is monotone and $L$-Lipschitz on $D$. -/
theorem isMaximalMonotone_splitOp_of_isLipschitzOnWithConst {C D : Set E} {L : ℝ} {F : E → E}
    {B : E → Set E} (hL : 0 ≤ L) (hB : IsMaximalMonotone B) (hC_closed : IsClosed C)
    (hdom : effectiveDomain B ⊆ C) (hCD : C ⊆ D) (hF_mono : GameTheory.IsMonotoneOperatorOn D F)
    (hF_lip : IsLipschitzOnWithConst D L F) : IsMaximalMonotone (splitOp D F B) :=
  isMaximalMonotone_splitOp hB hC_closed hdom hCD hF_mono (hF_lip.continuousOn hL)
end HilbertAdapter
end MonotoneAdapter

section ExtremalParams
variable {n : ℕ}
/-- Maximum parameter $\overline{L} = \max\bigl(\{L_n\} \cup \{L_i \mid i \in \mathrm{Fin}(n - 1)\}
\bigr)$. -/
noncomputable def maxParam (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) : ℝ :=
  (insert Lₙ (Finset.univ.image L)).max' (Finset.insert_nonempty _ _)
theorem maxParam_def (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) :
    maxParam L Lₙ = (insert Lₙ (Finset.univ.image L)).max' (Finset.insert_nonempty _ _) := rfl
/-- Minimum parameter $\underline{L} = \min\bigl(\{L_n\} \cup \{L_i \mid i \in \mathrm{Fin}(n - 1)\}
\bigr)$. -/
noncomputable def minParam (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) : ℝ :=
  (insert Lₙ (Finset.univ.image L)).min' (Finset.insert_nonempty _ _)
theorem minParam_def (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) :
    minParam L Lₙ = (insert Lₙ (Finset.univ.image L)).min' (Finset.insert_nonempty _ _) := rfl
/-- Upper bound $L_i \le \overline{L}$ for every auxiliary block $i$. -/
theorem le_maxParam (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) (i : Fin (n - 1)) : L i ≤ maxParam L Lₙ :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ i)))
/-- Upper bound $L_n \le \overline{L}$ for the $n$-th block parameter. -/
theorem le_maxParam_last (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) : Lₙ ≤ maxParam L Lₙ :=
  Finset.le_max' _ _ (Finset.mem_insert_self Lₙ _)
/-- Lower bound $\underline{L} \le L_i$ for every auxiliary block $i$. -/
theorem minParam_le (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) (i : Fin (n - 1)) : minParam L Lₙ ≤ L i :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ i)))
/-- Lower bound $\underline{L} \le L_n$ for the $n$-th block parameter. -/
theorem minParam_le_last (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) : minParam L Lₙ ≤ Lₙ :=
  Finset.min'_le _ _ (Finset.mem_insert_self Lₙ _)
/-- Ordering $\underline{L} \le \overline{L}$ between `minParam` and `maxParam`. -/
theorem minParam_le_maxParam (L : Fin (n - 1) → ℝ) (Lₙ : ℝ) : minParam L Lₙ ≤ maxParam L Lₙ :=
  (minParam_le_last L Lₙ).trans (le_maxParam_last L Lₙ)
/-- Strict positivity $0 < \underline{L}$ when all block parameters $L_i$ and $L_n$ are positive. -/
theorem minParam_pos {L : Fin (n - 1) → ℝ} {Lₙ : ℝ} (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    0 < minParam L Lₙ := by
  rw [minParam_def, Finset.lt_min'_iff]; intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx_img
  · exact hLₙ
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx_img; exact hL i
/-- Strict positivity $0 < \overline{L}$ whenever $L_n > 0$. -/
theorem maxParam_pos {L : Fin (n - 1) → ℝ} {Lₙ : ℝ} (hLₙ : 0 < Lₙ) : 0 < maxParam L Lₙ :=
  hLₙ.trans_le (le_maxParam_last L Lₙ)

private lemma stepSize_ratio_mem_Icc {c : ℝ} (hc : 0 < c) {L : Fin (n - 1) → ℝ} {Lₙ : ℝ}
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    0 < c / maxParam L Lₙ ∧ c / maxParam L Lₙ ≤ c / minParam L Lₙ ∧
      (∀ i, c / L i ∈ Set.Icc (c / maxParam L Lₙ) (c / minParam L Lₙ)) ∧
      c / Lₙ ∈ Set.Icc (c / maxParam L Lₙ) (c / minParam L Lₙ) := by
  have hmin : 0 < minParam L Lₙ := minParam_pos hL hLₙ
  refine ⟨div_pos hc (maxParam_pos hLₙ),
    div_le_div_of_nonneg_left hc.le hmin (minParam_le_maxParam L Lₙ),
    fun i ↦ ⟨div_le_div_of_nonneg_left hc.le (hL i) (le_maxParam L Lₙ i),
      div_le_div_of_nonneg_left hc.le hmin (minParam_le L Lₙ i)⟩,
    ⟨div_le_div_of_nonneg_left hc.le hLₙ (le_maxParam_last L Lₙ),
      div_le_div_of_nonneg_left hc.le hmin (minParam_le_last L Lₙ)⟩⟩

private lemma inv_min_stepSize_ratio_eq {c : ℝ} (hc : 0 < c) {L : Fin (n - 1) → ℝ} {Lₙ : ℝ}
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    (min (c / maxParam L Lₙ) (1 / (c / minParam L Lₙ)))⁻¹ =
      max (maxParam L Lₙ / c) (c / minParam L Lₙ) := by
  have ha : 0 < c / maxParam L Lₙ := div_pos hc (maxParam_pos hLₙ)
  have hb : 0 < 1 / (c / minParam L Lₙ) := one_div_pos.mpr (div_pos hc (minParam_pos hL hLₙ))
  have hinv : (min (c / maxParam L Lₙ) (1 / (c / minParam L Lₙ)))⁻¹ =
      max (c / maxParam L Lₙ)⁻¹ (1 / (c / minParam L Lₙ))⁻¹ := by
    rcases le_total (c / maxParam L Lₙ) (1 / (c / minParam L Lₙ)) with hab | hba
    · rw [min_eq_left hab, max_eq_left (inv_anti₀ ha hab)]
    · rw [min_eq_right hba, max_eq_right (inv_anti₀ hb hba)]
  rw [hinv, inv_div, one_div, inv_inv]
end ExtremalParams

private lemma norm_sub_nearestPointProj_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (r : E) {x : E} (hx : x ∈ C) :
    ‖x - Metric.nearestPointProj C r‖ ≤ ‖r - x‖ ∧
      ‖x - Metric.nearestPointProj C r‖ ^ 2 ≤ ‖r - x‖ ^ 2 := by
  set zBar : E := Metric.nearestPointProj C r
  have hin : ⟪r - zBar, x - zBar⟫_ℝ ≤ 0 :=
    nearestPointProj_inner_le_zero hC_ne hC_closed hC_conv r hx
  have hexp : ‖r - x‖ ^ 2 = ‖r - zBar‖ ^ 2 - 2 * ⟪r - zBar, x - zBar⟫_ℝ + ‖x - zBar‖ ^ 2 := by
    rw [show r - x = (r - zBar) - (x - zBar) by abel, norm_sub_sq_real]
  have hsq : ‖x - zBar‖ ^ 2 ≤ ‖r - x‖ ^ 2 := by linarith [sq_nonneg ‖r - zBar‖]
  exact ⟨by nlinarith [norm_nonneg (x - zBar), norm_nonneg (r - x)], hsq⟩
end StructuredSetup

/-! ### 2. Forward-Backward Projective Splitting Variant -/

section ForwardBackward

section SingleBlockFB
/-- Constant Forward-Backward proximal stepsize $\lambda_i = 2 \sigma^2 / L_i$. -/
noncomputable def fbStepSize (σ L_i : ℝ) : ℝ := 2 * σ ^ 2 / L_i
theorem fbStepSize_def (σ L_i : ℝ) : fbStepSize σ L_i = 2 * σ ^ 2 / L_i := rfl
/-- Strict positivity of `fbStepSize σ L_i` for $\sigma > 0$ and $L_i > 0$. -/
theorem fbStepSize_pos {σ L_i : ℝ} (hσ : 0 < σ) (hL : 0 < L_i) : 0 < fbStepSize σ L_i := by
  rw [fbStepSize_def]; positivity
/-- Primal Forward-Backward subproblem update
$x = (\lambda B_i + I)^{-1}\bigl(r + \lambda \tilde{w} - \lambda F_i(P_{C_i}(r))\bigr)$. -/
noncomputable def fbProxX {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (C_i : Set E) (F_i : E → E) (B_i : E → Set E) (lam : ℝ) (r wTilde : E) : E :=
  resolvent B_i lam (r + lam • wTilde - lam • F_i (Metric.nearestPointProj C_i r))
theorem fbProxX_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (C_i : Set E) (F_i : E → E) (B_i : E → Set E) (lam : ℝ) (r wTilde : E) :
    fbProxX C_i F_i B_i lam r wTilde =
      resolvent B_i lam (r + lam • wTilde - lam • F_i (Metric.nearestPointProj C_i r)) := rfl
/-- Dual Forward-Backward subproblem update $y = \lambda^{-1}(r + \lambda \tilde{w} - x)$. -/
noncomputable def fbDualY {E : Type*} [AddCommGroup E] [Module ℝ E] (lam : ℝ)
    (r wTilde x : E) : E := lam⁻¹ • (r + lam • wTilde - x)
theorem fbDualY_def {E : Type*} [AddCommGroup E] [Module ℝ E] (lam : ℝ) (r wTilde x : E) :
    fbDualY lam r wTilde x = lam⁻¹ • (r + lam • wTilde - x) := rfl
/-- Forward-Backward enlargement tolerance $\varepsilon = L_i \|x - P_{C_i}(r)\|^2 / 4$. -/
noncomputable def fbTolEps {E : Type*} [SeminormedAddCommGroup E] (C_i : Set E) (L_i : ℝ)
    (r x : E) : ℝ := L_i * ‖x - Metric.nearestPointProj C_i r‖ ^ 2 / 4
theorem fbTolEps_def {E : Type*} [SeminormedAddCommGroup E] (C_i : Set E) (L_i : ℝ) (r x : E) :
    fbTolEps C_i L_i r x = L_i * ‖x - Metric.nearestPointProj C_i r‖ ^ 2 / 4 := rfl
/-- Single-block relative-error verification for the Forward-Backward step: with
$\lambda = 2 \sigma^2 / L_i$, $(x, y)$ and $\varepsilon$ satisfy
$y \in (F_i|_{D_i}^{[\varepsilon]} + B_i)(x) \subseteq (F_i|_{D_i} + B_i)^{[\varepsilon]}(x)$,
$\lambda y + x - (r + \lambda \tilde{w}) = 0$, $2 \lambda \varepsilon \le \sigma^2 \|r - x\|^2$,
and `IsInexactProxStep`. -/
theorem fbStep_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {σ L_i : ℝ} (hσ : 0 < σ) (hL : 0 < L_i) {C_i D_i : Set E} {F_i : E → E} {B_i : E → Set E}
    (hB : IsMaximalMonotone B_i) (hC_ne : C_i.Nonempty) (hC_closed : IsClosed C_i)
    (hC_conv : Convex ℝ C_i) (hdom : effectiveDomain B_i ⊆ C_i) (hCD : C_i ⊆ D_i)
    (hF : IsCocoerciveOn D_i L_i⁻¹ F_i) (r wTilde : E) :
    let lam := fbStepSize σ L_i
    let x := fbProxX C_i F_i B_i lam r wTilde
    let y := fbDualY lam r wTilde x
    let ε := fbTolEps C_i L_i r x
    y ∈ opAdd (enlargement ε (ofFunOn D_i F_i)) B_i x ∧
      opAdd (enlargement ε (ofFunOn D_i F_i)) B_i x ⊆ enlargement ε (splitOp D_i F_i B_i) x ∧
      proxErrorVec lam r wTilde x y = 0 ∧ 2 * lam * ε ≤ σ ^ 2 * ‖r - x‖ ^ 2 ∧
      IsInexactProxStep σ (splitOp D_i F_i B_i) r wTilde lam x y ε := by
  intro lam x y ε; have hlam : 0 < lam := fbStepSize_pos hσ hL
  set zBar : E := Metric.nearestPointProj C_i r
  have hunp : r ∈ Metric.unpSet C_i := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hzBar_D : zBar ∈ D_i := hCD (Metric.nearestPointProj_mem_of_mem_unpSet hunp)
  have hb_mem : y - F_i zBar ∈ B_i x := by
    have hres := hB.sub_resolvent_mem hlam (r + lam • wTilde - lam • F_i zBar)
    have heq : lam⁻¹ • (r + lam • wTilde - lam • F_i zBar - x) = y - F_i zBar := by
      dsimp only [y]; rw [fbDualY_def,
        show r + lam • wTilde - lam • F_i zBar - x = (r + lam • wTilde - x) - lam • F_i zBar by
          abel, smul_sub, inv_smul_smul₀ hlam.ne']
    rwa [← fbProxX_def C_i F_i B_i lam r wTilde, heq] at hres
  have hx_C : x ∈ C_i := hdom (mem_effectiveDomain_iff.mpr ⟨_, hb_mem⟩)
  have hF_enl : F_i zBar ∈ enlargement ε (ofFunOn D_i F_i) x := by
    dsimp only [ε]; rw [fbTolEps_def]
    exact mem_enlargement_ofFunOn_of_isCocoerciveOn hL hF hzBar_D x
  have hmem_add : y ∈ opAdd (enlargement ε (ofFunOn D_i F_i)) B_i x :=
    mem_opAdd_iff.mpr ⟨F_i zBar, hF_enl, y - F_i zBar, hb_mem, add_sub_cancel _ _⟩
  have hsub_enl : opAdd (enlargement ε (ofFunOn D_i F_i)) B_i x ⊆
      enlargement ε (splitOp D_i F_i B_i) x := fun w hw ↦ by
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_opAdd_iff.mp hw
    have hsum := opAdd_enlargement_subset (ofFunOn D_i F_i) B_i x
      (mem_opAdd_iff.mpr ⟨u₁, hu₁, u₂,
        subset_enlargement_of_isSetMonotone hB.isSetMonotone le_rfl hu₂, rfl⟩)
    rwa [add_zero, ← splitOp_def] at hsum
  have herr : proxErrorVec lam r wTilde x y = 0 := by
    rw [proxErrorVec_def]; dsimp only [y]; rw [fbDualY_def, smul_inv_smul₀ hlam.ne']; abel
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; rw [fbTolEps_def]; positivity
  have htol_le : 2 * lam * ε ≤ σ ^ 2 * ‖r - x‖ ^ 2 := by
    have hprod : 2 * lam * ε = σ ^ 2 * ‖x - zBar‖ ^ 2 := by
      dsimp only [lam, ε, zBar]; rw [fbStepSize_def, fbTolEps_def]; field_simp [hL.ne']; ring
    rw [hprod]; exact mul_le_mul_of_nonneg_left
      (norm_sub_nearestPointProj_le hC_ne hC_closed hC_conv r hx_C).2 (sq_nonneg σ)
  refine ⟨hmem_add, hsub_enl, herr, htol_le, isInexactProxStep_iff.mpr ⟨hlam, hε_nn,
    hsub_enl hmem_add, ?_⟩⟩
  rw [herr, norm_zero, zero_pow two_ne_zero, zero_add, mul_add]
  exact htol_le.trans (le_add_of_nonneg_right (by positivity))
end SingleBlockFB

section AlgorithmFB
variable {γ : ℝ} [Fact (0 < γ)] {n : ℕ}
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

section FBSeqDefs
variable (σ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
  (C : ∀ i, Set (H i)) (F : ∀ i, H i → H i) (B : ∀ i, H i → Set (H i)) (L : Fin (n - 1) → ℝ)
  (Cₙ : Set H₀) (Fₙ : H₀ → H₀) (Bₙ : H₀ → Set H₀) (Lₙ : ℝ) (α β : ℕ → ℝ)
  (p₀ : EnlargedSpace γ H₀ H)

/-- Pair-state sequence `(p^k, p^{k-1})` for the Forward-Backward inertial projective splitting
method, initialized at `(p₀, p₀)`. -/
noncomputable def fbPSPair : ℕ → EnlargedSpace γ H₀ H × EnlargedSpace γ H₀ H :=
  Nat.rec (p₀, p₀) fun k st ↦
    let pHat := st.1 + α k • (st.1 - st.2); let pTilde := pHat + β k • (pHat - p₀)
    let x := fun i ↦ fbProxX (C i) (F i) (B i) (fbStepSize σ (L i))
      (G i (primal pTilde)) (dual pTilde i)
    let y := fun i ↦ fbDualY (fbStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i) (x i)
    let ε := fun i ↦ fbTolEps (C i) (L i) (G i (primal pTilde)) (x i)
    let xₙ := fbProxX Cₙ Fₙ Bₙ (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
    let yₙ := fbDualY (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde)) xₙ
    let εₙ := fbTolEps Cₙ Lₙ (primal pTilde) xₙ
    (Metric.nearestPointProj
      (psCutHalfspace G x y xₙ yₙ ε εₙ ∩ haugazeauHalfspace p₀ st.1) p₀, st.1)
theorem fbPSPair_def : fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ = Nat.rec (p₀, p₀) fun k st ↦
    let pHat := st.1 + α k • (st.1 - st.2); let pTilde := pHat + β k • (pHat - p₀)
    let x := fun i ↦ fbProxX (C i) (F i) (B i) (fbStepSize σ (L i))
      (G i (primal pTilde)) (dual pTilde i)
    let y := fun i ↦ fbDualY (fbStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i) (x i)
    let ε := fun i ↦ fbTolEps (C i) (L i) (G i (primal pTilde)) (x i)
    let xₙ := fbProxX Cₙ Fₙ Bₙ (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
    let yₙ := fbDualY (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde)) xₙ
    let εₙ := fbTolEps Cₙ Lₙ (primal pTilde) xₙ
    (Metric.nearestPointProj
      (psCutHalfspace G x y xₙ yₙ ε εₙ ∩ haugazeauHalfspace p₀ st.1) p₀, st.1) := rfl
@[simp, grind =] theorem fbPSPair_zero : fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ 0 = (p₀, p₀) := rfl

/-- Primal-dual iterate sequence $p^k \in \boldsymbol{\mathcal{H}}_\gamma$ generated by the
Forward-Backward inertial projective splitting algorithm. -/
noncomputable def fbPSSeq (k : ℕ) : EnlargedSpace γ H₀ H :=
  (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1
theorem fbPSSeq_def (k : ℕ) : fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 := rfl
@[simp, grind =] theorem fbPSSeq_zero : fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ 0 = p₀ := rfl
/-- The second component of `fbPSPair ... k` equals `fbPSSeq ... (k - 1)` for all $k \ge 0$. -/
theorem snd_fbPSPair (k : ℕ) : (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2 =
    fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ (k - 1) := by cases k <;> rfl
/-- Agreement between `inertialHat α (fbPSSeq ...)` and the pair-state Polyak extrapolation. -/
theorem inertialHat_fbPSSeq (k : ℕ) :
    inertialHat α (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k =
      (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 +
        α k • ((fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 -
          (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2) := by
  rw [inertialHat_def, snd_fbPSPair]; rfl
/-- Agreement between `inertialTilde α β (fbPSSeq ...)` and the pair-state anchored extrapolation.
-/
theorem inertialTilde_fbPSSeq (k : ℕ) :
    inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k =
      ((fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 +
          α k • ((fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 -
            (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2)) +
        β k • (((fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 +
            α k • ((fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 -
              (fbPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2)) - p₀) := by
  rw [inertialTilde_def, inertialHat_fbPSSeq, fbPSSeq_zero]

/-- Auxiliary primal subproblem sequence $x_i^k \in \mathcal{H}_i$ ($1 \le i \le n - 1$) for the
Forward-Backward projective splitting algorithm. -/
noncomputable def fbXSeq (k : ℕ) (i : Fin (n - 1)) : H i :=
  let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  fbProxX (C i) (F i) (B i) (fbStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i)
theorem fbXSeq_def (k : ℕ) (i : Fin (n - 1)) : fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
    let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    fbProxX (C i) (F i) (B i) (fbStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i) := rfl
/-- Auxiliary dual subproblem sequence $y_i^k \in \mathcal{H}_i$ ($1 \le i \le n - 1$) for the
Forward-Backward projective splitting algorithm. -/
noncomputable def fbYSeq (k : ℕ) (i : Fin (n - 1)) : H i :=
  let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  fbDualY (fbStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i)
    (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
theorem fbYSeq_def (k : ℕ) (i : Fin (n - 1)) : fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
    let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    fbDualY (fbStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i)
      (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) := rfl
/-- Enlargement tolerance sequence $\varepsilon_i^k \ge 0$ ($1 \le i \le n - 1$) for the
Forward-Backward projective splitting algorithm. -/
noncomputable def fbEpsSeq (k : ℕ) (i : Fin (n - 1)) : ℝ :=
  let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  fbTolEps (C i) (L i) (G i (primal pTilde)) (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
theorem fbEpsSeq_def (k : ℕ) (i : Fin (n - 1)) : fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
    let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    fbTolEps (C i) (L i) (G i (primal pTilde)) (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) := rfl
/-- Last-block primal subproblem sequence $x_n^k \in \mathcal{H}_0$ for the Forward-Backward
projective splitting algorithm. -/
noncomputable def fbXLastSeq (k : ℕ) : H₀ :=
  let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  fbProxX Cₙ Fₙ Bₙ (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
theorem fbXLastSeq_def (k : ℕ) : fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    fbProxX Cₙ Fₙ Bₙ (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde)) := rfl
/-- Last-block dual subproblem sequence $y_n^k \in \mathcal{H}_0$ for the Forward-Backward
projective splitting algorithm. -/
noncomputable def fbYLastSeq (k : ℕ) : H₀ :=
  let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  fbDualY (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
    (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
theorem fbYLastSeq_def (k : ℕ) : fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    fbDualY (fbStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
      (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) := rfl
/-- Last-block enlargement tolerance sequence $\varepsilon_n^k \ge 0$ for the Forward-Backward
projective splitting algorithm. -/
noncomputable def fbEpsLastSeq (k : ℕ) : ℝ :=
  let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  fbTolEps Cₙ Lₙ (primal pTilde) (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
theorem fbEpsLastSeq_def (k : ℕ) : fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    let pTilde := inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    fbTolEps Cₙ Lₙ (primal pTilde) (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) := rfl

/-- Step recurrence $p^{k+1} = P_{H_k \cap W_k}(p^0)$ for `fbPSSeq`. -/
theorem fbPSSeq_succ (k : ℕ) :
    fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ (k + 1) =
      Metric.nearestPointProj
        (psCutHalfspace G (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) ∩
        haugazeauHalfspace p₀ (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) p₀ := by
  change _ = Metric.nearestPointProj
    (psCutHalfspace G (fun i ↦ fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
      (fun i ↦ fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
      (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
      (fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
      (fun i ↦ fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
      (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) ∩
    haugazeauHalfspace p₀ (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) p₀
  dsimp only [fbXSeq, fbYSeq, fbEpsSeq, fbXLastSeq, fbYLastSeq, fbEpsLastSeq]
  rw [inertialTilde_fbPSSeq]; rfl
end FBSeqDefs

/-- The Forward-Backward projective splitting sequences realize `IsInertialPSRun` with constant
block stepsizes $\lambda_i = 2 \sigma^2 / L_i$ and satisfy the refined Minkowski-sum enlargement
inclusion $y_i^k \in (F_i|_{D_i}^{[\varepsilon_i^k]} + B_i)(x_i^k)$ at every iteration $k \ge 0$. -/
theorem fbPSSeq_isInertialPSRun {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hCₙ_ne : Cₙ.Nonempty) (hCₙ_closed : IsClosed Cₙ)
    (hCₙ_conv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF : ∀ i, IsCocoerciveOn (D i) (L i)⁻¹ (F i)) (hFₙ : IsCocoerciveOn Dₙ Lₙ⁻¹ Fₙ)
    (p₀ : EnlargedSpace γ H₀ H) :
    IsInertialPSRun σ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
      (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) α β
      (fun _ i ↦ fbStepSize σ (L i)) (fun _ ↦ fbStepSize σ Lₙ)
      (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
      (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) (fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
      (fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) ∧
    ∀ k, (∀ i, fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i ∈
        opAdd (enlargement (fbEpsSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
          (ofFunOn (D i) (F i))) (B i) (fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)) ∧
      fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k ∈
        opAdd (enlargement (fbEpsLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (ofFunOn Dₙ Fₙ)) Bₙ (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) := by
  have hblk := fun k i ↦ fbStep_spec hσ₀ (hL i) (hB i) (hC_ne i) (hC_closed i) (hC_conv i)
    (hdom i) (hCD i) (hF i)
    (G i (primal (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))
    (dual (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k) i)
  have hlast := fun k ↦ fbStep_spec hσ₀ hLₙ hBₙ hCₙ_ne hCₙ_closed hCₙ_conv hdomₙ hCDₙ hFₙ
    (primal (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k))
    (dualLast G (dual (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))
  refine ⟨isInertialPSRun_iff.mpr ⟨hσ₀.le, hσ₁, hα, hβ, fun k i ↦ (hblk k i).2.2.2.2,
    fun k ↦ (hlast k).2.2.2.2, fun k ↦ ?_⟩, fun k ↦ ⟨fun i ↦ (hblk k i).1, (hlast k).1⟩⟩
  rw [fbPSSeq_zero]; exact fbPSSeq_succ σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k

/-- Finite-termination optimality for the Forward-Backward projective splitting algorithm when
$x_i^k = G_i x_n^k$ for all $1 \le i \le n - 1$ and $\sum_i G_i^* y_i^k + y_n^k = 0$. -/
theorem mem_extendedSolSet_of_fb_stopping {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ} (α β : ℕ → ℝ)
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hCₙ_ne : Cₙ.Nonempty) (hCₙ_closed : IsClosed Cₙ)
    (hCₙ_conv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF : ∀ i, IsCocoerciveOn (D i) (L i)⁻¹ (F i)) (hFₙ : IsCocoerciveOn Dₙ Lₙ⁻¹ Fₙ)
    (p₀ : EnlargedSpace γ H₀ H) {k : ℕ}
    (hx : ∀ i, fbXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
      G i (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k))
    (hy : (∑ i, (G i).adjoint (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)) +
      fbYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k = 0) :
    mkEnlarged (fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
        (fbYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) ∈
      extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) ∧
    fbXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k ∈
      compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) :=
  mem_extendedSolSet_of_stopping_criteria hσ₀.le hσ₁ G
    (fun i ↦ isMaximalMonotone_splitOp_of_isCocoerciveOn (hL i) (hB i) (hC_closed i) (hdom i)
      (hCD i) (hF i))
    (isMaximalMonotone_splitOp_of_isCocoerciveOn hLₙ hBₙ hCₙ_closed hdomₙ hCDₙ hFₙ)
    (fun i ↦ (fbStep_spec hσ₀ (hL i) (hB i) (hC_ne i) (hC_closed i) (hC_conv i) (hdom i) (hCD i)
      (hF i) (G i (primal (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))
      (dual (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k) i)).2.2.2.2)
    (fbStep_spec hσ₀ hLₙ hBₙ hCₙ_ne hCₙ_closed hCₙ_conv hdomₙ hCDₙ hFₙ
      (primal (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k))
      (dualLast G (dual (inertialTilde α β (fbPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))).2.2.2.2
    hx hy
end AlgorithmFB

section StepSizeBoundsFB
variable {n : ℕ}
/-- Interval bounds $\lambda_i \in [\underline{\lambda}, \overline{\lambda}]$ with
$\underline{\lambda} = 2 \sigma^2 / \overline{L}$ and
$\overline{\lambda} = 2 \sigma^2 / \underline{L}$ for `fbStepSize`. -/
theorem fbStepSize_mem_Icc {σ : ℝ} (hσ : 0 < σ) {L : Fin (n - 1) → ℝ} {Lₙ : ℝ}
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    0 < 2 * σ ^ 2 / maxParam L Lₙ ∧ 2 * σ ^ 2 / maxParam L Lₙ ≤ 2 * σ ^ 2 / minParam L Lₙ ∧
      (∀ i, fbStepSize σ (L i) ∈
        Set.Icc (2 * σ ^ 2 / maxParam L Lₙ) (2 * σ ^ 2 / minParam L Lₙ)) ∧
      fbStepSize σ Lₙ ∈ Set.Icc (2 * σ ^ 2 / maxParam L Lₙ) (2 * σ ^ 2 / minParam L Lₙ) := by
  simpa only [fbStepSize_def] using stepSize_ratio_mem_Icc (by positivity : 0 < 2 * σ ^ 2) hL hLₙ
/-- Complexity reciprocal identity
$\bigl(\min\{\underline{\lambda}, 1 / \overline{\lambda}\}\bigr)^{-1} =
\max\{\overline{L} / (2 \sigma^2),\, 2 \sigma^2 / \underline{L}\}$ for `fbStepSize`. -/
theorem inv_min_fbStepSize_eq {σ : ℝ} (hσ : 0 < σ) {L : Fin (n - 1) → ℝ} {Lₙ : ℝ}
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    (min (2 * σ ^ 2 / maxParam L Lₙ) (1 / (2 * σ ^ 2 / minParam L Lₙ)))⁻¹ =
      max (maxParam L Lₙ / (2 * σ ^ 2)) (2 * σ ^ 2 / minParam L Lₙ) :=
  inv_min_stepSize_ratio_eq (by positivity : 0 < 2 * σ ^ 2) hL hLₙ
end StepSizeBoundsFB

end ForwardBackward

/-! ### 3. Tseng Forward-Backward-Forward Projective Splitting Variant -/

section TsengFBF

section SingleBlockTseng
/-- Constant Tseng Forward-Backward-Forward proximal stepsize $\lambda_i = \sigma / L_i$. -/
noncomputable def tsengStepSize (σ L_i : ℝ) : ℝ := σ / L_i
theorem tsengStepSize_def (σ L_i : ℝ) : tsengStepSize σ L_i = σ / L_i := rfl
/-- Strict positivity of `tsengStepSize σ L_i` for $\sigma > 0$ and $L_i > 0$. -/
theorem tsengStepSize_pos {σ L_i : ℝ} (hσ : 0 < σ) (hL : 0 < L_i) : 0 < tsengStepSize σ L_i :=
  div_pos hσ hL
/-- Primal Tseng Forward-Backward-Forward subproblem update
$x = (\lambda B_i + I)^{-1}\bigl(r + \lambda \tilde{w} - \lambda F_i(P_{C_i}(r))\bigr)$. -/
noncomputable def tsengProxX {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (C_i : Set E) (F_i : E → E) (B_i : E → Set E) (lam : ℝ) (r wTilde : E) : E :=
  resolvent B_i lam (r + lam • wTilde - lam • F_i (Metric.nearestPointProj C_i r))
theorem tsengProxX_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (C_i : Set E) (F_i : E → E) (B_i : E → Set E) (lam : ℝ) (r wTilde : E) :
    tsengProxX C_i F_i B_i lam r wTilde =
      resolvent B_i lam (r + lam • wTilde - lam • F_i (Metric.nearestPointProj C_i r)) := rfl
/-- Dual Tseng Forward-Backward-Forward subproblem update
$y = \lambda^{-1}(r + \lambda \tilde{w} - x) + F_i(x) - F_i(P_{C_i}(r))$. -/
noncomputable def tsengDualY {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (C_i : Set E) (F_i : E → E) (lam : ℝ) (r wTilde x : E) : E :=
  lam⁻¹ • (r + lam • wTilde - x) + F_i x - F_i (Metric.nearestPointProj C_i r)
theorem tsengDualY_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (C_i : Set E) (F_i : E → E) (lam : ℝ) (r wTilde x : E) :
    tsengDualY C_i F_i lam r wTilde x =
      lam⁻¹ • (r + lam • wTilde - x) + F_i x - F_i (Metric.nearestPointProj C_i r) := rfl

/-- Single-block relative-error verification for the Tseng Forward-Backward-Forward step: with
$\lambda = \sigma / L_i$, the pair $(x, y)$ satisfies $y \in (F_i|_{D_i} + B_i)(x)$,
$\|\lambda y + x - (r + \lambda \tilde{w})\| \le \sigma \|r - x\|$, and `IsInexactProxStep` with
zero tolerance $\varepsilon = 0$. -/
theorem tsengStep_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {σ L_i : ℝ} (hσ : 0 < σ) (hL : 0 < L_i) {C_i D_i : Set E} {F_i : E → E} {B_i : E → Set E}
    (hB : IsMaximalMonotone B_i) (hC_ne : C_i.Nonempty) (hC_closed : IsClosed C_i)
    (hC_conv : Convex ℝ C_i) (hdom : effectiveDomain B_i ⊆ C_i) (hCD : C_i ⊆ D_i)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D_i F_i)
    (hF_lip : IsLipschitzOnWithConst D_i L_i F_i) (r wTilde : E) :
    let lam := tsengStepSize σ L_i
    let x := tsengProxX C_i F_i B_i lam r wTilde
    let y := tsengDualY C_i F_i lam r wTilde x
    y ∈ splitOp D_i F_i B_i x ∧ ‖proxErrorVec lam r wTilde x y‖ ≤ σ * ‖r - x‖ ∧
      IsInexactProxStep σ (splitOp D_i F_i B_i) r wTilde lam x y 0 := by
  intro lam x y; have hlam : 0 < lam := tsengStepSize_pos hσ hL
  set zBar : E := Metric.nearestPointProj C_i r
  have hunp : r ∈ Metric.unpSet C_i := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hzBar_D : zBar ∈ D_i := hCD (Metric.nearestPointProj_mem_of_mem_unpSet hunp)
  have hb_mem : lam⁻¹ • (r + lam • wTilde - x) - F_i zBar ∈ B_i x := by
    have hres := hB.sub_resolvent_mem hlam (r + lam • wTilde - lam • F_i zBar)
    have heq : lam⁻¹ • (r + lam • wTilde - lam • F_i zBar - x) =
        lam⁻¹ • (r + lam • wTilde - x) - F_i zBar := by
      rw [show r + lam • wTilde - lam • F_i zBar - x = (r + lam • wTilde - x) - lam • F_i zBar by
        abel, smul_sub, inv_smul_smul₀ hlam.ne']
    rwa [← tsengProxX_def C_i F_i B_i lam r wTilde, heq] at hres
  have hx_C : x ∈ C_i := hdom (mem_effectiveDomain_iff.mpr ⟨_, hb_mem⟩)
  have hx_D : x ∈ D_i := hCD hx_C
  have hy_mem : y ∈ splitOp D_i F_i B_i x :=
    mem_splitOp_iff.mpr ⟨hx_D, lam⁻¹ • (r + lam • wTilde - x) - F_i zBar, hb_mem, by
      dsimp only [y, zBar]; rw [tsengDualY_def]; abel⟩
  have herr_eq : proxErrorVec lam r wTilde x y = lam • (F_i x - F_i zBar) := by
    rw [proxErrorVec_def]; dsimp only [y, zBar]
    rw [tsengDualY_def, show lam⁻¹ • (r + lam • wTilde - x) + F_i x -
        F_i (Metric.nearestPointProj C_i r) =
      lam⁻¹ • (r + lam • wTilde - x) + (F_i x - F_i (Metric.nearestPointProj C_i r)) by abel,
      smul_add, smul_inv_smul₀ hlam.ne']
    abel
  have herr_le : ‖proxErrorVec lam r wTilde x y‖ ≤ σ * ‖r - x‖ := by
    rw [herr_eq, norm_smul, Real.norm_of_nonneg hlam.le]
    calc lam * ‖F_i x - F_i zBar‖
        ≤ lam * (L_i * ‖x - zBar‖) := mul_le_mul_of_nonneg_left (hF_lip hx_D hzBar_D) hlam.le
      _ = σ * ‖x - zBar‖ := by dsimp only [lam]; rw [tsengStepSize_def]; field_simp [hL.ne']
      _ ≤ σ * ‖r - x‖ := mul_le_mul_of_nonneg_left
          (norm_sub_nearestPointProj_le hC_ne hC_closed hC_conv r hx_C).1 hσ.le
  refine ⟨hy_mem, herr_le, isInexactProxStep_iff.mpr ⟨hlam, le_rfl,
    subset_enlargement_of_isSetMonotone (isSetMonotone_splitOp hF_mono hB.isSetMonotone) le_rfl
      hy_mem, ?_⟩⟩
  have hsq : ‖proxErrorVec lam r wTilde x y‖ ^ 2 ≤ σ ^ 2 * ‖r - x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) herr_le 2
  rw [mul_zero, add_zero, mul_add]; exact hsq.trans (le_add_of_nonneg_right (by positivity))
end SingleBlockTseng

section AlgorithmTseng
variable {γ : ℝ} [Fact (0 < γ)] {n : ℕ}
  {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {H : Fin (n - 1) → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)]

section TsengSeqDefs
variable (σ : ℝ) (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
  (C : ∀ i, Set (H i)) (F : ∀ i, H i → H i) (B : ∀ i, H i → Set (H i)) (L : Fin (n - 1) → ℝ)
  (Cₙ : Set H₀) (Fₙ : H₀ → H₀) (Bₙ : H₀ → Set H₀) (Lₙ : ℝ) (α β : ℕ → ℝ)
  (p₀ : EnlargedSpace γ H₀ H)

/-- Pair-state sequence `(p^k, p^{k-1})` for the Tseng Forward-Backward-Forward inertial
projective splitting method, initialized at `(p₀, p₀)`. -/
noncomputable def tsengPSPair : ℕ → EnlargedSpace γ H₀ H × EnlargedSpace γ H₀ H :=
  Nat.rec (p₀, p₀) fun k st ↦
    let pHat := st.1 + α k • (st.1 - st.2); let pTilde := pHat + β k • (pHat - p₀)
    let x := fun i ↦ tsengProxX (C i) (F i) (B i) (tsengStepSize σ (L i))
      (G i (primal pTilde)) (dual pTilde i)
    let y := fun i ↦ tsengDualY (C i) (F i) (tsengStepSize σ (L i))
      (G i (primal pTilde)) (dual pTilde i) (x i)
    let xₙ := tsengProxX Cₙ Fₙ Bₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
    let yₙ := tsengDualY Cₙ Fₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde)) xₙ
    (Metric.nearestPointProj (psCutHalfspace G x y xₙ yₙ 0 0 ∩ haugazeauHalfspace p₀ st.1) p₀, st.1)
theorem tsengPSPair_def : tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ = Nat.rec (p₀, p₀) fun k st ↦
    let pHat := st.1 + α k • (st.1 - st.2); let pTilde := pHat + β k • (pHat - p₀)
    let x := fun i ↦ tsengProxX (C i) (F i) (B i) (tsengStepSize σ (L i))
      (G i (primal pTilde)) (dual pTilde i)
    let y := fun i ↦ tsengDualY (C i) (F i) (tsengStepSize σ (L i))
      (G i (primal pTilde)) (dual pTilde i) (x i)
    let xₙ := tsengProxX Cₙ Fₙ Bₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
    let yₙ := tsengDualY Cₙ Fₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde)) xₙ
    (Metric.nearestPointProj
      (psCutHalfspace G x y xₙ yₙ 0 0 ∩ haugazeauHalfspace p₀ st.1) p₀, st.1) := rfl
@[simp, grind =] theorem tsengPSPair_zero :
    tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ 0 = (p₀, p₀) := rfl

/-- Primal-dual iterate sequence $p^k \in \boldsymbol{\mathcal{H}}_\gamma$ generated by the Tseng
Forward-Backward-Forward inertial projective splitting algorithm. -/
noncomputable def tsengPSSeq (k : ℕ) : EnlargedSpace γ H₀ H :=
  (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1
theorem tsengPSSeq_def (k : ℕ) : tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 := rfl
@[simp, grind =] theorem tsengPSSeq_zero : tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ 0 = p₀ := rfl
/-- The second component of `tsengPSPair ... k` equals `tsengPSSeq ... (k - 1)` for all $k \ge 0$.
-/
theorem snd_tsengPSPair (k : ℕ) : (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2 =
    tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ (k - 1) := by cases k <;> rfl
/-- Agreement between `inertialHat α (tsengPSSeq ...)` and the pair-state Polyak extrapolation. -/
theorem inertialHat_tsengPSSeq (k : ℕ) :
    inertialHat α (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k =
      (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 +
        α k • ((tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 -
          (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2) := by
  rw [inertialHat_def, snd_tsengPSPair]; rfl
/-- Agreement between `inertialTilde α β (tsengPSSeq ...)` and the pair-state anchored
extrapolation. -/
theorem inertialTilde_tsengPSSeq (k : ℕ) :
    inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k =
      ((tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 +
          α k • ((tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 -
            (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2)) +
        β k • (((tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 +
            α k • ((tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).1 -
              (tsengPSPair σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k).2)) - p₀) := by
  rw [inertialTilde_def, inertialHat_tsengPSSeq, tsengPSSeq_zero]

/-- Auxiliary primal subproblem sequence $x_i^k \in \mathcal{H}_i$ ($1 \le i \le n - 1$) for the
Tseng Forward-Backward-Forward projective splitting algorithm. -/
noncomputable def tsengXSeq (k : ℕ) (i : Fin (n - 1)) : H i :=
  let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  tsengProxX (C i) (F i) (B i) (tsengStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i)
theorem tsengXSeq_def (k : ℕ) (i : Fin (n - 1)) : tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
    let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    tsengProxX (C i) (F i) (B i) (tsengStepSize σ (L i)) (G i (primal pTilde))
      (dual pTilde i) := rfl
/-- Auxiliary dual subproblem sequence $y_i^k \in \mathcal{H}_i$ ($1 \le i \le n - 1$) for the
Tseng Forward-Backward-Forward projective splitting algorithm. -/
noncomputable def tsengYSeq (k : ℕ) (i : Fin (n - 1)) : H i :=
  let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  tsengDualY (C i) (F i) (tsengStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i)
    (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
theorem tsengYSeq_def (k : ℕ) (i : Fin (n - 1)) : tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
    let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    tsengDualY (C i) (F i) (tsengStepSize σ (L i)) (G i (primal pTilde)) (dual pTilde i)
      (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i) := rfl
/-- Last-block primal subproblem sequence $x_n^k \in \mathcal{H}_0$ for the Tseng
Forward-Backward-Forward projective splitting algorithm. -/
noncomputable def tsengXLastSeq (k : ℕ) : H₀ :=
  let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  tsengProxX Cₙ Fₙ Bₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
theorem tsengXLastSeq_def (k : ℕ) : tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    tsengProxX Cₙ Fₙ Bₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde)) := rfl
/-- Last-block dual subproblem sequence $y_n^k \in \mathcal{H}_0$ for the Tseng
Forward-Backward-Forward projective splitting algorithm. -/
noncomputable def tsengYLastSeq (k : ℕ) : H₀ :=
  let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
  tsengDualY Cₙ Fₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
    (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
theorem tsengYLastSeq_def (k : ℕ) : tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k =
    let pTilde := inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k
    tsengDualY Cₙ Fₙ (tsengStepSize σ Lₙ) (primal pTilde) (dualLast G (dual pTilde))
      (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) := rfl

/-- Step recurrence $p^{k+1} = P_{H_k \cap W_k}(p^0)$ for `tsengPSSeq`. -/
theorem tsengPSSeq_succ (k : ℕ) :
    tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ (k + 1) =
      Metric.nearestPointProj
        (psCutHalfspace G (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
          (tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) 0 0 ∩
        haugazeauHalfspace p₀ (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) p₀ := by
  change _ = Metric.nearestPointProj
    (psCutHalfspace G (fun i ↦ tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
      (fun i ↦ tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)
      (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
      (tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) 0 0 ∩
    haugazeauHalfspace p₀ (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)) p₀
  dsimp only [tsengXSeq, tsengYSeq, tsengXLastSeq, tsengYLastSeq]
  rw [inertialTilde_tsengPSSeq]; rfl
end TsengSeqDefs

/-- The Tseng Forward-Backward-Forward projective splitting sequences realize `IsInertialPSRun`
with constant block stepsizes $\lambda_i = \sigma / L_i$, zero tolerances $\varepsilon = 0$, and
exact graph membership $y_i^k \in (F_i|_{D_i} + B_i)(x_i^k)$ at every iteration $k \ge 0$. -/
theorem tsengPSSeq_isInertialPSRun {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ}
    {α β : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k)
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hCₙ_ne : Cₙ.Nonempty) (hCₙ_closed : IsClosed Cₙ)
    (hCₙ_conv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF_mono : ∀ i, GameTheory.IsMonotoneOperatorOn (D i) (F i))
    (hFₙ_mono : GameTheory.IsMonotoneOperatorOn Dₙ Fₙ)
    (hF_lip : ∀ i, IsLipschitzOnWithConst (D i) (L i) (F i))
    (hFₙ_lip : IsLipschitzOnWithConst Dₙ Lₙ Fₙ) (p₀ : EnlargedSpace γ H₀ H) :
    IsInertialPSRun σ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ)
      (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) α β
      (fun _ i ↦ tsengStepSize σ (L i)) (fun _ ↦ tsengStepSize σ Lₙ)
      (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
      (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) (tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀)
      0 0 ∧
    ∀ k, (∀ i, tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i ∈
        splitOp (D i) (F i) (B i) (tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)) ∧
      tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k ∈
        splitOp Dₙ Fₙ Bₙ (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) := by
  have hblk := fun k i ↦ tsengStep_spec hσ₀ (hL i) (hB i) (hC_ne i) (hC_closed i) (hC_conv i)
    (hdom i) (hCD i) (hF_mono i) (hF_lip i)
    (G i (primal (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))
    (dual (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k) i)
  have hlast := fun k ↦ tsengStep_spec hσ₀ hLₙ hBₙ hCₙ_ne hCₙ_closed hCₙ_conv hdomₙ hCDₙ
    hFₙ_mono hFₙ_lip
    (primal (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k))
    (dualLast G (dual (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))
  refine ⟨isInertialPSRun_iff.mpr ⟨hσ₀.le, hσ₁, hα, hβ, fun k i ↦ (hblk k i).2.2,
    fun k ↦ (hlast k).2.2, fun k ↦ ?_⟩, fun k ↦ ⟨fun i ↦ (hblk k i).1, (hlast k).1⟩⟩
  rw [tsengPSSeq_zero]; exact tsengPSSeq_succ σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k

/-- Finite-termination optimality for the Tseng Forward-Backward-Forward projective splitting
algorithm when $x_i^k = G_i x_n^k$ for all $1 \le i \le n - 1$ and
$\sum_i G_i^* y_i^k + y_n^k = 0$. -/
theorem mem_extendedSolSet_of_tseng_stopping {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (G : ∀ i : Fin (n - 1), H₀ →L[ℝ] H i)
    {C D : ∀ i, Set (H i)} {F : ∀ i, H i → H i} {B : ∀ i, H i → Set (H i)} {L : Fin (n - 1) → ℝ}
    {Cₙ Dₙ : Set H₀} {Fₙ : H₀ → H₀} {Bₙ : H₀ → Set H₀} {Lₙ : ℝ} (α β : ℕ → ℝ)
    (hB : ∀ i, IsMaximalMonotone (B i)) (hBₙ : IsMaximalMonotone Bₙ)
    (hC_ne : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hCₙ_ne : Cₙ.Nonempty) (hCₙ_closed : IsClosed Cₙ)
    (hCₙ_conv : Convex ℝ Cₙ) (hdom : ∀ i, effectiveDomain (B i) ⊆ C i)
    (hdomₙ : effectiveDomain Bₙ ⊆ Cₙ) (hCD : ∀ i, C i ⊆ D i) (hCDₙ : Cₙ ⊆ Dₙ)
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ)
    (hF_mono : ∀ i, GameTheory.IsMonotoneOperatorOn (D i) (F i))
    (hFₙ_mono : GameTheory.IsMonotoneOperatorOn Dₙ Fₙ)
    (hF_lip : ∀ i, IsLipschitzOnWithConst (D i) (L i) (F i))
    (hFₙ_lip : IsLipschitzOnWithConst Dₙ Lₙ Fₙ) (p₀ : EnlargedSpace γ H₀ H) {k : ℕ}
    (hx : ∀ i, tsengXSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i =
      G i (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k))
    (hy : (∑ i, (G i).adjoint (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k i)) +
      tsengYLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k = 0) :
    mkEnlarged (tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k)
        (tsengYSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k) ∈
      extendedSolSet γ G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) ∧
    tsengXLastSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀ k ∈
      compositeSolSet G (fun i ↦ splitOp (D i) (F i) (B i)) (splitOp Dₙ Fₙ Bₙ) :=
  mem_extendedSolSet_of_stopping_criteria hσ₀.le hσ₁ G
    (fun i ↦ isMaximalMonotone_splitOp_of_isLipschitzOnWithConst (hL i).le (hB i) (hC_closed i)
      (hdom i) (hCD i) (hF_mono i) (hF_lip i))
    (isMaximalMonotone_splitOp_of_isLipschitzOnWithConst hLₙ.le hBₙ hCₙ_closed hdomₙ hCDₙ
      hFₙ_mono hFₙ_lip)
    (fun i ↦ (tsengStep_spec hσ₀ (hL i) (hB i) (hC_ne i) (hC_closed i) (hC_conv i) (hdom i)
      (hCD i) (hF_mono i) (hF_lip i)
      (G i (primal (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))
      (dual (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k) i)).2.2)
    (tsengStep_spec hσ₀ hLₙ hBₙ hCₙ_ne hCₙ_closed hCₙ_conv hdomₙ hCDₙ hFₙ_mono hFₙ_lip
      (primal (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k))
      (dualLast G (dual (inertialTilde α β (tsengPSSeq σ G C F B L Cₙ Fₙ Bₙ Lₙ α β p₀) k)))).2.2
    hx hy
end AlgorithmTseng

section StepSizeBoundsTseng
variable {n : ℕ}
/-- Interval bounds $\lambda_i \in [\underline{\lambda}, \overline{\lambda}]$ with
$\underline{\lambda} = \sigma / \overline{L}$ and $\overline{\lambda} = \sigma / \underline{L}$
for `tsengStepSize`. -/
theorem tsengStepSize_mem_Icc {σ : ℝ} (hσ : 0 < σ) {L : Fin (n - 1) → ℝ} {Lₙ : ℝ}
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    0 < σ / maxParam L Lₙ ∧ σ / maxParam L Lₙ ≤ σ / minParam L Lₙ ∧
      (∀ i, tsengStepSize σ (L i) ∈
        Set.Icc (σ / maxParam L Lₙ) (σ / minParam L Lₙ)) ∧
      tsengStepSize σ Lₙ ∈ Set.Icc (σ / maxParam L Lₙ) (σ / minParam L Lₙ) := by
  simpa only [tsengStepSize_def] using stepSize_ratio_mem_Icc hσ hL hLₙ
/-- Complexity reciprocal identity
$\bigl(\min\{\underline{\lambda}, 1 / \overline{\lambda}\}\bigr)^{-1} =
\max\{\overline{L} / \sigma,\, \sigma / \underline{L}\}$ for `tsengStepSize`. -/
theorem inv_min_tsengStepSize_eq {σ : ℝ} (hσ : 0 < σ) {L : Fin (n - 1) → ℝ} {Lₙ : ℝ}
    (hL : ∀ i, 0 < L i) (hLₙ : 0 < Lₙ) :
    (min (σ / maxParam L Lₙ) (1 / (σ / minParam L Lₙ)))⁻¹ =
      max (maxParam L Lₙ / σ) (σ / minParam L Lₙ) :=
  inv_min_stepSize_ratio_eq hσ hL hLₙ
end StepSizeBoundsTseng

end TsengFBF

end Papers.arxiv_2507_05382
