module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, "Classification of Lipschitz derivatives in terms
of semicontinuity and the Baire limit functions", arXiv:2509.20849 (v1),
https://arxiv.org/abs/2509.20849v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2509_20849.BaireLimit
public import Papers.arxiv_2509_20849.Defs

import Papers.arxiv_2509_20849.BhmvLemma

/-!
# Characterization of Lipschitz Maps on Convex Sets and Baire Limit Identities

This module formalizes the second half of Section 6 ("Characterization of Lipschitz functions on a
convex subset of a normed space") and the main theorem of Section 7 ("Baire limit functions of
Lipschitz derivatives") of Maslyuchenko and Wójcicki, *Classification of Lipschitz derivatives in
terms of semicontinuity and the Baire limit functions* (`arXiv:2509.20849v1`).

Given points $a, b$ in a convex subset $D$ of a real normed space $X$, we define the affine segment
map $T : [0, 1] \to D$ by $T(u) = a + u (b - a)$ (`Papers.arxiv_2509_20849.convexSegmentMap`)
and prove the chain-rule upper bound $\mathrm{lip}(f \circ T)(u_0) \le \|b - a\| \,
\mathrm{lip}\, f(T(u_0))$ for maps $f : D \to Y$ into any extended pseudometric space $Y$, together
with a strict-inequality example on $\mathbb{R}^2$. Combining this estimate with the unit-interval
Lipschitz criterion from `Papers.arxiv_2509_20849.BhmvLemma`, we prove that $f : D \to Y$ into a
pseudometric space is $\gamma$-Lipschitz if and only if $\mathrm{lip}\, f(x) \le \gamma$ for all
$x \in D$, deduce the supremum-norm identity $\|f\|_{\mathrm{lip}} = \|\mathrm{lip}\, f\|_\infty$
both in `ℝ≥0∞` and in `lp (fun _ : D ↦ ℝ) ∞`, and clarify the pointed-space remark for
$\mathrm{Lip}_a(D, Y)$.

Finally, for any locally convex subset $D \subseteq X$ (`Convex.IsLocallyConvexSet D`) and any map
$f : D \to Y$ into a pseudometric space, we establish the Baire limit identities
$(\mathrm{lip}\, f)^\vee = (\mathrm{Lip}\, f)^\vee = \mathbb{L}\mathrm{ip}\, f$, together with
`EReal`-valued, convex-domain, open-domain, and whole-space specializations and non-degenerate
witnesses.

## Main declarations

- `Papers.arxiv_2509_20849.convexSegmentMap`,
  `Papers.arxiv_2509_20849.dist_convexSegmentMap`,
  `Papers.arxiv_2509_20849.lipschitzWith_convexSegmentMap`: the affine segment map
  $T(u) = a + u(b - a)$ into a convex subset $D$ and its distance identity
  $\|T(u) - T(u_0)\| = |u - u_0| \, \|b - a\|$.
- `Papers.arxiv_2509_20849.bigLipRadius_comp_convexSegmentMap_le`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_convexSegmentMap_le`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_val_convexSegmentMap_le`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_affineSegment_le`,
  `Papers.arxiv_2509_20849.exists_strict_littleLipschitzDeriv_comp_convexSegmentMap`: the
  affine-segment chain-rule inequality for `Papers.arxiv_2509_20849.littleLipschitzDeriv` and a
  strict-inequality witness on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2509_20849.lipschitzWith_iff_forall_littleLipschitzDeriv_le`,
  `Papers.arxiv_2509_20849.lipschitzOnWith_iff_forall_littleLipschitzDeriv_domRestrict_le`,
  `Papers.arxiv_2509_20849.lipschitzConst_le_iff_forall_littleLipschitzDeriv_le`: characterization
  of $\gamma$-Lipschitz maps on convex subsets via
  `Papers.arxiv_2509_20849.littleLipschitzDeriv`.
- `Papers.arxiv_2509_20849.lipschitzConst_eq_iSup_littleLipschitzDeriv`,
  `Papers.arxiv_2509_20849.littleLipschitzDerivLp`,
  `Papers.arxiv_2509_20849.norm_littleLipschitzDerivLp`,
  `Papers.arxiv_2509_20849.forall_littleLipschitzDeriv_eq_zero_iff_eq_zero`,
  `Papers.arxiv_2509_20849.littleLipschitzDerivLp_eq_zero_iff`,
  `Papers.arxiv_2509_20849.exists_pointed_lipschitz_ne_eq_littleLipschitzDerivLp`: global
  Lipschitz constant as the supremum of `Papers.arxiv_2509_20849.littleLipschitzDeriv`, norm
  preservation into `lp (fun _ : D ↦ ℝ) ∞`, trivial kernel on pointed Lipschitz maps, and a
  counterexample to injectivity on $\mathrm{Lip}_a(D, Y)$.
- `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_localLipschitzConstant_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_ereal_littleLipschitzDeriv_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_ereal_localLipschitzConstant_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_of_convex`,
  `Papers.arxiv_2509_20849.upperBaire_localLipschitzConstant_eq_localLipschitzDeriv_of_convex`,
  `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_of_isOpen`,
  `Papers.arxiv_2509_20849.upperBaire_localLipschitzConstant_eq_localLipschitzDeriv_of_isOpen`,
  `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_normed`: upper
  Baire limit identities $(\mathrm{lip}\, f)^\vee = (\mathrm{Lip}\, f)^\vee =
  \mathbb{L}\mathrm{ip}\, f$ on locally convex, convex, and open subsets of real normed spaces.
- `Papers.arxiv_2509_20849.exists_locallyConvex_nonOpen_nonConvex_upperBaire_witness`,
  `Papers.arxiv_2509_20849.exists_strict_littleLipschitzDeriv_lt_upperBaire_witness`:
  non-degenerate intended-domain witnesses on $[0, 1) \cup (2, 3]$ and $\mathbb{R}$.

## Source correspondence

- Paper: `arXiv:2509.20849v1`, Section 6 (lines 937--1079) and Section 7 (lines 1153--1187).
- `\label{eq:norm_of_linear_difference}` (line 970):
  `Papers.arxiv_2509_20849.dist_convexSegmentMap`.
- `\label{lem:lip_linear_composition}` and `\label{eq:linear_chain_rule}` (lines 940--1022):
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_convexSegmentMap_le`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_val_convexSegmentMap_le`,
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_affineSegment_le`, and strict-inequality
  remark (lines 957--965)
  `Papers.arxiv_2509_20849.exists_strict_littleLipschitzDeriv_comp_convexSegmentMap`.
- `\label{thm:littleLipLeqGamma}` (lines 1024--1050):
  `Papers.arxiv_2509_20849.lipschitzWith_iff_forall_littleLipschitzDeriv_le`,
  `Papers.arxiv_2509_20849.lipschitzConst_le_iff_forall_littleLipschitzDeriv_le`.
- Corollary 6.5 and pointed-space remark (lines 1051--1079):
  `Papers.arxiv_2509_20849.lipschitzConst_eq_iSup_littleLipschitzDeriv`,
  `Papers.arxiv_2509_20849.littleLipschitzDerivLp`,
  `Papers.arxiv_2509_20849.norm_littleLipschitzDerivLp`,
  `Papers.arxiv_2509_20849.littleLipschitzDerivLp_eq_zero_iff`,
  `Papers.arxiv_2509_20849.exists_pointed_lipschitz_ne_eq_littleLipschitzDerivLp`.
- Section 7 main theorem (lines 1156--1187) and abstract corollaries (lines 209--211):
  `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_localLipschitzConstant_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_ereal_littleLipschitzDeriv_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_ereal_localLipschitzConstant_eq_localLipschitzDeriv`,
  `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_of_convex`,
  `Papers.arxiv_2509_20849.upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_of_isOpen`.

## Formalization Notes

- In `arXiv:2509.20849v1`, Section 6, lines 958--960 write $f \colon \mathbb{R} \to \mathbb{R}$
  defined as $f(x, y) = y$, $(x, y) \in \mathbb{R}$ for the strict-inequality example after
  `\label{lem:lip_linear_composition}`, where the domain $\mathbb{R}^2$ is intended; formalized on
  `EuclideanSpace ℝ (Fin 2)` in
  `Papers.arxiv_2509_20849.exists_strict_littleLipschitzDeriv_comp_convexSegmentMap`.
- In `arXiv:2509.20849v1`, Section 6, line 1035 applies `\label{lem:lip_linear_composition}` (stated
  for $f \colon X \to \mathbb{R}$) to $f \colon D \to Y$ with metric codomain $Y$. Formalizing the
  affine-segment estimate directly for $f \colon D \to Y$ into any extended pseudometric space in
  `Papers.arxiv_2509_20849.littleLipschitzDeriv_comp_convexSegmentMap_le` supplies the needed
  generality.
- In `arXiv:2509.20849v1`, Section 6, lines 1074--1078 conclude from
  $\|f\|_{\mathrm{lip}} = \|\mathrm{lip}\, f\|_\infty$ that $\mathrm{lip}$ is an isometric injection
  of the pointed Lipschitz space $\mathrm{Lip}_a(D, Y)$ (printed with $a \in X$ rather than
  $a \in D$) into $B(D, \mathbb{R})$. Because $\mathrm{lip}(-f) = \mathrm{lip}\, f$, the nonlinear
  map $\mathrm{lip}$ is norm-preserving (`Papers.arxiv_2509_20849.norm_littleLipschitzDerivLp`)
  with trivial kernel (`Papers.arxiv_2509_20849.littleLipschitzDerivLp_eq_zero_iff`), rather than
  injective or distance-preserving when $D$ has more than one point and $Y$ is nontrivial; see
  `Papers.arxiv_2509_20849.exists_pointed_lipschitz_ne_eq_littleLipschitzDerivLp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_20849

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

/-! ### Affine segment map on convex subsets -/

section ConvexSegment

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- For points `a, b` in a convex subset `D` of a real seminormed space, the affine segment map
`T : Set.Icc (0 : ℝ) 1 → D` defined by `T(u) = a + u • (b - a)`. -/
def convexSegmentMap {D : Set X} (hD : Convex ℝ D) (a b : D) (u : Icc (0 : ℝ) 1) : D :=
  ⟨a.1 + u.1 • (b.1 - a.1), hD.add_smul_sub_mem a.2 b.2 u.2⟩

/-- Definitional formula for `Papers.arxiv_2509_20849.convexSegmentMap`. -/
theorem convexSegmentMap_def {D : Set X} (hD : Convex ℝ D) (a b : D) (u : Icc (0 : ℝ) 1) :
    convexSegmentMap hD a b u = ⟨a.1 + u.1 • (b.1 - a.1), hD.add_smul_sub_mem a.2 b.2 u.2⟩ :=
  (rfl)

@[simp, grind =]
theorem convexSegmentMap_coe {D : Set X} (hD : Convex ℝ D) (a b : D) (u : Icc (0 : ℝ) 1) :
    (convexSegmentMap hD a b u : X) = a.1 + u.1 • (b.1 - a.1) :=
  (rfl)

@[simp, grind =]
theorem convexSegmentMap_zero {D : Set X} (hD : Convex ℝ D) (a b : D) :
    convexSegmentMap hD a b 0 = a := by ext; simp

@[simp, grind =]
theorem convexSegmentMap_one {D : Set X} (hD : Convex ℝ D) (a b : D) :
    convexSegmentMap hD a b 1 = b := by ext; simp

@[simp, grind =]
theorem convexSegmentMap_self {D : Set X} (hD : Convex ℝ D) (a : D) (u : Icc (0 : ℝ) 1) :
    convexSegmentMap hD a a u = a := by ext; simp

/-- Distance identity along `Papers.arxiv_2509_20849.convexSegmentMap`:
`dist (T u) (T u₀) = |u - u₀| * ‖b - a‖`. -/
theorem dist_convexSegmentMap {D : Set X} (hD : Convex ℝ D) (a b : D) (u u₀ : Icc (0 : ℝ) 1) :
    dist (convexSegmentMap hD a b u) (convexSegmentMap hD a b u₀) =
      |u.1 - u₀.1| * ‖b.1 - a.1‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, convexSegmentMap_coe, convexSegmentMap_coe]
  have hsub : a.1 + u.1 • (b.1 - a.1) - (a.1 + u₀.1 • (b.1 - a.1)) =
      (u.1 - u₀.1) • (b.1 - a.1) := by
    rw [sub_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs]

/-- `Papers.arxiv_2509_20849.convexSegmentMap hD a b` is `‖b.1 - a.1‖₊`-Lipschitz. -/
theorem lipschitzWith_convexSegmentMap {D : Set X} (hD : Convex ℝ D) (a b : D) :
    LipschitzWith ‖b.1 - a.1‖₊ (convexSegmentMap hD a b) := by
  refine LipschitzWith.of_dist_le_mul fun u u₀ ↦ ?_
  rw [dist_convexSegmentMap, Subtype.dist_eq, Real.dist_eq, coe_nnNorm, mul_comm]

end ConvexSegment

/-! ### Affine-segment chain-rule inequality for `littleLipschitzDeriv` -/

section AffineChainRule

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoEMetricSpace Y]

private lemma tendsto_mul_nhdsGT_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (fun r : ℝ ↦ L * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa only [mul_zero, id_eq] using
      ((tendsto_const_nhds (x := L)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hL hr

private lemma map_mul_nhdsGT_zero {L : ℝ} (hL : 0 < L) :
    Filter.map (fun r : ℝ ↦ L * r) (𝓝[>] 0) = 𝓝[>] 0 := by
  refine le_antisymm (tendsto_mul_nhdsGT_zero hL) ?_
  calc
    𝓝[>] (0 : ℝ)
      = Filter.map (fun ρ : ℝ ↦ L * (L⁻¹ * ρ)) (𝓝[>] 0) := by
          have hfun : (fun ρ : ℝ ↦ L * (L⁻¹ * ρ)) = id := by
            ext ρ; exact mul_inv_cancel_left₀ hL.ne' ρ
          rw [hfun, Filter.map_id]
    _ = Filter.map (fun r : ℝ ↦ L * r) (Filter.map (fun ρ : ℝ ↦ L⁻¹ * ρ) (𝓝[>] 0)) :=
          Filter.map_map.symm
    _ ≤ Filter.map (fun r : ℝ ↦ L * r) (𝓝[>] 0) :=
          Filter.map_mono (tendsto_mul_nhdsGT_zero (inv_pos.2 hL))

/-- Open-ball radius estimate along `Papers.arxiv_2509_20849.convexSegmentMap`: for any radius
`r : ℝ`, `bigLipRadius (f ∘ T) r u₀ ≤ ‖b - a‖ₑ * bigLipRadius f (‖b - a‖ * r) (T u₀)`. -/
theorem bigLipRadius_comp_convexSegmentMap_le
    {D : Set X} (hD : Convex ℝ D) (f : D → Y) (a b : D) (r : ℝ) (u₀ : Icc (0 : ℝ) 1) :
    bigLipRadius (f ∘ convexSegmentMap hD a b) r u₀ ≤
      ‖b.1 - a.1‖ₑ * bigLipRadius f (‖b.1 - a.1‖ * r) (convexSegmentMap hD a b u₀) := by
  by_cases hr : r ≤ 0
  · rw [bigLipRadius_of_nonpos hr]; exact zero_le
  have hr_pos : 0 < r := not_le.1 hr
  by_cases hba : b = a
  · subst hba
    have hconst : f ∘ convexSegmentMap hD b b = fun _ ↦ f b := by ext u; simp
    rw [hconst, bigLipRadius_const]; exact zero_le
  have hba_val : b.1 - a.1 ≠ 0 := sub_ne_zero.2 fun h ↦ hba (Subtype.ext h)
  have hL_pos : 0 < ‖b.1 - a.1‖ := norm_pos_iff.2 hba_val
  have hc0 : ‖b.1 - a.1‖ₑ ≠ 0 := eNorm_ne_zero.2 hba_val
  have hctop : ‖b.1 - a.1‖ₑ ≠ ⊤ := eNorm_ne_top
  rw [bigLipRadius_def, bigLipRadius_def, ENNReal.mul_iSup]
  refine iSup₂_le fun u hu ↦ ?_
  have hu_lt : |u.1 - u₀.1| < r := by
    simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.1 hu
  have hv_ball :
      convexSegmentMap hD a b u ∈
        Metric.ball (convexSegmentMap hD a b u₀) (‖b.1 - a.1‖ * r) := by
    rw [Metric.mem_ball, dist_convexSegmentMap, mul_comm]
    exact mul_lt_mul_of_pos_left hu_lt hL_pos
  refine le_iSup_of_le (convexSegmentMap hD a b u) ?_
  rw [ENNReal.mul_iSup]
  refine le_iSup_of_le hv_ball ?_
  have hrad : ENNReal.ofReal (‖b.1 - a.1‖ * r) = ‖b.1 - a.1‖ₑ * ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul hL_pos.le, ofReal_norm]
  rw [Function.comp_apply, Function.comp_apply, hrad, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ hc0 hctop]

/-- Chain-rule upper bound for `Papers.arxiv_2509_20849.littleLipschitzDeriv` along
`Papers.arxiv_2509_20849.convexSegmentMap`: for a convex subset `D ⊆ X`, a map `f : D → Y` into
an extended pseudometric space, `a, b : D`, and `u₀ ∈ [0, 1]`,
`lip (f ∘ T) u₀ ≤ ‖b - a‖ₑ * lip f (T u₀)`. -/
theorem littleLipschitzDeriv_comp_convexSegmentMap_le
    {D : Set X} (hD : Convex ℝ D) (f : D → Y) (a b : D) (u₀ : Icc (0 : ℝ) 1) :
    littleLipschitzDeriv (f ∘ convexSegmentMap hD a b) u₀ ≤
      ‖b.1 - a.1‖ₑ * littleLipschitzDeriv f (convexSegmentMap hD a b u₀) := by
  by_cases hba : b = a
  · subst hba
    have hconst : f ∘ convexSegmentMap hD b b = fun _ ↦ f b := by ext u; simp
    rw [hconst, littleLipschitzDeriv_const]; exact zero_le
  have hba_val : b.1 - a.1 ≠ 0 := sub_ne_zero.2 fun h ↦ hba (Subtype.ext h)
  have hL_pos : 0 < ‖b.1 - a.1‖ := norm_pos_iff.2 hba_val
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rw [littleLipschitzDeriv_def, littleLipschitzDeriv_def]
  refine (liminf_le_liminf (Eventually.of_forall fun r ↦
    bigLipRadius_comp_convexSegmentMap_le hD f a b r u₀)).trans_eq ?_
  rw [ENNReal.liminf_const_mul_of_ne_top eNorm_ne_top]
  congr 1
  exact (Filter.liminf_comp (fun ρ ↦ bigLipRadius f ρ (convexSegmentMap hD a b u₀))
    (fun r ↦ ‖b.1 - a.1‖ * r) (𝓝[>] 0)).trans (by rw [map_mul_nhdsGT_zero hL_pos])

/-- Affine-segment chain-rule upper bound for an ambient map `f : X → Y` restricted along a convex
subset `A ⊆ X`: for `T = Papers.arxiv_2509_20849.convexSegmentMap hA a b`,
`lip (fun u ↦ f (T u)) u₀ ≤ ‖b - a‖ₑ * lip f (T u₀)`. -/
theorem littleLipschitzDeriv_comp_val_convexSegmentMap_le
    {A : Set X} (hA : Convex ℝ A) (f : X → Y) (a b : A) (u₀ : Icc (0 : ℝ) 1) :
    littleLipschitzDeriv (fun u : Icc (0 : ℝ) 1 ↦ f (convexSegmentMap hA a b u)) u₀ ≤
      ‖b.1 - a.1‖ₑ * littleLipschitzDeriv f (convexSegmentMap hA a b u₀) :=
  (littleLipschitzDeriv_comp_convexSegmentMap_le hA (f ∘ Subtype.val) a b u₀).trans
    (mul_le_mul_right (littleLipschitzDeriv_comp_subtype_le f A _) _)

/-- Whole-space affine-segment chain-rule upper bound: for `f : X → Y`, `a, b : X`, and
`g(u) = f(a + u • (b - a))` on `Set.Icc (0 : ℝ) 1`,
`lip g u₀ ≤ ‖b - a‖ₑ * lip f (a + u₀ • (b - a))`. -/
theorem littleLipschitzDeriv_comp_affineSegment_le
    (f : X → Y) (a b : X) (u₀ : Icc (0 : ℝ) 1) :
    littleLipschitzDeriv (fun u : Icc (0 : ℝ) 1 ↦ f (a + u.1 • (b - a))) u₀ ≤
      ‖b - a‖ₑ * littleLipschitzDeriv f (a + u₀.1 • (b - a)) :=
  littleLipschitzDeriv_comp_val_convexSegmentMap_le convex_univ f ⟨a, trivial⟩ ⟨b, trivial⟩ u₀

end AffineChainRule

/-! ### Strict-inequality witness for the affine-segment chain rule on `ℝ²` -/

section StrictChainRuleWitness

private lemma bigLipRadius_proj_snd_euclideanSpace {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    bigLipRadius (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) r x = 1 := by
  refine le_antisymm ?_ ?_
  · rw [bigLipRadius_def]
    refine iSup₂_le fun u hu ↦ ?_
    have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
    have hcoord : |u 1 - x 1| ≤ dist u x := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      simpa using PiLp.norm_apply_le (u - x) (1 : Fin 2)
    have hlt : |u 1 - x 1| ≤ r := hcoord.trans (Metric.mem_ball.1 hu).le
    rw [edist_dist, Real.dist_eq]
    exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hlt) _).trans_eq
      (ENNReal.div_self hr0 ENNReal.ofReal_ne_top)
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    by_cases hb0 : b ≤ 0
    · simp [nonpos_iff_eq_zero.1 hb0]
    have hb_pos : 0 < b := not_le.1 hb0
    have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
    have hb_real_lt : b.toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hb
    have hb_real_pos : 0 < b.toReal := ENNReal.toReal_pos hb_pos.ne' hb_ne_top
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    let u : EuclideanSpace ℝ (Fin 2) := x + (b.toReal * r) • e₁
    have hbr_pos : 0 < b.toReal * r := mul_pos hb_real_pos hr
    have hdist : dist u x = b.toReal * r := by
      rw [dist_eq_norm, show u - x = (b.toReal * r) • e₁ by simp [u], norm_smul,
        Real.norm_of_nonneg hbr_pos.le, he₁_norm, mul_one]
    have hu_ball : u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, hdist]
      exact mul_lt_of_lt_one_left hr hb_real_lt
    have hdiff : |u 1 - x 1| = b.toReal * r := by
      have hval : u 1 - x 1 = b.toReal * r := by
        simp [u, e₁]
      rw [hval, abs_of_pos hbr_pos]
    rw [bigLipRadius_def]
    refine le_iSup₂_of_le u hu_ball ?_
    rw [edist_dist, Real.dist_eq, hdiff, ENNReal.ofReal_mul hb_real_pos.le,
      ENNReal.ofReal_toReal hb_ne_top,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top]

private lemma littleLipschitzDeriv_proj_snd_euclideanSpace (x : EuclideanSpace ℝ (Fin 2)) :
    littleLipschitzDeriv (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) x = 1 := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rw [littleLipschitzDeriv_def]
  have hev :
      (fun r : ℝ ↦ bigLipRadius (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) r x) =ᶠ[𝓝[>] 0]
        fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      using bigLipRadius_proj_snd_euclideanSpace hr x
  rw [liminf_congr hev, liminf_const]

/-- The affine-segment chain-rule bound can be strict at every point of `Set.Icc (0 : ℝ) 1`: on
`EuclideanSpace ℝ (Fin 2)`, the second-coordinate projection `f(x, y) = y` restricted to the
horizontal segment from `(0, 0)` to `(1, 0)` has `lip (f ∘ T) u₀ = 0`, whereas
`‖b - a‖ₑ * lip f (T u₀) = 1`. -/
theorem exists_strict_littleLipschitzDeriv_comp_convexSegmentMap :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : EuclideanSpace ℝ (Fin 2)),
      ∀ u₀ : Icc (0 : ℝ) 1,
        littleLipschitzDeriv (fun u : Icc (0 : ℝ) 1 ↦ f (a + u.1 • (b - a))) u₀ = 0 ∧
        ‖b - a‖ₑ * littleLipschitzDeriv f (a + u₀.1 • (b - a)) = 1 ∧
        littleLipschitzDeriv (fun u : Icc (0 : ℝ) 1 ↦ f (a + u.1 • (b - a))) u₀ <
          ‖b - a‖ₑ * littleLipschitzDeriv f (a + u₀.1 • (b - a)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 1
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨f, a, b, fun u₀ ↦ ?_⟩
  have hg_zero : (fun u : Icc (0 : ℝ) 1 ↦ f (a + u.1 • (b - a))) = fun _ ↦ 0 := by
    ext u
    simp [f, a, b]
  have hnorm_ba : ‖b - a‖ₑ = 1 := by
    have hnorm : ‖b - a‖ = 1 := by simp [a, b]
    rw [← ofReal_norm, hnorm, ENNReal.ofReal_one]
  have h1 : littleLipschitzDeriv (fun u : Icc (0 : ℝ) 1 ↦ f (a + u.1 • (b - a))) u₀ = 0 := by
    rw [hg_zero, littleLipschitzDeriv_const]
  have h2 : ‖b - a‖ₑ * littleLipschitzDeriv f (a + u₀.1 • (b - a)) = 1 := by
    rw [hnorm_ba, littleLipschitzDeriv_proj_snd_euclideanSpace, one_mul]
  exact ⟨h1, h2, by simp [h1, h2]⟩

end StrictChainRuleWitness

/-! ### Characterization of Lipschitz maps on convex subsets -/

section ConvexLipschitzCharacterization

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]

/-- On a convex subset `D` of a real normed space, a map `f : D → Y` into a pseudometric space is
`γ`-Lipschitz if and only if `Papers.arxiv_2509_20849.littleLipschitzDeriv f x ≤ γ` for all
`x : D`. -/
theorem lipschitzWith_iff_forall_littleLipschitzDeriv_le
    {D : Set X} (hD : Convex ℝ D) {f : D → Y} {γ : ℝ≥0} :
    LipschitzWith γ f ↔ ∀ x : D, littleLipschitzDeriv f x ≤ γ := by
  refine ⟨littleLipschitzDeriv_le_of_lipschitzWith, fun hf ↦ ?_⟩
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  let T : Icc (0 : ℝ) 1 → D := convexSegmentMap hD a b
  let g : Icc (0 : ℝ) 1 → Y := f ∘ T
  let γ₁ : ℝ≥0 := ‖b.1 - a.1‖₊ * γ
  have hg : ∀ u : Icc (0 : ℝ) 1, littleLipschitzDeriv g u ≤ γ₁ := fun u ↦
    (littleLipschitzDeriv_comp_convexSegmentMap_le hD f a b u).trans <| by
      rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm]
      exact mul_le_mul_right (hf (T u)) _
  have hg_lip : LipschitzWith γ₁ g := lipschitzWith_of_littleLipschitzDeriv_Icc_le hg
  have h01 := hg_lip.dist_le_mul 0 1
  have hgu₀ : g 0 = f a := by simp [g, T]
  have hgu₁ : g 1 = f b := by simp [g, T]
  have hdu : dist (0 : Icc (0 : ℝ) 1) 1 = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num
  rw [hgu₀, hgu₁, hdu, mul_one, NNReal.coe_mul, coe_nnNorm, ← dist_eq_norm, dist_comm b.1 a.1,
    ← Subtype.dist_eq, mul_comm] at h01
  exact h01

/-- On a convex subset `D` of a real normed space, an ambient map `f : X → Y` into a pseudometric
space is `γ`-Lipschitz on `D` if and only if
`Papers.arxiv_2509_20849.littleLipschitzDeriv (D.domRestrict f) x ≤ γ` for all `x : D`. -/
theorem lipschitzOnWith_iff_forall_littleLipschitzDeriv_domRestrict_le
    {D : Set X} (hD : Convex ℝ D) {f : X → Y} {γ : ℝ≥0} :
    LipschitzOnWith γ f D ↔ ∀ x : D, littleLipschitzDeriv (D.domRestrict f) x ≤ γ := by
  rw [lipschitzOnWith_iff_restrict]
  exact lipschitzWith_iff_forall_littleLipschitzDeriv_le hD

/-- On a convex subset `D` of a real normed space, the global Lipschitz constant
`Papers.arxiv_2509_20849.lipschitzConst f` of `f : D → Y` is at most `γ : ℝ≥0∞` if and only if
`Papers.arxiv_2509_20849.littleLipschitzDeriv f x ≤ γ` for all `x : D`. -/
theorem lipschitzConst_le_iff_forall_littleLipschitzDeriv_le
    {D : Set X} (hD : Convex ℝ D) {f : D → Y} {γ : ℝ≥0∞} :
    lipschitzConst f ≤ γ ↔ ∀ x : D, littleLipschitzDeriv f x ≤ γ := by
  refine ⟨fun h x ↦ (littleLipschitzDeriv_le_lipschitzConst f x).trans h, fun h ↦ ?_⟩
  by_cases hγ : γ = ⊤
  · rw [hγ]
    exact le_top
  lift γ to ℝ≥0 using hγ
  exact lipschitzConst_le_iff.2 ((lipschitzWith_iff_forall_littleLipschitzDeriv_le hD).2 h)

/-- On a convex subset `D` of a real normed space, the global Lipschitz constant of `f : D → Y`
equals the supremum of `Papers.arxiv_2509_20849.littleLipschitzDeriv f` over `D`. -/
theorem lipschitzConst_eq_iSup_littleLipschitzDeriv
    {D : Set X} (hD : Convex ℝ D) (f : D → Y) :
    lipschitzConst f = ⨆ x : D, littleLipschitzDeriv f x := by
  refine le_antisymm ?_ (iSup_le (littleLipschitzDeriv_le_lipschitzConst f))
  exact (lipschitzConst_le_iff_forall_littleLipschitzDeriv_le hD).2 (le_iSup _)

end ConvexLipschitzCharacterization

/-! ### Bounded-function supremum norm and pointed Lipschitz space properties -/

section BoundedFunctionNorm

/-- If `f : M → Y` on a metric domain has finite global Lipschitz constant, then its real-valued
little Lipschitz derivative `x ↦ (lip f x).toReal` belongs to `ℓ^∞(M, ℝ)`. -/
theorem memℓp_infty_toReal_littleLipschitzDeriv
    {M Y : Type*} [MetricSpace M] [PseudoEMetricSpace Y] {f : M → Y} (hf : lipschitzConst f < ⊤) :
    Memℓp (fun x : M ↦ (littleLipschitzDeriv f x).toReal) ∞ := by
  refine memℓp_infty ⟨(lipschitzConst f).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hf.ne (littleLipschitzDeriv_le_lipschitzConst f x)

/-- For a Lipschitz map `f : M → Y` (`Papers.arxiv_2509_20849.lipschitzConst f < ⊤`) on a metric
domain, its real-valued little Lipschitz derivative `x ↦ (lip f x).toReal` bundled in the Banach
space `lp (fun _ : M ↦ ℝ) ∞` of bounded real-valued functions on `M`. -/
def littleLipschitzDerivLp
    {M Y : Type*} [MetricSpace M] [PseudoEMetricSpace Y] {f : M → Y} (hf : lipschitzConst f < ⊤) :
    lp (fun _ : M ↦ ℝ) ∞ :=
  ⟨fun x ↦ (littleLipschitzDeriv f x).toReal, memℓp_infty_toReal_littleLipschitzDeriv hf⟩

/-- Definitional formula for `Papers.arxiv_2509_20849.littleLipschitzDerivLp`. -/
theorem littleLipschitzDerivLp_def
    {M Y : Type*} [MetricSpace M] [PseudoEMetricSpace Y] {f : M → Y} (hf : lipschitzConst f < ⊤) :
    littleLipschitzDerivLp hf =
      ⟨fun x ↦ (littleLipschitzDeriv f x).toReal, memℓp_infty_toReal_littleLipschitzDeriv hf⟩ :=
  (rfl)

@[simp, grind =]
theorem littleLipschitzDerivLp_apply
    {M Y : Type*} [MetricSpace M] [PseudoEMetricSpace Y] {f : M → Y} (hf : lipschitzConst f < ⊤)
    (x : M) :
    littleLipschitzDerivLp hf x = (littleLipschitzDeriv f x).toReal :=
  (rfl)

/-- For any Lipschitz map `f : D → Y` (`Papers.arxiv_2509_20849.lipschitzConst f < ⊤`) on a
convex subset `D` of a real normed space, the supremum norm `‖littleLipschitzDerivLp hf‖` in
`lp (fun _ : D ↦ ℝ) ∞` equals `(lipschitzConst f).toReal`. -/
theorem norm_littleLipschitzDerivLp
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]
    {D : Set X} (hD : Convex ℝ D) {f : D → Y} (hf : lipschitzConst f < ⊤) :
    ‖littleLipschitzDerivLp hf‖ = (lipschitzConst f).toReal := by
  rcases isEmpty_or_nonempty D with hEmpty | hNonempty
  · have hzero_lp : littleLipschitzDerivLp hf = 0 := lp.eq_zero' _
    have hzero_lip : lipschitzConst f = 0 := by
      rw [lipschitzConst_eq_iSup_littleLipschitzDeriv hD f]
      simp
    rw [hzero_lp, lp.norm_zero, hzero_lip, ENNReal.toReal_zero]
  · rw [lp.norm_eq_ciSup]
    have hnorm_pt :
        (fun x : D ↦ ‖littleLipschitzDerivLp hf x‖) =
          fun x : D ↦ (littleLipschitzDeriv f x).toReal := by
      ext x
      rw [littleLipschitzDerivLp_apply, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    rw [hnorm_pt]
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun x ↦
        ENNReal.toReal_mono hf.ne (littleLipschitzDeriv_le_lipschitzConst f x)
    · have hbdd : BddAbove (range fun x : D ↦ (littleLipschitzDeriv f x).toReal) := by
        refine ⟨(lipschitzConst f).toReal, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact ENNReal.toReal_mono hf.ne (littleLipschitzDeriv_le_lipschitzConst f x)
      let c : ℝ := ⨆ x : D, (littleLipschitzDeriv f x).toReal
      obtain ⟨x₀⟩ := hNonempty
      have hc_nonneg : 0 ≤ c :=
        ENNReal.toReal_nonneg.trans (le_ciSup hbdd x₀)
      have hlip_le : lipschitzConst f ≤ ENNReal.ofReal c := by
        rw [lipschitzConst_eq_iSup_littleLipschitzDeriv hD f]
        refine iSup_le fun x ↦ ?_
        have hx_ne : littleLipschitzDeriv f x ≠ ⊤ :=
          ne_top_of_le_ne_top hf.ne (littleLipschitzDeriv_le_lipschitzConst f x)
        rw [← ENNReal.ofReal_toReal hx_ne]
        exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd x)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlip_le).trans_eq
        (ENNReal.toReal_ofReal hc_nonneg)

/-- On a convex subset `D` of a real normed space, a map `f : D → Y` into a normed group that
vanishes at a basepoint `a : D` satisfies `littleLipschitzDeriv f = 0` everywhere if and only if
`f = 0`. -/
theorem forall_littleLipschitzDeriv_eq_zero_iff_eq_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {D : Set X} (hD : Convex ℝ D) {a : D} {f : D → Y} (ha : f a = 0) :
    (∀ x : D, littleLipschitzDeriv f x = 0) ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · refine eq_zero_of_lipschitzConst_eq_zero_of_apply_eq_zero ?_ ha
    rw [lipschitzConst_eq_iSup_littleLipschitzDeriv hD f]
    simp [h0]
  · rintro rfl x
    exact littleLipschitzDeriv_const 0 x

/-- For a Lipschitz map `f : D → Y` into a normed group on a convex subset `D` vanishing at `a : D`,
`littleLipschitzDerivLp hf = 0` if and only if `f = 0`. -/
theorem littleLipschitzDerivLp_eq_zero_iff
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {D : Set X} (hD : Convex ℝ D) {a : D} {f : D → Y} (hf : lipschitzConst f < ⊤) (ha : f a = 0) :
    littleLipschitzDerivLp hf = 0 ↔ f = 0 := by
  rw [← lp.norm_eq_zero_iff, norm_littleLipschitzDerivLp hD hf,
    ENNReal.toReal_eq_zero_iff, or_iff_left hf.ne]
  exact ⟨fun h0 ↦ eq_zero_of_lipschitzConst_eq_zero_of_apply_eq_zero h0 ha,
    fun h0 ↦ h0 ▸ lipschitzConst_zero⟩

/-- Counterexample showing that `lip` is neither injective nor distance-preserving on the pointed
Lipschitz space `Lip_a(D, ℝ)`: on the convex interval `D = Set.Icc (0 : ℝ) 1` with basepoint
`a = 0`, the functions `f(x) = x` and `g(x) = -x` vanish at `a`, have finite global Lipschitz
constant, and satisfy `f ≠ g` with `(lipschitzConst (f - g)).toReal = 2`, yet
`littleLipschitzDeriv f = littleLipschitzDeriv g` and
`littleLipschitzDerivLp hf = littleLipschitzDerivLp hg`. -/
theorem exists_pointed_lipschitz_ne_eq_littleLipschitzDerivLp :
    ∃ (a : Icc (0 : ℝ) 1) (f g : Icc (0 : ℝ) 1 → ℝ)
      (hf : lipschitzConst f < ⊤) (hg : lipschitzConst g < ⊤),
      a.1 = 0 ∧ f a = 0 ∧ g a = 0 ∧ f ≠ g ∧
      littleLipschitzDeriv f = littleLipschitzDeriv g ∧
      littleLipschitzDerivLp hf = littleLipschitzDerivLp hg ∧
      dist (littleLipschitzDerivLp hf) (littleLipschitzDerivLp hg) = 0 ∧
      (lipschitzConst (f - g)).toReal = 2 := by
  let a : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  let b : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let f : Icc (0 : ℝ) 1 → ℝ := fun x ↦ x.1
  let g : Icc (0 : ℝ) 1 → ℝ := -f
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [f, Subtype.dist_eq]
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp [g, f, Subtype.dist_eq, Real.dist_eq]
  have hf_lt : lipschitzConst f < ⊤ :=
    (lipschitzConst_le_of_lipschitzWith hf_lip).trans_lt ENNReal.coe_lt_top
  have hg_lt : lipschitzConst g < ⊤ :=
    (lipschitzConst_le_of_lipschitzWith hg_lip).trans_lt ENNReal.coe_lt_top
  have hfg_ne : f ≠ g := fun h ↦ by have hb := congrFun h b; norm_num [f, g, b] at hb
  have hlip_eq : littleLipschitzDeriv f = littleLipschitzDeriv g :=
    funext fun x ↦ (littleLipschitzDeriv_neg f x).symm
  have hlp_eq : littleLipschitzDerivLp hf_lt = littleLipschitzDerivLp hg_lt := by
    ext x; simp [hlip_eq]
  have hdiff_lip2 : LipschitzWith 2 (f - g) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hcalc : (f x - g x) - (f y - g y) = 2 * (x.1 - y.1) := by
      simp [f, g]
      ring
    rw [hcalc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_ofNat]
  have hdiff_const : lipschitzConst (f - g) = 2 := by
    refine le_antisymm (by simpa using lipschitzConst_le_of_lipschitzWith hdiff_lip2) ?_
    rw [lipschitzConst_def]
    have hba : b ≠ a := by
      intro h
      have h1 := congrArg Subtype.val h
      norm_num [a, b] at h1
    refine le_trans ?_ (le_iSup_of_le b (le_iSup_of_le a (le_iSup_of_le hba le_rfl)))
    have hed_num : edist ((f - g) b) ((f - g) a) = 2 := by
      rw [edist_dist, Real.dist_eq]
      have hv : (f - g) b - (f - g) a = 2 := by norm_num [f, g, a, b]
      rw [hv, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    have hed_den : edist b a = 1 := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      norm_num [a, b]
    rw [hed_num, hed_den, div_one]
  refine ⟨a, f, g, hf_lt, hg_lt, rfl, by simp [f, a], by simp [g, f, a], hfg_ne, hlip_eq, hlp_eq,
    by simp [hlp_eq], ?_⟩
  rw [hdiff_const]
  norm_num

end BoundedFunctionNorm

/-! ### Baire limit functions of Lipschitz derivatives on locally convex sets -/

section BaireLimitGeneralBounds

variable {M Y : Type*}

/-- On any extended pseudometric domain, `TauCeti.localLipschitzDeriv f` coincides with its upper
Baire limit function. -/
theorem upperBaire_localLipschitzDeriv [PseudoEMetricSpace M] [PseudoEMetricSpace Y] (f : M → Y) :
    upperBaire (localLipschitzDeriv f) = localLipschitzDeriv f :=
  upperBaire_eq_self_of_upperSemicontinuous (upperSemicontinuous_localLipschitzDeriv f)

/-- On any extended pseudometric domain, `(Lip f)^∨ ≤ LLip f`. -/
theorem upperBaire_localLipschitzConstant_le_localLipschitzDeriv
    [PseudoEMetricSpace M] [PseudoEMetricSpace Y] (f : M → Y) :
    upperBaire (localLipschitzConstant f) ≤ localLipschitzDeriv f :=
  upperBaire_le_of_upperSemicontinuous (upperSemicontinuous_localLipschitzDeriv f)
    (localLipschitzConstant_le_localLipschitzDeriv f)

/-- On any metric domain, `(lip f)^∨ ≤ (Lip f)^∨`. -/
theorem upperBaire_littleLipschitzDeriv_le_upperBaire_localLipschitzConstant
    [MetricSpace M] [PseudoEMetricSpace Y] (f : M → Y) :
    upperBaire (littleLipschitzDeriv f) ≤ upperBaire (localLipschitzConstant f) :=
  upperBaire_mono (littleLipschitzDeriv_le_localLipschitzConstant f)

end BaireLimitGeneralBounds

section BaireLimitLocallyConvex

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]

private lemma localLipschitzDeriv_le_upperBaire_littleLipschitzDeriv
    {D : Set X} (hD : Convex.IsLocallyConvexSet D) (f : D → Y) :
    localLipschitzDeriv f ≤ upperBaire (littleLipschitzDeriv f) := by
  intro x₀
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  lift b to ℝ≥0 using ne_top_of_lt hb2
  obtain ⟨U, hU_nhds, hU_lt⟩ := exists_nhds_forall_lt_of_upperBaire_lt hb1
  obtain ⟨V, hV_nhds, hV_conv, hVU⟩ := (isLocallyConvexSet_iff_subtype.1 hD) x₀ U hU_nhds
  let V' : Set X := (Subtype.val : D → X) '' V
  have hVD : V' ⊆ D := Subtype.coe_image_subset D V
  let j : V' → D := Set.inclusion hVD
  have hj_mem : ∀ y : V', j y ∈ V := by
    intro y
    rcases y.2 with ⟨z, hzV, hzy⟩
    have hjz : j y = z := Subtype.ext hzy.symm
    exact hjz ▸ hzV
  let g : V' → Y := f ∘ j
  have hg_radius : ∀ (y : V') (r : ℝ), bigLipRadius g r y ≤ bigLipRadius f r (j y) := by
    intro y r
    rw [bigLipRadius_def, bigLipRadius_def]
    refine iSup₂_le fun w hw ↦ ?_
    have hjw : j w ∈ Metric.ball (j y) r := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      exact Metric.mem_ball.1 hw
    exact le_iSup₂_of_le (j w) hjw le_rfl
  have hg_lip_le : ∀ y : V', littleLipschitzDeriv g y ≤ b := by
    intro y
    have hle : littleLipschitzDeriv g y ≤ littleLipschitzDeriv f (j y) := by
      rw [littleLipschitzDeriv_def, littleLipschitzDeriv_def]
      exact liminf_le_liminf (Eventually.of_forall fun r ↦ hg_radius y r)
    exact hle.trans (hU_lt (j y) (hVU (hj_mem y))).le
  have hg_lip : LipschitzWith b g :=
    (lipschitzWith_iff_forall_littleLipschitzDeriv_le hV_conv).2 hg_lip_le
  have hfV : LipschitzOnWith b f V := by
    intro u hu v hv
    let u' : V' := ⟨u.1, mem_image_of_mem Subtype.val hu⟩
    let v' : V' := ⟨v.1, mem_image_of_mem Subtype.val hv⟩
    have hju : j u' = u := Subtype.ext rfl
    have hjv : j v' = v := Subtype.ext rfl
    have hed : edist u' v' = edist u v := rfl
    simpa [g, Function.comp_apply, hju, hjv, hed] using hg_lip u' v'
  exact (hfV.localLipschitzDeriv_le hV_nhds).trans hb2.le

/-- On a locally convex subset `D` of a real normed space, the upper Baire limit function of the
little Lipschitz derivative `Papers.arxiv_2509_20849.littleLipschitzDeriv f` equals the local
Lipschitz derivative `TauCeti.localLipschitzDeriv f` for any map `f : D → Y` into a pseudometric
space. -/
theorem upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv
    {D : Set X} (hD : Convex.IsLocallyConvexSet D) (f : D → Y) :
    upperBaire (littleLipschitzDeriv f) = localLipschitzDeriv f :=
  le_antisymm
    ((upperBaire_littleLipschitzDeriv_le_upperBaire_localLipschitzConstant f).trans
      (upperBaire_localLipschitzConstant_le_localLipschitzDeriv f))
    (localLipschitzDeriv_le_upperBaire_littleLipschitzDeriv hD f)

/-- On a locally convex subset `D` of a real normed space, the upper Baire limit function of the
big Lipschitz derivative `TauCeti.localLipschitzConstant f` equals the local Lipschitz derivative
`TauCeti.localLipschitzDeriv f` for any map `f : D → Y` into a pseudometric space. -/
theorem upperBaire_localLipschitzConstant_eq_localLipschitzDeriv
    {D : Set X} (hD : Convex.IsLocallyConvexSet D) (f : D → Y) :
    upperBaire (localLipschitzConstant f) = localLipschitzDeriv f :=
  le_antisymm
    (upperBaire_localLipschitzConstant_le_localLipschitzDeriv f)
    ((localLipschitzDeriv_le_upperBaire_littleLipschitzDeriv hD f).trans
      (upperBaire_littleLipschitzDeriv_le_upperBaire_localLipschitzConstant f))

/-- `EReal`-valued form of `(lip f)^∨ = LLip f` for a real-valued function `f : D → ℝ` on a
locally convex subset `D` of a real normed space. -/
theorem upperBaire_ereal_littleLipschitzDeriv_eq_localLipschitzDeriv
    {D : Set X} (hD : Convex.IsLocallyConvexSet D) (f : D → ℝ) :
    upperBaire (fun x : D ↦ (littleLipschitzDeriv f x : EReal)) =
      fun x : D ↦ (localLipschitzDeriv f x : EReal) := by
  ext x
  rw [upperBaire_coe_ennreal, upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv hD f]

/-- `EReal`-valued form of `(Lip f)^∨ = LLip f` for a real-valued function `f : D → ℝ` on a
locally convex subset `D` of a real normed space. -/
theorem upperBaire_ereal_localLipschitzConstant_eq_localLipschitzDeriv
    {D : Set X} (hD : Convex.IsLocallyConvexSet D) (f : D → ℝ) :
    upperBaire (fun x : D ↦ (localLipschitzConstant f x : EReal)) =
      fun x : D ↦ (localLipschitzDeriv f x : EReal) := by
  ext x
  rw [upperBaire_coe_ennreal, upperBaire_localLipschitzConstant_eq_localLipschitzDeriv hD f]

/-- On a convex subset `D` of a real normed space, `(lip f)^∨ = LLip f` for any map `f : D → Y`
into a pseudometric space. -/
theorem upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_of_convex
    {D : Set X} (hD : Convex ℝ D) (f : D → Y) :
    upperBaire (littleLipschitzDeriv f) = localLipschitzDeriv f :=
  upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv (isLocallyConvexSet_of_convex hD) f

/-- On a convex subset `D` of a real normed space, `(Lip f)^∨ = LLip f` for any map `f : D → Y`
into a pseudometric space. -/
theorem upperBaire_localLipschitzConstant_eq_localLipschitzDeriv_of_convex
    {D : Set X} (hD : Convex ℝ D) (f : D → Y) :
    upperBaire (localLipschitzConstant f) = localLipschitzDeriv f :=
  upperBaire_localLipschitzConstant_eq_localLipschitzDeriv (isLocallyConvexSet_of_convex hD) f

/-- On an open subset `D` of a real normed space, `(lip f)^∨ = LLip f` for any map `f : D → Y` into
a pseudometric space. -/
theorem upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_of_isOpen
    {D : Set X} (hD : IsOpen D) (f : D → Y) :
    upperBaire (littleLipschitzDeriv f) = localLipschitzDeriv f :=
  upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv (isLocallyConvexSet_of_isOpen hD) f

/-- On an open subset `D` of a real normed space, `(Lip f)^∨ = LLip f` for any map `f : D → Y` into
a pseudometric space. -/
theorem upperBaire_localLipschitzConstant_eq_localLipschitzDeriv_of_isOpen
    {D : Set X} (hD : IsOpen D) (f : D → Y) :
    upperBaire (localLipschitzConstant f) = localLipschitzDeriv f :=
  upperBaire_localLipschitzConstant_eq_localLipschitzDeriv (isLocallyConvexSet_of_isOpen hD) f

/-- For a map `f : X → Y` from a real normed space into a pseudometric space,
`upperBaire (littleLipschitzDeriv f) = localLipschitzDeriv f`. -/
theorem upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_normed (f : X → Y) :
    upperBaire (littleLipschitzDeriv f) = localLipschitzDeriv f := by
  refine le_antisymm
    ((upperBaire_littleLipschitzDeriv_le_upperBaire_localLipschitzConstant f).trans
      (upperBaire_localLipschitzConstant_le_localLipschitzDeriv f))
    fun x₀ ↦ le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  lift b to ℝ≥0 using ne_top_of_lt hb2
  obtain ⟨U, hU_nhds, hU_lt⟩ := exists_nhds_forall_lt_of_upperBaire_lt hb1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU_nhds
  let B : Set X := Metric.ball x₀ r
  have hlipB : LipschitzOnWith b f B := by
    rw [lipschitzOnWith_iff_forall_littleLipschitzDeriv_domRestrict_le (convex_ball x₀ r)]
    intro y
    exact (littleLipschitzDeriv_comp_subtype_le f B y).trans (hU_lt y.1 (hball y.2)).le
  exact (hlipB.localLipschitzDeriv_le (Metric.ball_mem_nhds x₀ hr)).trans hb2.le

/-- For a map `f : X → Y` from a real normed space into a pseudometric space,
`upperBaire (localLipschitzConstant f) = localLipschitzDeriv f`. -/
theorem upperBaire_localLipschitzConstant_eq_localLipschitzDeriv_normed (f : X → Y) :
    upperBaire (localLipschitzConstant f) = localLipschitzDeriv f :=
  le_antisymm
    (upperBaire_localLipschitzConstant_le_localLipschitzDeriv f)
    ((upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_normed f).symm.trans_le
      (upperBaire_littleLipschitzDeriv_le_upperBaire_localLipschitzConstant f))

end BaireLimitLocallyConvex

/-! ### Non-degenerate intended-domain witnesses -/

section NonVacuityWitnesses

/-- Intended-domain witness on `D = [0, 1) ∪ (2, 3] ⊆ ℝ` (which is locally convex, yet neither open
nor convex) for the continuous non-globally-Lipschitz function `f(x) = √x`:
`(lip f)^∨ = (Lip f)^∨ = LLip f`, taking the value `⊤` at `0 ∈ D` and a finite value at the boundary
point `3 ∈ D`. -/
theorem exists_locallyConvex_nonOpen_nonConvex_upperBaire_witness :
    ∃ (D : Set ℝ) (f : D → ℝ) (x₀ x₁ : D),
      Convex.IsLocallyConvexSet D ∧ ¬ IsOpen D ∧ ¬ Convex ℝ D ∧
      Continuous f ∧ lipschitzConst f = ⊤ ∧
      upperBaire (littleLipschitzDeriv f) = localLipschitzDeriv f ∧
      upperBaire (localLipschitzConstant f) = localLipschitzDeriv f ∧
      localLipschitzDeriv f x₀ = ⊤ ∧ localLipschitzDeriv f x₁ < ⊤ := by
  let D : Set ℝ := Ico 0 1 ∪ Ioc 2 3
  have hlc : Convex.IsLocallyConvexSet D := isLocallyConvexSet_Ico_union_Ioc
  have h0D : (0 : ℝ) ∈ D := Or.inl ⟨le_rfl, zero_lt_one⟩
  have h3D : (3 : ℝ) ∈ D := Or.inr ⟨by norm_num, le_rfl⟩
  have hnot_open : ¬ IsOpen D := by
    intro hop
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hop 0 h0D
    let y : ℝ := -(min (r / 2) 1)
    have hy_neg : y < 0 := by
      dsimp [y]; exact neg_lt_zero.2 (lt_min (half_pos hr) zero_lt_one)
    have hy_ball : y ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hy_neg]
      have hle : -y ≤ r / 2 := by dsimp [y]; rw [neg_neg]; exact min_le_left _ _
      linarith
    rcases hsub hy_ball with ⟨h1, _⟩ | ⟨h2, _⟩ <;> linarith
  have hnot_conv : ¬ Convex ℝ D := fun hconv ↦ by
    have hmem := hconv h0D h3D (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add] at hmem
    rcases hmem with ⟨_, h1⟩ | ⟨h2, _⟩
    · norm_num at h1
    · norm_num at h2
  let f : D → ℝ := fun x ↦ Real.sqrt x.1
  have hf_cont : Continuous f := Real.continuous_sqrt.comp continuous_subtype_val
  let x₀ : D := ⟨0, h0D⟩
  let x₁ : D := ⟨3, h3D⟩
  have hx₀_top : localLipschitzDeriv f x₀ = ⊤ := by
    refine top_le_iff.1 (le_trans ?_ (localLipschitzConstant_le_localLipschitzDeriv f x₀))
    rw [top_le_iff, localLipschitzConstant_eq_top_iff]
    intro M ε hε
    let K : ℝ := max M 0 + 1
    have hK : 0 < K := by positivity
    let u : ℝ := min (min (ε / 2) (1 / 2)) (1 / (2 * K) ^ 2)
    have hu_pos : 0 < u := lt_min (lt_min (half_pos hε) (by norm_num)) (by positivity)
    have hu_lt_ε : u < ε :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have hu_lt_one : u < 1 := by
      have hle : u ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hu_le : u ≤ 1 / (2 * K) ^ 2 := min_le_right _ _
    let uD : D := ⟨u, Or.inl ⟨hu_pos.le, hu_lt_one⟩⟩
    refine ⟨uD, ?_, fun h ↦ hu_pos.ne' (congrArg Subtype.val h), ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact hu_lt_ε
    · have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu_pos
      have hsqrt_le : Real.sqrt u ≤ 1 / (2 * K) := by
        calc
          Real.sqrt u ≤ Real.sqrt (1 / (2 * K) ^ 2) := Real.sqrt_le_sqrt hu_le
          _ = 1 / (2 * K) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      have hMK : M * Real.sqrt u < 1 := by
        have hMleK : M ≤ K := (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
        calc
          M * Real.sqrt u ≤ K * Real.sqrt u := mul_le_mul_of_nonneg_right hMleK hsqrt_pos.le
          _ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hsqrt_le hK.le
          _ = 1 / 2 := by field_simp
          _ < 1 := by norm_num
      have hmul : M * u < Real.sqrt u := by
        calc
          M * u = (M * Real.sqrt u) * Real.sqrt u := by
            rw [mul_assoc, Real.mul_self_sqrt hu_pos.le]
          _ < 1 * Real.sqrt u := mul_lt_mul_of_pos_right hMK hsqrt_pos
          _ = Real.sqrt u := one_mul _
      simpa [f, x₀, uD, Subtype.dist_eq, Real.dist_eq, abs_of_pos hu_pos,
        abs_of_nonneg (Real.sqrt_nonneg u)] using hmul
  have hf_const_top : lipschitzConst f = ⊤ :=
    top_le_iff.1 (hx₀_top ▸ localLipschitzDeriv_le_lipschitzConst f x₀)
  have hx₁_lt_top : localLipschitzDeriv f x₁ < ⊤ := by
    rw [localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith]
    let U : Set D := Metric.ball x₁ (1 / 2)
    refine ⟨1, U, Metric.ball_mem_nhds x₁ (by norm_num), ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    have hu_gt : (2 : ℝ) < u.1 := by
      have h := abs_lt.1 (Metric.mem_ball.1 hu); have hx₁_val : x₁.1 = 3 := rfl; linarith
    have hv_gt : (2 : ℝ) < v.1 := by
      have h := abs_lt.1 (Metric.mem_ball.1 hv); have hx₁_val : x₁.1 = 3 := rfl; linarith
    have hsu : (1 : ℝ) < Real.sqrt u.1 :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
    have hsv : (1 : ℝ) < Real.sqrt v.1 :=
      Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by linarith))
    have hsum : (1 : ℝ) ≤ Real.sqrt u.1 + Real.sqrt v.1 := by linarith
    have hprod : |Real.sqrt u.1 - Real.sqrt v.1| * (Real.sqrt u.1 + Real.sqrt v.1) =
        |u.1 - v.1| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt u.1 + Real.sqrt v.1), ← abs_mul,
        mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hle : |Real.sqrt u.1 - Real.sqrt v.1| ≤ |u.1 - v.1| := by
      calc
        |Real.sqrt u.1 - Real.sqrt v.1| = |Real.sqrt u.1 - Real.sqrt v.1| * 1 := (mul_one _).symm
        _ ≤ |Real.sqrt u.1 - Real.sqrt v.1| * (Real.sqrt u.1 + Real.sqrt v.1) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
        _ = |u.1 - v.1| := hprod
    simpa [f, Subtype.dist_eq, Real.dist_eq] using hle
  exact ⟨D, f, x₀, x₁, hlc, hnot_open, hnot_conv, hf_cont, hf_const_top,
    upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv hlc f,
    upperBaire_localLipschitzConstant_eq_localLipschitzDeriv hlc f, hx₀_top, hx₁_lt_top⟩

/-- Witness on `ℝ` exhibiting a strict gap between `lip h 0 = Lip h 0 = 0` and `LLip h 0 = ⊤`
that is bridged by taking the upper Baire limit function `(lip h)^∨ 0 = (Lip h)^∨ 0 = ⊤`. -/
theorem exists_strict_littleLipschitzDeriv_lt_upperBaire_witness :
    ∃ h : ℝ → ℝ,
      littleLipschitzDeriv h 0 = 0 ∧
      localLipschitzConstant h 0 = 0 ∧
      localLipschitzDeriv h 0 = ⊤ ∧
      upperBaire (littleLipschitzDeriv h) 0 = ⊤ ∧
      upperBaire (localLipschitzConstant h) 0 = ⊤ := by
  let S : Set ℝ := range fun n : ℕ ↦ (1 : ℝ) / (n + 1)
  let h : ℝ → ℝ := S.indicator fun x ↦ x ^ 2
  have hh0 : h 0 = 0 := by
    refine indicator_of_notMem ?_ _
    rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    linarith
  have hBig0 : localLipschitzConstant h 0 = 0 := by
    refine nonpos_iff_eq_zero.1 <| le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    by_cases hctop : c = ⊤
    · rw [hctop]; exact le_top
    have hcr_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
    have hle : localLipschitzConstant h 0 ≤ ENNReal.ofReal c.toReal := by
      refine localLipschitzConstant_le_of_eventually_dist_le hcr_pos.le ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hcr_pos] with u hu
      have hu_lt : |u| < c.toReal := by simpa [Metric.mem_ball, Real.dist_eq] using hu
      have hhu : |h u| ≤ u ^ 2 := by
        by_cases huS : u ∈ S
        · simp [h, indicator_of_mem huS]
        · simp [h, indicator_of_notMem huS, sq_nonneg u]
      rw [hh0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      calc
        |h u| ≤ u ^ 2 := hhu
        _ = |u| * |u| := (sq_abs u).symm.trans (sq |u|)
        _ ≤ c.toReal * |u| := mul_le_mul_of_nonneg_right hu_lt.le (abs_nonneg u)
    rwa [ENNReal.ofReal_toReal hctop] at hle
  have hlip0 : littleLipschitzDeriv h 0 = 0 :=
    nonpos_iff_eq_zero.1 ((littleLipschitzDeriv_le_localLipschitzConstant h 0).trans_eq hBig0)
  have hnot_cont_pt : ∀ n : ℕ, ¬ ContinuousAt h ((1 : ℝ) / (n + 1)) := by
    intro n hcont
    let xₙ : ℝ := (1 : ℝ) / (n + 1)
    have hxₙ_pos : 0 < xₙ := by positivity
    have hxₙS : xₙ ∈ S := ⟨n, rfl⟩
    have hval_pos : 0 < xₙ ^ 2 := sq_pos_of_pos hxₙ_pos
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont (xₙ ^ 2 / 2) (half_pos hval_pos)
    let y : ℝ := xₙ + min (δ / 2) ((1 : ℝ) / (2 * ((n : ℝ) + 1) ^ 2 + 2 * (n : ℝ) + 3))
    have hstep_pos : 0 < y - xₙ := by
      dsimp [y]; rw [add_sub_cancel_left]; exact lt_min (half_pos hδ_pos) (by positivity)
    have hy_ball : y ∈ Metric.ball xₙ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hstep_pos]
      have hle : y - xₙ ≤ δ / 2 := by dsimp [y]; rw [add_sub_cancel_left]; exact min_le_left _ _
      linarith
    have hy_notS : y ∉ S := by
      rintro ⟨m, hm⟩
      dsimp at hm
      have hy_gt_xₙ : xₙ < y := sub_pos.1 hstep_pos
      have hm_lt_n : m < n := by
        by_contra! hnm
        have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by gcongr
        have : y ≤ xₙ := hm ▸ hle
        linarith
      cases n with
      | zero => omega
      | succ k =>
        have hmk : m ≤ k := Nat.lt_succ_iff.1 hm_lt_n
        have hy_ge : (1 : ℝ) / ((k : ℝ) + 1) ≤ y := by rw [← hm]; gcongr
        have hgap : (1 : ℝ) / ((k : ℝ) + 1) - xₙ =
            1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          dsimp [xₙ]; push_cast
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp; ring
        have hstep_le : y - xₙ ≤ 1 / (2 * ((k : ℝ) + 1 + 1) ^ 2 + 2 * ((k : ℝ) + 1) + 3) := by
          dsimp [y]; rw [add_sub_cancel_left]; push_cast; exact min_le_right _ _
        have hden_lt :
            ((k : ℝ) + 1) * ((k : ℝ) + 2) <
              2 * ((k : ℝ) + 1 + 1) ^ 2 + 2 * ((k : ℝ) + 1) + 3 := by nlinarith
        have hfrac_lt :
            1 / (2 * ((k : ℝ) + 1 + 1) ^ 2 + 2 * ((k : ℝ) + 1) + 3) <
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
          one_div_lt_one_div_of_lt (by positivity) hden_lt
        linarith
    have hhy : h y = 0 := indicator_of_notMem hy_notS _
    have hhx : h xₙ = xₙ ^ 2 := indicator_of_mem hxₙS _
    have hdist := hδ hy_ball
    rw [Real.dist_eq, hhy, hhx, zero_sub, abs_neg, abs_of_pos hval_pos] at hdist
    linarith
  have hlip_pt_top : ∀ n : ℕ, littleLipschitzDeriv h ((1 : ℝ) / (n + 1)) = ⊤ := fun n ↦ by
    by_contra hne
    exact hnot_cont_pt n (continuousAt_of_littleLipschitzDeriv_lt_top (lt_top_iff_ne_top.2 hne))
  have hbaire_top : upperBaire (littleLipschitzDeriv h) 0 = ⊤ := by
    rw [upperBaire_apply, eq_top_iff]
    refine le_iInf₂ fun U hU ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx_lt_r : (1 : ℝ) / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hn_pos]; have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).1 hn; nlinarith
    have hxU : (1 : ℝ) / ((n : ℝ) + 1) ∈ U := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hx_lt_r
    exact (hlip_pt_top n).symm.trans_le (le_iSup₂_of_le _ hxU le_rfl)
  have hloc_top : localLipschitzDeriv h 0 = ⊤ := by
    rw [← upperBaire_littleLipschitzDeriv_eq_localLipschitzDeriv_normed h]; exact hbaire_top
  have hbaire_big_top : upperBaire (localLipschitzConstant h) 0 = ⊤ := by
    rw [upperBaire_localLipschitzConstant_eq_localLipschitzDeriv_normed h]; exact hloc_top
  exact ⟨h, hlip0, hBig0, hloc_top, hbaire_top, hbaire_big_top⟩

end NonVacuityWitnesses

end Papers.arxiv_2509_20849
