module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality

/-!
# Dual Gap Functions, Weak Sharpness, and Auxiliary Projection Results for Bilevel VIPs

This module formalizes the foundational merit functions, distance-gap error bounds, and auxiliary
Hilbert-space projection and constrained quadratic minimization lemmas for bilevel variational
inequality problems over real inner product spaces:

1. **Operator norm supremum and Lipschitz continuity** (`opNormSup`): supremum
   $\sup_{x \in S} \|H(x)\|$ together with nonnegativity, monotonicity, boundedness and pointwise
   domination under Lipschitz continuity on bounded domains, and `ContinuousOn` from pointwise
   Lipschitz estimates.
2. **Dual gap functions and Minty characterization** (`dualGapEReal`, `dualGap`): extended-real and
   real-valued dual gap functions
   $\mathrm{Gap}(z, H, Q) = \sup_{x \in Q} \langle H(x), z - x \rangle$,
   coercion agreement on nonempty bounded-above sets, nonnegativity on $Q$, and equivalence with
   Stampacchia variational inequality solutions (`GameTheory.IsVariationalInequalitySol`) for
   continuous monotone operators on convex sets.
3. **Weak sharpness and distance-gap error bounds** (`IsWeaklySharpVISolSet`): $\sigma$-weak
   sharpness of order $M \ge 1$, the lower bound
   $\mathrm{Gap}(y, H, Q) \ge -\sup_{x \in Q} \|H(x)\| \, \mathrm{dist}(y, Q)$, the upper distance
   estimate $\mathrm{dist}(y, Q) \le (\mathrm{Gap}(y, F, X) / \sigma)^{1 / M}$ on $X$, and their
   combined negative lower bound on $\mathrm{Gap}(y, H, Q)$.
4. **Orthogonal projection and constrained quadratic minimization**: unique nearest-point existence,
   obtuse-angle variational characterization, and non-expansiveness for `Metric.nearestPointProj`
   on nonempty closed convex sets in complete real inner product spaces, plus closed-form attainment
   of $\min \{a s^2 + b t^2 \mid s, t \ge 0,\; s + t \ge c\} = \frac{a b}{a + b} c^2$.

## Main declarations

- `opNormSup`, `opNormSup_def`, `opNormSup_nonneg`,
  `bddAbove_norm_image_of_isBounded_of_lipschitz`, `norm_le_opNormSup`,
  `norm_le_opNormSup_of_isBounded_of_lipschitz`, `opNormSup_mono`, `continuousOn_of_norm_sub_le`:
  operator norm supremum and Lipschitz helpers.
- `dualGapEReal`, `dualGapEReal_def`, `dualGapEReal_ne_bot`, `dualGap`, `dualGap_def`,
  `bddAbove_inner_sub_image_of_isBounded_of_lipschitz`, `coe_dualGap_eq_dualGapEReal`,
  `coe_dualGap_eq_dualGapEReal_of_isBounded_of_lipschitz`, `inner_le_dualGap`,
  `dualGap_le_of_forall_le`, `dualGapEReal_nonneg_of_mem`, `dualGap_nonneg_of_mem`,
  `dualGap_nonneg_of_mem_of_isBounded_of_lipschitz`,
  `dualGapEReal_eq_zero_iff_isVariationalInequalitySol`,
  `dualGap_eq_zero_iff_isVariationalInequalitySol`: extended and real dual gap functions and Minty
  characterization.
- `IsWeaklySharpVISolSet`, `isWeaklySharpVISolSet_def`, `isWeaklySharpVISolSet_iff`,
  `IsWeaklySharpVISolSet.sigma_pos`, `IsWeaklySharpVISolSet.one_le_order`,
  `IsWeaklySharpVISolSet.bound`, `neg_opNormSup_mul_infDist_le_dualGapEReal`,
  `neg_opNormSup_mul_infDist_le_dualGap`,
  `neg_opNormSup_mul_infDist_le_dualGap_of_isBounded_of_lipschitz`,
  `infDist_nonneg_and_le_dualGap_div_rpow_of_isWeaklySharpVISolSet`,
  `neg_opNormSup_div_rpow_mul_dualGap_rpow_le_dualGap`: weak sharpness and dual-gap distance bounds.
- `existsUnique_mem_and_norm_sub_le`, `nearestPointProj_eq_hilbertProjection`,
  `eq_nearestPointProj_iff_inner_le_zero`, `nearestPointProj_mem_of_isClosed_convex`,
  `inner_sub_nearestPointProj_le_zero`, `norm_nearestPointProj_sub_le`,
  `norm_nearestPointProj_sub_le_of_mem`, `isLeast_quad_add_of_sum_ge`, `sInf_quad_add_of_sum_ge`:
  Hilbert orthogonal projection theorem and constrained two-variable quadratic minimization.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{eq:def.ch}`: `opNormSup`, `opNormSup_def`, `opNormSup_nonneg`,
  `bddAbove_norm_image_of_isBounded_of_lipschitz`, `norm_le_opNormSup`,
  `norm_le_opNormSup_of_isBounded_of_lipschitz`, `opNormSup_mono`.
- `\label{def:dualgap}`: `dualGapEReal`, `dualGapEReal_def`, `dualGapEReal_ne_bot`, `dualGap`,
  `dualGap_def`, `bddAbove_inner_sub_image_of_isBounded_of_lipschitz`,
  `coe_dualGap_eq_dualGapEReal`, `coe_dualGap_eq_dualGapEReal_of_isBounded_of_lipschitz`,
  `inner_le_dualGap`, `dualGap_le_of_forall_le`, `dualGapEReal_nonneg_of_mem`,
  `dualGap_nonneg_of_mem`, `dualGap_nonneg_of_mem_of_isBounded_of_lipschitz`,
  `dualGapEReal_eq_zero_iff_isVariationalInequalitySol`,
  `dualGap_eq_zero_iff_isVariationalInequalitySol`.
- `\label{pro:optm02}` (`\label{eq:bh}`, `\label{eq:bh02}`): `IsWeaklySharpVISolSet`,
  `isWeaklySharpVISolSet_def`, `isWeaklySharpVISolSet_iff`, `IsWeaklySharpVISolSet.sigma_pos`,
  `IsWeaklySharpVISolSet.one_le_order`, `IsWeaklySharpVISolSet.bound`,
  `neg_opNormSup_mul_infDist_le_dualGapEReal`, `neg_opNormSup_mul_infDist_le_dualGap`,
  `neg_opNormSup_mul_infDist_le_dualGap_of_isBounded_of_lipschitz`,
  `infDist_nonneg_and_le_dualGap_div_rpow_of_isWeaklySharpVISolSet`,
  `neg_opNormSup_div_rpow_mul_dualGap_rpow_le_dualGap`.
- `\label{sec:app}`, `\label{the:projection}`, `\label{lem:min}`:
  `existsUnique_mem_and_norm_sub_le`, `nearestPointProj_eq_hilbertProjection`,
  `eq_nearestPointProj_iff_inner_le_zero`, `nearestPointProj_mem_of_isClosed_convex`,
  `inner_sub_nearestPointProj_le_zero`, `norm_nearestPointProj_sub_le`,
  `norm_nearestPointProj_sub_le_of_mem`, `isLeast_quad_add_of_sum_ge`, `sInf_quad_add_of_sum_ge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_16640

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Operator norm supremum and Lipschitz helpers -/

section OpNormSup

variable {E : Type*} [NormedAddCommGroup E]

/-- Operator norm supremum $\sup_{x \in S} \|H(x)\|$ of a map $H \colon E \to E$ over a subset
$S \subseteq E$. -/
noncomputable def opNormSup (H : E → E) (S : Set E) : ℝ :=
  sSup ((fun x ↦ ‖H x‖) '' S)

/-- Explicit `sSup` formula for `opNormSup`. -/
theorem opNormSup_def (H : E → E) (S : Set E) : opNormSup H S = sSup ((fun x ↦ ‖H x‖) '' S) := by
  rfl

/-- The operator norm supremum `opNormSup H S` is always nonnegative. -/
theorem opNormSup_nonneg (H : E → E) (S : Set E) : 0 ≤ opNormSup H S := by
  rw [opNormSup_def]
  exact Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ norm_nonneg (H x)

/-- If $S$ is metrically bounded and $H$ is $L_H$-Lipschitz on a superset $\mathrm{domH} \supseteq
S$ with $L_H \ge 0$, then $\{\|H(x)\| \mid x \in S\}$ is bounded above. -/
theorem bddAbove_norm_image_of_isBounded_of_lipschitz {H : E → E} {S domH : Set E} {L_H : ℝ}
    (hS : Bornology.IsBounded S) (hdom : S ⊆ domH) (hL : 0 ≤ L_H)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) :
    BddAbove ((fun x ↦ ‖H x‖) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
    refine ⟨‖H x₀‖ + L_H * (R + ‖x₀‖), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hsub : ‖H x‖ ≤ ‖H x₀‖ + ‖H x - H x₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le (H x₀) (H x - H x₀)
    have h1 : ‖H x - H x₀‖ ≤ L_H * ‖x - x₀‖ := hlip x (hdom hx) x₀ (hdom hx₀)
    have h2 : ‖x - x₀‖ ≤ R + ‖x₀‖ := (norm_sub_le x x₀).trans (add_le_add_left (hR x hx) ‖x₀‖)
    exact hsub.trans (add_le_add_right (h1.trans (mul_le_mul_of_nonneg_left h2 hL)) _)

/-- For every $x \in S$, if $\{\|H(u)\| \mid u \in S\}$ is bounded above, then
$\|H(x)\| \le \mathrm{opNormSup}(H, S)$. -/
theorem norm_le_opNormSup {H : E → E} {S : Set E} {x : E} (hx : x ∈ S)
    (hbdd : BddAbove ((fun u ↦ ‖H u‖) '' S)) : ‖H x‖ ≤ opNormSup H S :=
  le_csSup hbdd (mem_image_of_mem _ hx)

/-- Pointwise bound $\|H(x)\| \le \mathrm{opNormSup}(H, S)$ for $x \in S$ when $S$ is bounded and
$H$ is $L_H$-Lipschitz on $\mathrm{domH} \supseteq S$. -/
theorem norm_le_opNormSup_of_isBounded_of_lipschitz {H : E → E} {S domH : Set E} {L_H : ℝ} {x : E}
    (hS : Bornology.IsBounded S) (hdom : S ⊆ domH) (hL : 0 ≤ L_H)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) (hx : x ∈ S) :
    ‖H x‖ ≤ opNormSup H S :=
  norm_le_opNormSup hx (bddAbove_norm_image_of_isBounded_of_lipschitz hS hdom hL hlip)

/-- Monotonicity of `opNormSup` on nonempty subsets when the larger norm image is bounded above. -/
theorem opNormSup_mono {H : E → E} {S₁ S₂ : Set E} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove ((fun u ↦ ‖H u‖) '' S₂)) : opNormSup H S₁ ≤ opNormSup H S₂ :=
  csSup_le_csSup hbdd (hS₁.image _) (image_mono hsub)

/-- Any map satisfying $\|H(u) - H(v)\| \le L \|u - v\|$ on a superset $\mathrm{domH} \supseteq S$
with $L \ge 0$ is continuous on $S$. -/
theorem continuousOn_of_norm_sub_le {H : E → E} {S domH : Set E} {L : ℝ}
    (hdom : S ⊆ domH) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L * ‖u - v‖) :
    ContinuousOn H S := by
  have hlipOn : LipschitzOnWith (Real.toNNReal L) H domH := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip u hu v hv
  exact hlipOn.continuousOn.mono hdom

end OpNormSup

/-! ### Dual gap functions and Minty characterization -/

section DualGap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real dual gap function $\mathrm{Gap}_{\overline{\mathbb{R}}}(z, H, Q) =
\sup_{x \in Q} \langle H(x), z - x \rangle \in [-\infty, \infty]$ associated to
$\mathrm{VIP}(H, Q)$. -/
noncomputable def dualGapEReal (H : E → E) (Q : Set E) (z : E) : EReal :=
  sSup ((fun x ↦ (⟪H x, z - x⟫_ℝ : EReal)) '' Q)

/-- Explicit `sSup` formula for `dualGapEReal`. -/
theorem dualGapEReal_def (H : E → E) (Q : Set E) (z : E) :
    dualGapEReal H Q z = sSup ((fun x ↦ (⟪H x, z - x⟫_ℝ : EReal)) '' Q) := by rfl

/-- On any nonempty set $Q$, the extended-real dual gap never takes the value $-\infty$. -/
theorem dualGapEReal_ne_bot {H : E → E} {Q : Set E} (hQ : Q.Nonempty) (z : E) :
    dualGapEReal H Q z ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hQ
  have hle : (⟪H x₀, z - x₀⟫_ℝ : EReal) ≤ dualGapEReal H Q z :=
    le_sSup (mem_image_of_mem (fun x ↦ (⟪H x, z - x⟫_ℝ : EReal)) hx₀)
  exact ((EReal.bot_lt_coe _).trans_le hle).ne'

/-- Real-valued dual gap function
$\mathrm{Gap}(z, H, Q) = \sup_{x \in Q} \langle H(x), z - x \rangle$ associated to
$\mathrm{VIP}(H, Q)$. -/
noncomputable def dualGap (H : E → E) (Q : Set E) (z : E) : ℝ :=
  sSup ((fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q)

/-- Explicit `sSup` formula for `dualGap`. -/
theorem dualGap_def (H : E → E) (Q : Set E) (z : E) :
    dualGap H Q z = sSup ((fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q) := by rfl

/-- If $Q$ is metrically bounded and $H$ is $L_H$-Lipschitz on $\mathrm{domH} \supseteq Q$ with
$L_H \ge 0$, then $\{\langle H(x), z - x \rangle \mid x \in Q\}$ is bounded above for every $z$. -/
theorem bddAbove_inner_sub_image_of_isBounded_of_lipschitz {H : E → E} {Q domH : Set E} {L_H : ℝ}
    (hQ : Bornology.IsBounded Q) (hdom : Q ⊆ domH) (hL : 0 ≤ L_H)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) (z : E) :
    BddAbove ((fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q) := by
  rcases Q.eq_empty_or_nonempty with rfl | _
  · simp
  · have hnorm_bdd := bddAbove_norm_image_of_isBounded_of_lipschitz hQ hdom hL hlip
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hQ
    refine ⟨opNormSup H Q * (‖z‖ + R), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hcs : ⟪H x, z - x⟫_ℝ ≤ ‖H x‖ * ‖z - x‖ := real_inner_le_norm _ _
    have hzx : ‖z - x‖ ≤ ‖z‖ + R := (norm_sub_le z x).trans (add_le_add_right (hR x hx) ‖z‖)
    have hHx : ‖H x‖ ≤ opNormSup H Q := norm_le_opNormSup hx hnorm_bdd
    exact hcs.trans (mul_le_mul hHx hzx (norm_nonneg _) (opNormSup_nonneg H Q))

/-- When $Q$ is nonempty and $\{\langle H(x), z - x \rangle \mid x \in Q\}$ is bounded above, the
coerced real dual gap `(dualGap H Q z : EReal)` agrees with `dualGapEReal H Q z`. -/
theorem coe_dualGap_eq_dualGapEReal {H : E → E} {Q : Set E} {z : E} (hQ : Q.Nonempty)
    (hbdd : BddAbove ((fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q)) :
    (dualGap H Q z : EReal) = dualGapEReal H Q z := by
  rw [dualGap_def, dualGapEReal_def]
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨q, hsup_lt, hq_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hq_ub : ∀ r ∈ (fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q, r ≤ q := by
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_sSup (mem_image_of_mem _ hx)).trans hsup_lt.le)
    exact (EReal.coe_lt_coe_iff.mp hq_lt).not_ge (csSup_le (hQ.image _) hq_ub)
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd (mem_image_of_mem _ hx))

/-- Coercion agreement `(dualGap H Q z : EReal) = dualGapEReal H Q z` when $Q$ is nonempty and
bounded and $H$ is $L_H$-Lipschitz on $\mathrm{domH} \supseteq Q$. -/
theorem coe_dualGap_eq_dualGapEReal_of_isBounded_of_lipschitz {H : E → E} {Q domH : Set E} {L_H : ℝ}
    (hQ_ne : Q.Nonempty) (hQ_bdd : Bornology.IsBounded Q) (hdom : Q ⊆ domH) (hL : 0 ≤ L_H)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) (z : E) :
    (dualGap H Q z : EReal) = dualGapEReal H Q z :=
  coe_dualGap_eq_dualGapEReal hQ_ne
    (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hQ_bdd hdom hL hlip z)

/-- Pointwise upper bound $\langle H(x), z - x \rangle \le \mathrm{dualGap}(H, Q, z)$ for $x \in Q$
when the inner-product image is bounded above. -/
theorem inner_le_dualGap {H : E → E} {Q : Set E} {z x : E} (hx : x ∈ Q)
    (hbdd : BddAbove ((fun u ↦ ⟪H u, z - u⟫_ℝ) '' Q)) : ⟪H x, z - x⟫_ℝ ≤ dualGap H Q z :=
  le_csSup hbdd (mem_image_of_mem _ hx)

/-- Least-upper-bound rule for `dualGap` on a nonempty set $Q$. -/
theorem dualGap_le_of_forall_le {H : E → E} {Q : Set E} {z : E} {B : ℝ} (hQ : Q.Nonempty)
    (hB : ∀ x ∈ Q, ⟪H x, z - x⟫_ℝ ≤ B) : dualGap H Q z ≤ B := by
  rw [dualGap_def]; exact csSup_le (hQ.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ hB x hx

/-- For any $z \in Q$, `0 ≤ dualGapEReal H Q z`. -/
theorem dualGapEReal_nonneg_of_mem {H : E → E} {Q : Set E} {z : E} (hz : z ∈ Q) :
    0 ≤ dualGapEReal H Q z := by
  rw [dualGapEReal_def, ← EReal.coe_zero]; exact le_sSup ⟨z, hz, by simp⟩

/-- For any $z \in Q$, if $\{\langle H(x), z - x \rangle \mid x \in Q\}$ is bounded above, then
`0 ≤ dualGap H Q z`. -/
theorem dualGap_nonneg_of_mem {H : E → E} {Q : Set E} {z : E} (hz : z ∈ Q)
    (hbdd : BddAbove ((fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q)) : 0 ≤ dualGap H Q z := by
  simpa only [sub_self, inner_zero_right] using inner_le_dualGap hz hbdd

/-- Nonnegativity `0 ≤ dualGap H Q z` for $z \in Q$ when $Q$ is bounded and $H$ is $L_H$-Lipschitz
on $\mathrm{domH} \supseteq Q$. -/
theorem dualGap_nonneg_of_mem_of_isBounded_of_lipschitz {H : E → E} {Q domH : Set E} {L_H : ℝ}
    {z : E} (hQ : Bornology.IsBounded Q) (hdom : Q ⊆ domH) (hL : 0 ≤ L_H)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) (hz : z ∈ Q) :
    0 ≤ dualGap H Q z :=
  dualGap_nonneg_of_mem hz (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hQ hdom hL hlip z)

/-- Minty dual-gap characterization in `EReal`: if $Q$ is convex, $H$ is monotone and continuous on
$Q$, and $z \in Q$, then `dualGapEReal H Q z = 0` holds if and only if $z$ solves
$\mathrm{VIP}(H, Q)$. -/
theorem dualGapEReal_eq_zero_iff_isVariationalInequalitySol {H : E → E} {Q : Set E}
    (hconv : Convex ℝ Q) (hmono : GameTheory.IsMonotoneOperatorOn Q H) (hcont : ContinuousOn H Q)
    {z : E} (hz : z ∈ Q) :
    dualGapEReal H Q z = 0 ↔ GameTheory.IsVariationalInequalitySol Q H z := by
  rw [GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hcont]
  refine ⟨fun h0 ↦ ⟨hz, fun x hx ↦ ?_⟩, fun ⟨_, hminty⟩ ↦ ?_⟩
  · have hle : (⟪H x, z - x⟫_ℝ : EReal) ≤ ((0 : ℝ) : EReal) := by
      rw [EReal.coe_zero, ← h0, dualGapEReal_def]; exact le_sSup (mem_image_of_mem _ hx)
    have hreal : ⟪H x, z - x⟫_ℝ ≤ 0 := EReal.coe_le_coe_iff.mp hle
    rw [show x - z = -(z - x) by abel, inner_neg_right]; linarith
  · refine le_antisymm ?_ (dualGapEReal_nonneg_of_mem hz)
    rw [dualGapEReal_def]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have hm := hminty x hx
    have hle : ⟪H x, z - x⟫_ℝ ≤ 0 := by
      rw [show z - x = -(x - z) by abel, inner_neg_right]; linarith
    rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.mpr hle

/-- Minty dual-gap characterization in `ℝ`: if $Q$ is convex, $H$ is monotone and continuous on $Q$,
$\{\langle H(x), z - x \rangle \mid x \in Q\}$ is bounded above, and $z \in Q$, then
`dualGap H Q z = 0` holds if and only if $z$ solves $\mathrm{VIP}(H, Q)$. -/
theorem dualGap_eq_zero_iff_isVariationalInequalitySol {H : E → E} {Q : Set E}
    (hconv : Convex ℝ Q) (hmono : GameTheory.IsMonotoneOperatorOn Q H) (hcont : ContinuousOn H Q)
    {z : E} (hbdd : BddAbove ((fun x ↦ ⟪H x, z - x⟫_ℝ) '' Q)) (hz : z ∈ Q) :
    dualGap H Q z = 0 ↔ GameTheory.IsVariationalInequalitySol Q H z := by
  rw [← dualGapEReal_eq_zero_iff_isVariationalInequalitySol hconv hmono hcont hz,
    ← coe_dualGap_eq_dualGapEReal ⟨z, hz⟩ hbdd, ← EReal.coe_zero, EReal.coe_eq_coe_iff]

end DualGap

/-! ### Weak sharpness and distance-gap bounds -/

section WeakSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate asserting that $Q$ is $\sigma$-weakly sharp of order $M \ge 1$ with respect to
$(F, X)$, i.e., $\sigma > 0$, $M \ge 1$, and
$\sigma \, \mathrm{dist}(y, Q)^M \le \langle F(x), y - x \rangle$ for all $x \in Q$ and
$y \in X$. -/
def IsWeaklySharpVISolSet (F : E → E) (X Q : Set E) (σ M : ℝ) : Prop :=
  0 < σ ∧ 1 ≤ M ∧ ∀ x ∈ Q, ∀ y ∈ X, σ * Metric.infDist y Q ^ M ≤ ⟪F x, y - x⟫_ℝ

/-- Definitional equality for `IsWeaklySharpVISolSet`. -/
theorem isWeaklySharpVISolSet_def (F : E → E) (X Q : Set E) (σ M : ℝ) :
    IsWeaklySharpVISolSet F X Q σ M =
      (0 < σ ∧ 1 ≤ M ∧ ∀ x ∈ Q, ∀ y ∈ X, σ * Metric.infDist y Q ^ M ≤ ⟪F x, y - x⟫_ℝ) := by rfl

@[simp, grind =]
theorem isWeaklySharpVISolSet_iff {F : E → E} {X Q : Set E} {σ M : ℝ} :
    IsWeaklySharpVISolSet F X Q σ M ↔
      0 < σ ∧ 1 ≤ M ∧ ∀ x ∈ Q, ∀ y ∈ X, σ * Metric.infDist y Q ^ M ≤ ⟪F x, y - x⟫_ℝ := Iff.rfl

/-- Positivity `0 < σ` of the weak-sharpness modulus. -/
theorem IsWeaklySharpVISolSet.sigma_pos {F : E → E} {X Q : Set E} {σ M : ℝ}
    (h : IsWeaklySharpVISolSet F X Q σ M) : 0 < σ := h.1

/-- Exponent bound `1 ≤ M` of a weakly sharp solution set. -/
theorem IsWeaklySharpVISolSet.one_le_order {F : E → E} {X Q : Set E} {σ M : ℝ}
    (h : IsWeaklySharpVISolSet F X Q σ M) : 1 ≤ M := h.2.1

/-- Pointwise weak-sharpness lower bound `σ * Metric.infDist y Q ^ M ≤ ⟪F x, y - x⟫_ℝ`. -/
theorem IsWeaklySharpVISolSet.bound {F : E → E} {X Q : Set E} {σ M : ℝ}
    (h : IsWeaklySharpVISolSet F X Q σ M) {x y : E} (hx : x ∈ Q) (hy : y ∈ X) :
    σ * Metric.infDist y Q ^ M ≤ ⟪F x, y - x⟫_ℝ := h.2.2 x hx y hy

/-- Extended-real lower bound $-\mathrm{opNormSup}(H, Q) \, \mathrm{dist}(y, Q) \le
\mathrm{dualGapEReal}(H, Q, y)$ for all $y \in E$ when $Q$ is nonempty and $\|H\|$ is bounded above
on $Q$. -/
theorem neg_opNormSup_mul_infDist_le_dualGapEReal {H : E → E} {Q : Set E} (hQ : Q.Nonempty)
    (hbddH : BddAbove ((fun x ↦ ‖H x‖) '' Q)) (y : E) :
    ((-opNormSup H Q * Metric.infDist y Q : ℝ) : EReal) ≤ dualGapEReal H Q y := by
  by_contra! hlt
  obtain ⟨r, hsup_lt, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hr_lt_real : r < -opNormSup H Q * Metric.infDist y Q := EReal.coe_lt_coe_iff.mp hr_lt
  have hub : ∀ x ∈ Q, ⟪H x, y - x⟫_ℝ ≤ r := fun x hx ↦
    EReal.coe_le_coe_iff.mp ((le_sSup (mem_image_of_mem _ hx)).trans hsup_lt.le)
  rcases eq_or_lt_of_le (opNormSup_nonneg H Q) with hB0 | hBpos
  · obtain ⟨x₀, hx₀⟩ := hQ
    have hHx₀_nonpos : ‖H x₀‖ ≤ 0 := (norm_le_opNormSup hx₀ hbddH).trans hB0.symm.le
    have hHx₀ : H x₀ = 0 := norm_le_zero_iff.mp hHx₀_nonpos
    have h0_le_r : 0 ≤ r := by simpa only [hHx₀, inner_zero_left] using hub x₀ hx₀
    have hr_neg : r < 0 := by simpa only [← hB0, neg_zero, zero_mul] using hr_lt_real
    exact hr_neg.not_ge h0_le_r
  · have hdist_lb : ∀ x ∈ Q, (-r) / opNormSup H Q ≤ dist y x := by
      intro x hx
      rw [div_le_iff₀ hBpos, mul_comm, dist_eq_norm]
      have hcs : -⟪H x, y - x⟫_ℝ ≤ ‖H x‖ * ‖y - x‖ := by
        have h1 : ⟪-H x, y - x⟫_ℝ ≤ ‖-H x‖ * ‖y - x‖ := real_inner_le_norm _ _
        simpa only [inner_neg_left, norm_neg] using h1
      have hmul : ‖H x‖ * ‖y - x‖ ≤ opNormSup H Q * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (norm_le_opNormSup hx hbddH) (norm_nonneg _)
      linarith [hub x hx]
    have hinf : (-r) / opNormSup H Q ≤ Metric.infDist y Q := (Metric.le_infDist hQ).mpr hdist_lb
    rw [div_le_iff₀ hBpos] at hinf
    linarith

/-- Real lower bound $-\mathrm{opNormSup}(H, Q) \, \mathrm{dist}(y, Q) \le
\mathrm{dualGap}(H, Q, y)$ when $Q$ is nonempty and both $\{\|H(x)\| \mid x \in Q\}$ and
$\{\langle H(x), y - x \rangle \mid x \in Q\}$ are bounded above. -/
theorem neg_opNormSup_mul_infDist_le_dualGap {H : E → E} {Q : Set E} {y : E} (hQ : Q.Nonempty)
    (hbddH : BddAbove ((fun x ↦ ‖H x‖) '' Q))
    (hbddGap : BddAbove ((fun x ↦ ⟪H x, y - x⟫_ℝ) '' Q)) :
    -opNormSup H Q * Metric.infDist y Q ≤ dualGap H Q y := by
  rw [← EReal.coe_le_coe_iff, coe_dualGap_eq_dualGapEReal hQ hbddGap]
  exact neg_opNormSup_mul_infDist_le_dualGapEReal hQ hbddH y

/-- Real lower bound $-\mathrm{opNormSup}(H, Q) \, \mathrm{dist}(y, Q) \le
\mathrm{dualGap}(H, Q, y)$ when $Q$ is nonempty and bounded and $H$ is $L_H$-Lipschitz on
$\mathrm{domH} \supseteq Q$. -/
theorem neg_opNormSup_mul_infDist_le_dualGap_of_isBounded_of_lipschitz {H : E → E}
    {Q domH : Set E} {L_H : ℝ} (hQ_ne : Q.Nonempty) (hQ_bdd : Bornology.IsBounded Q)
    (hdom : Q ⊆ domH) (hL : 0 ≤ L_H)
    (hlip : ∀ u ∈ domH, ∀ v ∈ domH, ‖H u - H v‖ ≤ L_H * ‖u - v‖) (y : E) :
    -opNormSup H Q * Metric.infDist y Q ≤ dualGap H Q y :=
  neg_opNormSup_mul_infDist_le_dualGap hQ_ne
    (bddAbove_norm_image_of_isBounded_of_lipschitz hQ_bdd hdom hL hlip)
    (bddAbove_inner_sub_image_of_isBounded_of_lipschitz hQ_bdd hdom hL hlip y)

/-- Under $\sigma$-weak sharpness of order $M \ge 1$ on nonempty $Q \subseteq X$, every $y \in X$
with bounded inner-product image satisfies
$0 \le \mathrm{dist}(y, Q) \le (\mathrm{dualGap}(F, X, y) / \sigma)^{1 / M}$. -/
theorem infDist_nonneg_and_le_dualGap_div_rpow_of_isWeaklySharpVISolSet {F : E → E}
    {X Q : Set E} {σ M : ℝ} {y : E} (hQ : Q.Nonempty) (hQX : Q ⊆ X)
    (hbdd : BddAbove ((fun z ↦ ⟪F z, y - z⟫_ℝ) '' X))
    (hsharp : IsWeaklySharpVISolSet F X Q σ M) (hy : y ∈ X) :
    0 ≤ Metric.infDist y Q ∧ Metric.infDist y Q ≤ (dualGap F X y / σ) ^ (1 / M) := by
  refine ⟨Metric.infDist_nonneg, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hQ
  have hσ : 0 < σ := hsharp.sigma_pos
  have hM : 0 < M := lt_of_lt_of_le one_pos hsharp.one_le_order
  have h1 : σ * Metric.infDist y Q ^ M ≤ dualGap F X y :=
    (hsharp.bound hx₀ hy).trans (inner_le_dualGap (hQX hx₀) hbdd)
  have hdiv : Metric.infDist y Q ^ M ≤ dualGap F X y / σ :=
    (le_div_iff₀ hσ).mpr (by linarith)
  have hgap_nonneg : 0 ≤ dualGap F X y / σ :=
    (Real.rpow_nonneg Metric.infDist_nonneg M).trans hdiv
  rw [one_div]
  exact (Real.le_rpow_inv_iff_of_pos Metric.infDist_nonneg hgap_nonneg hM).mpr hdiv

/-- Combined lower bound $-\frac{\mathrm{opNormSup}(H, Q)}{\sigma^{1 / M}}
\mathrm{dualGap}(F, X, y)^{1 / M} \le \mathrm{dualGap}(H, Q, y)$ for $y \in X$ under
$\sigma$-weak sharpness of order $M \ge 1$ on nonempty $Q \subseteq X$. -/
theorem neg_opNormSup_div_rpow_mul_dualGap_rpow_le_dualGap {F H : E → E} {X Q : Set E}
    {σ M : ℝ} {y : E} (hQ : Q.Nonempty) (hQX : Q ⊆ X)
    (hbddH : BddAbove ((fun x ↦ ‖H x‖) '' Q))
    (hbddGapH : BddAbove ((fun x ↦ ⟪H x, y - x⟫_ℝ) '' Q))
    (hbddGapF : BddAbove ((fun z ↦ ⟪F z, y - z⟫_ℝ) '' X))
    (hsharp : IsWeaklySharpVISolSet F X Q σ M) (hy : y ∈ X) :
    -(opNormSup H Q / σ ^ (1 / M)) * dualGap F X y ^ (1 / M) ≤ dualGap H Q y := by
  have hσ : 0 < σ := hsharp.sigma_pos
  have hgapF_nonneg : 0 ≤ dualGap F X y := dualGap_nonneg_of_mem hy hbddGapF
  have hdist :=
    (infDist_nonneg_and_le_dualGap_div_rpow_of_isWeaklySharpVISolSet hQ hQX hbddGapF hsharp hy).2
  have hdist_eq :
      (dualGap F X y / σ) ^ (1 / M) = dualGap F X y ^ (1 / M) / σ ^ (1 / M) :=
    Real.div_rpow hgapF_nonneg hσ.le (1 / M)
  have hmul : opNormSup H Q * Metric.infDist y Q ≤
      (opNormSup H Q / σ ^ (1 / M)) * dualGap F X y ^ (1 / M) := by
    calc opNormSup H Q * Metric.infDist y Q
        ≤ opNormSup H Q * (dualGap F X y ^ (1 / M) / σ ^ (1 / M)) :=
          mul_le_mul_of_nonneg_left (hdist_eq ▸ hdist) (opNormSup_nonneg H Q)
      _ = (opNormSup H Q / σ ^ (1 / M)) * dualGap F X y ^ (1 / M) := by ring
  have hlb := neg_opNormSup_mul_infDist_le_dualGap hQ hbddH hbddGapH
  linarith

end WeakSharpness

/-! ### Auxiliary projection and constrained quadratic minimization results -/

section HilbertProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Orthogonal projection theorem on nonempty closed convex subsets of a complete real inner product
space: there exists a unique point $p \in X$ minimizing $\|x - p\|$ over $X$. -/
theorem existsUnique_mem_and_norm_sub_le {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (x : E) :
    ∃! p, p ∈ X ∧ ∀ y ∈ X, ‖x - p‖ ≤ ‖x - y‖ := by
  have hunp : x ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact mem_univ x
  simpa only [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff,
    Metric.mem_metricProjSet_iff_norm] using hunp

/-- On any nonempty closed convex subset $X$ of a complete real inner product space,
`Metric.nearestPointProj X x` coincides with `GameTheory.hilbertProjection`. -/
theorem nearestPointProj_eq_hilbertProjection {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (x : E) :
    Metric.nearestPointProj X x =
      GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv x := by
  have hunp : x ∈ Metric.unpSet X := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hX_ne hX_closed hX_conv]
    exact mem_univ x
  symm
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hX_conv]
  exact ⟨GameTheory.hilbertProjection_mem X hX_ne hX_closed.isComplete hX_conv x,
    fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hX_ne hX_closed.isComplete hX_conv x hy⟩

/-- Variational obtuse-angle characterization of `Metric.nearestPointProj` onto a nonempty closed
convex set $X$: $z = P_X(x)$ if and only if $z \in X$ and $\langle x - z, x' - z \rangle \le 0$ for
all $x' \in X$. -/
theorem eq_nearestPointProj_iff_inner_le_zero {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {x z : E} :
    z = Metric.nearestPointProj X x ↔ z ∈ X ∧ ∀ x' ∈ X, ⟪x - z, x' - z⟫_ℝ ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hX_ne hX_closed hX_conv x,
    GameTheory.eq_hilbertProjection_iff hX_ne hX_closed.isComplete hX_conv]

/-- For any nonempty closed convex set $X$, `Metric.nearestPointProj X x` belongs to $X$. -/
theorem nearestPointProj_mem_of_isClosed_convex {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (x : E) :
    Metric.nearestPointProj X x ∈ X := by
  rw [nearestPointProj_eq_hilbertProjection hX_ne hX_closed hX_conv x]
  exact GameTheory.hilbertProjection_mem X hX_ne hX_closed.isComplete hX_conv x

/-- Obtuse-angle inequality $\langle x - P_X(x), x' - P_X(x) \rangle \le 0$ for $x' \in X$. -/
theorem inner_sub_nearestPointProj_le_zero {X : Set E} (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (x : E) {x' : E} (hx' : x' ∈ X) :
    ⟪x - Metric.nearestPointProj X x, x' - Metric.nearestPointProj X x⟫_ℝ ≤ 0 := by
  rw [nearestPointProj_eq_hilbertProjection hX_ne hX_closed hX_conv x]
  exact GameTheory.inner_hilbertProjection_le_zero hX_ne hX_closed.isComplete hX_conv x hx'

/-- Non-expansiveness $\|P_X(u) - P_X(v)\| \le \|u - v\|$ of the orthogonal projection onto a
nonempty closed convex set $X$. -/
theorem norm_nearestPointProj_sub_le {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (u v : E) :
    ‖Metric.nearestPointProj X u - Metric.nearestPointProj X v‖ ≤ ‖u - v‖ := by
  rw [nearestPointProj_eq_hilbertProjection hX_ne hX_closed hX_conv u,
    nearestPointProj_eq_hilbertProjection hX_ne hX_closed hX_conv v]
  have hlip := GameTheory.lipschitzWith_one_hilbertProjection X hX_ne hX_closed.isComplete hX_conv
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hlip.dist_le_mul u v

/-- Contraction to points inside $X$: for $y \in X$, $\|P_X(u) - y\| \le \|u - y\|$. -/
theorem norm_nearestPointProj_sub_le_of_mem {X : Set E} (hX_closed : IsClosed X)
    (hX_conv : Convex ℝ X) (u : E) {y : E} (hy : y ∈ X) :
    ‖Metric.nearestPointProj X u - y‖ ≤ ‖u - y‖ := by
  have h1 := norm_nearestPointProj_sub_le ⟨y, hy⟩ hX_closed hX_conv u y
  rwa [Metric.nearestPointProj_of_mem hy] at h1

end HilbertProjection

section QuadraticMin

private theorem mul_div_add_mul_sq_le_add_mul_sq {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : c ≤ s + t) :
    a * b / (a + b) * c ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
  have hst_nonneg : 0 ≤ s + t := add_nonneg hs ht
  have hcsq : c ^ 2 ≤ (s + t) ^ 2 := by
    nlinarith [mul_le_mul hst hst hc hst_nonneg]
  have hcoef_nonneg : 0 ≤ a * b / (a + b) := div_nonneg (mul_nonneg ha hb) hab.le
  calc a * b / (a + b) * c ^ 2
      ≤ a * b / (a + b) * (s + t) ^ 2 := mul_le_mul_of_nonneg_left hcsq hcoef_nonneg
    _ ≤ a * s ^ 2 + b * t ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hab]
        have hdiff :
            (a * s ^ 2 + b * t ^ 2) * (a + b) - a * b * (s + t) ^ 2 = (a * s - b * t) ^ 2 := by
          ring
        nlinarith [sq_nonneg (a * s - b * t)]

/-- Closed-form attainment of the constrained quadratic minimum
$\min \{a s^2 + b t^2 \mid s, t \ge 0,\; s + t \ge c\} = \frac{a b}{a + b} c^2$ for $a, b \ge 0$
with $a + b > 0$ and $c \ge 0$. -/
theorem isLeast_quad_add_of_sum_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 0 ≤ c) :
    IsLeast {v : ℝ | ∃ s ≥ 0, ∃ t ≥ 0, c ≤ s + t ∧ v = a * s ^ 2 + b * t ^ 2}
      (a * b / (a + b) * c ^ 2) := by
  have hab_ne : a + b ≠ 0 := hab.ne'
  refine ⟨⟨b * c / (a + b), div_nonneg (mul_nonneg hb hc) hab.le,
    a * c / (a + b), div_nonneg (mul_nonneg ha hc) hab.le, ?_, by field_simp; ring⟩, ?_⟩
  · exact (show b * c / (a + b) + a * c / (a + b) = c by field_simp; ring).ge
  · rintro v ⟨s, hs, t, ht, hst, rfl⟩
    exact mul_div_add_mul_sq_le_add_mul_sq ha hb hab hc hs ht hst

/-- Infimum formulation $\inf \{a s^2 + b t^2 \mid s, t \ge 0,\; s + t \ge c\} =
\frac{a b}{a + b} c^2$ for $a, b \ge 0$ with $a + b > 0$ and $c \ge 0$. -/
theorem sInf_quad_add_of_sum_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 0 ≤ c) :
    sInf {v : ℝ | ∃ s ≥ 0, ∃ t ≥ 0, c ≤ s + t ∧ v = a * s ^ 2 + b * t ^ 2} =
      a * b / (a + b) * c ^ 2 :=
  (isLeast_quad_add_of_sum_ge ha hb hab hc).csInf_eq

end QuadraticMin

end Papers.arxiv_2507_16640
