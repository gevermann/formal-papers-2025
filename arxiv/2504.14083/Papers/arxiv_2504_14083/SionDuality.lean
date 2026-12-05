module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2504_14083.Defs
public import Papers.arxiv_2504_14083.SchurComplement

import PaperLib.Optimization.Minimax.SionMinimax
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Sion Minimax Duality, Kernel Alignment, Bounded Multipliers, and Violation Bounds

Formalization of Section `\S Duality in SCQPs` (Lemmas 0--4, their corollaries, and the
constrained-vs-unconstrained dual equivalence) of `arXiv:2504.14083` (*Inferring Structure via
Duality for Photonic Inverse Design*). Here the boundary-feasibility criterion and quantitative
violation bound (`Lemma 4`) hold for all $\bm{x} \in S_{\mathtt{P}}$ and arbitrary $\bm{A}_o$
without assuming positive primal value or $\bm{A}_o = \bm{0}$.

## Main declarations

- **Lemma 0**: `sionVal_eq_dualVal`, `exists_isMax_sionFun`.
- **Constrained vs. unconstrained dual**: `unconstrainedDualVal`, `dualVal_eq_unconstrainedDualVal`,
  `exists_unconstrainedMax_lt_of_not_mem_kappaSet`,
  `exists_unconstrainedDual_lt_of_not_mem_kappaSet`.
- **Lemma 1 and corollary**: `sionFun_eq_eval_of_mem_feasibleSet`, `sionFun_eq_eval_of_linear`,
  `convexHullFeasible_subset_sionSet`, `primalVal_eq_sSup_convexHullFeasible_of_linear`,
  `isStronglyDual_of_sionSet_eq_convexHullFeasible_of_linear`.
- **Sharp Lemma 2 and corollaries**: `pinvDualPrimal`, `isMaxOn_univ_lagrangian_iff`,
  `isMaxOn_kappaSet_pinvDualPrimal`, `sub_mem_ker_of_isMaxOn_lagrangian`,
  `sub_mem_ker_of_mem_kappaSet_of_mem_range`, `sub_mem_sup_ker_of_isMinOn_dualFun`,
  `starProjection_pinvDualPrimal_eq_of_isMinOn_dualFun`, `sub_mem_iInf_ker_of_isMaxOn_sionFun`.
- **Lemma 3 and repaired remark**: `boundedDualCone`, `boundedSionFun`,
  `exists_boundedDualCone_sionVal_eq`, `exists_delta_of_zero_mem_interior_kappaSet`,
  `not_exists_delta_of_zero_not_mem_feasibleSet`.
- **Lemma 4, violation bounds, and boundary strong duality**:
  `eval_nonneg_of_mem_sionSet_of_recessionCone`,
  `forall_eval_nonneg_of_mem_sionSet_of_posDef_eq_zero`, `violation_bound_of_mem_sionSet`,
  `violation_bound_eigenvalues_of_mem_sionSet`,
  `sionSet_inter_kappaZero_eq_feasibleSet_inter_kappaZero`,
  `sionSet_inter_frontier_eq_feasibleSet_inter_frontier`,
  `isStronglyDual_of_isMaxOn_sionFun_boundary`, `isStronglyDual_of_isMaxOn_sionFun_frontier`.
  (All in namespace `Optimization.CompactQCQP`.)

## Source correspondence

- `arXiv:2504.14083` (`verlan.tex`), `\S Duality in SCQPs`: lines 277--286 (unconstrained dual),
  eq. `\label{sion}` / Lemma 0 (lines 328--359), Lemma 1 & Corollary (lines 361--382),
  Lemma 2 & Corollary (lines 384--409), Lemma 3 & Remark (lines 411--440), Lemma 4 & Remark
  (lines 442--457).

## Formalization Notes

- **Lemma 2 (`verlan.tex` lines 384--407)**: lines 385 and 406 write
  $\ker \bm{A}_{\bm{\phi}_{\circledast}}$ instead of $\ker \bm{A}_{\bm{\psi}_{\circledast}} =
  \ker(\bm{A}_o + \bm{A}_{\bm{\phi}_{\circledast}})$ (contrast lines 387 and 390); line 394
  assumes $\bm{x}_{\circledast} = \bm{A}_{\bm{\psi}_{\circledast}}^{\dagger}
  \bm{s}_{\bm{\psi}_{\circledast}}$ maximizes $\mathcal{L}(\bm{\phi}_{\circledast}, \cdot)$ on
  $F_{\bm{\kappa}}$, which requires $\bm{s}_{\bm{\psi}_{\circledast}} \in
  \mathrm{range}(\bm{A}_{\bm{\psi}_{\circledast}})$ and $\bm{x}_{\circledast} \in
  F_{\bm{\kappa}}$ in the singular case; line 387's "complement of $\cup$" refers to
  $(\ker \bm{A}_{\bm{\psi}_{\circledast a}} + \ker \bm{A}_{\bm{\psi}_{\circledast b}})^\perp$.
- **Lemma 3 and Remark (lines 428--440)**: line 429 claims $\bm{\phi} \in \Psi_{\mathtt{P}}
  \Rightarrow \bm{\phi} / \|\bm{\phi}\| \in \Phi_{\mathtt{P}}^1$ (valid when $\bm{A}_o \preceq
  \bm{0}$); for general $\bm{A}_o$, normalized directions approach $\Phi_{\mathtt{P}}^1$ as
  $\|\bm{\phi}\| \to \infty$ so a finite $b > 0$ still exists. At line 439, $c_{\bm{\phi}} > 0
  \lor \bm{s}_{\bm{\phi}} \neq \bm{0}$ on $\partial \Phi_{\mathtt{P}}^1$ does not force
  $\max_{F_{\bm{\kappa}}} f_{\bm{\phi}} > 0$ without $0 \in \mathrm{int}(F_{\bm{\kappa}})$ and
  $0 \in F_{\mathtt{P}}$ (`not_exists_delta_of_zero_not_mem_feasibleSet`).
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

open Filter Set Topology
open scoped ComplexOrder _root_.Matrix

noncomputable section

namespace Optimization

namespace CompactQCQP

section Helpers

private lemma biInf_ereal_eq_bot_of_unboundedBelow {α : Type*} {s : Set α} {f : α → ℝ}
    (h : ∀ r : ℝ, ∃ x ∈ s, f x < r) : (⨅ x ∈ s, (f x : EReal)) = ⊥ := by
  rw [eq_bot_iff, le_bot_iff, iInf_eq_bot]
  intro b hb
  induction b using EReal.rec with
  | bot => exact absurd hb (lt_irrefl _)
  | coe r => obtain ⟨x, hx, hlt⟩ := h r; exact ⟨x, by simp [hx, EReal.coe_lt_coe_iff.mpr hlt]⟩
  | top => obtain ⟨x, hx, _⟩ := h 0; exact ⟨x, by simp [hx, EReal.coe_lt_top]⟩

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (b : EReal) + (ε : EReal)) : a ≤ (b : EReal) := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | coe c =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (by simpa only [← EReal.coe_add] using h ε hε))
  | top =>
    have h1 := h 1 zero_lt_one
    rw [← EReal.coe_add] at h1
    exact False.elim ((EReal.coe_lt_top _).not_ge h1)

private lemma ereal_coe_sInf_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · exact le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  · obtain ⟨x₀, hx₀⟩ := hs
    have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
    obtain ⟨b, hb⟩ := hbdd
    have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe b)
        (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩))).ne'
    have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hm]
    refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma sSup_eq_of_isMaxOn {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hne : K.Nonempty) {f : α → ℝ} (hf : Continuous f)
    {x : α} (hx : x ∈ K) (hmax : IsMaxOn f K x) : sSup (f '' K) = f x :=
  le_antisymm (csSup_le (hne.image f) fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸ hmax hy)
    (le_csSup (hK.image hf).bddAbove ⟨x, hx, rfl⟩)

private lemma sInf_eq_of_isMinOn {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hne : K.Nonempty) {f : α → ℝ} (hf : Continuous f)
    {x : α} (hx : x ∈ K) (hmin : IsMinOn f K x) : sInf (f '' K) = f x :=
  le_antisymm (csInf_le (hK.image hf).bddBelow ⟨x, hx, rfl⟩)
    (le_csInf (hne.image f) fun _ ⟨_, hy, hEq⟩ ↦ hEq ▸ hmin hy)

private lemma exists_pos_forall_ge_add_smul_posDef {n : Type*} [Finite n]
    {M K : Matrix n n ℂ} (hM : M.IsHermitian) (hK : K.PosDef) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, (M + t • K).PosDef := by
  let f : ℝ → selfAdjoint (Matrix n n ℂ) := fun ε ↦ ⟨ε • M + K,
    Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        star_trivial, hM.eq, hK.isHermitian.eq]⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((continuous_id.smul continuous_const).add continuous_const) _
  have hopen := IsOpen.preimage hf_cont Matrix.isOpen_setOfPred_posDef_selfAdjoint
  have hf0 : (0 : ℝ) ∈ f ⁻¹' {A : selfAdjoint (Matrix n n ℂ) | (A : Matrix n n ℂ).PosDef} := by
    simpa [f] using hK
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hf0)
  let t₀ : ℝ := (δ / 2)⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr (half_pos hδ_pos)
  have ht₀_def : (M + t₀ • K).PosDef := by
    have hEq : M + t₀ • K = t₀ • (f (δ / 2) : Matrix n n ℂ) := by
      dsimp only [f, t₀]
      rw [smul_add, smul_smul, inv_mul_cancel₀ (half_pos hδ_pos).ne', one_smul]
    exact hEq ▸ (hball (by simp [abs_of_pos hδ_pos, hδ_pos]) :
      (f (δ / 2) : Matrix n n ℂ).PosDef).smul ht₀_pos
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_⟩
  rw [show M + t • K = (M + t₀ • K) + (t - t₀) • K by rw [add_assoc, ← add_smul, add_sub_cancel]]
  exact ht₀_def.add_posSemidef (hK.posSemidef.smul (sub_nonneg.mpr ht))

private lemma re_star_dotProduct_mulVec_comm {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u v : n → ℂ) :
    (star u ⬝ᵥ A *ᵥ v).re = (star v ⬝ᵥ A *ᵥ u).re := by
  have hconj : star (star v ⬝ᵥ A *ᵥ u) = star u ⬝ᵥ A *ᵥ v := by
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, star_star, hA.eq, Matrix.dotProduct_mulVec]
  rw [← hconj, Complex.star_def, Complex.conj_re]

private lemma re_star_mulVec_dotProduct {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u v : n → ℂ) :
    (star (A *ᵥ u) ⬝ᵥ v).re = (star u ⬝ᵥ A *ᵥ v).re := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

private lemma continuous_re_star_dotProduct_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Continuous (fun v : EuclideanSpace ℂ n ↦ (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re) := by
  have hcoord : ∀ i : n, Continuous (fun v : EuclideanSpace ℂ n ↦ v.ofLp i) :=
    fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℂ))
  simp only [dotProduct, Matrix.mulVec]; fun_prop

private lemma continuous_re_star_dotProduct_compositeQuad_mulVec {J n : Type*} [Fintype J]
    [Fintype n] (P : CompactQCQP J n) :
    Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦
      (star p.2.ofLp ⬝ᵥ (P.compositeQuad p.1).A *ᵥ p.2.ofLp).re) := by
  have hA : Continuous (fun u : J → ℝ ↦ (P.compositeQuad u).A) := by
    simp_rw [P.A_compositeQuad]; fun_prop
  have hcoord : ∀ i : n, Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦ p.2.ofLp i) :=
    fun i ↦ (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : n ↦ ℂ)).comp continuous_snd)
  have hmat : ∀ i j : n, Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦
      (P.compositeQuad p.1).A i j) := fun i j ↦
    ((continuous_apply j).comp (continuous_apply i)).comp (hA.comp continuous_fst)
  simp only [dotProduct, Matrix.mulVec]; fun_prop

private lemma continuous_eval_compositeQuad {J n : Type*} [Fintype J] [Fintype n]
    (P : CompactQCQP J n) :
    Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦ (P.compositeQuad p.1).eval p.2) := by
  rw [show (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦ (P.compositeQuad p.1).eval p.2) =
    fun p ↦ ∑ j, p.1 j * (P.con j).eval p.2 from funext fun p ↦ P.eval_compositeQuad p.1 p.2]
  have hterm : ∀ j : J, Continuous (fun p : (J → ℝ) × EuclideanSpace ℂ n ↦
      p.1 j * (P.con j).eval p.2) := fun j ↦
    ((continuous_apply j).comp continuous_fst).mul ((P.con j).continuous_eval.comp continuous_snd)
  fun_prop

private lemma isCompact_unit_sphere_preimage (J : Type*) [Fintype J] :
    IsCompact (WithLp.ofLp '' Metric.sphere (0 : EuclideanSpace ℝ J) 1) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).image (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))

private lemma re_star_dotProduct_mulVec_scale_inv_norm {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) {w : n → ℂ} (hw : w ≠ 0) :
    let v : EuclideanSpace ℂ n := ‖WithLp.toLp 2 w‖⁻¹ • WithLp.toLp 2 w
    v ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1 ∧
      (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re = (‖WithLp.toLp 2 w‖⁻¹) ^ 2 * (star w ⬝ᵥ A *ᵥ w).re := by
  intro v
  have hnorm_pos : 0 < ‖WithLp.toLp 2 w‖ := norm_pos_iff.mpr fun h ↦ hw (congrArg WithLp.ofLp h)
  have hsc : ‖WithLp.toLp 2 w‖⁻¹ • w = ((‖WithLp.toLp 2 w‖⁻¹ : ℝ) : ℂ) • w := by
    ext i; simp [Complex.real_smul]
  refine ⟨by simp [v, norm_smul, hnorm_pos.ne'], ?_⟩
  dsimp only [v]
  rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, hsc, star_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mulVec_smul]
  simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring

end Helpers
section Lemma0
variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

private lemma continuous_lagrangian_fst (x : EuclideanSpace ℂ n) :
    Continuous (fun φ ↦ P.lagrangian φ x) :=
  P.continuous_lagrangian.comp (continuous_id.prodMk continuous_const)

private lemma continuous_lagrangian_snd (φ : J → ℝ) :
    Continuous (fun x ↦ P.lagrangian φ x) :=
  P.continuous_lagrangian.comp (continuous_const.prodMk continuous_id)

private lemma dualVal_eq_iInf_iSup :
    P.dualVal = ⨅ φ ∈ P.dualCone, ⨆ x ∈ P.kappaSet, (P.lagrangian φ x : EReal) := by
  rw [dualVal_def]; exact iInf_congr fun φ ↦ iInf_congr fun _ ↦ P.dualFun_coe_eq_iSup_lagrangian φ

/-- Sion minimax equality: for every compactly-regularized Hermitian QCQP `P`, the Sion value
coincides with the dual value, $\mathtt{S}(\mathtt{P}) = \mathtt{D}(\mathtt{P})$. -/
theorem sionVal_eq_dualVal : P.sionVal = P.dualVal := by
  have hsion : P.sionVal = ⨆ x ∈ P.kappaSet, ⨅ φ ∈ P.dualCone, (P.lagrangian φ x : EReal) := by
    rw [sionVal_def]; exact iSup_congr fun x ↦ iSup_congr fun _ ↦ P.sionFun_def x
  rw [hsion, P.dualVal_eq_iInf_iSup]
  exact Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    P.kappaSet_nonempty P.convex_kappaSet P.isCompact_kappaSet
    (fun y _ ↦ (P.continuous_lagrangian_fst y).continuousOn)
    (fun y _ ↦ P.convexOn_lagrangian_left y P.convex_dualCone)
    (fun φ _ ↦ (P.continuous_lagrangian_snd φ).continuousOn)
    (fun _ hφ ↦ (P.concaveOn_lagrangian hφ).subset (Set.subset_univ _) P.convex_kappaSet)

/-- **Attainment of the Sion program**: every compactly-regularized Hermitian QCQP `P` admits
a maximizer `xStar ∈ P.kappaSet` attaining `P.sionFun xStar = P.sionVal`. -/
theorem exists_isMax_sionFun : ∃ xStar ∈ P.kappaSet, P.sionFun xStar = P.sionVal := by
  obtain ⟨xStar, hxStar, hval⟩ := Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    P.kappaSet_nonempty P.convex_kappaSet P.isCompact_kappaSet
    (fun y _ ↦ (P.continuous_lagrangian_fst y).continuousOn)
    (fun y _ ↦ P.convexOn_lagrangian_left y P.convex_dualCone)
    (fun φ _ ↦ (P.continuous_lagrangian_snd φ).continuousOn)
    (fun _ hφ ↦ (P.concaveOn_lagrangian hφ).subset (Set.subset_univ _) P.convex_kappaSet)
  exact ⟨xStar, hxStar, by rw [sionFun_def, hval, ← P.dualVal_eq_iInf_iSup, ← P.sionVal_eq_dualVal]⟩

end Lemma0

section UnconstrainedDual

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Unconstrained dual program value
$\inf_{\bm{\phi} \in \Psi_{\mathtt{P}}} \sup_{\bm{x} \in \mathbb{C}^n}
\mathcal{L}(\bm{\phi}, \bm{x})$ in `EReal`. -/
def unconstrainedDualVal : EReal :=
  ⨅ φ ∈ P.dualCone, ⨆ x : EuclideanSpace ℂ n, (P.lagrangian φ x : EReal)

lemma unconstrainedDualVal_def :
    P.unconstrainedDualVal =
      ⨅ φ ∈ P.dualCone, ⨆ x : EuclideanSpace ℂ n, (P.lagrangian φ x : EReal) := rfl

private lemma lagrangian_add_smul_kappa (φ : J → ℝ) (t : ℝ) (x : EuclideanSpace ℂ n) :
    P.lagrangian (φ + t • P.κ) x = P.lagrangian φ x + t * P.kappaQuad.eval x := by
  rw [P.lagrangian_eq_eval, P.lagrangian_eq_eval, P.compositeQuad_add, P.compositeQuad_smul,
    ← add_assoc, ComplexQuad.eval_add, ComplexQuad.eval_smul, P.kappaQuad_def]

private lemma add_smul_kappa_mem_dualCone {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    {t : ℝ} (ht : 0 ≤ t) : φ + t • P.κ ∈ P.dualCone := by
  refine ⟨fun j ↦ add_nonneg (hφ.1 j) (mul_nonneg ht (P.κ_nonneg j)), ?_⟩
  rw [P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add, ComplexQuad.A_smul,
    ← add_assoc, ← P.kappaQuad_def]
  exact hφ.2.add (P.posDef_kappaMatrix.posSemidef.smul ht)

private lemma dualVal_le_add_of_dualCone {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    {ε : ℝ} (hε : 0 < ε) :
    P.unconstrainedDualVal ≤ ((P.dualFun φ + ε : ℝ) : EReal) := by
  obtain ⟨x_kmax, _, hkmax⟩ := P.isCompact_kappaSet.exists_isMaxOn P.kappaSet_nonempty
    P.kappaQuad.continuous_eval.continuousOn
  let t₀ : ℝ := ε / (max (P.kappaQuad.eval x_kmax) 0 + 1)
  have ht₀_pos : 0 < t₀ := div_pos hε (by positivity)
  have ht₀_bound : ∀ x ∈ P.kappaSet, t₀ * P.kappaQuad.eval x ≤ ε := fun x hx ↦
    (mul_le_mul_of_nonneg_left ((hkmax hx).trans ((le_max_left _ 0).trans
      (le_add_of_nonneg_right zero_le_one))) ht₀_pos.le).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  obtain ⟨x₀, hx₀⟩ := P.kappaSet_nonempty
  let q₀ : ComplexQuad n := P.obj + P.compositeQuad (φ + t₀ • P.κ)
  let q₁ : ComplexQuad n := ⟨q₀.s, q₀.A, q₀.isHermitian, q₀.c - P.lagrangian φ x₀⟩
  have hq₁_pos : q₁.A.PosDef := by
    dsimp only [q₁, q₀]
    rw [ComplexQuad.A_add, P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add,
      ComplexQuad.A_smul, ← add_assoc, ← P.kappaQuad_def]
    exact Matrix.PosDef.posSemidef_add hφ.2 (P.posDef_kappaMatrix.smul ht₀_pos)
  obtain ⟨R₁, hR₁⟩ := (ComplexQuad.isCompact_feasibleSet_of_posDef
    hq₁_pos).isBounded.subset_closedBall (0 : EuclideanSpace ℂ n)
  obtain ⟨R₂, hR₂⟩ := P.isCompact_kappaSet.isBounded.subset_closedBall (0 : EuclideanSpace ℂ n)
  let Y : Set (EuclideanSpace ℂ n) := Metric.closedBall (0 : EuclideanSpace ℂ n) (max R₁ R₂)
  have hx₀_Y : x₀ ∈ Y := Metric.closedBall_subset_closedBall (le_max_right R₁ R₂) (hR₂ hx₀)
  have hreduce : ∀ t : ℝ, t₀ ≤ t →
      (⨆ x : EuclideanSpace ℂ n, (P.lagrangian (φ + t • P.κ) x : EReal)) =
        ⨆ x ∈ Y, (P.lagrangian (φ + t • P.κ) x : EReal) := fun t ht ↦ by
    refine le_antisymm (iSup_le fun x ↦ ?_)
      (iSup₂_le fun x _ ↦ le_iSup (fun y ↦ (P.lagrangian (φ + t • P.κ) y : EReal)) x)
    by_cases hxY : x ∈ Y
    · exact le_iSup₂_of_le x hxY le_rfl
    · have hq₁_neg : q₁.eval x < 0 := by
        by_contra! hge
        exact hxY (Metric.closedBall_subset_closedBall (le_max_left R₁ R₂) (hR₁ hge))
      have hk_neg : P.kappaQuad.eval x < 0 := by
        by_contra! hge
        exact hxY (Metric.closedBall_subset_closedBall (le_max_right R₁ R₂) (hR₂ hge))
      have hq₁_eq : q₁.eval x = P.lagrangian (φ + t₀ • P.κ) x - P.lagrangian φ x₀ := by
        rw [P.lagrangian_eq_eval, ComplexQuad.eval_def, ComplexQuad.eval_def]
        dsimp only [q₁, q₀]; ring
      have hle_t : P.lagrangian (φ + t • P.κ) x ≤ P.lagrangian (φ + t₀ • P.κ) x := by
        rw [P.lagrangian_add_smul_kappa, P.lagrangian_add_smul_kappa]
        linarith [mul_le_mul_of_nonpos_right ht hk_neg.le]
      have hx₀_ge : P.lagrangian φ x₀ ≤ P.lagrangian (φ + t • P.κ) x₀ := by
        rw [P.lagrangian_add_smul_kappa]
        exact le_add_of_nonneg_right (mul_nonneg (lt_of_lt_of_le ht₀_pos ht).le hx₀)
      exact le_iSup₂_of_le x₀ hx₀_Y (EReal.coe_le_coe_iff.mpr (by linarith))
  have hfun : ∀ x, (fun t : ℝ ↦ P.lagrangian (φ + t • P.κ) x) =
      fun t ↦ P.lagrangian φ x + t * P.kappaQuad.eval x :=
    fun x ↦ funext fun t ↦ P.lagrangian_add_smul_kappa φ t x
  have hminimax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (X := Set.Ici t₀) (Y := Y)
    ⟨x₀, hx₀_Y⟩ (convex_closedBall 0 _) (isCompact_closedBall 0 _)
    (fun x _ ↦ by
      rw [hfun x]; exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
    (fun x _ ↦ by
      rw [hfun x]
      exact (convexOn_const _ (convex_Ici t₀)).add
        (((LinearMap.mul ℝ ℝ).flip (P.kappaQuad.eval x)).convexOn (convex_Ici t₀)))
    (fun t _ ↦ (P.continuous_lagrangian_snd (φ + t • P.κ)).continuousOn)
    (fun t ht ↦ (P.concaveOn_lagrangian
      (P.add_smul_kappa_mem_dualCone hφ (ht₀_pos.le.trans ht))).subset
        (Set.subset_univ _) (convex_closedBall 0 _))
  have hinner : ∀ x ∈ Y, (⨅ t ∈ Set.Ici t₀, (P.lagrangian (φ + t • P.κ) x : EReal)) ≤
      ((P.dualFun φ + ε : ℝ) : EReal) := fun x _ ↦ by
    by_cases hxK : x ∈ P.kappaSet
    · refine iInf₂_le_of_le t₀ le_rfl ?_; rw [P.lagrangian_add_smul_kappa]
      exact EReal.coe_le_coe_iff.mpr (add_le_add (P.le_dualFun φ hxK) (ht₀_bound x hxK))
    · have hk_neg : P.kappaQuad.eval x < 0 := by by_contra! hge; exact hxK hge
      rw [show (⨅ t ∈ Set.Ici t₀, (P.lagrangian (φ + t • P.κ) x : EReal)) = ⊥ from by
        refine biInf_ereal_eq_bot_of_unboundedBelow fun r ↦
          ⟨max t₀ ((r - P.lagrangian φ x - 1) / P.kappaQuad.eval x), le_max_left _ _, ?_⟩
        rw [P.lagrangian_add_smul_kappa]
        have hmul : max t₀ ((r - P.lagrangian φ x - 1) / P.kappaQuad.eval x) *
            P.kappaQuad.eval x ≤ r - P.lagrangian φ x - 1 :=
          (mul_le_mul_of_nonpos_right (le_max_right _ _) hk_neg.le).trans_eq
            (div_mul_cancel₀ _ hk_neg.ne)
        linarith]
      exact bot_le
  calc P.unconstrainedDualVal
      ≤ ⨅ t ∈ Set.Ici t₀, ⨆ x : EuclideanSpace ℂ n, (P.lagrangian (φ + t • P.κ) x : EReal) := by
        rw [unconstrainedDualVal_def]
        exact le_iInf₂ fun t ht ↦ iInf₂_le_of_le (φ + t • P.κ)
          (P.add_smul_kappa_mem_dualCone hφ (ht₀_pos.le.trans ht)) le_rfl
    _ = ⨅ t ∈ Set.Ici t₀, ⨆ x ∈ Y, (P.lagrangian (φ + t • P.κ) x : EReal) :=
          iInf_congr fun t ↦ iInf_congr fun ht ↦ hreduce t ht
    _ = ⨆ x ∈ Y, ⨅ t ∈ Set.Ici t₀, (P.lagrangian (φ + t • P.κ) x : EReal) := hminimax.symm
    _ ≤ ((P.dualFun φ + ε : ℝ) : EReal) := iSup₂_le hinner

/-- Equivalence between the constrained dual value `P.dualVal` (where the inner supremum is
taken over `P.kappaSet`) and the unconstrained dual value `P.unconstrainedDualVal` (over
`EuclideanSpace ℂ n`). -/
theorem dualVal_eq_unconstrainedDualVal : P.dualVal = P.unconstrainedDualVal := by
  refine le_antisymm ?_ ?_
  · rw [dualVal_def, unconstrainedDualVal_def]
    refine le_iInf₂ fun φ hφ ↦ iInf₂_le_of_le φ hφ ?_
    rw [P.dualFun_coe_eq_iSup_lagrangian φ]
    exact iSup₂_le fun x _ ↦ le_iSup (fun y ↦ (P.lagrangian φ y : EReal)) x
  · rw [dualVal_def]
    exact le_iInf₂ fun φ hφ ↦ ereal_le_of_forall_pos_le_add fun ε hε ↦ by
      simpa only [EReal.coe_add] using P.dualVal_le_add_of_dualCone hφ hε

private lemma isMaxOn_univ_lagrangian_mp {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    {x : EuclideanSpace ℂ n} (hmax : IsMaxOn (P.lagrangian φ) Set.univ x) :
    (P.obj.A + (P.compositeQuad φ).A) *ᵥ x.ofLp = (P.obj.s + (P.compositeQuad φ).s).ofLp := by
  let ψ : ComplexQuad n := P.obj + P.compositeQuad φ
  have hψ_psd : ψ.A.PosSemidef := by simpa [ψ, ComplexQuad.A_add] using hφ.2
  have hψ_herm : ψ.A.IsHermitian := hψ_psd.isHermitian
  change ψ.A *ᵥ x.ofLp = ψ.s.ofLp
  let r : n → ℂ := ψ.s.ofLp - ψ.A *ᵥ x.ofLp
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 r
  let N : ℝ := (star r ⬝ᵥ r).re
  let Q : ℝ := (star r ⬝ᵥ ψ.A *ᵥ r).re
  have hN_nonneg : 0 ≤ N := by
    dsimp only [N, dotProduct]; rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (r i).re, sq_nonneg (r i).im]
  have hQ_nonneg : 0 ≤ Q := hψ_psd.re_dotProduct_nonneg r
  have hline : ∀ t : ℝ, ψ.eval (x + t • v) - ψ.eval x = 2 * t * N - t ^ 2 * Q := fun t ↦ by
    have hsm : t • r = (t : ℂ) • r := by ext i; simp [Complex.real_smul]
    have hconj : star (star r ⬝ᵥ ψ.s.ofLp) = star ψ.s.ofLp ⬝ᵥ r := by
      rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
    have hlin : (star ψ.s.ofLp ⬝ᵥ (x + t • v).ofLp).re =
        (star ψ.s.ofLp ⬝ᵥ x.ofLp).re + t * (star r ⬝ᵥ ψ.s.ofLp).re := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, hsm, dotProduct_add,
        dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul,
        show (star ψ.s.ofLp ⬝ᵥ r).re = (star r ⬝ᵥ ψ.s.ofLp).re from
          by rw [← hconj, Complex.star_def, Complex.conj_re]]
    have hq : (star (x + t • v).ofLp ⬝ᵥ ψ.A *ᵥ (x + t • v).ofLp).re =
        (star x.ofLp ⬝ᵥ ψ.A *ᵥ x.ofLp).re + 2 * t * (star r ⬝ᵥ ψ.A *ᵥ x.ofLp).re +
          t ^ 2 * Q := by
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp, hsm, star_add, star_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_add, Matrix.mulVec_smul,
        add_dotProduct, dotProduct_add, dotProduct_add, Complex.add_re, Complex.add_re,
        Complex.add_re]
      simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [re_star_dotProduct_mulVec_comm hψ_herm x.ofLp r]; dsimp only [Q]; ring
    have hN_eq : (star r ⬝ᵥ ψ.s.ofLp).re - (star r ⬝ᵥ ψ.A *ᵥ x.ofLp).re = N := by
      dsimp only [N, r]; rw [dotProduct_sub, Complex.sub_re]
    rw [ComplexQuad.eval_def, ComplexQuad.eval_def, hlin, hq, ← hN_eq]; ring
  have hN_zero : N = 0 := by
    by_contra hne
    let t : ℝ := N / (Q + 1)
    have ht_pos : 0 < t := div_pos (lt_of_le_of_ne hN_nonneg (Ne.symm hne)) (by linarith)
    have hle : P.lagrangian φ (x + t • v) ≤ P.lagrangian φ x := hmax (Set.mem_univ (x + t • v))
    rw [P.lagrangian_eq_eval, P.lagrangian_eq_eval] at hle
    have hdiff := hline t
    have htQ : t * Q < N :=
      (mul_lt_mul_of_pos_left (lt_add_one Q) ht_pos).trans_eq (div_mul_cancel₀ N (by linarith))
    nlinarith
  have hr_zero : r = 0 := by
    ext i
    have hsum_zero : (∑ k : n, ((r k).re ^ 2 + (r k).im ^ 2)) = 0 := by
      simpa [N, dotProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im, sq] using hN_zero
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp
      hsum_zero i (Finset.mem_univ i)
    have hre0 : (r i).re = 0 := by nlinarith [sq_nonneg (r i).re, sq_nonneg (r i).im]
    have him0 : (r i).im = 0 := by nlinarith [sq_nonneg (r i).re, sq_nonneg (r i).im]
    rw [Pi.zero_apply]; exact Complex.ext (by simp [hre0]) (by simp [him0])
  exact (sub_eq_zero.mp hr_zero).symm

/-- **Stationarity characterization of global Lagrangian maximizers**: for `φ ∈ P.dualCone`,
`x` maximizes `P.lagrangian φ` on `Set.univ` if and only if
`(P.obj.A + (P.compositeQuad φ).A) *ᵥ x.ofLp = (P.obj.s + (P.compositeQuad φ).s).ofLp`. -/
theorem isMaxOn_univ_lagrangian_iff {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    (x : EuclideanSpace ℂ n) :
    IsMaxOn (P.lagrangian φ) Set.univ x ↔
      (P.obj.A + (P.compositeQuad φ).A) *ᵥ x.ofLp = (P.obj.s + (P.compositeQuad φ).s).ofLp := by
  refine ⟨P.isMaxOn_univ_lagrangian_mp hφ, fun hstat y _ ↦ ?_⟩
  let ψ : ComplexQuad n := P.obj + P.compositeQuad φ
  have hψ_psd : ψ.A.PosSemidef := by simpa [ψ, ComplexQuad.A_add] using hφ.2
  have hψ_herm : ψ.A.IsHermitian := hψ_psd.isHermitian
  change ψ.A *ᵥ x.ofLp = ψ.s.ofLp at hstat
  change P.lagrangian φ y ≤ P.lagrangian φ x
  rw [P.lagrangian_eq_eval φ x, P.lagrangian_eq_eval φ y]
  change ψ.eval y ≤ ψ.eval x
  have hdiff : ψ.eval x - ψ.eval y = (star (y - x).ofLp ⬝ᵥ ψ.A *ᵥ (y - x).ofLp).re := by
    have hsx : (star ψ.s.ofLp ⬝ᵥ x.ofLp).re = (star x.ofLp ⬝ᵥ ψ.A *ᵥ x.ofLp).re := by
      rw [← hstat]; exact re_star_mulVec_dotProduct hψ_herm x.ofLp x.ofLp
    have hsy : (star ψ.s.ofLp ⬝ᵥ y.ofLp).re = (star x.ofLp ⬝ᵥ ψ.A *ᵥ y.ofLp).re := by
      rw [← hstat]; exact re_star_mulVec_dotProduct hψ_herm x.ofLp y.ofLp
    have hquad : (star (y - x).ofLp ⬝ᵥ ψ.A *ᵥ (y - x).ofLp).re =
        (star y.ofLp ⬝ᵥ ψ.A *ᵥ y.ofLp).re - 2 * (star x.ofLp ⬝ᵥ ψ.A *ᵥ y.ofLp).re +
          (star x.ofLp ⬝ᵥ ψ.A *ᵥ x.ofLp).re := by
      rw [WithLp.ofLp_sub, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,
        re_star_dotProduct_mulVec_comm hψ_herm y.ofLp x.ofLp]
      ring
    rw [ComplexQuad.eval_def, ComplexQuad.eval_def, hsx, hsy, hquad]; ring
  have hnn : 0 ≤ (star (y - x).ofLp ⬝ᵥ ψ.A *ᵥ (y - x).ofLp).re :=
    hψ_psd.re_dotProduct_nonneg (y - x).ofLp
  linarith

private lemma isMaxOn_univ_strictDualCone [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone) :
    IsMaxOn (P.lagrangian φ) Set.univ
      (WithLp.toLp 2 ((P.obj.A + (P.compositeQuad φ).A)⁻¹ *ᵥ
        (P.obj.s + (P.compositeQuad φ).s).ofLp)) := by
  rw [P.isMaxOn_univ_lagrangian_iff (P.strictDualCone_subset_dualCone hφ)]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hφ.2.isUnit
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma iSup_lagrangian_eq_of_strictDualCone [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone) :
    (⨆ x : EuclideanSpace ℂ n, (P.lagrangian φ x : EReal)) =
      (P.lagrangian φ
        (WithLp.toLp 2 ((P.obj.A + (P.compositeQuad φ).A)⁻¹ *ᵥ
          (P.obj.s + (P.compositeQuad φ).s).ofLp)) : EReal) :=
  le_antisymm
    (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (P.isMaxOn_univ_strictDualCone hφ (Set.mem_univ x)))
    (le_iSup (fun x ↦ (P.lagrangian φ x : EReal)) _)

/-- **Strict unconstrained dual descent along `κ` (real maxima)**: if `φ ∈ P.strictDualCone` and
its unconstrained Lagrangian maximizer `x_star` lies outside `P.kappaSet`, then increasing `φ` in
the direction `P.κ` by a small `δ > 0` stays in `P.strictDualCone` and strictly decreases the
real unconstrained Lagrangian maximum. -/
theorem exists_unconstrainedMax_lt_of_not_mem_kappaSet [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone)
    (hnot : WithLp.toLp 2 ((P.obj.A + (P.compositeQuad φ).A)⁻¹ *ᵥ
      (P.obj.s + (P.compositeQuad φ).s).ofLp) ∉ P.kappaSet) :
    ∃ δ : ℝ, 0 < δ ∧ φ + δ • P.κ ∈ P.strictDualCone ∧
      P.lagrangian (φ + δ • P.κ)
        (WithLp.toLp 2 ((P.obj.A + (P.compositeQuad (φ + δ • P.κ)).A)⁻¹ *ᵥ
          (P.obj.s + (P.compositeQuad (φ + δ • P.κ)).s).ofLp)) <
      P.lagrangian φ
        (WithLp.toLp 2 ((P.obj.A + (P.compositeQuad φ).A)⁻¹ *ᵥ
          (P.obj.s + (P.compositeQuad φ).s).ofLp)) := by
  let xStar := WithLp.toLp 2 ((P.obj.A + (P.compositeQuad φ).A)⁻¹ *ᵥ
    (P.obj.s + (P.compositeQuad φ).s).ofLp)
  let xSol : ℝ → EuclideanSpace ℂ n := fun δ ↦
    WithLp.toLp 2 ((P.obj.A + (P.compositeQuad (φ + δ • P.κ)).A)⁻¹ *ᵥ
      (P.obj.s + (P.compositeQuad (φ + δ • P.κ)).s).ofLp)
  have hA_cont : Continuous fun δ : ℝ ↦ P.obj.A + (P.compositeQuad (φ + δ • P.κ)).A := by
    simp_rw [P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add, ComplexQuad.A_smul]
    fun_prop
  have hs_cont : Continuous fun δ : ℝ ↦ (P.obj.s + (P.compositeQuad (φ + δ • P.κ)).s).ofLp :=
    (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℂ)).comp (by
      simp_rw [P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.s_add, ComplexQuad.s_smul]
      fun_prop)
  have hinv_cont : ContinuousAt
      (fun δ : ℝ ↦ (P.obj.A + (P.compositeQuad (φ + δ • P.κ)).A)⁻¹) 0 :=
    ContinuousAt.matrix_inv hA_cont.continuousAt (by simpa using hφ.2.det_pos.ne')
  have hx_cont : ContinuousAt xSol 0 := (PiLp.continuous_toLp 2 (fun _ : n ↦ ℂ)).continuousAt.comp
    ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
      (hinv_cont.prodMk hs_cont.continuousAt))
  have hk_neg : P.kappaQuad.eval (xSol 0) < 0 := by
    rw [show xSol 0 = xStar by simp [xSol, xStar]]; by_contra! hge; exact hnot hge
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((P.kappaQuad.continuous_eval.continuousAt.comp hx_cont).eventually
      (isOpen_Iio.mem_nhds hk_neg))
  have hδ_pos : 0 < r / 2 := half_pos hr_pos
  have hδ_neg : P.kappaQuad.eval (xSol (r / 2)) < 0 := hr_ball (by simp [abs_of_pos hr_pos, hr_pos])
  have hmem : φ + (r / 2) • P.κ ∈ P.strictDualCone :=
    ⟨fun j ↦ add_nonneg (hφ.1 j) (mul_nonneg hδ_pos.le (P.κ_nonneg j)), by
      rw [P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add, ComplexQuad.A_smul,
        ← add_assoc, ← P.kappaQuad_def]
      exact hφ.2.add (P.posDef_kappaMatrix.smul hδ_pos)⟩
  refine ⟨r / 2, hδ_pos, hmem, ?_⟩
  rw [P.lagrangian_add_smul_kappa]
  have hmax_φ : P.lagrangian φ (xSol (r / 2)) ≤ P.lagrangian φ xStar :=
    P.isMaxOn_univ_strictDualCone hφ (Set.mem_univ (xSol (r / 2)))
  linarith [mul_neg_of_pos_of_neg hδ_pos hδ_neg]

/-- **Strict unconstrained dual descent along `κ`**: if `φ ∈ P.strictDualCone` and its
unconstrained maximizer lies outside `P.kappaSet`, then there exists `δ > 0` with
`φ + δ • P.κ ∈ P.strictDualCone` giving a strictly smaller unconstrained dual value in `EReal`. -/
theorem exists_unconstrainedDual_lt_of_not_mem_kappaSet [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone)
    (hnot : WithLp.toLp 2 ((P.obj.A + (P.compositeQuad φ).A)⁻¹ *ᵥ
      (P.obj.s + (P.compositeQuad φ).s).ofLp) ∉ P.kappaSet) :
    ∃ δ : ℝ, 0 < δ ∧ φ + δ • P.κ ∈ P.strictDualCone ∧
      (⨆ x : EuclideanSpace ℂ n, (P.lagrangian (φ + δ • P.κ) x : EReal)) <
        ⨆ x : EuclideanSpace ℂ n, (P.lagrangian φ x : EReal) := by
  obtain ⟨δ, hδ_pos, hmem, hlt⟩ := P.exists_unconstrainedMax_lt_of_not_mem_kappaSet hφ hnot
  refine ⟨δ, hδ_pos, hmem, ?_⟩
  rw [P.iSup_lagrangian_eq_of_strictDualCone hmem, P.iSup_lagrangian_eq_of_strictDualCone hφ]
  exact EReal.coe_lt_coe_iff.mpr hlt

end UnconstrainedDual
section Lemma1
variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

private lemma zero_mem_dualCone_of_posSemidef (hA : P.obj.A.PosSemidef) :
    (0 : J → ℝ) ∈ P.dualCone :=
  ⟨fun _ ↦ le_rfl, by simpa using hA⟩

/-- When `P.obj.A.PosSemidef`, the Sion function coincides with `P.obj.eval` on `P.feasibleSet`. -/
theorem sionFun_eq_eval_of_mem_feasibleSet (hA : P.obj.A.PosSemidef)
    {x : EuclideanSpace ℂ n} (hx : x ∈ P.feasibleSet) :
    P.sionFun x = (P.obj.eval x : EReal) := by
  refine le_antisymm ?_ (by
    rw [sionFun_def]; refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [P.lagrangian_def]
    exact le_add_of_nonneg_right (Fintype.sum_nonneg fun j ↦ mul_nonneg (hφ.1 j) (hx j)))
  rw [sionFun_def]
  refine iInf₂_le_of_le (0 : J → ℝ) (P.zero_mem_dualCone_of_posSemidef hA) ?_
  simp [P.lagrangian_def]

private lemma concaveOn_eval_neg_of_linear (hlin : P.obj.IsLinear) :
    ConcaveOn ℝ Set.univ (fun x ↦ -P.obj.eval x) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb : b = 1 - a := by linarith
  subst hb
  have hcomb := P.obj.eval_combo x y a
  rw [(ComplexQuad.isLinear_iff P.obj).mp hlin, Matrix.zero_mulVec, dotProduct_zero,
    Complex.zero_re, mul_zero, sub_zero] at hcomb
  change a * (-P.obj.eval x) + (1 - a) * (-P.obj.eval y) ≤ -P.obj.eval (a • x + (1 - a) • y)
  linarith

/-- When `P.obj.IsLinear`, `P.sionFun y = (P.obj.eval y : EReal)` for every
`y ∈ P.convexHullFeasible`. -/
theorem sionFun_eq_eval_of_linear (hlin : P.obj.IsLinear)
    {y : EuclideanSpace ℂ n} (hy : y ∈ P.convexHullFeasible) :
    P.sionFun y = (P.obj.eval y : EReal) := by
  refine le_antisymm ?_ (by
    rw [sionFun_def]; refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hconv_set : Convex ℝ {x : EuclideanSpace ℂ n | 0 ≤ P.lagrangian φ x + (-P.obj.eval x)} :=
      by simpa using ((P.concaveOn_lagrangian hφ).add
        (P.concaveOn_eval_neg_of_linear hlin)).convex_ge 0
    have hsub : P.feasibleSet ⊆
        {x : EuclideanSpace ℂ n | 0 ≤ P.lagrangian φ x + (-P.obj.eval x)} := fun x hx ↦ by
      change 0 ≤ P.lagrangian φ x + (-P.obj.eval x); rw [P.lagrangian_def]
      linarith [Fintype.sum_nonneg fun j ↦ mul_nonneg (hφ.1 j) (hx j)]
    have hy_mem : 0 ≤ P.lagrangian φ y + (-P.obj.eval y) := convexHull_min hsub hconv_set hy
    linarith)
  rw [sionFun_def]
  refine iInf₂_le_of_le (0 : J → ℝ)
    (P.zero_mem_dualCone_of_posSemidef ((ComplexQuad.isLinear_iff P.obj).mp hlin ▸
      Matrix.PosSemidef.zero)) ?_
  simp [P.lagrangian_def]

/-- For every `CompactQCQP`, the convex hull of the feasible set is contained in the Sion set,
$C_{\mathtt{P}} \subseteq S_{\mathtt{P}}$. -/
theorem convexHullFeasible_subset_sionSet : P.convexHullFeasible ⊆ P.sionSet := by
  intro y hy
  refine ⟨P.convexHullFeasible_subset_kappaSet hy, ?_⟩
  obtain ⟨x_min, _, hmin⟩ := P.isCompact_feasibleSet.exists_isMinOn P.feasibleSet_nonempty
    P.obj.continuous_eval.continuousOn
  let l : ℝ := P.obj.eval x_min
  have hsub : P.feasibleSet ⊆ {x : EuclideanSpace ℂ n | (l : EReal) ≤ P.sionFun x} := by
    intro x hx; rw [Set.mem_ofPred_eq, P.sionFun_def]
    refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_; rw [P.lagrangian_def]
    have hx_ge : l ≤ P.obj.eval x := hmin hx
    have hsum : 0 ≤ ∑ j, φ j * (P.con j).eval x :=
      Fintype.sum_nonneg fun j ↦ mul_nonneg (hφ.1 j) (hx j)
    linarith
  have hconv : Convex ℝ {x : EuclideanSpace ℂ n | (l : EReal) ≤ P.sionFun x} := by
    simpa using P.quasiconcaveOn_sionFun_ereal_univ (l : EReal)
  exact (lt_of_lt_of_le (EReal.bot_lt_coe l) (convexHull_min hsub hconv hy)).ne'

/-- When `P.obj.IsLinear`, maximizing `P.obj.eval` over `P.feasibleSet` yields the same value as
maximizing over `P.convexHullFeasible`. -/
theorem primalVal_eq_sSup_convexHullFeasible_of_linear (hlin : P.obj.IsLinear) :
    P.primalVal = ⨆ x ∈ P.convexHullFeasible, (P.obj.eval x : EReal) := by
  refine le_antisymm (by
    rw [primalVal_def]
    exact iSup₂_le fun x hx ↦
      le_iSup₂_of_le x (P.feasibleSet_subset_convexHullFeasible hx) le_rfl) ?_
  obtain ⟨x_max, hx_max_mem, hmax⟩ := P.isCompact_feasibleSet.exists_isMaxOn
    P.feasibleSet_nonempty P.obj.continuous_eval.continuousOn
  have hconv : Convex ℝ {x : EuclideanSpace ℂ n | 0 ≤ P.obj.eval x_max + (-P.obj.eval x)} := by
    simpa using ((concaveOn_const _ convex_univ).add
      (P.concaveOn_eval_neg_of_linear hlin)).convex_ge 0
  have hsub : P.feasibleSet ⊆ {x : EuclideanSpace ℂ n | 0 ≤ P.obj.eval x_max + (-P.obj.eval x)} :=
    fun x hx ↦ by
      have hle : P.obj.eval x ≤ P.obj.eval x_max := hmax hx
      change 0 ≤ P.obj.eval x_max + (-P.obj.eval x); linarith
  refine iSup₂_le fun y hy ↦ ?_
  have hy_mem : 0 ≤ P.obj.eval x_max + (-P.obj.eval y) := convexHull_min hsub hconv hy
  rw [primalVal_def]
  exact le_iSup₂_of_le x_max hx_max_mem (EReal.coe_le_coe_iff.mpr (by linarith))

/-- If `P.obj.IsLinear` and `P.sionSet = P.convexHullFeasible`, then `P` is strongly dual. -/
theorem isStronglyDual_of_sionSet_eq_convexHullFeasible_of_linear (hlin : P.obj.IsLinear)
    (heq : P.sionSet = P.convexHullFeasible) : P.IsStronglyDual := by
  rw [isStronglyDual_iff, ← P.sionVal_eq_dualVal, P.sionVal_def,
    P.primalVal_eq_sSup_convexHullFeasible_of_linear hlin, ← heq]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦
    le_iSup₂_of_le x hx.1 (P.sionFun_eq_eval_of_linear hlin (heq ▸ hx)).symm.le)
  by_cases hbot : P.sionFun x = ⊥
  · rw [hbot]; exact bot_le
  · have hmem : x ∈ P.sionSet := ⟨hx, hbot⟩
    exact le_iSup₂_of_le x hmem (P.sionFun_eq_eval_of_linear hlin (heq ▸ hmem)).le

end Lemma1
section Lemma2
variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Candidate dual-primal point
$\bm{x}_{\circledast} = \bm{A}_{\bm{\psi}}^{\dagger} \bm{s}_{\bm{\psi}}$ computed via the
Moore--Penrose pseudoinverse of $\bm{A}_o + \bm{A}_{\bm{\phi}}$. -/
def pinvDualPrimal (φ : J → ℝ) : EuclideanSpace ℂ n :=
  WithLp.toLp 2
    ((P.obj.A + (P.compositeQuad φ).A).pinv *ᵥ (P.obj.s + (P.compositeQuad φ).s).ofLp)

lemma pinvDualPrimal_def (φ : J → ℝ) :
    P.pinvDualPrimal φ =
      WithLp.toLp 2
        ((P.obj.A + (P.compositeQuad φ).A).pinv *ᵥ (P.obj.s + (P.compositeQuad φ).s).ofLp) :=
  rfl

/-- Sufficient range condition for `P.pinvDualPrimal φ` to maximize `P.lagrangian φ` on
`P.kappaSet`. -/
theorem isMaxOn_kappaSet_pinvDualPrimal {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    (hrange : (P.obj.s + (P.compositeQuad φ).s).ofLp ∈
      LinearMap.range (P.obj.A + (P.compositeQuad φ).A).mulVecLin) :
    IsMaxOn (P.lagrangian φ) P.kappaSet (P.pinvDualPrimal φ) := by
  have hstat : (P.obj.A + (P.compositeQuad φ).A) *ᵥ (P.pinvDualPrimal φ).ofLp =
      (P.obj.s + (P.compositeQuad φ).s).ofLp := by
    rw [pinvDualPrimal_def, WithLp.ofLp_toLp]
    exact (Matrix.isMoorePenroseInverse_pinv _).isInnerInverse.exists_mulVec_eq_iff.mp hrange
  intro y _
  exact (P.isMaxOn_univ_lagrangian_iff hφ (P.pinvDualPrimal φ)).mpr hstat (Set.mem_univ y)

private theorem sub_mem_ker_of_isMaxOn_kappaSet {φStar : J → ℝ} (hφ : φStar ∈ P.dualCone)
    (hφ_min : IsMinOn P.dualFun P.dualCone φStar)
    {xTilde xStar : EuclideanSpace ℂ n}
    (hxTilde_mem : xTilde ∈ P.kappaSet) (hxTilde_max : IsMaxOn P.sionFun P.kappaSet xTilde)
    (hxStar_mem : xStar ∈ P.kappaSet)
    (hxStar_max : IsMaxOn (P.lagrangian φStar) P.kappaSet xStar) :
    (xTilde - xStar).ofLp ∈ LinearMap.ker (P.obj.A + (P.compositeQuad φStar).A).mulVecLin := by
  have hdual_eq : P.dualFun φStar = P.lagrangian φStar xStar :=
    le_antisymm (let ⟨_, hy, hy_eq⟩ := P.dualFun_attained φStar; hy_eq ▸ hxStar_max hy)
      (P.le_dualFun φStar hxStar_mem)
  have hsion_eq : P.sionFun xTilde = P.sionVal := by
    rw [P.sionVal_def]
    exact le_antisymm (le_iSup₂_of_le xTilde hxTilde_mem le_rfl)
      (iSup₂_le fun x hx ↦ hxTilde_max hx)
  have hval_eq : P.sionFun xTilde = (P.lagrangian φStar xStar : EReal) := by
    rw [hsion_eq, P.sionVal_eq_dualVal, P.dualVal_def, ← hdual_eq]
    exact le_antisymm (iInf₂_le φStar hφ)
      (le_iInf₂ fun φ hφ' ↦ EReal.coe_le_coe_iff.mpr (hφ_min hφ'))
  have hlag_eq : P.lagrangian φStar xTilde = P.lagrangian φStar xStar :=
    le_antisymm (hxStar_max hxTilde_mem) (EReal.coe_le_coe_iff.mp
      (by rw [← hval_eq, P.sionFun_def]; exact iInf₂_le φStar hφ))
  let q : ComplexQuad n := P.obj + P.compositeQuad φStar
  let m : EuclideanSpace ℂ n := (1 / 2 : ℝ) • xTilde + (1 / 2 : ℝ) • xStar
  have hm_le : q.eval m ≤ q.eval xStar := by
    simpa [q, P.lagrangian_eq_eval] using hxStar_max
      (P.convex_kappaSet hxTilde_mem hxStar_mem (by norm_num) (by norm_num) (by norm_num))
  have hq_eq : q.eval xTilde = q.eval xStar := by
    simpa [q, P.lagrangian_eq_eval] using hlag_eq
  have hre_zero : (star (xTilde - xStar).ofLp ⬝ᵥ q.A *ᵥ (xTilde - xStar).ofLp).re = 0 := by
    have hcomb := q.eval_combo xTilde xStar (1 / 2)
    rw [show (1 / 2 : ℝ) • xTilde + (1 - (1 / 2 : ℝ)) • xStar = m by norm_num [m]] at hcomb
    have hqA : 0 ≤ (star (xTilde - xStar).ofLp ⬝ᵥ q.A *ᵥ (xTilde - xStar).ofLp).re :=
      hφ.2.re_dotProduct_nonneg (xTilde - xStar).ofLp
    linarith
  have hmul_zero := hφ.2.dotProduct_mulVec_zero_iff.mp
    (Complex.ext hre_zero (hφ.2.isHermitian.im_star_dotProduct_mulVec_self _))
  dsimp only [q] at hmul_zero; exact hmul_zero

/-- Kernel alignment for dual-primal maximizers: if `φStar ∈ P.dualCone` minimizes `P.dualFun`
on `P.dualCone`, `xTilde ∈ P.kappaSet` maximizes `P.sionFun` on `P.kappaSet`, and
`P.pinvDualPrimal φStar ∈ P.kappaSet` maximizes `P.lagrangian φStar` on `P.kappaSet`, then
`(xTilde - P.pinvDualPrimal φStar).ofLp` lies in
`LinearMap.ker (P.obj.A + (P.compositeQuad φStar).A).mulVecLin`. -/
theorem sub_mem_ker_of_isMaxOn_lagrangian {φStar : J → ℝ} (hφ : φStar ∈ P.dualCone)
    (hφ_min : IsMinOn P.dualFun P.dualCone φStar) {xTilde : EuclideanSpace ℂ n}
    (hxTilde_mem : xTilde ∈ P.kappaSet) (hxTilde_max : IsMaxOn P.sionFun P.kappaSet xTilde)
    (hxStar_mem : P.pinvDualPrimal φStar ∈ P.kappaSet)
    (hxStar_max : IsMaxOn (P.lagrangian φStar) P.kappaSet (P.pinvDualPrimal φStar)) :
    (xTilde - P.pinvDualPrimal φStar).ofLp ∈
      LinearMap.ker (P.obj.A + (P.compositeQuad φStar).A).mulVecLin :=
  P.sub_mem_ker_of_isMaxOn_kappaSet hφ hφ_min hxTilde_mem hxTilde_max hxStar_mem hxStar_max

/-- Range-condition kernel alignment: if `φStar ∈ P.dualCone` minimizes `P.dualFun` on
`P.dualCone`, `xTilde ∈ P.kappaSet` maximizes `P.sionFun` on `P.kappaSet`,
`P.pinvDualPrimal φStar ∈ P.kappaSet`, and
`(P.obj.s + (P.compositeQuad φStar).s).ofLp ∈ LinearMap.range (P.obj.A + (P.compositeQuad
φStar).A).mulVecLin`, then `(xTilde - P.pinvDualPrimal φStar).ofLp` lies in
`LinearMap.ker (P.obj.A + (P.compositeQuad φStar).A).mulVecLin`. -/
theorem sub_mem_ker_of_mem_kappaSet_of_mem_range {φStar : J → ℝ} (hφ : φStar ∈ P.dualCone)
    (hφ_min : IsMinOn P.dualFun P.dualCone φStar) {xTilde : EuclideanSpace ℂ n}
    (hxTilde_mem : xTilde ∈ P.kappaSet) (hxTilde_max : IsMaxOn P.sionFun P.kappaSet xTilde)
    (hxStar_mem : P.pinvDualPrimal φStar ∈ P.kappaSet)
    (hrange : (P.obj.s + (P.compositeQuad φStar).s).ofLp ∈
      LinearMap.range (P.obj.A + (P.compositeQuad φStar).A).mulVecLin) :
    (xTilde - P.pinvDualPrimal φStar).ofLp ∈
      LinearMap.ker (P.obj.A + (P.compositeQuad φStar).A).mulVecLin :=
  P.sub_mem_ker_of_isMaxOn_lagrangian hφ hφ_min hxTilde_mem hxTilde_max hxStar_mem
    (P.isMaxOn_kappaSet_pinvDualPrimal hφ hrange)

/-- Difference of two pseudoinverse primal points: for two dual minimizers `φa, φb ∈ P.dualCone`
whose pseudoinverse points lie in and maximize the corresponding Lagrangians on `P.kappaSet`,
`(P.pinvDualPrimal φa - P.pinvDualPrimal φb).ofLp` lies in
`LinearMap.ker A_{ψ_a} ⊔ LinearMap.ker A_{ψ_b}`. -/
theorem sub_mem_sup_ker_of_isMinOn_dualFun {φa φb : J → ℝ}
    (hφa : φa ∈ P.dualCone) (hφa_min : IsMinOn P.dualFun P.dualCone φa)
    (hφb : φb ∈ P.dualCone) (hφb_min : IsMinOn P.dualFun P.dualCone φb)
    (hxa_mem : P.pinvDualPrimal φa ∈ P.kappaSet)
    (hxa_max : IsMaxOn (P.lagrangian φa) P.kappaSet (P.pinvDualPrimal φa))
    (hxb_mem : P.pinvDualPrimal φb ∈ P.kappaSet)
    (hxb_max : IsMaxOn (P.lagrangian φb) P.kappaSet (P.pinvDualPrimal φb)) :
    (P.pinvDualPrimal φa - P.pinvDualPrimal φb).ofLp ∈
      LinearMap.ker (P.obj.A + (P.compositeQuad φa).A).mulVecLin ⊔
        LinearMap.ker (P.obj.A + (P.compositeQuad φb).A).mulVecLin := by
  obtain ⟨xTilde, hxTilde_mem, hxTilde_val⟩ := P.exists_isMax_sionFun
  have hxTilde_max : IsMaxOn P.sionFun P.kappaSet xTilde := fun x hx ↦ by
    rw [hxTilde_val, P.sionVal_def]
    exact le_iSup₂_of_le (f := fun y _ ↦ P.sionFun y) x hx le_rfl
  have ha := P.sub_mem_ker_of_isMaxOn_lagrangian hφa hφa_min hxTilde_mem hxTilde_max hxa_mem hxa_max
  have hb := P.sub_mem_ker_of_isMaxOn_lagrangian hφb hφb_min hxTilde_mem hxTilde_max hxb_mem hxb_max
  have heq : (P.pinvDualPrimal φa - P.pinvDualPrimal φb).ofLp =
      -(xTilde - P.pinvDualPrimal φa).ofLp + (xTilde - P.pinvDualPrimal φb).ofLp := by
    simp only [WithLp.ofLp_sub, neg_sub]; abel
  exact heq ▸ Submodule.add_mem_sup (Submodule.neg_mem _ ha) hb

/-- Orthogonal projection agreement: for two dual minimizers `φa, φb ∈ P.dualCone` whose
pseudoinverse points lie in and maximize the corresponding Lagrangians on `P.kappaSet`, the
orthogonal projections of `P.pinvDualPrimal φa` and `P.pinvDualPrimal φb` onto
`(ker A_{ψ_a} ⊔ ker A_{ψ_b})ᗮ` agree. -/
theorem starProjection_pinvDualPrimal_eq_of_isMinOn_dualFun {φa φb : J → ℝ}
    (hφa : φa ∈ P.dualCone) (hφa_min : IsMinOn P.dualFun P.dualCone φa)
    (hφb : φb ∈ P.dualCone) (hφb_min : IsMinOn P.dualFun P.dualCone φb)
    (hxa_mem : P.pinvDualPrimal φa ∈ P.kappaSet)
    (hxa_max : IsMaxOn (P.lagrangian φa) P.kappaSet (P.pinvDualPrimal φa))
    (hxb_mem : P.pinvDualPrimal φb ∈ P.kappaSet)
    (hxb_max : IsMaxOn (P.lagrangian φb) P.kappaSet (P.pinvDualPrimal φb)) :
    let K : Submodule ℂ (EuclideanSpace ℂ n) :=
      Submodule.comap (WithLp.linearEquiv 2 ℂ (n → ℂ)).toLinearMap
        (LinearMap.ker (P.obj.A + (P.compositeQuad φa).A).mulVecLin ⊔
          LinearMap.ker (P.obj.A + (P.compositeQuad φb).A).mulVecLin)
    Kᗮ.starProjection (P.pinvDualPrimal φa) = Kᗮ.starProjection (P.pinvDualPrimal φb) := by
  intro K
  have hproj0 : Kᗮ.starProjection (P.pinvDualPrimal φa - P.pinvDualPrimal φb) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (P.sub_mem_sup_ker_of_isMinOn_dualFun hφa hφa_min hφb hφb_min
        hxa_mem hxa_max hxb_mem hxb_max)
  rw [map_sub, sub_eq_zero] at hproj0; exact hproj0

/-- Unconditional difference of Sion maximizers: for any family of dual minimizers `φ : ι → J
→ ℝ` and any two Sion maximizers `x₁, x₂ ∈ P.kappaSet`, `(x₁ - x₂).ofLp` lies in
`⨅ i, LinearMap.ker (P.obj.A + (P.compositeQuad (φ i)).A).mulVecLin`. -/
theorem sub_mem_iInf_ker_of_isMaxOn_sionFun {ι : Type*} {φ : ι → J → ℝ}
    (hφ : ∀ i, φ i ∈ P.dualCone) (hφ_min : ∀ i, IsMinOn P.dualFun P.dualCone (φ i))
    {x₁ x₂ : EuclideanSpace ℂ n}
    (hx₁_mem : x₁ ∈ P.kappaSet) (hx₁_max : IsMaxOn P.sionFun P.kappaSet x₁)
    (hx₂_mem : x₂ ∈ P.kappaSet) (hx₂_max : IsMaxOn P.sionFun P.kappaSet x₂) :
    (x₁ - x₂).ofLp ∈ ⨅ i, LinearMap.ker (P.obj.A + (P.compositeQuad (φ i)).A).mulVecLin := by
  rw [Submodule.mem_iInf]; intro i
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := P.dualFun_attained (φ i)
  have hxStar_max : IsMaxOn (P.lagrangian (φ i)) P.kappaSet xStar := fun x hx ↦
    hxStar_eq.symm ▸ P.le_dualFun (φ i) hx
  have h₁ := P.sub_mem_ker_of_isMaxOn_kappaSet (hφ i) (hφ_min i)
    hx₁_mem hx₁_max hxStar_mem hxStar_max
  have h₂ := P.sub_mem_ker_of_isMaxOn_kappaSet (hφ i) (hφ_min i)
    hx₂_mem hx₂_max hxStar_mem hxStar_max
  have heq : (x₁ - x₂).ofLp = (x₁ - xStar).ofLp - (x₂ - xStar).ofLp := by
    simp only [WithLp.ofLp_sub]; abel
  exact heq ▸ Submodule.sub_mem _ h₁ h₂

end Lemma2
section Lemma3
variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Bounded dual multiplier cone
$\Psi_{\mathtt{P}}^b = \{\bm{\phi} \in \Psi_{\mathtt{P}} \mid \|\bm{\phi}\|_2 \le b\}$. -/
def boundedDualCone (b : ℝ) : Set (J → ℝ) :=
  {φ ∈ P.dualCone | ‖WithLp.toLp 2 φ‖ ≤ b}

lemma boundedDualCone_def (b : ℝ) :
    P.boundedDualCone b = {φ ∈ P.dualCone | ‖WithLp.toLp 2 φ‖ ≤ b} := rfl

@[simp, grind =]
lemma mem_boundedDualCone_iff (b : ℝ) (φ : J → ℝ) :
    φ ∈ P.boundedDualCone b ↔ φ ∈ P.dualCone ∧ ‖WithLp.toLp 2 φ‖ ≤ b := .rfl

/-- Bounded Sion function
$\mathcal{S}_b(\bm{x}) = \inf_{\bm{\phi} \in \Psi_{\mathtt{P}}^b}
\mathcal{L}(\bm{\phi}, \bm{x})$. -/
def boundedSionFun (b : ℝ) (x : EuclideanSpace ℂ n) : ℝ :=
  sInf ((fun φ ↦ P.lagrangian φ x) '' P.boundedDualCone b)

lemma boundedSionFun_def (b : ℝ) (x : EuclideanSpace ℂ n) :
    P.boundedSionFun b x = sInf ((fun φ ↦ P.lagrangian φ x) '' P.boundedDualCone b) := rfl

/-- The bounded dual cone `P.boundedDualCone b` is compact for every `b : ℝ`. -/
theorem isCompact_boundedDualCone (b : ℝ) : IsCompact (P.boundedDualCone b) := by
  have hball := (isCompact_closedBall (0 : EuclideanSpace ℝ J) b).image
    (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))
  have hsub : P.boundedDualCone b ⊆
      WithLp.ofLp '' Metric.closedBall (0 : EuclideanSpace ℝ J) b := fun φ hφ ↦
    ⟨WithLp.toLp 2 φ, by simpa [Metric.mem_closedBall, dist_zero_right] using hφ.2, rfl⟩
  have hclosed : IsClosed (P.boundedDualCone b) := P.isClosed_dualCone.inter (isClosed_le
    (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ))) continuous_const)
  exact hball.of_isClosed_subset hclosed hsub

/-- The bounded dual cone `P.boundedDualCone b` is convex for every `b : ℝ`. -/
theorem convex_boundedDualCone (b : ℝ) : Convex ℝ (P.boundedDualCone b) := by
  have hpre : {φ : J → ℝ | ‖WithLp.toLp 2 φ‖ ≤ b} =
      (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ J) b := by
    ext φ; simp [Metric.mem_closedBall, dist_zero_right]
  exact P.convex_dualCone.inter
    (hpre ▸ (convex_closedBall (0 : EuclideanSpace ℝ J) b).linear_preimage _)

/-- The bounded Sion function `P.boundedSionFun b` is continuous on `EuclideanSpace ℂ n`. -/
theorem continuous_boundedSionFun (b : ℝ) : Continuous (P.boundedSionFun b) := by
  have heq : P.boundedSionFun b =
      fun x ↦ sInf ((fun φ ↦ (fun p : EuclideanSpace ℂ n × (J → ℝ) ↦ P.lagrangian p.2 p.1)
        (x, φ)) '' P.boundedDualCone b) := by ext x; simp [boundedSionFun_def]
  exact heq ▸ Optimization.continuous_sInf_of_isCompact (P.isCompact_boundedDualCone b)
    (P.continuous_lagrangian.comp continuous_swap)

/-- When `P.boundedDualCone b` is nonempty, `P.boundedSionFun b` is concave on `Set.univ`. -/
theorem concaveOn_boundedSionFun {b : ℝ} (hne : (P.boundedDualCone b).Nonempty) :
    ConcaveOn ℝ Set.univ (P.boundedSionFun b) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  obtain ⟨φ, hφ_mem, hφ_min⟩ := (P.isCompact_boundedDualCone b).exists_isMinOn hne
    (P.continuous_lagrangian_fst (t₁ • x + t₂ • y)).continuousOn
  have hbdd_x := ((P.isCompact_boundedDualCone b).image (P.continuous_lagrangian_fst x)).bddBelow
  have hbdd_y := ((P.isCompact_boundedDualCone b).image (P.continuous_lagrangian_fst y)).bddBelow
  have hinf_eq : P.boundedSionFun b (t₁ • x + t₂ • y) = P.lagrangian φ (t₁ • x + t₂ • y) := by
    rw [boundedSionFun_def]
    exact sInf_eq_of_isMinOn (P.isCompact_boundedDualCone b) hne (P.continuous_lagrangian_fst _)
      hφ_mem hφ_min
  have hconc := (P.concaveOn_lagrangian hφ_mem.1).2 (Set.mem_univ x) (Set.mem_univ y) ht₁ ht₂ hsum
  rw [hinf_eq]
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (csInf_le hbdd_x ⟨φ, hφ_mem, rfl⟩) ht₁)
    (mul_le_mul_of_nonneg_left (csInf_le hbdd_y ⟨φ, hφ_mem, rfl⟩) ht₂)) hconc

private lemma exists_norm_bound_recession_margin {δ : ℝ}
    (hδ_spec : ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      δ < sSup ((P.compositeQuad φ).eval '' P.kappaSet)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ φ ∈ P.dualCone, r₀ ≤ ‖WithLp.toLp 2 φ‖ →
      δ < sSup ((P.compositeQuad (‖WithLp.toLp 2 φ‖⁻¹ • φ)).eval '' P.kappaSet) := by
  let T : Set (J → ℝ) := {u : J → ℝ | (∀ j, 0 ≤ u j) ∧ ‖WithLp.toLp 2 u‖ = 1}
  have hT_comp : IsCompact T := by
    have hT_eq : T = (⋂ j : J, {u : J → ℝ | 0 ≤ u j}) ∩
        (WithLp.ofLp '' Metric.sphere (0 : EuclideanSpace ℝ J) 1) := by
      ext u
      simp only [T, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_image,
        Metric.mem_sphere, dist_zero_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨WithLp.toLp 2 u, h2, rfl⟩⟩,
        fun ⟨h1, ⟨v, hv, hvu⟩⟩ ↦ ⟨h1, hvu ▸ hv⟩⟩
    exact hT_eq ▸ (isCompact_unit_sphere_preimage J).inter_left
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
  let g : (J → ℝ) → ℝ := fun u ↦ sSup ((P.compositeQuad u).eval '' P.kappaSet)
  let K_bad : Set (J → ℝ) := {u ∈ T | g u ≤ δ}
  have hK_bad_comp : IsCompact K_bad := hT_comp.inter_right (isClosed_Iic.preimage
    (Optimization.continuous_sSup_of_isCompact P.isCompact_kappaSet
      (continuous_eval_compositeQuad P)))
  rcases K_bad.eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, zero_lt_one, fun φ hφ hr ↦ ?_⟩
    have hr_pos : 0 < ‖WithLp.toLp 2 φ‖ := lt_of_lt_of_le zero_lt_one hr
    have hu_T : ‖WithLp.toLp 2 φ‖⁻¹ • φ ∈ T :=
      ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hφ.1 j), by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']⟩
    by_contra! hle
    have hu_bad : ‖WithLp.toLp 2 φ‖⁻¹ • φ ∈ K_bad := ⟨hu_T, hle⟩
    rw [h_empty] at hu_bad; exact hu_bad
  · obtain ⟨u₀, hu₀_mem⟩ := id h_ne
    have hnontriv : Nontrivial (EuclideanSpace ℂ n) := by
      by_contra! hsub
      apply fun hpsd ↦ not_lt_of_ge hu₀_mem.2 (hδ_spec u₀ ⟨hu₀_mem.1.1, hpsd⟩ hu₀_mem.1.2)
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (P.compositeQuad u₀).isHermitian ?_
      intro w
      have hw : w = 0 := by
        simpa using congrArg WithLp.ofLp (Subsingleton.elim (WithLp.toLp 2 w) 0)
      simp [hw]
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    let μ : (J → ℝ) → ℝ := fun u ↦ sInf ((fun v : EuclideanSpace ℂ n ↦
      (star v.ofLp ⬝ᵥ (P.compositeQuad u).A *ᵥ v.ofLp).re) '' Metric.sphere 0 1)
    have hμ_cont : Continuous μ := Optimization.continuous_sInf_of_isCompact
      (isCompact_sphere (0 : EuclideanSpace ℂ n) 1)
      (continuous_re_star_dotProduct_compositeQuad_mulVec P)
    obtain ⟨u_max, hu_max_mem, hu_max⟩ := hK_bad_comp.exists_isMaxOn h_ne hμ_cont.continuousOn
    have hμ_neg : ∀ u ∈ K_bad, μ u < 0 := fun u hu ↦ by
      have hu_not_psd : ¬ (P.compositeQuad u).A.PosSemidef := fun hpsd ↦
        not_lt_of_ge hu.2 (hδ_spec u ⟨hu.1.1, hpsd⟩ hu.1.2)
      have hex : ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℂ n) 1,
          (star v.ofLp ⬝ᵥ (P.compositeQuad u).A *ᵥ v.ofLp).re < 0 := by
        by_contra! hnonneg; apply hu_not_psd
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (P.compositeQuad u).isHermitian
          fun w ↦ RCLike.nonneg_iff.mpr
            ⟨?_, (P.compositeQuad u).isHermitian.im_star_dotProduct_mulVec_self w⟩
        by_cases hw : w = 0
        · simp [hw]
        · obtain ⟨hv_mem, hscale⟩ :=
            re_star_dotProduct_mulVec_scale_inv_norm (P.compositeQuad u).A hw
          have hv_ge := hscale ▸ hnonneg _ hv_mem
          exact nonneg_of_mul_nonneg_right hv_ge (sq_pos_of_pos (inv_pos.mpr
            (norm_pos_iff.mpr fun h ↦ hw (congrArg WithLp.ofLp h))))
      obtain ⟨v, hv_mem, hv_neg⟩ := hex
      exact (csInf_le ((isCompact_sphere (0 : EuclideanSpace ℂ n) 1).image
        (continuous_re_star_dotProduct_mulVec (P.compositeQuad u).A)).bddBelow
        ⟨v, hv_mem, rfl⟩).trans_lt hv_neg
    let η : ℝ := -μ u_max
    have hη_pos : 0 < η := neg_pos.mpr (hμ_neg u_max hu_max_mem)
    let f_obj : EuclideanSpace ℂ n → ℝ := fun v ↦ (star v.ofLp ⬝ᵥ P.obj.A *ᵥ v.ofLp).re
    obtain ⟨v_max, _, hv_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMaxOn
      hsphere_ne (continuous_re_star_dotProduct_mulVec P.obj.A).continuousOn
    let M_o : ℝ := max 0 (f_obj v_max)
    let r₀ : ℝ := M_o / η + 1
    have hM_o_nonneg : 0 ≤ M_o := le_max_left 0 _
    refine ⟨r₀, by positivity, fun φ hφ hr ↦ ?_⟩
    have hr_pos : 0 < ‖WithLp.toLp 2 φ‖ := lt_of_lt_of_le (by positivity) hr
    let r : ℝ := ‖WithLp.toLp 2 φ‖
    let u : J → ℝ := r⁻¹ • φ
    have hu_T : u ∈ T := ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hφ.1 j), by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']⟩
    by_contra! hle
    have hμu : μ u ≤ -η := by
      have hmax_u : μ u ≤ μ u_max := hu_max ⟨hu_T, hle⟩
      dsimp only [η]; linarith
    obtain ⟨v, hv_mem, hv_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn
      hsphere_ne (continuous_re_star_dotProduct_mulVec (P.compositeQuad u).A).continuousOn
    have hv_bound : (star v.ofLp ⬝ᵥ (P.compositeQuad u).A *ᵥ v.ofLp).re ≤ -η := by
      rw [← sInf_eq_of_isMinOn (isCompact_sphere 0 1) hsphere_ne
        (continuous_re_star_dotProduct_mulVec _) hv_mem hv_min]; exact hμu
    have hpsd_v : 0 ≤ (star v.ofLp ⬝ᵥ (P.obj.A + (P.compositeQuad φ).A) *ᵥ v.ofLp).re :=
      hφ.2.re_dotProduct_nonneg v.ofLp
    have hphi_eq : φ = r • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hsplit : (star v.ofLp ⬝ᵥ (P.obj.A + (P.compositeQuad φ).A) *ᵥ v.ofLp).re =
        f_obj v + r * (star v.ofLp ⬝ᵥ (P.compositeQuad u).A *ᵥ v.ofLp).re := by
      nth_rw 1 [hphi_eq]
      rw [P.compositeQuad_smul, ComplexQuad.A_smul, Matrix.add_mulVec, dotProduct_add,
        Complex.add_re, show (r • (P.compositeQuad u).A) *ᵥ v.ofLp =
          (r : ℂ) • ((P.compositeQuad u).A *ᵥ v.ofLp) from by
            rw [show r • (P.compositeQuad u).A = (r : ℂ) • (P.compositeQuad u).A by
              ext i j; simp [Complex.real_smul], Matrix.smul_mulVec],
        dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hM_v : f_obj v ≤ M_o := (hv_max hv_mem).trans (le_max_right 0 _)
    have hr_mul := mul_le_mul_of_nonneg_left hv_bound hr_pos.le
    have hr_eta : M_o + r * (-η) ≤ -η := by
      have h1 := mul_le_mul_of_nonneg_right hr hη_pos.le
      have h2 : (M_o / η + 1) * η = M_o + η := by field_simp
      linarith
    linarith

/-- Bounded dual-cone equivalence: given `δ > 0` with `δ < sSup ((P.compositeQuad φ).eval ''
P.kappaSet)` on unit `φ ∈ P.recessionCone`, there exists `b > 0` with `P.boundedDualCone b`
nonempty, compact, and convex, containing a global minimizer of `P.dualFun`, matching `P.sionVal`,
and making `P.boundedSionFun b` continuous and concave on `Set.univ`. -/
theorem exists_boundedDualCone_sionVal_eq
    (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      δ < sSup ((P.compositeQuad φ).eval '' P.kappaSet)) :
    ∃ b : ℝ, 0 < b ∧
      (P.boundedDualCone b).Nonempty ∧
      IsCompact (P.boundedDualCone b) ∧
      Convex ℝ (P.boundedDualCone b) ∧
      (∃ φ ∈ P.boundedDualCone b, IsMinOn P.dualFun P.dualCone φ) ∧
      (⨆ x ∈ P.kappaSet, (P.boundedSionFun b x : EReal)) = P.sionVal ∧
      Continuous (P.boundedSionFun b) ∧
      ConcaveOn ℝ Set.univ (P.boundedSionFun b) := by
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hδ
  obtain ⟨r₀, hr₀_pos, hr₀_spec⟩ := P.exists_norm_bound_recession_margin hδ_spec
  obtain ⟨φ₀, hφ₀⟩ := P.dualCone_nonempty
  obtain ⟨x_min, _, hx_min⟩ := P.isCompact_kappaSet.exists_isMinOn P.kappaSet_nonempty
    P.obj.continuous_eval.continuousOn
  let l : ℝ := P.obj.eval x_min
  let D₀ : ℝ := P.dualFun φ₀
  let b : ℝ := max (max r₀ ‖WithLp.toLp 2 φ₀‖) ((D₀ - l) / δ + 1)
  have hb_pos : 0 < b := lt_of_lt_of_le hr₀_pos ((le_max_left _ _).trans (le_max_left _ _))
  have hb_ne : (P.boundedDualCone b).Nonempty :=
    ⟨φ₀, hφ₀, (le_max_right r₀ _).trans (le_max_left _ _)⟩
  have hb_comp := P.isCompact_boundedDualCone b
  have hb_conv := P.convex_boundedDualCone b
  have houtside : ∀ φ ∈ P.dualCone, b < ‖WithLp.toLp 2 φ‖ → P.dualFun φ₀ < P.dualFun φ := by
    intro φ hφ hb_lt
    have hg_lt := hr₀_spec φ hφ (((le_max_left r₀ _).trans (le_max_left _ _)).trans hb_lt.le)
    obtain ⟨x_sup, hx_sup_mem, hx_sup_eq⟩ := P.isCompact_kappaSet.exists_isMaxOn
      P.kappaSet_nonempty (P.compositeQuad (‖WithLp.toLp 2 φ‖⁻¹ • φ)).continuous_eval.continuousOn
    rw [sSup_eq_of_isMaxOn P.isCompact_kappaSet P.kappaSet_nonempty
      (P.compositeQuad _).continuous_eval hx_sup_mem hx_sup_eq,
      P.compositeQuad_smul, ComplexQuad.eval_smul] at hg_lt
    have hr_pos : 0 < ‖WithLp.toLp 2 φ‖ := lt_trans hb_pos hb_lt
    have hcomp_gt : ‖WithLp.toLp 2 φ‖ * δ < (P.compositeQuad φ).eval x_sup :=
      (mul_lt_mul_of_pos_left hg_lt hr_pos).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul])
    have hlag_gt : D₀ < P.lagrangian φ x_sup := by
      rw [P.lagrangian_eq_eval, ComplexQuad.eval_add]
      have hl_le : l ≤ P.obj.eval x_sup := hx_min hx_sup_mem
      have hmul := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_right _ _) hb_lt) hδ_pos
      have heq : ((D₀ - l) / δ + 1) * δ = D₀ - l + δ := by field_simp
      linarith
    exact hlag_gt.trans_le (P.le_dualFun φ hx_sup_mem)
  obtain ⟨φ_star, hφ_star_mem, hφ_star_min⟩ :=
    (P.lowerSemicontinuous_dualFun.lowerSemicontinuousOn _).exists_isMinOn hb_ne hb_comp
  have hφ_star_global : IsMinOn P.dualFun P.dualCone φ_star := fun φ hφ ↦ by
    by_cases hmem : φ ∈ P.boundedDualCone b
    · exact hφ_star_min hmem
    · have hb_lt : b < ‖WithLp.toLp 2 φ‖ := by by_contra! hle; exact hmem ⟨hφ, hle⟩
      exact (hφ_star_min ⟨hφ₀, (le_max_right r₀ _).trans (le_max_left _ _)⟩).trans
        (houtside φ hφ hb_lt).le
  have hsion_b : (⨆ x ∈ P.kappaSet, (P.boundedSionFun b x : EReal)) = P.sionVal := by
    have h1 : (⨅ φ ∈ P.boundedDualCone b, ⨆ x ∈ P.kappaSet, (P.lagrangian φ x : EReal)) =
        (P.dualFun φ_star : EReal) := le_antisymm
      (iInf₂_le_of_le φ_star hφ_star_mem (by rw [P.dualFun_coe_eq_iSup_lagrangian]))
      (le_iInf₂ fun φ hφ ↦ by
        rw [← P.dualFun_coe_eq_iSup_lagrangian]; exact EReal.coe_le_coe_iff.mpr (hφ_star_min hφ))
    have h2 : P.dualVal = (P.dualFun φ_star : EReal) := by
      rw [P.dualVal_def]
      exact le_antisymm (iInf₂_le φ_star hφ_star_mem.1)
        (le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr (hφ_star_global hφ))
    calc (⨆ x ∈ P.kappaSet, (P.boundedSionFun b x : EReal))
        = ⨆ x ∈ P.kappaSet, ⨅ φ ∈ P.boundedDualCone b, (P.lagrangian φ x : EReal) :=
          iSup_congr fun x ↦ iSup_congr fun _ ↦ by
            rw [boundedSionFun_def]
            exact ereal_coe_sInf_image hb_ne
              ((hb_comp.image (P.continuous_lagrangian_fst x)).bddBelow)
      _ = ⨅ φ ∈ P.boundedDualCone b, ⨆ x ∈ P.kappaSet, (P.lagrangian φ x : EReal) :=
          Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
            P.kappaSet_nonempty P.convex_kappaSet P.isCompact_kappaSet
            (fun y _ ↦ (P.continuous_lagrangian_fst y).continuousOn)
            (fun y _ ↦ P.convexOn_lagrangian_left y hb_conv)
            (fun φ _ ↦ (P.continuous_lagrangian_snd φ).continuousOn)
            (fun _ hφ ↦ (P.concaveOn_lagrangian hφ.1).subset (Set.subset_univ _) P.convex_kappaSet)
      _ = P.dualVal := h1.trans h2.symm
      _ = P.sionVal := P.sionVal_eq_dualVal.symm
  exact ⟨b, hb_pos, hb_ne, hb_comp, hb_conv, ⟨φ_star, hφ_star_mem, hφ_star_global⟩, hsion_b,
    P.continuous_boundedSionFun b, P.concaveOn_boundedSionFun hb_ne⟩

/-- If `0 < P.kappaQuad.c`, then `0` lies in the interior of `P.kappaSet`. -/
theorem zero_mem_interior_kappaSet_of_c_pos (hc : 0 < P.kappaQuad.c) :
    (0 : EuclideanSpace ℂ n) ∈ interior P.kappaSet :=
  interior_maximal (fun _ hx ↦ le_of_lt hx) (isOpen_Ioi.preimage P.kappaQuad.continuous_eval)
    (by simpa [ComplexQuad.eval_def] using hc)

/-- Uniform positive-margin recession criterion: if `0 ∈ interior P.kappaSet`,
`0 ∈ P.feasibleSet`, and every unit vector `φ ∈ P.recessionCone` satisfies
`0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0`, then there exists `δ > 0` strictly
bounding `sSup ((P.compositeQuad φ).eval '' P.kappaSet)` from below over all unit recession
directions. -/
theorem exists_delta_of_zero_mem_interior_kappaSet
    (hint : (0 : EuclideanSpace ℂ n) ∈ interior P.kappaSet)
    (hzero : (0 : EuclideanSpace ℂ n) ∈ P.feasibleSet)
    (hrec : ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      δ < sSup ((P.compositeQuad φ).eval '' P.kappaSet) := by
  let S : Set (J → ℝ) := {φ ∈ P.recessionCone | ‖WithLp.toLp 2 φ‖ = 1}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun φ hφ hnorm ↦ False.elim ?_⟩
    have hmem : φ ∈ S := ⟨hφ, hnorm⟩; rw [hS_empty] at hmem; exact hmem
  · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hpos_each : ∀ φ ∈ S, 0 < sSup ((P.compositeQuad φ).eval '' P.kappaSet) := by
      intro φ ⟨hφ, hnorm⟩
      let q : ComplexQuad n := P.compositeQuad φ
      have hqc_nonneg : 0 ≤ q.c := by
        have hev0 : 0 ≤ q.eval 0 := by
          dsimp only [q]; rw [P.eval_compositeQuad]
          exact Fintype.sum_nonneg fun j ↦ mul_nonneg (hφ.1 j) (hzero j)
        simpa [ComplexQuad.eval_def] using hev0
      rcases hrec φ hφ hnorm with hc_pos | hs_ne
      · exact hc_pos.trans_le ((by simp [ComplexQuad.eval_def] : q.eval 0 = q.c) ▸ le_csSup
          (P.isCompact_kappaSet.image q.continuous_eval).bddAbove ⟨0, interior_subset hint, rfl⟩)
      · have hs_norm_pos : 0 < ‖q.s‖ := norm_pos_iff.mpr hs_ne
        let Q : ℝ := (star q.s.ofLp ⬝ᵥ q.A *ᵥ q.s.ofLp).re
        have hQ_nonneg : 0 ≤ Q := hφ.2.re_dotProduct_nonneg q.s.ofLp
        let t : ℝ := min (r / (2 * ‖q.s‖)) (‖q.s‖ ^ 2 / (Q + 1))
        have ht_pos : 0 < t := lt_min (div_pos hr_pos (by positivity))
          (div_pos (sq_pos_of_pos hs_norm_pos) (by linarith))
        have hx_ball : t • q.s ∈ Metric.ball (0 : EuclideanSpace ℂ n) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs_norm_pos.le).trans_lt
            (by have : (r / (2 * ‖q.s‖)) * ‖q.s‖ = r / 2 := by field_simp
                linarith [half_lt_self hr_pos])
        have hx_eval : q.eval (t • q.s) = 2 * t * ‖q.s‖ ^ 2 - t ^ 2 * Q + q.c := by
          have hs_dot : (star q.s.ofLp ⬝ᵥ q.s.ofLp).re = ‖q.s‖ ^ 2 := by
            rw [show star q.s.ofLp ⬝ᵥ q.s.ofLp = inner ℂ q.s q.s by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
              inner_self_eq_norm_sq_to_K]; norm_cast
          have hsm : t • q.s.ofLp = (t : ℂ) • q.s.ofLp := by ext i; simp [Complex.real_smul]
          rw [ComplexQuad.eval_def, WithLp.ofLp_smul, hsm, star_smul, Complex.star_def,
            Complex.conj_ofReal, Matrix.mulVec_smul]
          simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
          rw [hs_dot]; dsimp only [Q]; ring
        have htQ : t * Q < ‖q.s‖ ^ 2 :=
          (mul_lt_mul_of_pos_left (lt_add_one Q) ht_pos).trans_le
            ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans_eq
              (div_mul_cancel₀ _ (by linarith)))
        exact (by rw [hx_eval]; nlinarith : 0 < q.eval (t • q.s)).trans_le
          (le_csSup (P.isCompact_kappaSet.image q.continuous_eval).bddAbove
            ⟨t • q.s, hr_ball hx_ball, rfl⟩)
    have hS_comp : IsCompact S := (show S = P.recessionCone ∩
        (WithLp.ofLp '' Metric.sphere (0 : EuclideanSpace ℝ J) 1) from by
      ext φ; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Metric.mem_sphere,
        dist_zero_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨WithLp.toLp 2 φ, h2, rfl⟩⟩,
        fun ⟨h1, ⟨v, hv, hvφ⟩⟩ ↦ ⟨h1, hvφ ▸ hv⟩⟩) ▸
      (isCompact_unit_sphere_preimage J).inter_left P.isClosed_recessionCone
    let g : (J → ℝ) → ℝ := fun φ ↦ sSup ((P.compositeQuad φ).eval '' P.kappaSet)
    obtain ⟨φ_min, hφ_min_mem, hφ_min⟩ := hS_comp.exists_isMinOn hS_ne
      (Optimization.continuous_sSup_of_isCompact P.isCompact_kappaSet
        (continuous_eval_compositeQuad P)).continuousOn
    exact ⟨g φ_min / 2, half_pos (hpos_each φ_min hφ_min_mem), fun φ hφ hnorm ↦
      (half_lt_self (hpos_each φ_min hφ_min_mem)).trans_le (hφ_min ⟨hφ, hnorm⟩)⟩

/-- Specialization of `exists_delta_of_zero_mem_interior_kappaSet` under `0 < P.kappaQuad.c`. -/
theorem exists_delta_of_kappaQuad_c_pos (hc : 0 < P.kappaQuad.c)
    (hzero : (0 : EuclideanSpace ℂ n) ∈ P.feasibleSet)
    (hrec : ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      δ < sSup ((P.compositeQuad φ).eval '' P.kappaSet) :=
  P.exists_delta_of_zero_mem_interior_kappaSet (P.zero_mem_interior_kappaSet_of_c_pos hc) hzero hrec

/-- Sharpness witness showing `0 ∈ P.feasibleSet` cannot be omitted from
`exists_delta_of_zero_mem_interior_kappaSet`: there exists a `CompactQCQP (Fin 2) (Fin 1)` with
`0 ∈ interior P.kappaSet`, `0 < P.kappaQuad.c`, and `∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ =
1 → 0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0`, yet `0 ∉ P.feasibleSet` and no `δ > 0`
bounds `sSup ((P.compositeQuad φ).eval '' P.kappaSet)` below. -/
theorem not_exists_delta_of_zero_not_mem_feasibleSet :
    ∃ P : CompactQCQP (Fin 2) (Fin 1),
      (0 : EuclideanSpace ℂ (Fin 1)) ∈ interior P.kappaSet ∧
      0 < P.kappaQuad.c ∧
      (∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
        0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0) ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
        δ < sSup ((P.compositeQuad φ).eval '' P.kappaSet) := by
  let q₀ : ComplexQuad (Fin 1) := ⟨0, 1, Matrix.isHermitian_one, 1⟩
  let q₁ : ComplexQuad (Fin 1) := ⟨WithLp.toLp 2 (fun _ ↦ 1), 0, Matrix.isHermitian_zero, -2⟩
  let P : CompactQCQP (Fin 2) (Fin 1) :=
    { obj := 0, con := fun j ↦ if j = 0 then q₀ else q₁, κ := fun j ↦ if j = 0 then 1 else 0
      κ_nonneg := fun j ↦ by fin_cases j <;> norm_num
      feasible_nonempty := ⟨WithLp.toLp 2 (fun _ ↦ 1), Set.mem_iInter.mpr fun j ↦ by
        fin_cases j <;> simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_def, q₀, q₁,
          dotProduct]⟩
      compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_smul, add_zero,
          one_smul, q₀]; exact Matrix.PosDef.one) }
  have hc_pos : 0 < P.kappaQuad.c := by rw [P.kappaQuad_def, P.c_compositeQuad]; simp [P, q₀]
  have hrec : ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
      0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0 := by
    intro φ hφ hnorm; by_cases h1 : φ 1 = 0
    · left
      have hsq : φ 0 ^ 2 + φ 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hnorm
        rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
      rw [h1, sq, zero_pow two_ne_zero, add_zero] at hsq
      have h0 : φ 0 = 1 := by nlinarith [hφ.1 0]
      rw [P.c_compositeQuad]; simp [P, q₀, q₁, Fin.sum_univ_two, h0, h1]
    · right; intro hs0
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v.ofLp 0) hs0
      rw [P.s_compositeQuad] at h0
      exact h1 (by simpa [P, q₀, q₁] using h0)
  refine ⟨P, P.zero_mem_interior_kappaSet_of_c_pos hc_pos, hc_pos, hrec, ?_⟩
  rintro ⟨δ, hδ_pos, hδ⟩
  let φ₁ : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hφ₁_mem : φ₁ ∈ P.recessionCone := ⟨fun j ↦ by fin_cases j <;> norm_num [φ₁], by
    rw [P.A_compositeQuad]; simp [P, φ₁, q₁, Matrix.PosSemidef.zero]⟩
  have hlt := hδ φ₁ hφ₁_mem (by rw [EuclideanSpace.norm_eq]; simp [φ₁])
  have hle : sSup ((P.compositeQuad φ₁).eval '' P.kappaSet) ≤ 0 := by
    refine csSup_le (P.kappaSet_nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_kappa : 0 ≤ (∑ j : Fin 2, P.κ j • P.con j).eval x := by
      simpa [P.kappaQuad_def, P.compositeQuad_def] using hx
    have hnorm_le : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
      simp only [P, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_smul, add_zero,
        one_smul, ComplexQuad.eval_def, q₀, WithLp.ofLp_zero, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Pi.zero_apply, Complex.zero_re, Complex.zero_im] at hx_kappa
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    have hre_le : (x.ofLp 0).re ≤ 1 := by
      have h1 : (x.ofLp 0).re * (x.ofLp 0).re ≤ ‖x.ofLp 0‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (x.ofLp 0).im]
      nlinarith [h1.trans hnorm_le]
    have heval1 : (P.compositeQuad φ₁).eval x = 2 * (x.ofLp 0).re - 2 := by
      rw [P.eval_compositeQuad]; simp [P, φ₁, q₁, ComplexQuad.eval_def, dotProduct]; ring
    linarith
  linarith

end Lemma3
section Lemma4
variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Every point in `P.sionSet` satisfies `(P.compositeQuad ζ).eval xStar ≥ 0` for every recession
multiplier `ζ ∈ P.recessionCone`. -/
theorem eval_nonneg_of_mem_sionSet_of_recessionCone {xStar : EuclideanSpace ℂ n}
    (hx : xStar ∈ P.sionSet) {ζ : J → ℝ} (hζ : ζ ∈ P.recessionCone) :
    0 ≤ (P.compositeQuad ζ).eval xStar := by
  by_contra! hneg
  obtain ⟨φ₀, hφ₀⟩ := P.dualCone_nonempty
  suffices hbot : P.sionFun xStar = ⊥ from hx.2 hbot
  rw [P.sionFun_def]
  refine biInf_ereal_eq_bot_of_unboundedBelow fun r ↦ ?_
  let t : ℝ := max 0 ((r - P.lagrangian φ₀ xStar - 1) / (P.compositeQuad ζ).eval xStar)
  refine ⟨φ₀ + t • ζ, ⟨fun j ↦ add_nonneg (hφ₀.1 j) (mul_nonneg (le_max_left 0 _) (hζ.1 j)), by
    rw [P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add, ComplexQuad.A_smul,
      ← add_assoc]
    exact hφ₀.2.add (hζ.2.smul (le_max_left 0 _))⟩, ?_⟩
  have hlag : P.lagrangian (φ₀ + t • ζ) xStar =
      P.lagrangian φ₀ xStar + t * (P.compositeQuad ζ).eval xStar := by
    rw [P.lagrangian_eq_eval, P.lagrangian_eq_eval, P.compositeQuad_add, P.compositeQuad_smul,
      ← add_assoc, ComplexQuad.eval_add, ComplexQuad.eval_smul]
  have hmul := (mul_le_mul_of_nonpos_right (le_max_right 0 _) hneg.le).trans_eq
    (div_mul_cancel₀ (r - P.lagrangian φ₀ xStar - 1) hneg.ne)
  rw [hlag]; linarith

/-- Boundary feasibility criterion: if `xStar ∈ P.sionSet` and `γ : J → ℝ` is nonnegative with
`(P.compositeQuad γ).A.PosDef` and `(P.compositeQuad γ).eval xStar = 0`, then `xStar ∈
P.feasibleSet`. -/
theorem forall_eval_nonneg_of_mem_sionSet_of_posDef_eq_zero {xStar : EuclideanSpace ℂ n}
    (hx : xStar ∈ P.sionSet) {γ : J → ℝ} (hγ_nonneg : ∀ j, 0 ≤ γ j)
    (hγ_pos : (P.compositeQuad γ).A.PosDef) (hγ_zero : (P.compositeQuad γ).eval xStar = 0) :
    xStar ∈ P.feasibleSet := by
  classical
  rw [P.mem_feasibleSet_iff]
  intro j
  obtain ⟨δ, hδ_pos, hδ_posDef⟩ := exists_pos_forall_ge_add_smul_posDef
    (P.con j).isHermitian hγ_pos
  let ζ : J → ℝ := Pi.single j 1 + δ • γ
  have hζ_mem : ζ ∈ P.recessionCone := ⟨fun i ↦ add_nonneg (by by_cases h : i = j <;> simp [h])
      (mul_nonneg hδ_pos.le (hγ_nonneg i)), by
    have hA : (P.compositeQuad ζ).A = (P.con j).A + δ • (P.compositeQuad γ).A := by
      simp only [ζ, P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add,
        ComplexQuad.A_smul]
      rw [P.A_compositeQuad]; simp
    exact hA ▸ (hδ_posDef δ le_rfl).posSemidef⟩
  have hev := P.eval_nonneg_of_mem_sionSet_of_recessionCone hx hζ_mem
  have hev_eq : (P.compositeQuad ζ).eval xStar = (P.con j).eval xStar := by
    simp only [ζ, P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.eval_add,
      ComplexQuad.eval_smul, hγ_zero, mul_zero, add_zero]
    rw [P.eval_compositeQuad]; simp [Pi.single_apply]
  rwa [hev_eq] at hev

/-- **Quantitative constraint violation bound**: for any `xStar ∈ P.sionSet`, constraint `j`, and
positive-definite composite direction `γ` (`∀ i, 0 ≤ γ i`) with lower quadratic-form bound
`m > 0` for `(P.compositeQuad γ).A` and lower quadratic-form bound `μ` for `(P.con j).A`,
if `(P.con j).eval xStar = -r` and `(P.compositeQuad γ).eval xStar = s`, then
`r ≤ (|μ| / m) * s`. -/
theorem violation_bound_of_mem_sionSet {xStar : EuclideanSpace ℂ n} (hx : xStar ∈ P.sionSet)
    (j : J) {γ : J → ℝ} (hγ_nonneg : ∀ i, 0 ≤ γ i) {r s m μ : ℝ}
    (hr_eq : (P.con j).eval xStar = -r) (hs_eq : (P.compositeQuad γ).eval xStar = s)
    (hm_pos : 0 < m)
    (hm : ∀ v : EuclideanSpace ℂ n,
      m * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ (P.compositeQuad γ).A *ᵥ v.ofLp).re)
    (hμ : ∀ v : EuclideanSpace ℂ n,
      μ * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ (P.con j).A *ᵥ v.ofLp).re) :
    r ≤ (|μ| / m) * s := by
  classical
  let α : ℝ := |μ| / m
  let ζ : J → ℝ := Pi.single j 1 + α • γ
  have hζ_A : (P.compositeQuad ζ).A = (P.con j).A + α • (P.compositeQuad γ).A := by
    simp only [ζ, P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add, ComplexQuad.A_smul]
    rw [P.A_compositeQuad]; simp
  have hζ_mem : ζ ∈ P.recessionCone := ⟨fun i ↦ add_nonneg (by by_cases h : i = j <;> simp [h])
      (mul_nonneg (div_nonneg (abs_nonneg μ) hm_pos.le) (hγ_nonneg i)),
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (P.compositeQuad ζ).isHermitian fun v ↦
      RCLike.nonneg_iff.mpr ⟨by
        change 0 ≤ (star v ⬝ᵥ (P.compositeQuad ζ).A *ᵥ v).re
        let vL : EuclideanSpace ℂ n := WithLp.toLp 2 v
        have hsm : α • (P.compositeQuad γ).A = (α : ℂ) • (P.compositeQuad γ).A := by
          ext a b; simp [Complex.real_smul]
        have hre : (star v ⬝ᵥ (P.compositeQuad ζ).A *ᵥ v).re =
            (star vL.ofLp ⬝ᵥ (P.con j).A *ᵥ vL.ofLp).re +
              α * (star vL.ofLp ⬝ᵥ (P.compositeQuad γ).A *ᵥ vL.ofLp).re := by
          rw [hζ_A, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hsm, Matrix.smul_mulVec,
            dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have h3 : α * (m * ‖vL‖ ^ 2) = |μ| * ‖vL‖ ^ 2 := by
          dsimp only [α]; rw [← mul_assoc, div_mul_cancel₀ _ hm_pos.ne']
        have h4 : 0 ≤ (μ + |μ|) * ‖vL‖ ^ 2 := mul_nonneg (by linarith [neg_le_abs μ]) (sq_nonneg _)
        linarith [hμ vL, mul_le_mul_of_nonneg_left (hm vL) (div_nonneg (abs_nonneg μ) hm_pos.le)],
        (P.compositeQuad ζ).isHermitian.im_star_dotProduct_mulVec_self v⟩⟩
  have hev := P.eval_nonneg_of_mem_sionSet_of_recessionCone hx hζ_mem
  have hev_eq : (P.compositeQuad ζ).eval xStar = -r + α * s := by
    simp only [ζ, P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.eval_add,
      ComplexQuad.eval_smul, hs_eq]
    rw [P.eval_compositeQuad]; simp [Pi.single_apply, hr_eq]
  linarith

private lemma inf_eigenvalues_mul_norm_sq_le {A : Matrix n n ℂ} [DecidableEq n]
    (hA : A.IsHermitian) (v : EuclideanSpace ℂ n) :
    (⨅ i : n, hA.eigenvalues i) * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ A *ᵥ v.ofLp).re := by
  let lam : ℝ := ⨅ i : n, hA.eigenvalues i
  have hdiag : (Matrix.diagonal fun i : n ↦ ((hA.eigenvalues i - lam : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr
      (sub_nonneg.mpr (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i))
  have hlam : lam • (1 : Matrix n n ℂ) = (lam : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; simp [Complex.real_smul]
  have hsub_psd : (A - lam • (1 : Matrix n n ℂ)).PosSemidef := by
    have hconj : A - lam • (1 : Matrix n n ℂ) =
        Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary
          (Matrix.diagonal fun i : n ↦ ((hA.eigenvalues i - lam : ℝ) : ℂ)) := by
      have hdiag_eq : (Matrix.diagonal fun i : n ↦ ((hA.eigenvalues i - lam : ℝ) : ℂ)) =
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (lam : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
      rw [hdiag_eq, map_sub, map_smul, map_one, ← hA.spectral_theorem, hlam]
    rw [hconj, Unitary.conjStarAlgAut_apply]
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe).mpr hdiag
  have hre : 0 ≤ (star v.ofLp ⬝ᵥ (A - lam • (1 : Matrix n n ℂ)) *ᵥ v.ofLp).re :=
    hsub_psd.re_dotProduct_nonneg v.ofLp
  have hvv : (star v.ofLp ⬝ᵥ v.ofLp).re = ‖v‖ ^ 2 := by
    rw [show star v.ofLp ⬝ᵥ v.ofLp = inner ℂ v v by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm], inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hlam, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hvv] at hre
  linarith

/-- **Quantitative violation bound (eigenvalue form)**: specialization of
`violation_bound_of_mem_sionSet` taking `m = ⨅ i, hγ_pos.isHermitian.eigenvalues i` and
`μ = ⨅ i, (P.con j).isHermitian.eigenvalues i`. -/
theorem violation_bound_eigenvalues_of_mem_sionSet [DecidableEq n] [Nonempty n]
    {xStar : EuclideanSpace ℂ n} (hx : xStar ∈ P.sionSet) (j : J) {γ : J → ℝ}
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : (P.compositeQuad γ).A.PosDef) {r s : ℝ}
    (hr_eq : (P.con j).eval xStar = -r) (hs_eq : (P.compositeQuad γ).eval xStar = s) :
    r ≤ (|⨅ i : n, (P.con j).isHermitian.eigenvalues i| /
        (⨅ i : n, hγ_pos.isHermitian.eigenvalues i)) * s :=
  P.violation_bound_of_mem_sionSet hx j hγ_nonneg hr_eq hs_eq (by
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min hγ_pos.isHermitian.eigenvalues
    exact lt_of_lt_of_le (hγ_pos.eigenvalues_pos i₀) (le_ciInf fun i ↦ hi₀ i))
    (inf_eigenvalues_mul_norm_sq_le hγ_pos.isHermitian)
    (inf_eigenvalues_mul_norm_sq_le (P.con j).isHermitian)

private lemma mem_kappaSet_and_eval_eq_zero_of_mem_frontier {x : EuclideanSpace ℂ n}
    (hx : x ∈ frontier P.kappaSet) : x ∈ P.kappaSet ∧ P.kappaQuad.eval x = 0 := by
  have hx_mem : x ∈ P.kappaSet := by
    have : x ∈ closure P.kappaSet := hx.1; rwa [P.isClosed_kappaSet.closure_eq] at this
  refine ⟨hx_mem, ?_⟩; have hk_nonneg : 0 ≤ P.kappaQuad.eval x := hx_mem; by_contra hne
  exact hx.2 (interior_maximal (fun _ hy ↦ le_of_lt hy)
    (isOpen_Ioi.preimage P.kappaQuad.continuous_eval) (lt_of_le_of_ne hk_nonneg (Ne.symm hne)))

/-- **Boundary coincidence (`P.kappaQuad.eval = 0`)**: the Sion set and feasible set agree on
the zero locus `{x | P.kappaQuad.eval x = 0}`. -/
theorem sionSet_inter_kappaZero_eq_feasibleSet_inter_kappaZero :
    {x ∈ P.sionSet | P.kappaQuad.eval x = 0} = {x ∈ P.feasibleSet | P.kappaQuad.eval x = 0} := by
  ext x
  refine ⟨fun ⟨hx_sion, hx_zero⟩ ↦ ⟨?_, hx_zero⟩, fun ⟨hx_feas, hx_zero⟩ ↦ ⟨?_, hx_zero⟩⟩
  · exact P.forall_eval_nonneg_of_mem_sionSet_of_posDef_eq_zero hx_sion P.κ_nonneg
      (by simpa only [P.kappaQuad_def] using P.posDef_kappaMatrix)
      (by simpa only [P.kappaQuad_def] using hx_zero)
  · exact P.convexHullFeasible_subset_sionSet (P.feasibleSet_subset_convexHullFeasible hx_feas)

/-- **Boundary coincidence (`frontier P.kappaSet`)**: the Sion set and feasible set agree on
the topological boundary `frontier P.kappaSet`. -/
theorem sionSet_inter_frontier_eq_feasibleSet_inter_frontier :
    P.sionSet ∩ frontier P.kappaSet = P.feasibleSet ∩ frontier P.kappaSet := by
  ext x
  refine ⟨fun ⟨hx_sion, hx_front⟩ ↦ ⟨?_, hx_front⟩, fun ⟨hx_feas, hx_front⟩ ↦ ⟨?_, hx_front⟩⟩
  · have hmem : x ∈ {y ∈ P.sionSet | P.kappaQuad.eval y = 0} :=
      ⟨hx_sion, (P.mem_kappaSet_and_eval_eq_zero_of_mem_frontier hx_front).2⟩
    rw [P.sionSet_inter_kappaZero_eq_feasibleSet_inter_kappaZero] at hmem; exact hmem.1
  · exact P.convexHullFeasible_subset_sionSet (P.feasibleSet_subset_convexHullFeasible hx_feas)

/-- **Boundary maximizer implies strong duality**: if `xStar ∈ P.kappaSet` maximizes
`P.sionFun` on `P.kappaSet` and `P.kappaQuad.eval xStar = 0`, then `P` is strongly dual. -/
theorem isStronglyDual_of_isMaxOn_sionFun_boundary {xStar : EuclideanSpace ℂ n}
    (hx_mem : xStar ∈ P.kappaSet) (hx_max : IsMaxOn P.sionFun P.kappaSet xStar)
    (hx_zero : P.kappaQuad.eval xStar = 0) : P.IsStronglyDual := by
  have hsion_eq : P.sionFun xStar = P.sionVal := by
    rw [P.sionVal_def]
    exact le_antisymm (le_iSup₂_of_le xStar hx_mem le_rfl) (iSup₂_le fun x hx ↦ hx_max hx)
  obtain ⟨x₀, hx₀⟩ := P.feasibleSet_nonempty
  have hsion_ne_bot : P.sionFun xStar ≠ ⊥ := by
    have hge0 : (P.obj.eval x₀ : EReal) ≤ P.primalVal := by
      rw [P.primalVal_def]; exact le_iSup₂_of_le x₀ hx₀ le_rfl
    exact (lt_of_lt_of_le (EReal.bot_lt_coe _)
      (hsion_eq.symm ▸ hge0.trans P.primalVal_le_sionVal)).ne'
  have hx_feas : xStar ∈ P.feasibleSet := by
    have hmem : xStar ∈ {y ∈ P.sionSet | P.kappaQuad.eval y = 0} :=
      ⟨⟨hx_mem, hsion_ne_bot⟩, hx_zero⟩
    rw [P.sionSet_inter_kappaZero_eq_feasibleSet_inter_kappaZero] at hmem; exact hmem.1
  obtain ⟨t, ht_pos, ht_posDef⟩ := exists_pos_forall_ge_add_smul_posDef
    P.obj.isHermitian P.posDef_kappaMatrix
  have htk_mem : t • P.κ ∈ P.dualCone := ⟨fun j ↦ mul_nonneg ht_pos.le (P.κ_nonneg j), by
    rw [P.compositeQuad_smul, ComplexQuad.A_smul, ← P.kappaQuad_def]
    exact (ht_posDef t le_rfl).posSemidef⟩
  have hdual_le : P.dualVal ≤ P.primalVal := by
    calc P.dualVal
        = P.sionFun xStar := P.sionVal_eq_dualVal.symm.trans hsion_eq.symm
      _ ≤ (P.lagrangian (t • P.κ) xStar : EReal) := by rw [P.sionFun_def]; exact iInf₂_le _ htk_mem
      _ = (P.obj.eval xStar : EReal) := by
        rw [P.lagrangian_eq_eval, P.compositeQuad_smul, ComplexQuad.eval_add,
          ComplexQuad.eval_smul, ← P.kappaQuad_def, hx_zero, mul_zero, add_zero]
      _ ≤ P.primalVal := by rw [P.primalVal_def]; exact le_iSup₂_of_le xStar hx_feas le_rfl
  exact le_antisymm hdual_le P.primalVal_le_dualVal

/-- **Frontier maximizer implies strong duality**: if `xStar ∈ frontier P.kappaSet` maximizes
`P.sionFun` on `P.kappaSet`, then `P` is strongly dual. -/
theorem isStronglyDual_of_isMaxOn_sionFun_frontier {xStar : EuclideanSpace ℂ n}
    (hx_front : xStar ∈ frontier P.kappaSet) (hx_max : IsMaxOn P.sionFun P.kappaSet xStar) :
    P.IsStronglyDual :=
  let ⟨hx_mem, hx_zero⟩ := P.mem_kappaSet_and_eval_eq_zero_of_mem_frontier hx_front
  P.isStronglyDual_of_isMaxOn_sionFun_boundary hx_mem hx_max hx_zero

end Lemma4
end CompactQCQP
end Optimization
end
end Papers.arxiv_2504_14083
