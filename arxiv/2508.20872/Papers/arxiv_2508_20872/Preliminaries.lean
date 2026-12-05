module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meggie Marschner, Mathias Staudigl,
   "Tikhonov regularized exterior penalty methods for hierarchical variational inequalities",
   arXiv:2508.20872, https://arxiv.org/abs/2508.20872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Fitzpatrick
public import PaperLib.Optimization.MonotoneOperator.Perturbation

import PaperLib.Optimization.VariationalAnalysis.EquilibriumProblem.Resolvent
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Hierarchical Variational Inequalities: Preliminaries and Regularization Operators

Foundational problem setup, variational inequality reformulations, Hilbert-space existence and
geometric properties, algebraic norm identities, sequence convergence lemmas, and properties of
the Tikhonov-proximal auxiliary mapping and forward-backward residual for hierarchical variational
inequalities $\mathrm{VI}(\mathbb{G}, \mathcal{S}_0)$ where
$\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$ on a real Hilbert space $\mathcal{H}$.

## Main declarations

- **Hierarchical solution sets**: `Papers.arxiv_2508_20872.lowerSolSet`,
  `Papers.arxiv_2508_20872.upperSolSet`, `Papers.arxiv_2508_20872.isMaximalMonotone_add_ofFun`,
  `Papers.arxiv_2508_20872.isClosed_lowerSolSet`, `Papers.arxiv_2508_20872.convex_lowerSolSet`,
  `Papers.arxiv_2508_20872.isBounded_lowerSolSet`,
  `Papers.arxiv_2508_20872.mem_zeroSet_add_convexNormalCone_iff`,
  `Papers.arxiv_2508_20872.exists_vi_of_isBounded_of_isClosed_of_convex`,
  `Papers.arxiv_2508_20872.nonempty_upperSolSet`,
  `Papers.arxiv_2508_20872.isClosed_upperSolSet`, `Papers.arxiv_2508_20872.convex_upperSolSet`.
- **Preliminaries**: `Papers.arxiv_2508_20872.mem_iff_forall_inner_nonneg_of_isMaximalMonotone`,
  `Papers.arxiv_2508_20872.mem_zeroSet_add_convexNormalCone_of_isParamonotone`,
  `Papers.arxiv_2508_20872.norm_add_smul_sq`,
  `Papers.arxiv_2508_20872.norm_add_sq_bounds`,
  `Papers.arxiv_2508_20872.norm_sub_sq_bounds`,
  `Papers.arxiv_2508_20872.summable_posPart_of_le_mul_add`,
  `Papers.arxiv_2508_20872.posPart_le_pow_mul_of_le_mul`,
  `Papers.arxiv_2508_20872.tendsto_of_sub_smul_le`,
  `Papers.arxiv_2508_20872.summable_of_sub_smul_le`.
- **Tikhonov-proximal auxiliary operator and merit function**:
  `Papers.arxiv_2508_20872.tikhonovOp`, `Papers.arxiv_2508_20872.tikhonovLip`,
  `Papers.arxiv_2508_20872.isStronglyMonotone_tikhonovOp`,
  `Papers.arxiv_2508_20872.lipschitzWith_tikhonovOp`,
  `Papers.arxiv_2508_20872.fbStep`, `Papers.arxiv_2508_20872.fbContractionRate`,
  `Papers.arxiv_2508_20872.lipschitzWith_fbStep`,
  `Papers.arxiv_2508_20872.existsUnique_auxSol`, `Papers.arxiv_2508_20872.auxSol`,
  `Papers.arxiv_2508_20872.fbMerit`, `Papers.arxiv_2508_20872.fbMerit_eq_zero_iff`,
  `Papers.arxiv_2508_20872.norm_sub_auxSol_le_mul_fbMerit`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.20872`):
- `\label{eq:P}`, `\label{eq:Phi}`: `lowerSolSet`, `upperSolSet`,
  `tikhonovOp`, `nonempty_upperSolSet`, and structural properties of $\mathcal{S}_0$ and
  $\mathcal{S}_1$.
- `\label{lem:graphMM}`: `mem_iff_forall_inner_nonneg_of_isMaximalMonotone`.
- `\label{lem:solution}`: `mem_zeroSet_add_convexNormalCone_of_isParamonotone` (repaired with
  paramonotonicity of $\mathbb{G}$).
- `\label{lem1}`: `norm_add_smul_sq` (with missing square exponent on $\|u - v\|^2$ restored).
- `\label{lem2}`: `norm_add_sq_bounds`, `norm_sub_sq_bounds`.
- `\label{lem3}`: `summable_posPart_of_le_mul_add`, `posPart_le_pow_mul_of_le_mul`,
  `tendsto_of_sub_smul_le`, `summable_of_sub_smul_le`.
- `\label{lem:Properties-Phi}`: `isStronglyMonotone_tikhonovOp`, `lipschitzWith_tikhonovOp`.
- `\label{lem:gradient}`: `fbMerit`, `fbMerit_eq_zero_iff`, `norm_sub_auxSol_le_mul_fbMerit`.

## Formalization Notes

- `\label{lem:solution}` in `root.tex` omits paramonotonicity of $\mathbb{G}$ (false for general
  monotone Lipschitz maps such as planar skew rotation on the closed unit disk); repaired here by
  assuming `MonotoneOperator.IsParamonotone (MonotoneOperator.ofFun G)`.
- `\label{lem1}` in `root.tex` omits the square on $\|u - v\|$ in the final term; corrected here
  to `-ξ * ‖u - v‖ ^ 2`.
-/

@[expose] public section

open Bornology Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_20872

/-! ### Hierarchical Solution Sets and Standing Assumptions -/

section ProblemSetup

/-- The lower-level solution set $\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$ for a
set-valued operator $A : H \to \mathcal{P}(H)$ and single-valued operator $F : H \to H$. -/
def lowerSolSet {H : Type*} [AddCommGroup H] (A : H → Set H) (F : H → H) : Set H :=
  zeroSet (opAdd A (ofFun F))

/-- Definitional unfolding of `lowerSolSet`. -/
theorem lowerSolSet_def {H : Type*} [AddCommGroup H] (A : H → Set H) (F : H → H) :
    lowerSolSet A F = zeroSet (opAdd A (ofFun F)) := rfl

/-- Membership characterization for `lowerSolSet`: $u \in \mathcal{S}_0 \iff -F(u) \in A(u)$. -/
@[simp, grind =]
theorem mem_lowerSolSet_iff {H : Type*} [AddCommGroup H] {A : H → Set H} {F : H → H} {u : H} :
    u ∈ lowerSolSet A F ↔ -F u ∈ A u := by
  simp only [lowerSolSet_def, mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · rintro ⟨a, ha, _, rfl, hadd⟩
    have ha' : a = -F u := eq_neg_of_add_eq_zero_left hadd
    exact ha' ▸ ha
  · intro hmem
    exact ⟨-F u, hmem, F u, rfl, neg_add_cancel (F u)⟩

/-- Every element of $\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$ belongs to
$\mathrm{dom}(\mathbb{A})$. -/
theorem lowerSolSet_subset_effectiveDomain {H : Type*} [AddCommGroup H]
    (A : H → Set H) (F : H → H) :
    lowerSolSet A F ⊆ effectiveDomain A := fun u hu ↦
  ⟨-F u, mem_lowerSolSet_iff.mp hu⟩

/-- The upper-level hierarchical solution set
$\mathcal{S}_1 = \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{S}_0})$. -/
def upperSolSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) (F G : H → H) : Set H :=
  zeroSet (opAdd (ofFun G) (convexNormalCone (lowerSolSet A F)))

/-- Definitional unfolding of `upperSolSet`. -/
theorem upperSolSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) (F G : H → H) :
    upperSolSet A F G = zeroSet (opAdd (ofFun G) (convexNormalCone (lowerSolSet A F))) := rfl

/-- Variational inequality characterization of $\mathrm{zer}(\mathbb{G} + \mathrm{N}_K)$:
$u \in \mathrm{zer}(\mathbb{G} + \mathrm{N}_K) \iff u \in K \wedge
\forall v \in K,\, 0 \le \langle \mathbb{G}(u), v - u \rangle_{\mathbb{R}}$. -/
theorem mem_zeroSet_add_convexNormalCone_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {G : H → H} {u : H} :
    u ∈ zeroSet (opAdd (ofFun G) (convexNormalCone K)) ↔
      u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪G u, v - u⟫_ℝ := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, mem_convexNormalCone_iff]
  constructor
  · rintro ⟨_, rfl, p, ⟨hu, hp⟩, hadd⟩
    have hp_eq : p = -G u := eq_neg_of_add_eq_zero_right hadd
    refine ⟨hu, fun v hv ↦ ?_⟩
    have hle := hp v hv
    rw [hp_eq, inner_neg_left, neg_nonpos] at hle
    exact hle
  · rintro ⟨hu, hvi⟩
    refine ⟨G u, rfl, -G u, ⟨hu, fun v hv ↦ ?_⟩, add_neg_cancel (G u)⟩
    rw [inner_neg_left, neg_nonpos]
    exact hvi v hv

/-- Membership characterization of `upperSolSet`: $u \in \mathcal{S}_1$ if and only if
$u \in \mathcal{S}_0$ and $\langle \mathbb{G}(u), v - u \rangle_{\mathbb{R}} \ge 0$ for all
$v \in \mathcal{S}_0$. -/
@[simp, grind =]
theorem mem_upperSolSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} {F G : H → H} {u : H} :
    u ∈ upperSolSet A F G ↔ u ∈ lowerSolSet A F ∧ ∀ v ∈ lowerSolSet A F, 0 ≤ ⟪G u, v - u⟫_ℝ :=
  mem_zeroSet_add_convexNormalCone_iff

/-- Every element of $\mathcal{S}_1$ belongs to $\mathcal{S}_0$. -/
theorem upperSolSet_subset_lowerSolSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) (F G : H → H) :
    upperSolSet A F G ⊆ lowerSolSet A F := fun _ hu ↦
  (mem_upperSolSet_iff.mp hu).1

/-- When $\mathrm{dom}(\mathbb{A})$ is bounded, $\mathcal{S}_0$ is bounded. -/
theorem isBounded_lowerSolSet {H : Type*} [NormedAddCommGroup H]
    {A : H → Set H} (hA_dom : IsBounded (effectiveDomain A)) (F : H → H) :
    IsBounded (lowerSolSet A F) :=
  hA_dom.subset (lowerSolSet_subset_effectiveDomain A F)

/-- When $\mathrm{dom}(\mathbb{A})$ is bounded, $\mathcal{S}_1$ is bounded. -/
theorem isBounded_upperSolSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} (hA_dom : IsBounded (effectiveDomain A)) (F G : H → H) :
    IsBounded (upperSolSet A F G) :=
  (isBounded_lowerSolSet hA_dom F).subset (upperSolSet_subset_lowerSolSet A F G)

section HilbertStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under standing assumptions on $(A, F)$, the sum operator $A + F$ is maximally monotone. -/
theorem isMaximalMonotone_add_ofFun {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L_F : ℝ≥0} (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F) :
    IsMaximalMonotone (opAdd A (ofFun F)) :=
  hA.add_ofFun_of_lipschitzWith hF_mono hF_lip

/-- Under standing assumptions on $(A, F)$, $\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$
is closed. -/
theorem isClosed_lowerSolSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L_F : ℝ≥0} (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F) :
    IsClosed (lowerSolSet A F) :=
  (isMaximalMonotone_add_ofFun hA hF_mono hF_lip).isClosed_zeroSet

/-- Under standing assumptions on $(A, F)$, $\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$
is convex. -/
theorem convex_lowerSolSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {F : H → H} {L_F : ℝ≥0} (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F) :
    Convex ℝ (lowerSolSet A F) :=
  (isMaximalMonotone_add_ofFun hA hF_mono hF_lip).convex_zeroSet

/-- **Infinite-dimensional Browder–Hartman–Stampacchia theorem**: on any nonempty bounded closed
convex subset $K$ of a real Hilbert space $H$, every continuous monotone operator $G : H \to H$
admits a variational inequality solution $z^* \in K$ with
$\langle G(z^*), y - z^* \rangle_{\mathbb{R}} \ge 0$ for all $y \in K$. -/
theorem exists_vi_of_isBounded_of_isClosed_of_convex {K : Set H}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_bdd : IsBounded K) {G : H → H} (hG_cont : Continuous G)
    (hG_mono : IsMonotoneOperator G) :
    ∃ z ∈ K, ∀ y ∈ K, 0 ≤ ⟪G z, y - z⟫_ℝ := by
  have hG_mono_on : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪G x - G y, x - y⟫_ℝ := fun x _ y _ ↦ hG_mono x y
  have hres : ∀ n : ℕ, ∃ z ∈ K,
      ∀ y ∈ K, 0 ≤ ⟪G z, y - z⟫_ℝ + (1 / ((n : ℝ) + 1)) * ⟪z - 0, y - z⟫_ℝ := fun n ↦
    (PaperLib.InnerProductSpace.existsUnique_mem_viResolventSet_hilbert hK_ne hK_closed hK_conv
      hG_cont.continuousOn hG_mono_on (by positivity : (0 : ℝ) < (n : ℝ) + 1) 0).exists
  choose z hzK hzvi using hres
  have hz_bdd : IsBounded (Set.range z) :=
    hK_bdd.subset (Set.range_subset_iff.mpr hzK)
  obtain ⟨z_star, φ, hφ_mono, hφ_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hz_bdd
  have hz_star_mem : z_star ∈ K := by
    have hweak_closed : IsClosed (toWeakSpace ℝ H '' K) := by
      rw [← hK_closed.closure_eq, hK_conv.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem_cl : toWeakSpace ℝ H z_star ∈ toWeakSpace ℝ H '' K :=
      hweak_closed.mem_of_tendsto hφ_weak (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hzK _))
    obtain ⟨w, hwK, hw_eq⟩ := hmem_cl
    exact ((toWeakSpace ℝ H).injective hw_eq) ▸ hwK
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK_bdd
  have hM_nn : 0 ≤ M := by
    obtain ⟨y₀, hy₀⟩ := hK_ne
    exact (norm_nonneg y₀).trans (hM y₀ hy₀)
  have hminty : ∀ y ∈ K, 0 ≤ ⟪G y, y - z_star⟫_ℝ := by
    intro y hyK
    have hterm_lim : Tendsto (fun k ↦ ⟪G y, y - z (φ k)⟫_ℝ) atTop (𝓝 ⟪G y, y - z_star⟫_ℝ) := by
      have h1 := (tendsto_const_nhds (x := ⟪G y, y⟫_ℝ)).sub
        (tendsto_inner_of_tendsto_toWeakSpace hφ_weak (G y))
      rw [← inner_sub_right] at h1
      exact h1.congr fun k ↦ (inner_sub_right (G y) y (z (φ k))).symm
    have hphi_tendsto : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
    have herr_lim : Tendsto (fun k ↦ (1 / ((φ k : ℝ) + 1)) * (M * (‖y‖ + M))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (M * (‖y‖ + M))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (M * (‖y‖ + M))
      exact h0.comp hphi_tendsto
    have hineq : ∀ k : ℕ, -((1 / ((φ k : ℝ) + 1)) * (M * (‖y‖ + M))) ≤
        ⟪G y, y - z (φ k)⟫_ℝ := by
      intro k
      have hmono_k : ⟪G (z (φ k)), y - z (φ k)⟫_ℝ ≤ ⟪G y, y - z (φ k)⟫_ℝ := by
        have hm := hG_mono y (z (φ k))
        rw [inner_sub_left] at hm
        linarith
      have hsum_nn : 0 ≤ ⟪G y, y - z (φ k)⟫_ℝ +
          (1 / ((φ k : ℝ) + 1)) * ⟪z (φ k) - 0, y - z (φ k)⟫_ℝ :=
        le_trans (hzvi (φ k) y hyK) (add_le_add hmono_k le_rfl)
      have hcauchy : |⟪z (φ k) - 0, y - z (φ k)⟫_ℝ| ≤ M * (‖y‖ + M) := by
        rw [sub_zero]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hz_le : ‖z (φ k)‖ ≤ M := hM _ (hzK _)
        have hyz_le : ‖y - z (φ k)‖ ≤ ‖y‖ + M := (norm_sub_le y _).trans (by linarith [hz_le])
        exact mul_le_mul hz_le hyz_le (norm_nonneg _) hM_nn
      have hpos_le : ⟪z (φ k) - 0, y - z (φ k)⟫_ℝ ≤ M * (‖y‖ + M) := (abs_le.mp hcauchy).2
      have hpos_coef : (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1) := by positivity
      have hscaled : (1 / ((φ k : ℝ) + 1)) * ⟪z (φ k) - 0, y - z (φ k)⟫_ℝ ≤
          (1 / ((φ k : ℝ) + 1)) * (M * (‖y‖ + M)) :=
        mul_le_mul_of_nonneg_left hpos_le hpos_coef
      linarith [hsum_nn, hscaled]
    have hlim_neg : Tendsto (fun k ↦ -((1 / ((φ k : ℝ) + 1)) * (M * (‖y‖ + M)))) atTop (𝓝 0) := by
      simpa using herr_lim.neg
    exact le_of_tendsto_of_tendsto' hlim_neg hterm_lim hineq
  refine ⟨z_star, hz_star_mem, fun y hyK ↦ ?_⟩
  have hseq : ∀ n : ℕ,
      0 ≤ ⟪G (z_star + (1 / ((n : ℝ) + 2)) • (y - z_star)), y - z_star⟫_ℝ := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_lt : t < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity)]
      linarith
    have hyt_mem : z_star + t • (y - z_star) ∈ K := by
      have hrew : z_star + t • (y - z_star) = (1 - t) • z_star + t • y := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hrew]
      exact hK_conv hz_star_mem hyK (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
    have h0 := hminty (z_star + t • (y - z_star)) hyt_mem
    rw [add_sub_cancel_left, real_inner_smul_right] at h0
    exact nonneg_of_mul_nonneg_right h0 ht_pos
  have ht_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt_lim : Tendsto (fun n : ℕ ↦ z_star + (1 / ((n : ℝ) + 2)) • (y - z_star)) atTop
      (𝓝 z_star) := by
    simpa using tendsto_const_nhds.add (ht_lim.smul_const (y - z_star))
  have hinner_lim : Tendsto
      (fun n : ℕ ↦ ⟪G (z_star + (1 / ((n : ℝ) + 2)) • (y - z_star)), y - z_star⟫_ℝ)
      atTop (𝓝 ⟪G z_star, y - z_star⟫_ℝ) :=
    ((hG_cont.tendsto z_star).comp hpt_lim).inner tendsto_const_nhds
  exact ge_of_tendsto hinner_lim (Eventually.of_forall hseq)

/-- Under standing assumptions on $(A, F, G)$, the upper-level hierarchical solution set
$\mathcal{S}_1 = \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{S}_0})$ is nonempty. -/
theorem nonempty_upperSolSet {A : H → Set H} (hA : IsMaximalMonotone A)
    (hA_dom : IsBounded (effectiveDomain A)) {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F)
    (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith L_G G)
    (hS0_ne : (lowerSolSet A F).Nonempty) :
    (upperSolSet A F G).Nonempty := by
  obtain ⟨z, hz0, hzvi⟩ := exists_vi_of_isBounded_of_isClosed_of_convex hS0_ne
    (isClosed_lowerSolSet hA hF_mono hF_lip) (convex_lowerSolSet hA hF_mono hF_lip)
    (isBounded_lowerSolSet hA_dom F) hG_lip.continuous hG_mono
  exact ⟨z, mem_upperSolSet_iff.mpr ⟨hz0, hzvi⟩⟩

/-- Under standing assumptions on $(A, F, G)$, $\mathbb{G} + \mathrm{N}_{\mathcal{S}_0}$ is
maximally monotone. -/
theorem isMaximalMonotone_add_convexNormalCone {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) (hS0_ne : (lowerSolSet A F).Nonempty) :
    IsMaximalMonotone (opAdd (ofFun G) (convexNormalCone (lowerSolSet A F))) := by
  rw [opAdd_comm]
  exact (isMaximalMonotone_convexNormalCone hS0_ne (isClosed_lowerSolSet hA hF_mono hF_lip)
    (convex_lowerSolSet hA hF_mono hF_lip)).add_ofFun_of_lipschitzWith hG_mono hG_lip

/-- Under standing assumptions on $(A, F, G)$, $\mathcal{S}_1$ is closed. -/
theorem isClosed_upperSolSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) (hS0_ne : (lowerSolSet A F).Nonempty) :
    IsClosed (upperSolSet A F G) :=
  (isMaximalMonotone_add_convexNormalCone hA hF_mono hF_lip hG_mono hG_lip hS0_ne).isClosed_zeroSet

/-- Under standing assumptions on $(A, F, G)$, $\mathcal{S}_1$ is convex. -/
theorem convex_upperSolSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) (hS0_ne : (lowerSolSet A F).Nonempty) :
    Convex ℝ (upperSolSet A F G) :=
  (isMaximalMonotone_add_convexNormalCone hA hF_mono hF_lip hG_mono hG_lip hS0_ne).convex_zeroSet

end HilbertStructure

end ProblemSetup

/-! ### Preliminaries: Maximality, Paramonotone VIs, Norm Identities, and Sequence Lemmas -/

section Preliminaries

/-- **Maximal monotonicity graph criterion**: for a maximally monotone operator $A : H \to
\mathcal{P}(H)$, $a \in A(x)$ if and only if $\langle a - b, x - y \rangle_{\mathbb{R}} \ge 0$
for all $(y, b) \in \mathrm{gra}(A)$. -/
theorem mem_iff_forall_inner_nonneg_of_isMaximalMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A) {x a : H} :
    a ∈ A x ↔ ∀ ⦃y b : H⦄, b ∈ A y → 0 ≤ ⟪a - b, x - y⟫_ℝ := by
  refine ⟨fun ha y b hb ↦ ?_, fun h ↦ hA.mem_of_monotone fun y b hb ↦ ?_⟩
  · rw [real_inner_comm]
    exact hA.isSetMonotone ha hb
  · rw [real_inner_comm]
    exact h hb

/-- **Paramonotone variational inequality characterization**: for any subset $K \subseteq H$, if
$G : H \to H$ is paramonotone (`IsParamonotone (ofFun G)`),
$u^* \in \mathrm{zer}(G + \mathrm{N}_K)$, and $v \in K$ satisfies
$\langle G(v), u^* - v \rangle_{\mathbb{R}} \ge 0$, then $v \in \mathrm{zer}(G + \mathrm{N}_K)$. -/
theorem mem_zeroSet_add_convexNormalCone_of_isParamonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H} {G : H → H}
    (hG : IsParamonotone (ofFun G)) {u_star v : H}
    (hu : u_star ∈ zeroSet (opAdd (ofFun G) (convexNormalCone K)))
    (hvK : v ∈ K) (hinner : 0 ≤ ⟪G v, u_star - v⟫_ℝ) :
    v ∈ zeroSet (opAdd (ofFun G) (convexNormalCone K)) := by
  rw [mem_zeroSet_add_convexNormalCone_iff] at hu ⊢
  rcases hu with ⟨_, hu_vi⟩
  refine ⟨hvK, fun y hyK ↦ ?_⟩
  have h1 : 0 ≤ -⟪G u_star, u_star - v⟫_ℝ := by
    have h := hu_vi v hvK
    rw [show v - u_star = -(u_star - v) by abel, inner_neg_right] at h
    exact h
  have hmono : 0 ≤ ⟪G u_star - G v, u_star - v⟫_ℝ :=
    isSetMonotone_ofFun_iff.mp hG.isSetMonotone u_star v
  rw [inner_sub_left] at hmono
  have hzero : ⟪u_star - v, G u_star - G v⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_left]
    linarith
  have hswap := (hG.2 (x := u_star) (y := v) (u := G u_star) (v := G v) rfl rfl hzero).1
  rw [mem_ofFun_iff] at hswap
  have hsplit : ⟪G v, y - v⟫_ℝ = ⟪G u_star, y - u_star⟫_ℝ + ⟪G v, u_star - v⟫_ℝ := by
    rw [hswap, ← inner_add_right, sub_add_sub_cancel]
  linarith [hu_vi y hyK]

/-- **Affine norm-square identity**: for all $u, v \in H$ and $\xi \in \mathbb{R}$,
$\|u + \xi v\|^2 = (1 + \xi)\|u\|^2 + \xi(1 + \xi)\|v\|^2 - \xi\|u - v\|^2$. -/
theorem norm_add_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (ξ : ℝ) :
    ‖u + ξ • v‖ ^ 2 = (1 + ξ) * ‖u‖ ^ 2 + ξ * (1 + ξ) * ‖v‖ ^ 2 - ξ * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    mul_pow, sq_abs]
  ring

/-- **Weighted Young norm-square bounds (sum)**: for all $u, v \in H$ and $t > 0$,
$(1 - t)\|u\|^2 + (1 - t^{-1})\|v\|^2 \le \|u + v\|^2 \le (1 + t)\|u\|^2 + (1 + t^{-1})\|v\|^2$. -/
theorem norm_add_sq_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {t : ℝ} (ht : 0 < t) :
    (1 - t) * ‖u‖ ^ 2 + (1 - 1 / t) * ‖v‖ ^ 2 ≤ ‖u + v‖ ^ 2 ∧
      ‖u + v‖ ^ 2 ≤ (1 + t) * ‖u‖ ^ 2 + (1 + 1 / t) * ‖v‖ ^ 2 := by
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hinv_sq : (1 / s) ^ 2 = 1 / t := by
    rw [div_pow, one_pow, hs_sq]
  have hsub_sq : 0 ≤ ‖s • u - (1 / s) • v‖ ^ 2 := sq_nonneg _
  have hadd_sq : 0 ≤ ‖s • u + (1 / s) • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
    Real.norm_of_nonneg (one_div_pos.mpr hs_pos).le, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, hs_sq, hinv_sq] at hsub_sq
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
    Real.norm_of_nonneg (one_div_pos.mpr hs_pos).le, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, hs_sq, hinv_sq] at hadd_sq
  have hcancel : s * (1 / s) = 1 := mul_one_div_cancel hs_pos.ne'
  have hinner_upper : 2 * ⟪u, v⟫_ℝ ≤ t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2 := by
    have h1 : 2 * (s * (1 / s) * ⟪u, v⟫_ℝ) ≤ t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2 := by linarith
    rwa [hcancel, one_mul] at h1
  have hinner_lower : -(t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2) ≤ 2 * ⟪u, v⟫_ℝ := by
    have h1 : -(t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2) ≤ 2 * (s * (1 / s) * ⟪u, v⟫_ℝ) := by linarith
    rwa [hcancel, one_mul] at h1
  rw [norm_add_sq_real]
  constructor <;> linarith

/-- **Weighted Young norm-square bounds (difference)**: for all $u, v \in H$ and $t > 0$,
$(1 - t)\|u\|^2 + (1 - t^{-1})\|v\|^2 \le \|u - v\|^2 \le (1 + t)\|u\|^2 + (1 + t^{-1})\|v\|^2$. -/
theorem norm_sub_sq_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {t : ℝ} (ht : 0 < t) :
    (1 - t) * ‖u‖ ^ 2 + (1 - 1 / t) * ‖v‖ ^ 2 ≤ ‖u - v‖ ^ 2 ∧
      ‖u - v‖ ^ 2 ≤ (1 + t) * ‖u‖ ^ 2 + (1 + 1 / t) * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_bounds u (-v) ht

private lemma posPart_succ_le_of_le_mul_add {a b C : ℕ → ℝ} {α : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ α) (hb_nn : ∀ k, 0 ≤ b k)
    (hC : ∀ k, C (k + 1) ≤ a k * C k + b k) (k : ℕ) :
    max (C (k + 1)) 0 ≤ α * max (C k) 0 + b k := by
  have hα_nn : 0 ≤ α := (ha_nn 0).trans (ha_le 0)
  refine max_le ?_ (add_nonneg (mul_nonneg hα_nn (le_max_right _ _)) (hb_nn k))
  calc C (k + 1) ≤ a k * C k + b k := hC k
    _ ≤ a k * max (C k) 0 + b k :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (ha_nn k)) le_rfl
    _ ≤ α * max (C k) 0 + b k :=
        add_le_add (mul_le_mul_of_nonneg_right (ha_le k) (le_max_right _ _)) le_rfl

/-- **Alvarez–Attouch summability of positive parts**: if $0 \le a_k \le \alpha < 1$, $0 \le b_k$,
$\sum_{k=0}^\infty b_k < \infty$, and $C_{k+1} \le a_k C_k + b_k$ for all $k \in \mathbb{N}$, then
$\sum_{k=0}^\infty \max(C_k, 0) < \infty$. -/
theorem summable_posPart_of_le_mul_add {a b C : ℕ → ℝ} {α : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ α) (hα_lt : α < 1)
    (hb_nn : ∀ k, 0 ≤ b k) (hb_sum : Summable b)
    (hC : ∀ k, C (k + 1) ≤ a k * C k + b k) :
    Summable (fun k ↦ max (C k) 0) := by
  let P : ℕ → ℝ := fun k ↦ max (C k) 0
  have hα_nn : 0 ≤ α := (ha_nn 0).trans (ha_le 0)
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hstep : ∀ k, P (k + 1) ≤ α * P k + b k :=
    posPart_succ_le_of_le_mul_add ha_nn ha_le hb_nn hC
  have hsum_succ : Summable (fun k ↦ P (k + 1)) := by
    refine summable_of_sum_range_le (fun k ↦ le_max_right _ _)
      (c := (α * P 0 + ∑' k, b k) / (1 - α)) fun N ↦ ?_
    have hshift : ∑ k ∈ Finset.range N, P k ≤ P 0 + ∑ k ∈ Finset.range N, P (k + 1) := by
      cases N with
      | zero => simp [P]
      | succ n =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k ↦ P (k + 1))]
        linarith [le_max_right (C (n + 1)) 0]
    have hsum_le : ∑ k ∈ Finset.range N, P (k + 1) ≤
        α * (∑ k ∈ Finset.range N, P k) + ∑ k ∈ Finset.range N, b k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstep k
    have hb_part : ∑ k ∈ Finset.range N, b k ≤ ∑' k, b k :=
      hb_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hb_nn k
    have hmul_le : (1 - α) * (∑ k ∈ Finset.range N, P (k + 1)) ≤ α * P 0 + ∑' k, b k := by
      have h1 : α * (∑ k ∈ Finset.range N, P k) ≤
          α * P 0 + α * (∑ k ∈ Finset.range N, P (k + 1)) := by
        nlinarith
      linarith
    exact (le_div_iff₀ h1m_pos).mpr (by linarith)
  exact (summable_nat_add_iff 1).mp hsum_succ

/-- **Alvarez–Attouch geometric decay when $b_k \equiv 0$**: if $0 \le a_k \le \alpha < 1$ and
$C_{k+1} \le a_k C_k$ for all $k \in \mathbb{N}$, then $\max(C_k, 0) \le \alpha^{k-1} \max(C_1, 0)$
for all $k \ge 1$. -/
theorem posPart_le_pow_mul_of_le_mul {a C : ℕ → ℝ} {α : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ α)
    (hC : ∀ k, C (k + 1) ≤ a k * C k) {k : ℕ} (hk : 1 ≤ k) :
    max (C k) 0 ≤ α ^ (k - 1) * max (C 1) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ n ih =>
    have hstep := posPart_succ_le_of_le_mul_add ha_nn ha_le (fun _ ↦ le_rfl)
      (fun j ↦ by simpa using hC j) (n + 1)
    rw [add_zero] at hstep
    have hα_nn : 0 ≤ α := (ha_nn 0).trans (ha_le 0)
    calc max (C (n + 1 + 1)) 0 ≤ α * max (C (n + 1)) 0 := hstep
      _ ≤ α * (α ^ n * max (C 1) 0) := mul_le_mul_of_nonneg_left ih hα_nn
      _ = α ^ (n + 1) * max (C 1) 0 := by rw [pow_succ']; ring

/-- **Alvarez–Attouch sequence convergence ($d \le 1$)**: if $(w_k)_{k \in \mathbb{N}}$ is
nonnegative, $d \le 1$, $w_{k+1} - d w_k \le C_{k+1}$ for all $k \in \mathbb{N}$, and
$\sum_{k=0}^\infty \max(C_k, 0) < \infty$, then $(w_k)_{k \in \mathbb{N}}$ converges. -/
theorem tendsto_of_sub_smul_le {C w : ℕ → ℝ} {d : ℝ} (hd_le : d ≤ 1)
    (hw_nn : ∀ k, 0 ≤ w k) (hCw : ∀ k, w (k + 1) - d * w k ≤ C (k + 1))
    (hP_sum : Summable (fun k ↦ max (C k) 0)) :
    ∃ L : ℝ, Tendsto w atTop (𝓝 L) := by
  let P : ℕ → ℝ := fun k ↦ max (C k) 0
  have hP_succ_sum : Summable (fun k ↦ P (k + 1)) := (summable_nat_add_iff 1).mpr hP_sum
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, P (k + 1)
  have hS_lim : Tendsto S atTop (𝓝 (∑' k, P (k + 1))) :=
    hP_succ_sum.hasSum.tendsto_sum_nat
  have hS_le : ∀ N, S N ≤ ∑' k, P (k + 1) := fun N ↦
    hP_succ_sum.sum_le_tsum (Finset.range N) fun k _ ↦ le_max_right _ _
  let s : ℕ → ℝ := fun N ↦ w N - S N
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
    have h1 : w (k + 1) - w k ≤ P (k + 1) := by
      have hdw : d * w k ≤ w k := mul_le_of_le_one_left (hw_nn k) hd_le
      exact (by linarith [hCw k] : w (k + 1) - w k ≤ C (k + 1)).trans (le_max_left _ _)
    have hS_succ : S (k + 1) = S k + P (k + 1) := Finset.sum_range_succ _ k
    dsimp only [s]
    linarith
  have hs_bdd : BddBelow (Set.range s) := ⟨-(∑' k, P (k + 1)), by
    rintro _ ⟨N, rfl⟩
    dsimp only [s]
    linarith [hw_nn N, hS_le N]⟩
  have hs_lim : ∃ l, Tendsto s atTop (𝓝 l) := by
    rcases tendsto_atTop_of_antitone hs_anti with hbot | hl
    · exfalso
      obtain ⟨M, hM⟩ := hs_bdd
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atBot.mp hbot (M - 1))
      have h1 : s N ≤ M - 1 := hN N le_rfl
      have h2 : M ≤ s N := hM (mem_range_self N)
      linarith
    · exact hl
  obtain ⟨l, hl⟩ := hs_lim
  refine ⟨l + ∑' k, P (k + 1), ?_⟩
  have hw_eq : w = fun N ↦ s N + S N := funext fun N ↦ by simp [s]
  rw [hw_eq]
  exact hl.add hS_lim

/-- **Alvarez–Attouch $\ell^1$ summability ($d \in [0, 1)$)**: if $(w_k)_{k \in \mathbb{N}}$ is
nonnegative, $0 \le d < 1$, $w_{k+1} - d w_k \le C_{k+1}$ for all $k \in \mathbb{N}$, and
$\sum_{k=0}^\infty \max(C_k, 0) < \infty$, then $\sum_{k=0}^\infty w_k < \infty$ (and in
particular $w_k \to 0$). -/
theorem summable_of_sub_smul_le {C w : ℕ → ℝ} {d : ℝ} (hd_nn : 0 ≤ d) (hd_lt : d < 1)
    (hw_nn : ∀ k, 0 ≤ w k) (hCw : ∀ k, w (k + 1) - d * w k ≤ C (k + 1))
    (hP_sum : Summable (fun k ↦ max (C k) 0)) :
    Summable w := by
  let P : ℕ → ℝ := fun k ↦ max (C k) 0
  have hP_succ_sum : Summable (fun k ↦ P (k + 1)) := (summable_nat_add_iff 1).mpr hP_sum
  have h1m_pos : 0 < 1 - d := sub_pos.mpr hd_lt
  have hw_succ_sum : Summable (fun k ↦ w (k + 1)) := by
    refine summable_of_sum_range_le (fun k ↦ hw_nn (k + 1))
      (c := (d * w 0 + ∑' k, P (k + 1)) / (1 - d)) fun N ↦ ?_
    have hshift : ∑ k ∈ Finset.range N, w k ≤ w 0 + ∑ k ∈ Finset.range N, w (k + 1) := by
      cases N with
      | zero => simp [hw_nn 0]
      | succ n =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k ↦ w (k + 1))]
        linarith [hw_nn (n + 1)]
    have hsum_le : ∑ k ∈ Finset.range N, w (k + 1) ≤
        d * (∑ k ∈ Finset.range N, w k) + ∑ k ∈ Finset.range N, P (k + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      linarith [hCw k, le_max_left (C (k + 1)) 0]
    have hP_part : ∑ k ∈ Finset.range N, P (k + 1) ≤ ∑' k, P (k + 1) :=
      hP_succ_sum.sum_le_tsum (Finset.range N) fun k _ ↦ le_max_right _ _
    have hmul_le : (1 - d) * (∑ k ∈ Finset.range N, w (k + 1)) ≤ d * w 0 + ∑' k, P (k + 1) := by
      have h1 : d * (∑ k ∈ Finset.range N, w k) ≤
          d * w 0 + d * (∑ k ∈ Finset.range N, w (k + 1)) := by
        nlinarith
      linarith
    exact (le_div_iff₀ h1m_pos).mpr (by linarith)
  exact (summable_nat_add_iff 1).mp hw_succ_sum

end Preliminaries

/-! ### Tikhonov-Proximal Auxiliary Operator, Forward-Backward Map, and Merit Function -/

section AuxiliaryProblem

/-- The Tikhonov-proximal regularized single-valued operator
$\Phi_{\alpha,\beta}(v, w) = \mathbb{F}(v) + \beta \mathbb{G}(v) + \alpha(v - w)$. -/
def tikhonovOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F G : H → H) (α β : ℝ) (w v : H) : H :=
  F v + β • G v + α • (v - w)

/-- Definitional unfolding of `tikhonovOp`. -/
theorem tikhonovOp_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F G : H → H) (α β : ℝ) (w v : H) :
    tikhonovOp F G α β w v = F v + β • G v + α • (v - w) := rfl

/-- Pointwise evaluation formula for `tikhonovOp`. -/
@[simp, grind =]
theorem tikhonovOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (F G : H → H) (α β : ℝ) (w v : H) :
    tikhonovOp F G α β w v = F v + β • G v + α • (v - w) := rfl

/-- The combined Lipschitz modulus $L_{\alpha,\beta} = L_F + \beta L_G + \alpha$ of
$\Phi_{\alpha,\beta}(\cdot, w)$. -/
def tikhonovLip (L_F L_G : ℝ≥0) (α β : ℝ) : ℝ :=
  (L_F : ℝ) + β * (L_G : ℝ) + α

/-- Definitional unfolding of `tikhonovLip`. -/
theorem tikhonovLip_def (L_F L_G : ℝ≥0) (α β : ℝ) :
    tikhonovLip L_F L_G α β = (L_F : ℝ) + β * (L_G : ℝ) + α := rfl

/-- Positivity of `tikhonovLip` whenever $\alpha > 0$ and $\beta \ge 0$. -/
theorem tikhonovLip_pos (L_F L_G : ℝ≥0) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    0 < tikhonovLip L_F L_G α β := by
  dsimp only [tikhonovLip]
  positivity

/-- Lower bound $\alpha \le L_{\alpha,\beta}$ whenever $\beta \ge 0$. -/
theorem le_tikhonovLip (L_F L_G : ℝ≥0) (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    α ≤ tikhonovLip L_F L_G α β := by
  dsimp only [tikhonovLip]
  have h1 : 0 ≤ (L_F : ℝ) + β * (L_G : ℝ) := by positivity
  linarith

section HilbertAux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Strong monotonicity of $\Phi_{\alpha,\beta}(\cdot, w)$**: for $\alpha > 0$ and $\beta \ge 0$,
$v \mapsto \Phi_{\alpha,\beta}(v, w)$ is $\alpha$-strongly monotone. -/
theorem isStronglyMonotone_tikhonovOp {F G : H → H} (hF_mono : IsMonotoneOperator F)
    (hG_mono : IsMonotoneOperator G) {α β : ℝ} (hβ : 0 ≤ β) (w : H) :
    IsStronglyMonotoneOperator α (tikhonovOp F G α β w) := by
  rw [isStronglyMonotoneOperator_iff]
  intro u v
  have hrew : tikhonovOp F G α β w u - tikhonovOp F G α β w v =
      (F u - F v) + β • (G u - G v) + α • (u - v) := by
    simp only [tikhonovOp_apply, smul_sub]
    abel
  rw [hrew, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hF : 0 ≤ ⟪F u - F v, u - v⟫_ℝ := hF_mono u v
  have hG : 0 ≤ β * ⟪G u - G v, u - v⟫_ℝ := mul_nonneg hβ (hG_mono u v)
  linarith

/-- **Lipschitz norm bound for $\Phi_{\alpha,\beta}(\cdot, w)$**: for $\alpha \ge 0$ and
$\beta \ge 0$,
$\|\Phi_{\alpha,\beta}(u, w) - \Phi_{\alpha,\beta}(v, w)\| \le L_{\alpha,\beta} \|u - v\|$. -/
theorem norm_tikhonovOp_sub_le {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_lip : LipschitzWith L_F F) (hG_lip : LipschitzWith L_G G)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w u v : H) :
    ‖tikhonovOp F G α β w u - tikhonovOp F G α β w v‖ ≤
      tikhonovLip L_F L_G α β * ‖u - v‖ := by
  have hrew : tikhonovOp F G α β w u - tikhonovOp F G α β w v =
      (F u - F v) + β • (G u - G v) + α • (u - v) := by
    simp only [tikhonovOp_apply, smul_sub]
    abel
  have hF : ‖F u - F v‖ ≤ (L_F : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hF_lip.dist_le_mul u v
  have hG : ‖G u - G v‖ ≤ (L_G : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hG_lip.dist_le_mul u v
  rw [hrew]
  calc ‖(F u - F v) + β • (G u - G v) + α • (u - v)‖
      ≤ ‖(F u - F v) + β • (G u - G v)‖ + ‖α • (u - v)‖ := norm_add_le _ _
    _ ≤ (‖F u - F v‖ + ‖β • (G u - G v)‖) + ‖α • (u - v)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = ‖F u - F v‖ + β * ‖G u - G v‖ + α * ‖u - v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ, Real.norm_of_nonneg hα]
    _ ≤ (L_F : ℝ) * ‖u - v‖ + β * ((L_G : ℝ) * ‖u - v‖) + α * ‖u - v‖ := by
        gcongr
    _ = tikhonovLip L_F L_G α β * ‖u - v‖ := by
        dsimp only [tikhonovLip]
        ring

/-- **Lipschitz continuity of $\Phi_{\alpha,\beta}(\cdot, w)$**: for $\alpha \ge 0$ and
$\beta \ge 0$, $v \mapsto \Phi_{\alpha,\beta}(v, w)$ is `L_{\alpha,\beta}`-Lipschitz. -/
theorem lipschitzWith_tikhonovOp {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_lip : LipschitzWith L_F F) (hG_lip : LipschitzWith L_G G)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : H) :
    LipschitzWith ⟨tikhonovLip L_F L_G α β, by dsimp only [tikhonovLip]; positivity⟩
      (tikhonovOp F G α β w) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_tikhonovOp_sub_le hF_lip hG_lip hα hβ w u v

/-- The forward-backward operator
$T_\gamma(v) = \mathsf{J}_{\gamma \mathbb{A}}(v - \gamma \Phi_{\alpha,\beta}(v, w))$. -/
noncomputable def fbStep (A : H → Set H) (F G : H → H) (α β γ : ℝ) (w v : H) : H :=
  resolvent A γ (v - γ • tikhonovOp F G α β w v)

/-- Definitional unfolding of `fbStep`. -/
theorem fbStep_def (A : H → Set H) (F G : H → H) (α β γ : ℝ) (w v : H) :
    fbStep A F G α β γ w v = resolvent A γ (v - γ • tikhonovOp F G α β w v) := rfl

/-- Pointwise evaluation formula for `fbStep`. -/
@[simp, grind =]
theorem fbStep_apply (A : H → Set H) (F G : H → H) (α β γ : ℝ) (w v : H) :
    fbStep A F G α β γ w v = resolvent A γ (v - γ • tikhonovOp F G α β w v) := rfl

/-- The forward-backward contraction factor
$q(\alpha, L, \gamma) = \sqrt{1 - \gamma(2\alpha - \gamma L^2)}$. -/
noncomputable def fbContractionRate (α L γ : ℝ) : ℝ :=
  Real.sqrt (1 - γ * (2 * α - γ * L ^ 2))

/-- Definitional unfolding of `fbContractionRate`. -/
theorem fbContractionRate_def (α L γ : ℝ) :
    fbContractionRate α L γ = Real.sqrt (1 - γ * (2 * α - γ * L ^ 2)) := rfl

/-- Nonnegativity of the radicand $1 - \gamma(2\alpha - \gamma L^2)$ whenever
$0 \le \alpha \le L$. -/
theorem one_sub_fb_radicand_nonneg {α L : ℝ} (hα : 0 ≤ α) (hαL : α ≤ L) (γ : ℝ) :
    0 ≤ 1 - γ * (2 * α - γ * L ^ 2) := by
  have hL2 : α ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hα hαL 2
  have hid : 1 - γ * (2 * α - γ * L ^ 2) = (1 - γ * α) ^ 2 + γ ^ 2 * (L ^ 2 - α ^ 2) := by ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hL2))

/-- Square of `fbContractionRate`: $q(\alpha, L, \gamma)^2 = 1 - \gamma(2\alpha - \gamma L^2)$. -/
theorem fbContractionRate_sq {α L : ℝ} (hα : 0 ≤ α) (hαL : α ≤ L) (γ : ℝ) :
    fbContractionRate α L γ ^ 2 = 1 - γ * (2 * α - γ * L ^ 2) :=
  Real.sq_sqrt (one_sub_fb_radicand_nonneg hα hαL γ)

/-- Strict contraction bound $q(\alpha, L, \gamma) < 1$ whenever $0 < \gamma$ and
$\gamma L^2 < 2\alpha$. -/
theorem fbContractionRate_lt_one {α L γ : ℝ} (hα : 0 ≤ α) (hαL : α ≤ L)
    (hγ_pos : 0 < γ) (hγ_lt : γ * L ^ 2 < 2 * α) :
    fbContractionRate α L γ < 1 := by
  rw [fbContractionRate_def]
  refine lt_of_lt_of_eq (Real.sqrt_lt_sqrt (one_sub_fb_radicand_nonneg hα hαL γ) ?_) Real.sqrt_one
  have hprod : 0 < γ * (2 * α - γ * L ^ 2) := mul_pos hγ_pos (sub_pos.mpr hγ_lt)
  linarith

/-- The forward-backward residual merit function
$\mathcal{G}^\gamma_{\alpha,\beta}(v, w) = \gamma^{-1}(v - T_\gamma(v))$. -/
noncomputable def fbMerit (A : H → Set H) (F G : H → H) (α β γ : ℝ) (w v : H) : H :=
  γ⁻¹ • (v - fbStep A F G α β γ w v)

/-- Definitional unfolding of `fbMerit`. -/
theorem fbMerit_def (A : H → Set H) (F G : H → H) (α β γ : ℝ) (w v : H) :
    fbMerit A F G α β γ w v = γ⁻¹ • (v - fbStep A F G α β γ w v) := rfl

/-- Pointwise evaluation formula for `fbMerit`. -/
@[simp, grind =]
theorem fbMerit_apply (A : H → Set H) (F G : H → H) (α β γ : ℝ) (w v : H) :
    fbMerit A F G α β γ w v = γ⁻¹ • (v - fbStep A F G α β γ w v) := rfl

/-- The unique auxiliary solution $\bar{u}_{\alpha,\beta}(w) \in
\mathrm{zer}(\mathbb{A} + \Phi_{\alpha,\beta}(\cdot, w))$ (defaulting to `0` when no solution
exists). -/
noncomputable def auxSol (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H) : H := by
  classical
  exact if h : ∃ u : H, u ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w)))
    then Classical.choose h else 0

/-- Definitional unfolding of `auxSol`. -/
theorem auxSol_def (A : H → Set H) (F G : H → H) (α β : ℝ) (w : H) :
    auxSol A F G α β w = by
      classical
      exact if h : ∃ u : H, u ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w)))
        then Classical.choose h else 0 := rfl

/-- Totalized-value guard: when no auxiliary solution exists, `auxSol` returns `0`. -/
theorem auxSol_eq_zero_of_not_exists {A : H → Set H} {F G : H → H} {α β : ℝ} {w : H}
    (h : ¬ ∃ u : H, u ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w)))) :
    auxSol A F G α β w = 0 := by
  classical
  rw [auxSol_def, dite_eq_right_of_eq_false (eq_false h)]

section HilbertCompleteAux

variable [CompleteSpace H]

/-- **Contraction property of the forward-backward step $T_\gamma$**: for $\alpha > 0$,
$\beta \ge 0$, and $0 < \gamma < 2\alpha / L_{\alpha,\beta}^2$, we have
$\|T_\gamma(z_1) - T_\gamma(z_2)\| \le q(\alpha, L_{\alpha,\beta}, \gamma) \|z_1 - z_2\|$. -/
theorem norm_fbStep_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ_pos : 0 < γ) (w z₁ z₂ : H) :
    ‖fbStep A F G α β γ w z₁ - fbStep A F G α β γ w z₂‖ ≤
      fbContractionRate α (tikhonovLip L_F L_G α β) γ * ‖z₁ - z₂‖ := by
  set L := tikhonovLip L_F L_G α β
  set q := fbContractionRate α L γ
  have hαL : α ≤ L := le_tikhonovLip L_F L_G α hβ
  have hres : ‖fbStep A F G α β γ w z₁ - fbStep A F G α β γ w z₂‖ ≤
      ‖(z₁ - γ • tikhonovOp F G α β w z₁) - (z₂ - γ • tikhonovOp F G α β w z₂)‖ := by
    have h1 := (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul
      (z₁ - γ • tikhonovOp F G α β w z₁) (z₂ - γ • tikhonovOp F G α β w z₂)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, fbStep_apply] using h1
  have hrew : (z₁ - γ • tikhonovOp F G α β w z₁) - (z₂ - γ • tikhonovOp F G α β w z₂) =
      (z₁ - z₂) - γ • (tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂) := by
    rw [smul_sub]
    abel
  have hstrong : α * ‖z₁ - z₂‖ ^ 2 ≤
      ⟪tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂, z₁ - z₂⟫_ℝ :=
    (isStronglyMonotoneOperator_iff.mp
      (isStronglyMonotone_tikhonovOp hF_mono hG_mono hβ w)) z₁ z₂
  have hlip_Φ : ‖tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂‖ ≤ L * ‖z₁ - z₂‖ :=
    norm_tikhonovOp_sub_le hF_lip hG_lip hα.le hβ w z₁ z₂
  have hlip_sq :
      ‖tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂‖ ^ 2 ≤ L ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
    have h0 := norm_nonneg (tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂)
    nlinarith
  have hsq : ‖fbStep A F G α β γ w z₁ - fbStep A F G α β γ w z₂‖ ^ 2 ≤
      q ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
    have h1 : ‖fbStep A F G α β γ w z₁ - fbStep A F G α β γ w z₂‖ ^ 2 ≤
        ‖(z₁ - z₂) - γ • (tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂)‖ ^ 2 := by
      rw [← hrew]
      exact pow_le_pow_left₀ (norm_nonneg _) hres 2
    have hexp : ‖(z₁ - z₂) - γ • (tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂)‖ ^ 2 =
        ‖z₁ - z₂‖ ^ 2 -
          2 * γ * ⟪tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂, z₁ - z₂⟫_ℝ +
          γ ^ 2 * ‖tikhonovOp F G α β w z₁ - tikhonovOp F G α β w z₂‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z₁ - z₂), norm_smul,
        Real.norm_of_nonneg hγ_pos.le, mul_pow]
      ring
    have hq2 : q ^ 2 = 1 - γ * (2 * α - γ * L ^ 2) := fbContractionRate_sq hα.le hαL γ
    nlinarith [sq_nonneg γ]
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (fbStep A F G α β γ w z₁ - fbStep A F G α β γ w z₂),
    mul_nonneg hq_nn (norm_nonneg (z₁ - z₂))]

/-- `ContractingWith` instance for the forward-backward operator $T_\gamma$ when
$0 < \gamma < 2\alpha / L_{\alpha,\beta}^2$. -/
theorem contractingWith_fbStep {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ_pos : 0 < γ) (hγ_lt : γ * tikhonovLip L_F L_G α β ^ 2 < 2 * α) (w : H) :
    ContractingWith ⟨fbContractionRate α (tikhonovLip L_F L_G α β) γ, Real.sqrt_nonneg _⟩
      (fbStep A F G α β γ w) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  · exact Subtype.mk_lt_mk.mpr
      (fbContractionRate_lt_one hα.le (le_tikhonovLip L_F L_G α hβ) hγ_pos hγ_lt)
  · rw [dist_eq_norm, dist_eq_norm]
    exact norm_fbStep_sub_le hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ_pos w z₁ z₂

/-- Fixed points of `fbStep A F G α β γ w` coincide with zeros of
$\mathbb{A} + \Phi_{\alpha,\beta}(\cdot, w)$ for any $\gamma > 0$. -/
theorem isFixedPt_fbStep_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    (F G : H → H) {α β γ : ℝ} (hγ : 0 < γ) (w u : H) :
    fbStep A F G α β γ w u = u ↔ u ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w))) := by
  rw [fbStep_apply, eq_comm, hA.eq_resolvent_iff_mem hγ]
  have hsub : γ⁻¹ • ((u - γ • tikhonovOp F G α β w u) - u) = -tikhonovOp F G α β w u := by
    rw [show (u - γ • tikhonovOp F G α β w u) - u = -(γ • tikhonovOp F G α β w u) by abel,
      smul_neg, inv_smul_smul₀ hγ.ne']
  rw [hsub]
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun hu ↦ ⟨-tikhonovOp F G α β w u, hu, tikhonovOp F G α β w u, rfl, neg_add_cancel _⟩,
    fun ⟨a, ha, _, rfl, hadd⟩ ↦ (eq_neg_of_add_eq_zero_left hadd) ▸ ha⟩

/-- **Existence and uniqueness of the auxiliary solution $\bar{u}_{\alpha,\beta}(w)$**: for all
$\alpha > 0$, $\beta \ge 0$, and $w \in H$, the auxiliary monotone inclusion
$0 \in \mathbb{A}(u) + \Phi_{\alpha,\beta}(u, w)$ admits a unique solution. -/
theorem existsUnique_auxSol {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    ∃! u : H, u ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w))) := by
  set L := tikhonovLip L_F L_G α β
  have hL_pos : 0 < L := tikhonovLip_pos L_F L_G hα hβ
  set γ : ℝ := α / L ^ 2
  have hγ_pos : 0 < γ := div_pos hα (sq_pos_of_pos hL_pos)
  have hγ_lt : γ * L ^ 2 < 2 * α := by
    dsimp only [γ]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hL_pos).ne']
    linarith
  have hcontr := contractingWith_fbStep hA hF_mono hF_lip hG_mono hG_lip hα hβ hγ_pos hγ_lt w
  let u : H := hcontr.fixedPoint (fbStep A F G α β γ w)
  have hu_fix : fbStep A F G α β γ w u = u := hcontr.fixedPoint_isFixedPt
  refine ⟨u, (isFixedPt_fbStep_iff hA F G hγ_pos w u).mp hu_fix, fun u' hu' ↦ ?_⟩
  exact hcontr.fixedPoint_unique ((isFixedPt_fbStep_iff hA F G hγ_pos w u').mpr hu')

/-- Membership of `auxSol` in $\mathrm{zer}(\mathbb{A} + \Phi_{\alpha,\beta}(\cdot, w))$ for
$\alpha > 0$ and $\beta \ge 0$. -/
theorem auxSol_mem_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    auxSol A F G α β w ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w))) := by
  classical
  have hex := (existsUnique_auxSol hA hF_mono hF_lip hG_mono hG_lip hα hβ w).exists
  have heq : auxSol A F G α β w = Classical.choose hex := by
    simp only [auxSol_def, hex, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec hex

/-- Inclusion $-\Phi_{\alpha,\beta}(\bar{u}_{\alpha,\beta}(w), w) \in
\mathbb{A}(\bar{u}_{\alpha,\beta}(w))$. -/
theorem neg_tikhonovOp_auxSol_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    -tikhonovOp F G α β w (auxSol A F G α β w) ∈ A (auxSol A F G α β w) := by
  have hmem := auxSol_mem_zeroSet hA hF_mono hF_lip hG_mono hG_lip hα hβ w
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff] at hmem
  rcases hmem with ⟨a, ha, _, rfl, hadd⟩
  exact (eq_neg_of_add_eq_zero_left hadd) ▸ ha

/-- Every auxiliary solution $\bar{u}_{\alpha,\beta}(w)$ lies in $\mathrm{dom}(\mathbb{A})$. -/
theorem auxSol_mem_effectiveDomain {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H) :
    auxSol A F G α β w ∈ effectiveDomain A :=
  ⟨_, neg_tikhonovOp_auxSol_mem hA hF_mono hF_lip hG_mono hG_lip hα hβ w⟩

/-- Uniqueness characterization of `auxSol`: $u = \bar{u}_{\alpha,\beta}(w)$ if and only if
$u \in \mathrm{zer}(\mathbb{A} + \Phi_{\alpha,\beta}(\cdot, w))$. -/
theorem eq_auxSol_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {w u : H} :
    u = auxSol A F G α β w ↔ u ∈ zeroSet (opAdd A (ofFun (tikhonovOp F G α β w))) := by
  refine ⟨fun h ↦ h ▸ auxSol_mem_zeroSet hA hF_mono hF_lip hG_mono hG_lip hα hβ w, fun hu ↦ ?_⟩
  obtain ⟨_, -, huniq⟩ := existsUnique_auxSol hA hF_mono hF_lip hG_mono hG_lip hα hβ w
  exact (huniq u hu).trans
    (huniq (auxSol A F G α β w) (auxSol_mem_zeroSet hA hF_mono hF_lip hG_mono hG_lip hα hβ w)).symm

/-- Fixed-point characterization of `auxSol`: for $\gamma > 0$,
$T_\gamma(\bar{u}_{\alpha,\beta}(w)) = \bar{u}_{\alpha,\beta}(w)$. -/
theorem fbStep_auxSol_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (w : H) :
    fbStep A F G α β γ w (auxSol A F G α β w) = auxSol A F G α β w :=
  (isFixedPt_fbStep_iff hA F G hγ w (auxSol A F G α β w)).mpr
    (auxSol_mem_zeroSet hA hF_mono hF_lip hG_mono hG_lip hα hβ w)

/-- Zero-residual equivalence: for $\alpha > 0$, $\beta \ge 0$, and $\gamma > 0$,
$\mathcal{G}^\gamma_{\alpha,\beta}(v, w) = 0 \iff v = \bar{u}_{\alpha,\beta}(w)$. -/
theorem fbMerit_eq_zero_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (w v : H) :
    fbMerit A F G α β γ w v = 0 ↔ v = auxSol A F G α β w := by
  rw [fbMerit_apply, smul_eq_zero, or_iff_right (inv_pos.mpr hγ).ne', sub_eq_zero, eq_comm,
    isFixedPt_fbStep_iff hA F G hγ w v,
    eq_auxSol_iff hA hF_mono hF_lip hG_mono hG_lip hα hβ]

/-- **Residual-to-solution error bound**: for all $\alpha > 0$, $\beta \ge 0$, $\gamma > 0$, and
$v, w \in H$,
$\|v - \bar{u}_{\alpha,\beta}(w)\| \le \frac{1 + \gamma L_{\alpha,\beta}}{\alpha}
\|\mathcal{G}^\gamma_{\alpha,\beta}(v, w)\|$. -/
theorem norm_sub_auxSol_le_mul_fbMerit {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (v w : H) :
    ‖v - auxSol A F G α β w‖ ≤
      ((1 + γ * tikhonovLip L_F L_G α β) / α) * ‖fbMerit A F G α β γ w v‖ := by
  set u_bar := auxSol A F G α β w
  set g := fbMerit A F G α β γ w v
  set Φ := tikhonovOp F G α β w
  set L := tikhonovLip L_F L_G α β
  have hg_sub : v - γ • g = fbStep A F G α β γ w v := by
    dsimp only [g]
    rw [fbMerit_apply, smul_inv_smul₀ hγ.ne', sub_sub_cancel]
  have hmem1 : g - Φ v ∈ A (v - γ • g) := by
    have hres := hA.sub_resolvent_mem hγ (v - γ • Φ v)
    change γ⁻¹ • ((v - γ • Φ v) - fbStep A F G α β γ w v) ∈ A (fbStep A F G α β γ w v) at hres
    have heq_val : γ⁻¹ • ((v - γ • Φ v) - fbStep A F G α β γ w v) = g - Φ v := by
      rw [show (v - γ • Φ v) - fbStep A F G α β γ w v =
        (v - fbStep A F G α β γ w v) - γ • Φ v by abel, smul_sub, inv_smul_smul₀ hγ.ne']
      rfl
    rwa [heq_val, ← hg_sub] at hres
  have hmem2 : -Φ u_bar ∈ A u_bar :=
    neg_tikhonovOp_auxSol_mem hA hF_mono hF_lip hG_mono hG_lip hα hβ w
  have hmono_A := hA.isSetMonotone hmem1 hmem2
  rw [show (g - Φ v) - (-Φ u_bar) = g - (Φ v - Φ u_bar) by abel,
    show (v - γ • g) - u_bar = (v - u_bar) - γ • g by abel] at hmono_A
  have hexp : ⟪(v - u_bar) - γ • g, g - (Φ v - Φ u_bar)⟫_ℝ =
      ⟪v - u_bar, g⟫_ℝ - ⟪v - u_bar, Φ v - Φ u_bar⟫_ℝ - γ * ‖g‖ ^ 2 +
        γ * ⟪g, Φ v - Φ u_bar⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hexp] at hmono_A
  have hstrong : α * ‖v - u_bar‖ ^ 2 ≤ ⟪v - u_bar, Φ v - Φ u_bar⟫_ℝ := by
    rw [real_inner_comm]
    exact (isStronglyMonotoneOperator_iff.mp
      (isStronglyMonotone_tikhonovOp hF_mono hG_mono hβ w)) v u_bar
  have hcs1 : ⟪v - u_bar, g⟫_ℝ ≤ ‖v - u_bar‖ * ‖g‖ := real_inner_le_norm _ _
  have hcs2 : ⟪g, Φ v - Φ u_bar⟫_ℝ ≤ ‖g‖ * ‖Φ v - Φ u_bar‖ := real_inner_le_norm _ _
  have hlip_Φ : ‖Φ v - Φ u_bar‖ ≤ L * ‖v - u_bar‖ :=
    norm_tikhonovOp_sub_le hF_lip hG_lip hα.le hβ w v u_bar
  have hquad : α * ‖v - u_bar‖ ^ 2 ≤ (1 + γ * L) * ‖g‖ * ‖v - u_bar‖ := by
    have hγ_g_nn : 0 ≤ γ * ‖g‖ ^ 2 := mul_nonneg hγ.le (sq_nonneg _)
    have hγ_inner : γ * ⟪g, Φ v - Φ u_bar⟫_ℝ ≤ γ * (L * ‖v - u_bar‖ * ‖g‖) := by
      have h1 : ⟪g, Φ v - Φ u_bar⟫_ℝ ≤ L * ‖v - u_bar‖ * ‖g‖ := by
        calc ⟪g, Φ v - Φ u_bar⟫_ℝ ≤ ‖g‖ * ‖Φ v - Φ u_bar‖ := hcs2
          _ ≤ ‖g‖ * (L * ‖v - u_bar‖) := mul_le_mul_of_nonneg_left hlip_Φ (norm_nonneg _)
          _ = L * ‖v - u_bar‖ * ‖g‖ := by ring
      exact mul_le_mul_of_nonneg_left h1 hγ.le
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (v - u_bar)) with hv_zero | hv_pos
  · rw [← hv_zero]
    exact mul_nonneg (div_nonneg (by have := tikhonovLip_pos L_F L_G hα hβ; positivity) hα.le)
      (norm_nonneg _)
  · have hlin : α * ‖v - u_bar‖ ≤ (1 + γ * L) * ‖g‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

end HilbertCompleteAux

end HilbertAux

end AuxiliaryProblem

end Papers.arxiv_2508_20872
