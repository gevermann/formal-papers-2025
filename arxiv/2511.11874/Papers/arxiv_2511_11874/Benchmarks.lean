module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11874.MixedAndTransport
public import Papers.arxiv_2511_11874.GalerkinWitness
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Benchmark Computational Domains, High-Contrast Mobility, and Weak Fine-Scale BVPs

This module formalizes under standard Lean axioms the computational domains, coarse/refined
partitions, extensions, time-stepping, high-contrast mobility, and benchmark boundary-value
problems of `arXiv:2511.11874` (`arXiv:2511.11874v1`):

1. **Computational domains, coarse/refined partitions, extensions, Forward Euler, and CFL**:
   target domain $\Omega = [0, 9] \times [0, 3]$, two-sided extended domain
   $\Omega_{\mathrm{ext}}^{\mathrm{(LR)}} = [-9/5, 54/5] \times [0, 3]$, right-extended domain
   $\Omega_{\mathrm{ext}}^{\mathrm{(R)}} = [0, 63/5] \times [0, 3]$, exact areas and inclusions,
   $10 \times 1$ coarse blocks, $20 \times 1$ refined flow blocks, edge-averaged velocities,
   periodic left and reflective right concentration extensions, Forward Euler discrete mass
   conservation, and the Courant–Friedrichs–Lewy (CFL) number.
2. **High-contrast mobility and weak $H(\mathrm{div}) \times H^1$ fine-scale benchmark BVPs**:
   the dual-continuum high-contrast mobility $\lambda(s) \in \{1, 1000\}$ with exact contrast
   ratio $1000$, boundary-value problem predicates `IsGravityDrivenFingeringBVP`,
   `IsViscousFingeringBVP`, and `IsInterfaceFlatteningBVP` formulated in weak variational form
   across discontinuous `highContrastMobility`, single-continuum channel witnesses, and genuine
   **two-continuum $1000:1$ high-contrast witnesses**
   (`isInterfaceFlatteningBVP_twoContinuum_witness`, `isViscousFingeringBVP_twoContinuum_witness`)
   exhibiting non-differentiable interface kinks and velocity jumps on `targetDomain` and
   `rightExtDomain`.

## Main declarations

* `Papers.arxiv_2511_11874.targetDomain`, `Papers.arxiv_2511_11874.twoSidedExtDomain`,
  `Papers.arxiv_2511_11874.rightExtDomain`, `Papers.arxiv_2511_11874.coarseBlock`,
  `Papers.arxiv_2511_11874.refinedFlowBlock`, `Papers.arxiv_2511_11874.edgeAvgVelocity`,
  `Papers.arxiv_2511_11874.periodicHorizExt`, `Papers.arxiv_2511_11874.reflectiveRightExt`,
  `Papers.arxiv_2511_11874.forwardEulerConcStep`, `Papers.arxiv_2511_11874.cflNumber`.
* `Papers.arxiv_2511_11874.highContrastMobility`,
  `Papers.arxiv_2511_11874.viscousDarcyVelocity`,
  `Papers.arxiv_2511_11874.IsGravityDrivenFingeringBVP`,
  `Papers.arxiv_2511_11874.IsViscousFingeringBVP`,
  `Papers.arxiv_2511_11874.IsInterfaceFlatteningBVP`,
  `Papers.arxiv_2511_11874.isInterfaceFlatteningBVP_twoContinuum_witness`,
  `Papers.arxiv_2511_11874.isViscousFingeringBVP_twoContinuum_witness`.

## Source correspondence

* `paper6.tex`, lines 618–643, 671, 704, 787, 842, 892, 1002,
  1078–1081, 1102, 1114: domains, $10 \times 1$ and $20 \times 1$ grids, extensions, Forward
  Euler, CFL number, and simulation horizons.
* `paper6.tex`, lines 657–666, 949–972, and 1051–1072: high-contrast mobility and fine-scale
  benchmark BVPs.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology
local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Computational domains, coarse/fine grid geometry, extensions, Forward Euler, and CFL -/

section DomainsGridsAndCFL

/-- Target computational domain $\Omega = [0, 9] \times [0, 3]$ in `EuclideanSpace ℝ (Fin 2)`. -/
def targetDomain : Set (EuclideanSpace ℝ (Fin 2)) := planarRect 0 9 0 3

/-- Definitional formula for `targetDomain`. -/
theorem targetDomain_def : targetDomain = planarRect 0 9 0 3 := rfl

/-- Exact Lebesgue area $27$ of `targetDomain`. -/
theorem volume_real_targetDomain : volume.real targetDomain = 27 := by
  rw [targetDomain_def, volume_real_planarRect (by norm_num) (by norm_num)]
  norm_num

/-- Two-sided extended domain $\Omega_{\mathrm{ext}}^{\mathrm{(LR)}} = [-9/5, 54/5] \times [0, 3]$
with extension width $\Delta^{\mathrm{ext}} = 9/5 = 1.8$. -/
def twoSidedExtDomain : Set (EuclideanSpace ℝ (Fin 2)) := planarRect (-9 / 5) (54 / 5) 0 3

/-- Definitional formula for `twoSidedExtDomain`. -/
theorem twoSidedExtDomain_def :
    twoSidedExtDomain = planarRect (-9 / 5) (54 / 5) 0 3 := rfl

/-- Exact Lebesgue area $189 / 5 = 37.8$ of `twoSidedExtDomain`. -/
theorem volume_real_twoSidedExtDomain : volume.real twoSidedExtDomain = 189 / 5 := by
  rw [twoSidedExtDomain_def, volume_real_planarRect (by norm_num) (by norm_num)]
  norm_num

/-- Right-extended domain $\Omega_{\mathrm{ext}}^{\mathrm{(R)}} = [0, 63/5] \times [0, 3]$
with right extension width $2 \Delta^{\mathrm{ext}} = 18/5 = 3.6$. -/
def rightExtDomain : Set (EuclideanSpace ℝ (Fin 2)) := planarRect 0 (63 / 5) 0 3

/-- Definitional formula for `rightExtDomain`. -/
theorem rightExtDomain_def : rightExtDomain = planarRect 0 (63 / 5) 0 3 := rfl

/-- Exact Lebesgue area $189 / 5 = 37.8$ of `rightExtDomain`. -/
theorem volume_real_rightExtDomain : volume.real rightExtDomain = 189 / 5 := by
  rw [rightExtDomain_def, volume_real_planarRect (by norm_num) (by norm_num)]
  norm_num

/-- Inclusion $\Omega \subseteq \Omega_{\mathrm{ext}}^{\mathrm{(LR)}}$. -/
theorem targetDomain_subset_twoSidedExtDomain : targetDomain ⊆ twoSidedExtDomain := by
  intro x hx
  rw [targetDomain_def, mem_planarRect_iff] at hx
  rw [twoSidedExtDomain_def, mem_planarRect_iff]
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩

/-- Inclusion $\Omega \subseteq \Omega_{\mathrm{ext}}^{\mathrm{(R)}}$. -/
theorem targetDomain_subset_rightExtDomain : targetDomain ⊆ rightExtDomain := by
  intro x hx
  rw [targetDomain_def, mem_planarRect_iff] at hx
  rw [rightExtDomain_def, mem_planarRect_iff]
  exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩

/-- Coarse $10 \times 1$ rectangular block $K_l = [9l/10, 9(l+1)/10] \times [0, 3]$ for
$l \in \mathrm{Fin}\;10$. -/
def coarseBlock (l : Fin 10) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarRect (9 * (l : ℝ) / 10) (9 * ((l : ℝ) + 1) / 10) 0 3

/-- Definitional formula for `coarseBlock`. -/
theorem coarseBlock_def (l : Fin 10) :
    coarseBlock l = planarRect (9 * (l : ℝ) / 10) (9 * ((l : ℝ) + 1) / 10) 0 3 := rfl

/-- Membership characterization for `coarseBlock`. -/
@[simp, grind =]
theorem mem_coarseBlock_iff (l : Fin 10) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ coarseBlock l ↔
      x 0 ∈ Set.Icc (9 * (l : ℝ) / 10) (9 * ((l : ℝ) + 1) / 10) ∧ x 1 ∈ Set.Icc 0 3 := by
  rw [coarseBlock_def, mem_planarRect_iff]

/-- The zeroth coarse block `coarseBlock 0` coincides with `coarseBlockZero`. -/
theorem coarseBlock_zero_eq_coarseBlockZero : coarseBlock 0 = coarseBlockZero := by
  ext x
  rw [mem_coarseBlock_iff, coarseBlockZero_def, Set.mem_ofPred_eq]
  norm_num

/-- Every coarse block $K_l$ has Lebesgue area $27 / 10 = 2.7$. -/
theorem volume_real_coarseBlock (l : Fin 10) : volume.real (coarseBlock l) = 27 / 10 := by
  rw [coarseBlock_def, volume_real_planarRect (by linarith) (by norm_num)]
  ring

/-- The $10 \times 1$ coarse blocks cover the target domain $\Omega = [0, 9] \times [0, 3]$. -/
theorem iUnion_coarseBlock_eq_targetDomain : (⋃ l : Fin 10, coarseBlock l) = targetDomain := by
  ext x
  rw [Set.mem_iUnion, targetDomain_def, mem_planarRect_iff]
  constructor
  · rintro ⟨l, hl⟩
    rw [mem_coarseBlock_iff] at hl
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l.val
    have hl9 : (l : ℝ) + 1 ≤ 10 := by
      have : l.val + 1 ≤ 10 := l.isLt
      exact_mod_cast this
    exact ⟨⟨by linarith [hl.1.1], by linarith [hl.1.2]⟩, hl.2⟩
  · rintro ⟨⟨hx0, hx9⟩, hy⟩
    by_cases hx_top : x 0 = 9
    · refine ⟨9, ?_⟩
      rw [mem_coarseBlock_iff, hx_top]
      norm_num
      exact hy
    · have hk_lt : (10 * x 0 / 9) < 10 := by
        have : x 0 < 9 := lt_of_le_of_ne hx9 hx_top
        linarith
      have hk_nonneg : 0 ≤ 10 * x 0 / 9 := by linarith
      let n : ℕ := Nat.floor (10 * x 0 / 9)
      have hn_lt : n < 10 := by
        rw [Nat.floor_lt hk_nonneg]
        exact hk_lt
      refine ⟨⟨n, hn_lt⟩, ?_⟩
      rw [mem_coarseBlock_iff]
      have hfl : (n : ℝ) ≤ 10 * x 0 / 9 := Nat.floor_le hk_nonneg
      have hcl : 10 * x 0 / 9 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨⟨by linarith, by linarith⟩, hy⟩

/-- The sum of the Lebesgue areas of the 10 coarse blocks equals `volume.real targetDomain`
($= 27$). -/
theorem sum_volume_real_coarseBlock :
    (∑ l : Fin 10, volume.real (coarseBlock l)) = volume.real targetDomain ∧
      ∑ l : Fin 10, volume.real (coarseBlock l) = 27 := by
  simp_rw [volume_real_coarseBlock]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, volume_real_targetDomain]
  norm_num

/-- Refined $20 \times 1$ flow block $K_r^{\mathrm{flow}} = [9r/20, 9(r+1)/20] \times [0, 3]$ for
$r \in \mathrm{Fin}\;20$. -/
def refinedFlowBlock (r : Fin 20) : Set (EuclideanSpace ℝ (Fin 2)) :=
  planarRect (9 * (r : ℝ) / 20) (9 * ((r : ℝ) + 1) / 20) 0 3

/-- Definitional formula for `refinedFlowBlock`. -/
theorem refinedFlowBlock_def (r : Fin 20) :
    refinedFlowBlock r = planarRect (9 * (r : ℝ) / 20) (9 * ((r : ℝ) + 1) / 20) 0 3 := rfl

/-- Membership characterization for `refinedFlowBlock`. -/
@[simp, grind =]
theorem mem_refinedFlowBlock_iff (r : Fin 20) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ refinedFlowBlock r ↔
      x 0 ∈ Set.Icc (9 * (r : ℝ) / 20) (9 * ((r : ℝ) + 1) / 20) ∧ x 1 ∈ Set.Icc 0 3 := by
  rw [refinedFlowBlock_def, mem_planarRect_iff]

/-- Every refined flow block has Lebesgue area $27 / 20$. -/
theorem volume_real_refinedFlowBlock (r : Fin 20) :
    volume.real (refinedFlowBlock r) = 27 / 20 := by
  rw [refinedFlowBlock_def, volume_real_planarRect (by linarith) (by norm_num)]
  ring

/-- Each $10 \times 1$ coarse block $K_l$ is the exact union of the two adjacent $20 \times 1$
refined flow blocks indexed by $2l$ and $2l + 1$. -/
theorem coarseBlock_eq_union_refinedFlowBlock (l : Fin 10) :
    coarseBlock l =
      refinedFlowBlock ⟨2 * l.val, by omega⟩ ∪ refinedFlowBlock ⟨2 * l.val + 1, by omega⟩ := by
  ext x
  rw [Set.mem_union, mem_coarseBlock_iff, mem_refinedFlowBlock_iff, mem_refinedFlowBlock_iff]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hy⟩
    by_cases hmid : x 0 ≤ 9 * (2 * (l : ℝ) + 1) / 20
    · exact Or.inl ⟨⟨by linarith, hmid⟩, hy⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, hy⟩
  · rintro (⟨⟨hlo, hhi⟩, hy⟩ | ⟨⟨hlo, hhi⟩, hy⟩)
    · exact ⟨⟨by linarith, by linarith⟩, hy⟩
    · exact ⟨⟨by linarith, by linarith⟩, hy⟩

/-- Edge-based multicontinuum velocity computed as the arithmetic average of the two adjacent
$20 \times 1$ block-based velocities sharing the interior edge $E_l$. -/
def edgeAvgVelocity (V_block : Fin 20 → ℝ) (l : Fin 19) : ℝ :=
  (V_block ⟨l.val, by omega⟩ + V_block ⟨l.val + 1, by omega⟩) / 2

/-- Pointwise evaluation formula for `edgeAvgVelocity`. -/
@[simp, grind =]
theorem edgeAvgVelocity_apply (V_block : Fin 20 → ℝ) (l : Fin 19) :
    edgeAvgVelocity V_block l = (V_block ⟨l.val, by omega⟩ + V_block ⟨l.val + 1, by omega⟩) / 2 :=
  rfl

/-- Definitional alias for `edgeAvgVelocity_apply`. -/
alias edgeAvgVelocity_def := edgeAvgVelocity_apply

/-- Linearity and constant preservation for `edgeAvgVelocity`. -/
theorem edgeAvgVelocity_const (v₀ : ℝ) (l : Fin 19) :
    edgeAvgVelocity (fun _ ↦ v₀) l = v₀ := by
  rw [edgeAvgVelocity_def]
  ring

/-- Fine-grid mesh step ratios ($9 / 280$ in $x_0$, $1 / 30$ in $x_1$) and LeoPart particle count
consistency ($32$ particles per triangle across $2 \times 392 \times 90$ fine triangles). -/
theorem fineGrid_particle_consistency :
    ((54 / 5 : ℝ) - (-9 / 5)) / 392 = 9 / 280 ∧
      (63 / 5 : ℝ) / 392 = 9 / 280 ∧
      (9 : ℝ) / 280 = 9 / 280 ∧
      (3 : ℝ) / 90 = 1 / 30 ∧
      (2257920 : ℕ) = 32 * (2 * 392 * 90) := by
  norm_num

/-- Periodic horizontal extension $c_{\mathrm{per}}(x_0, x_1) = c(x_0 + L, x_1)$ used for left
oversampled layers. -/
def periodicHorizExt (L : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c (planarPt (x 0 + L) (x 1))

/-- Pointwise evaluation formula for `periodicHorizExt`. -/
@[simp, grind =]
theorem periodicHorizExt_apply (L : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    periodicHorizExt L c x = c (planarPt (x 0 + L) (x 1)) := rfl

/-- Definitional alias for `periodicHorizExt_apply`. -/
alias periodicHorizExt_def := periodicHorizExt_apply

/-- Range preservation for `periodicHorizExt` under horizontal domain shifts. -/
theorem periodicHorizExt_mem_Icc {L a₀ b₀ a₁ b₁ u v : ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ y ∈ planarRect a₀ b₀ a₁ b₁, c y ∈ Set.Icc u v)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarRect (a₀ - L) (b₀ - L) a₁ b₁) :
    periodicHorizExt L c x ∈ Set.Icc u v := by
  rw [periodicHorizExt_def]
  refine hc (planarPt (x 0 + L) (x 1)) ?_
  rw [mem_planarRect_iff] at hx ⊢
  simp only [planarPt_zero, planarPt_one, Set.mem_Icc] at hx ⊢
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩

/-- Period-$9$ left extension maps the left extension strip $[-9/5, 0] \times [0, 3]$ into
$[0, 1]$ whenever $c$ maps `targetDomain` into $[0, 1]$. -/
theorem periodicHorizExt_nine_mem_Icc {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ y ∈ targetDomain, c y ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarRect (-9 / 5) 0 0 3) :
    periodicHorizExt 9 c x ∈ Set.Icc (0 : ℝ) 1 := by
  refine periodicHorizExt_mem_Icc (L := 9) (a₀ := 0) (b₀ := 9) (a₁ := 0) (b₁ := 3) hc ?_
  rw [mem_planarRect_iff] at hx ⊢
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩

/-- Reflective horizontal extension $c_{\mathrm{ref}}(x_0, x_1) = c(2 L_1 - x_0, x_1)$ across the
vertical line $x_0 = L_1$. -/
def reflectiveRightExt (L₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c (planarPt (2 * L₁ - x 0) (x 1))

/-- Pointwise evaluation formula for `reflectiveRightExt`. -/
@[simp, grind =]
theorem reflectiveRightExt_apply (L₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reflectiveRightExt L₁ c x = c (planarPt (2 * L₁ - x 0) (x 1)) := rfl

/-- Definitional alias for `reflectiveRightExt_apply`. -/
alias reflectiveRightExt_def := reflectiveRightExt_apply

/-- Involution property of `reflectiveRightExt`. -/
@[grind =]
theorem reflectiveRightExt_invol (L₁ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reflectiveRightExt L₁ (reflectiveRightExt L₁ c) x = c x := by
  rw [reflectiveRightExt_def, reflectiveRightExt_def]
  simp only [planarPt_zero, planarPt_one]
  have h0 : 2 * L₁ - (2 * L₁ - x 0) = x 0 := by ring
  rw [h0, planarPt_eta]

/-- Trace continuity on the reflection boundary $x_0 = L_1$. -/
theorem reflectiveRightExt_on_boundary {L₁ : ℝ} (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = L₁) :
    reflectiveRightExt L₁ c x = c x := by
  rw [reflectiveRightExt_def]
  have h0 : 2 * L₁ - x 0 = x 0 := by linarith
  rw [h0, planarPt_eta]

/-- Range preservation for `reflectiveRightExt` across the boundary $x_0 = L_1$. -/
theorem reflectiveRightExt_mem_Icc {L₁ a₀ b₀ a₁ b₁ u v : ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ y ∈ planarRect a₀ b₀ a₁ b₁, c y ∈ Set.Icc u v)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarRect (2 * L₁ - b₀) (2 * L₁ - a₀) a₁ b₁) :
    reflectiveRightExt L₁ c x ∈ Set.Icc u v := by
  rw [reflectiveRightExt_def]
  refine hc (planarPt (2 * L₁ - x 0) (x 1)) ?_
  rw [mem_planarRect_iff] at hx ⊢
  simp only [planarPt_zero, planarPt_one, Set.mem_Icc] at hx ⊢
  exact ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2⟩

/-- Reflection across $x_0 = 9$ maps $[9, 54/5] \times [0, 3]$ into $[0, 1]$ whenever $c$ maps
`targetDomain` into $[0, 1]$. -/
theorem reflectiveRightExt_nine_mem_Icc {c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ y ∈ targetDomain, c y ∈ Set.Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarRect 9 (54 / 5) 0 3) :
    reflectiveRightExt 9 c x ∈ Set.Icc (0 : ℝ) 1 := by
  refine reflectiveRightExt_mem_Icc (L₁ := 9) (a₀ := 0) (b₀ := 9) (a₁ := 0) (b₁ := 3) hc ?_
  rw [mem_planarRect_iff] at hx ⊢
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩

/-- Forward Euler coarse-scale concentration update
$C_m^{n+1} = C_m^n - \tau (\mathrm{flux}_{m+1} - \mathrm{flux}_m)$ across a $1$D coarse block
partition indexed by `Fin M`. -/
def forwardEulerConcStep {M : ℕ} (τ : ℝ) (C : Fin M → ℝ)
    (flux : Fin (M + 1) → ℝ) (m : Fin M) : ℝ :=
  C m - τ * (flux m.succ - flux m.castSucc)

/-- Pointwise evaluation formula for `forwardEulerConcStep`. -/
@[simp, grind =]
theorem forwardEulerConcStep_apply {M : ℕ} (τ : ℝ) (C : Fin M → ℝ)
    (flux : Fin (M + 1) → ℝ) (m : Fin M) :
    forwardEulerConcStep τ C flux m = C m - τ * (flux m.succ - flux m.castSucc) := rfl

/-- Definitional alias for `forwardEulerConcStep_apply`. -/
alias forwardEulerConcStep_def := forwardEulerConcStep_apply

/-- **Discrete mass balance for Forward Euler transport.** Summing `forwardEulerConcStep` over
all coarse blocks telescopes the inter-block fluxes into the outer boundary flux difference
$\tau (\mathrm{flux}(\mathrm{Fin.last}\;M) - \mathrm{flux}\;0)$. -/
theorem sum_forwardEulerConcStep {M : ℕ} (τ : ℝ) (C : Fin M → ℝ) (flux : Fin (M + 1) → ℝ) :
    (∑ m : Fin M, forwardEulerConcStep τ C flux m) =
      (∑ m : Fin M, C m) - τ * (flux (Fin.last M) - flux 0) := by
  simp_rw [forwardEulerConcStep_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  congr 1
  induction M with
  | zero => simp [Fin.last]
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun m ↦ C m.castSucc) (fun k ↦ flux k.castSucc)
    have hsucc : ∀ m : Fin M, m.castSucc.succ = m.succ.castSucc := fun m ↦ rfl
    have hcast : ∀ m : Fin M, m.castSucc.castSucc = m.castSucc.castSucc := fun _ ↦ rfl
    have hsum : (∑ x : Fin M, (flux x.castSucc.succ - flux x.castSucc.castSucc)) =
        flux (Fin.last M).castSucc - flux 0 := by
      simpa [Fin.castSucc_zero] using ih'
    rw [hsum]
    have hlast : (Fin.last M).castSucc = (Fin.last M).castSucc := rfl
    change flux (Fin.last M).castSucc - flux 0 +
        (flux (Fin.last (M + 1)) - flux (Fin.last M).castSucc) =
      flux (Fin.last (M + 1)) - flux 0
    ring

/-- Exact discrete mass conservation when boundary fluxes at both outer endpoints vanish. -/
theorem sum_forwardEulerConcStep_eq_of_zero_flux {M : ℕ} (τ : ℝ) (C : Fin M → ℝ)
    {flux : Fin (M + 1) → ℝ} (h0 : flux 0 = 0) (hlast : flux (Fin.last M) = 0) :
    ∑ m : Fin M, forwardEulerConcStep τ C flux m = ∑ m : Fin M, C m := by
  rw [sum_forwardEulerConcStep, h0, hlast]
  ring

/-- Courant–Friedrichs–Lewy (CFL) number $\frac{\tau}{h} \sup_{x \in D} \|v(x)\|$. -/
def cflNumber (τ h : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (τ / h) * sSup ((fun x ↦ ‖v x‖) '' D)

/-- Evaluation formula for `cflNumber`. -/
@[simp, grind =]
theorem cflNumber_apply (τ h : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    cflNumber τ h D v = (τ / h) * sSup ((fun x ↦ ‖v x‖) '' D) := rfl

/-- Definitional alias for `cflNumber_apply`. -/
alias cflNumber_def := cflNumber_apply

/-- Nonnegativity of `cflNumber` on nonempty domains with bounded velocity and `0 ≤ τ`, `0 < h`. -/
theorem cflNumber_nonneg {τ h : ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hD : D.Nonempty) (hbdd : BddAbove ((fun x ↦ ‖v x‖) '' D))
    (hτ : 0 ≤ τ) (hh : 0 < h) :
    0 ≤ cflNumber τ h D v := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hsup : 0 ≤ sSup ((fun x ↦ ‖v x‖) '' D) :=
    le_trans (norm_nonneg (v x₀)) (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  rw [cflNumber_def]
  exact mul_nonneg (div_nonneg hτ hh.le) hsup

/-- Pointwise lower bound $(\tau / h) \|v(x)\| \le \mathrm{cflNumber}\;\tau\;h\;D\;v$ for any
$x \in D$ under bounded velocity, `0 ≤ τ`, and `0 < h`. -/
theorem le_cflNumber_of_mem {τ h : ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hbdd : BddAbove ((fun x ↦ ‖v x‖) '' D)) (hτ : 0 ≤ τ) (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D) :
    (τ / h) * ‖v x‖ ≤ cflNumber τ h D v := by
  rw [cflNumber_def]
  exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x, hx, rfl⟩) (div_nonneg hτ hh.le)

/-- Upper bound `cflNumber τ h D v ≤ (τ / h) * M_vel` when `∀ x ∈ D, ‖v x‖ ≤ M_vel` on a nonempty
domain with `0 ≤ τ` and `0 < h`. -/
theorem cflNumber_le {τ h : ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hD : D.Nonempty) (hτ : 0 ≤ τ) (hh : 0 < h)
    {M_vel : ℝ} (hM : ∀ x ∈ D, ‖v x‖ ≤ M_vel) :
    cflNumber τ h D v ≤ (τ / h) * M_vel := by
  rw [cflNumber_def]
  refine mul_le_mul_of_nonneg_left (csSup_le (hD.image _) ?_) (div_nonneg hτ hh.le)
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- Exact time horizons for the gravity-driven dual/triple, viscous fingering, and interface
flattening benchmarks. -/
theorem benchmark_horizons :
    (120 : ℝ) * (333 / 10000) = 3996 / 1000 ∧
      (150 : ℝ) * (4 / 100) = 6 ∧
      ((120 : ℝ) + 150) * (188 / 100000) = 5076 / 10000 ∧
      (1000 : ℝ) * (15 / 100000) = 15 / 100 ∧
      (100 : ℝ) * (15 / 10000) = 15 / 100 := by
  norm_num

end DomainsGridsAndCFL

/-! ### High-contrast mobility and fine-scale benchmark BVPs -/

section HighContrastAndBenchmarkBVPs

/-- High-contrast dual-continuum mobility $\lambda(s) = 1000$ on $I_0 = [1/2, 1]$ and $1$
otherwise. -/
def highContrastMobility (s : ℝ) : ℝ :=
  if 1 / 2 ≤ s ∧ s ≤ 1 then 1000 else 1

/-- Pointwise evaluation formula for `highContrastMobility`. -/
@[simp, grind =]
theorem highContrastMobility_apply (s : ℝ) :
    highContrastMobility s = if 1 / 2 ≤ s ∧ s ≤ 1 then 1000 else 1 := rfl

/-- Definitional alias for `highContrastMobility_apply`. -/
alias highContrastMobility_def := highContrastMobility_apply

/-- On the high-concentration continuum $I_0 = [1/2, 1]$, `highContrastMobility s = 1000`. -/
theorem highContrastMobility_of_mem_zero {s : ℝ} (hs : s ∈ dualContinuumIntervals 0) :
    highContrastMobility s = 1000 := by
  rw [dualContinuumIntervals_zero, Set.mem_Icc] at hs
  rw [highContrastMobility_def]
  split_ifs with h
  · rfl
  · exfalso; exact h hs

/-- On the low-concentration continuum $I_1 = [0, 1/2)$, `highContrastMobility s = 1`. -/
theorem highContrastMobility_of_mem_one {s : ℝ} (hs : s ∈ dualContinuumIntervals 1) :
    highContrastMobility s = 1 := by
  rw [dualContinuumIntervals_one, Set.mem_Ico] at hs
  rw [highContrastMobility_def]
  split_ifs with h
  · exfalso; linarith [h.1, hs.2]
  · rfl

/-- Uniform lower bound $1 \le \lambda(s)$. -/
theorem one_le_highContrastMobility (s : ℝ) : 1 ≤ highContrastMobility s := by
  rw [highContrastMobility_def]
  split_ifs <;> norm_num

/-- Uniform upper bound $\lambda(s) \le 1000$. -/
theorem highContrastMobility_le_thousand (s : ℝ) : highContrastMobility s ≤ 1000 := by
  rw [highContrastMobility_def]
  split_ifs <;> norm_num

/-- Strict positivity $0 < \lambda(s)$ everywhere. -/
theorem highContrastMobility_pos (s : ℝ) : 0 < highContrastMobility s :=
  lt_of_lt_of_le zero_lt_one (one_le_highContrastMobility s)

/-- Nonvanishing $\lambda(s) \neq 0$ everywhere. -/
theorem highContrastMobility_ne_zero (s : ℝ) : highContrastMobility s ≠ 0 :=
  (highContrastMobility_pos s).ne'

/-- Indicator decomposition $\lambda(s) = 1000\,\psi_0(s) + 1\,\psi_1(s)$ for all $s \in [0, 1]$. -/
theorem highContrastMobility_eq_indicator_sum {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    highContrastMobility s =
      1000 * continuumIndicator dualContinuumIntervals 0 s +
        1 * continuumIndicator dualContinuumIntervals 1 s := by
  by_cases hs0 : s ∈ dualContinuumIntervals 0
  · have hs1 : s ∉ dualContinuumIntervals 1 :=
      Set.disjoint_left.mp (pairwise_disjoint_dualContinuumIntervals (by decide : (0 : Fin 2) ≠ 1))
        hs0
    rw [highContrastMobility_of_mem_zero hs0, continuumIndicator_mem hs0,
      continuumIndicator_notMem hs1]
    norm_num
  · have hs1 : s ∈ dualContinuumIntervals 1 := by
      rw [dualContinuumIntervals_zero, Set.mem_Icc] at hs0
      rw [dualContinuumIntervals_one, Set.mem_Ico]
      rw [Set.mem_Icc] at hs
      exact ⟨hs.1, lt_of_not_ge fun hge ↦ hs0 ⟨hge, hs.2⟩⟩
    rw [highContrastMobility_of_mem_one hs1, continuumIndicator_notMem hs0,
      continuumIndicator_mem hs1]
    norm_num

/-- Exact mobility contrast ratio $\sup_{s \in [0, 1]} \lambda(s) / \inf_{s \in [0, 1]} \lambda(s)
= 1000$. -/
theorem highContrastMobility_contrast_ratio :
    sSup (highContrastMobility '' Set.Icc (0 : ℝ) 1) /
      sInf (highContrastMobility '' Set.Icc (0 : ℝ) 1) = 1000 := by
  have hsup : sSup (highContrastMobility '' Set.Icc (0 : ℝ) 1) = 1000 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨1000, ⟨1, ⟨zero_le_one, le_rfl⟩, highContrastMobility_of_mem_zero
        (by rw [dualContinuumIntervals_zero]; norm_num)⟩⟩ ?_
      rintro _ ⟨s, _, rfl⟩
      exact highContrastMobility_le_thousand s
    · refine le_csSup ⟨1000, fun y hy ↦ ?_⟩ ⟨1, ⟨zero_le_one, le_rfl⟩,
        highContrastMobility_of_mem_zero (by rw [dualContinuumIntervals_zero]; norm_num)⟩
      rcases hy with ⟨s, _, rfl⟩
      exact highContrastMobility_le_thousand s
  have hinf : sInf (highContrastMobility '' Set.Icc (0 : ℝ) 1) = 1 := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨1, fun y hy ↦ ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩,
        highContrastMobility_of_mem_one (by rw [dualContinuumIntervals_one]; norm_num)⟩
      rcases hy with ⟨s, _, rfl⟩
      exact one_le_highContrastMobility s
    · refine le_csInf ⟨1, ⟨0, ⟨le_rfl, zero_le_one⟩,
        highContrastMobility_of_mem_one (by rw [dualContinuumIntervals_one]; norm_num)⟩⟩ ?_
      rintro _ ⟨s, _, rfl⟩
      exact one_le_highContrastMobility s
  rw [hsup, hinf]
  norm_num

/-- Non-gravitational Darcy velocity $v(x) = -\lambda(c(x)) \nabla p(x)$ for contrast-determined
flow problems. -/
def viscousDarcyVelocity (mob : ℝ → ℝ) (c p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(mob (c x) • gradient p x)

/-- Pointwise evaluation formula for `viscousDarcyVelocity`. -/
@[simp, grind =]
theorem viscousDarcyVelocity_apply (mob : ℝ → ℝ) (c p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    viscousDarcyVelocity mob c p x = -(mob (c x) • gradient p x) := rfl

/-- Definitional alias for `viscousDarcyVelocity_apply`. -/
alias viscousDarcyVelocity_def := viscousDarcyVelocity_apply

/-- Fine-scale gravity-driven fingering boundary-value problem on $[a_0, b_0] \times [a_1, b_1]$
with spatially dependent mobility $\lambda(x)$, coupled Darcy–transport PDEs, and impermeable
boundary conditions $v \cdot n = 0$ on all four boundary segments. -/
def IsGravityDrivenFingeringBVP (a₀ b₀ a₁ b₁ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2) → ℝ) (c p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (I_t : Set ℝ) : Prop :=
  IsFineScaleCoupledSystemOn (fun _ ↦ lam) (fun _ _ ↦ 0) c p I_t (planarRect a₀ b₀ a₁ b₁) ∧
    ∀ t ∈ I_t,
      let v := darcyVelocity (fun _ ↦ lam) (c t) (p t)
      (∀ x₁ ∈ Set.Icc a₁ b₁, v (planarPt a₀ x₁) 0 = 0 ∧ v (planarPt b₀ x₁) 0 = 0) ∧
      (∀ x₀ ∈ Set.Icc a₀ b₀, v (planarPt x₀ a₁) 1 = 0 ∧ v (planarPt x₀ b₁) 1 = 0)

/-- Definitional formula for `IsGravityDrivenFingeringBVP`. -/
theorem isGravityDrivenFingeringBVP_def (a₀ b₀ a₁ b₁ : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2) → ℝ) (c p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (I_t : Set ℝ) :
    IsGravityDrivenFingeringBVP a₀ b₀ a₁ b₁ lam c p I_t =
      (IsFineScaleCoupledSystemOn (fun _ ↦ lam) (fun _ _ ↦ 0) c p I_t (planarRect a₀ b₀ a₁ b₁) ∧
        ∀ t ∈ I_t,
          let v := darcyVelocity (fun _ ↦ lam) (c t) (p t)
          (∀ x₁ ∈ Set.Icc a₁ b₁, v (planarPt a₀ x₁) 0 = 0 ∧ v (planarPt b₀ x₁) 0 = 0) ∧
          (∀ x₀ ∈ Set.Icc a₀ b₀, v (planarPt x₀ a₁) 1 = 0 ∧ v (planarPt x₀ b₁) 1 = 0)) := rfl

/-- Unfolding characterization of `IsGravityDrivenFingeringBVP`. -/
@[simp, grind =]
theorem isGravityDrivenFingeringBVP_iff {a₀ b₀ a₁ b₁ : ℝ}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {c p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_t : Set ℝ} :
    IsGravityDrivenFingeringBVP a₀ b₀ a₁ b₁ lam c p I_t ↔
      IsFineScaleCoupledSystemOn (fun _ ↦ lam) (fun _ _ ↦ 0) c p I_t (planarRect a₀ b₀ a₁ b₁) ∧
        ∀ t ∈ I_t,
          let v := darcyVelocity (fun _ ↦ lam) (c t) (p t)
          (∀ x₁ ∈ Set.Icc a₁ b₁, v (planarPt a₀ x₁) 0 = 0 ∧ v (planarPt b₀ x₁) 0 = 0) ∧
          (∀ x₀ ∈ Set.Icc a₀ b₀, v (planarPt x₀ a₁) 1 = 0 ∧ v (planarPt x₀ b₁) 1 = 0) := Iff.rfl

/-- Zero boundary volume flux and zero conservative concentration boundary flux under impermeable
boundary conditions in `IsGravityDrivenFingeringBVP`. -/
theorem rectBoundaryFlux_eq_zero_of_isGravityDrivenFingeringBVP
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {c p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_t : Set ℝ} (hbvp : IsGravityDrivenFingeringBVP a₀ b₀ a₁ b₁ lam c p I_t)
    {t : ℝ} (ht : t ∈ I_t) :
    rectBoundaryFlux a₀ b₀ a₁ b₁ (darcyVelocity (fun _ ↦ lam) (c t) (p t)) = 0 ∧
      rectBoundaryFlux a₀ b₀ a₁ b₁
        (fun x ↦ c t x • darcyVelocity (fun _ ↦ lam) (c t) (p t) x) = 0 := by
  obtain ⟨⟨h0, h1⟩, hbc⟩ := hbvp
  obtain ⟨hxbc, hybc⟩ := hbc t ht
  constructor
  · rw [rectBoundaryFlux_def]
    have i1 : (∫ x₁ in a₁..b₁,
        (darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt b₀ x₁) 0 -
         darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt a₀ x₁) 0)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a₁) (b := b₁) (μ := volume)]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [Set.uIcc_of_le h₁] at hx₁
      obtain ⟨ha, hb⟩ := hxbc x₁ hx₁
      rw [ha, hb, sub_zero]
    have i2 : (∫ x₀ in a₀..b₀,
        (darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt x₀ b₁) 1 -
         darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt x₀ a₁) 1)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := a₀) (b := b₀) (μ := volume)]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le h₀] at hx₀
      obtain ⟨ha, hb⟩ := hybc x₀ hx₀
      rw [ha, hb, sub_zero]
    rw [i1, i2, add_zero]
  · rw [rectBoundaryFlux_def]
    have i1 : (∫ x₁ in a₁..b₁,
        ((c t (planarPt b₀ x₁) • darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt b₀ x₁)) 0 -
         (c t (planarPt a₀ x₁) • darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt a₀ x₁)) 0)) =
        0 := by
      rw [← intervalIntegral.integral_zero (a := a₁) (b := b₁) (μ := volume)]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [Set.uIcc_of_le h₁] at hx₁
      obtain ⟨ha, hb⟩ := hxbc x₁ hx₁
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ha, hb]
      ring
    have i2 : (∫ x₀ in a₀..b₀,
        ((c t (planarPt x₀ b₁) • darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt x₀ b₁)) 1 -
         (c t (planarPt x₀ a₁) • darcyVelocity (fun _ ↦ lam) (c t) (p t) (planarPt x₀ a₁)) 1)) =
        0 := by
      rw [← intervalIntegral.integral_zero (a := a₀) (b := b₀) (μ := volume)]
      refine intervalIntegral.integral_congr fun x₀ hx₀ ↦ ?_
      rw [Set.uIcc_of_le h₀] at hx₀
      obtain ⟨ha, hb⟩ := hybc x₀ hx₀
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ha, hb]
      ring
    rw [i1, i2, add_zero]

private lemma hasGradientAt_fin2_proj (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y m) (EuclideanSpace.single m 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, PiLp.single_apply, PiLp.proj_apply]
  fin_cases m <;> simp

/-- **Non-trivial smooth hydrostatic witness for `IsGravityDrivenFingeringBVP`** on
`twoSidedExtDomain` with $\lambda \equiv 1$ and smooth concentration
$c(t, x) = (1 + \sin(x_0)) / 2 \in [0, 1]$ spanning both dual continua. -/
theorem isGravityDrivenFingeringBVP_hydrostatic_witness :
    let c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (1 + Real.sin (x 0)) / 2
    let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ (x 0 - Real.cos (x 0)) / 2
    IsGravityDrivenFingeringBVP (-9 / 5) (54 / 5) 0 3 (fun _ ↦ 1) c p Set.univ ∧
      (∀ t x, c t x ∈ Set.Icc (0 : ℝ) 1) ∧
      c 0 (planarPt 0 0) ∈ dualContinuumIntervals 0 ∧
      c 0 (planarPt (-1) 0) ∈ dualContinuumIntervals 1 := by
  intro c p
  have hp_grad : ∀ t x, gradient (p t) x = c t x • gravityUnitVec 2 := by
    intro t x
    have hd : HasDerivAt (fun s : ℝ ↦ (s - Real.cos s) / 2) ((1 + Real.sin (x 0)) / 2) (x 0) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - Real.cos s) (1 - -Real.sin (x 0)) (x 0) :=
        (hasDerivAt_id (x 0)).sub (Real.hasDerivAt_cos (x 0))
      exact (h1.div_const 2).congr_deriv (by ring)
    have hg : HasGradientAt (p t) (c t x • gravityUnitVec 2) x := by
      simpa [p, c, gravityUnitVec_def, Function.comp_def] using
        HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (x := x)
          hd (hasGradientAt_fin2_proj 0 x)
    exact hg.gradient
  have hv_zero : ∀ t x, darcyVelocity (fun _ _ ↦ (1 : ℝ)) (c t) (p t) x = 0 := by
    intro t x
    rw [darcyVelocity_def, hp_grad t x, sub_self, smul_zero, neg_zero]
  have hp_diff : ∀ t x, DifferentiableAt ℝ (p t) x := fun t x ↦ by
    have hcd : ContDiff ℝ ∞ (p t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub
        ((Real.contDiff_cos (n := ∞)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).div_const 2
    exact hcd.differentiable (by simp) x
  have hv_eq_zero : ∀ t, darcyVelocity (fun _ _ ↦ (1 : ℝ)) (c t) (p t) = 0 :=
    fun t ↦ funext (hv_zero t)
  refine ⟨⟨⟨fun t _ x _ ↦ ⟨hp_diff t x, by rw [hv_eq_zero t]; exact differentiableAt_const 0,
      by rw [hv_eq_zero t]; exact TauCeti.PDE.pointwiseDiv_const 0 x⟩, ?_⟩, fun t _ ↦ ?_⟩,
    ?_, ?_, ?_⟩
  · intro t _ x _
    have hmul0 : (fun y ↦ c t y • darcyVelocity (fun _ _ ↦ (1 : ℝ)) (c t) (p t) y) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
      funext y; rw [hv_zero t y, smul_zero]
    refine ⟨differentiableAt_const _, by rw [hmul0]; exact differentiableAt_const 0, ?_⟩
    rw [hmul0, TauCeti.PDE.pointwiseDiv_const 0 x, deriv_const', add_zero]
  · simp only [hv_zero, PiLp.zero_apply, implies_true, and_self]
  · intro t x
    rw [Set.mem_Icc]
    have hlo : -1 ≤ Real.sin (x 0) := Real.neg_one_le_sin (x 0)
    have hhi : Real.sin (x 0) ≤ 1 := Real.sin_le_one (x 0)
    change 0 ≤ (1 + Real.sin (x 0)) / 2 ∧ (1 + Real.sin (x 0)) / 2 ≤ 1
    exact ⟨by linarith, by linarith⟩
  · rw [dualContinuumIntervals_zero, Set.mem_Icc]
    simp only [c, planarPt_zero, Real.sin_zero]
    norm_num
  · rw [dualContinuumIntervals_one, Set.mem_Ico]
    have hsin_neg : Real.sin (-1) < 0 := by
      rw [Real.sin_neg]
      linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])]
    have hsin_ge : -1 ≤ Real.sin (-1) := Real.neg_one_le_sin (-1)
    change 0 ≤ (1 + Real.sin ((planarPt (-1) 0) 0)) / 2 ∧
      (1 + Real.sin ((planarPt (-1) 0) 0)) / 2 < 1 / 2
    rw [planarPt_zero]
    exact ⟨by linarith, by linarith⟩

/-- Weak $H(\mathrm{div}) \times H^1$ fine-scale viscous fingering boundary-value problem on
$R = [a_0, b_0] \times [a_1, b_1]$ (`paper6.tex`, lines 951–962): across potentially
discontinuous mobility
$\lambda(c)$, requires continuous $H^1_{\mathrm{loc}}$ fields $(p(t), c(t))$, integrable Darcy
velocity $v = -\lambda(c)\nabla p$, a.e. differentiability and advective transport
$c_t + \langle v, \nabla c \rangle = 0$, weak Green–Gauss incompressibility with prescribed normal
inflow $v \cdot (-e_1) = g_{\mathrm{in}}$ on $\Gamma_L$ and no-flux walls on
$\Gamma_B \cup \Gamma_T$ against all $C^1$ test functions $q$ vanishing on $\Gamma_R$, outlet
Dirichlet pressure $p = p_{\mathrm{out}}$ on $\Gamma_R$, and inlet concentration
$c = c_{\mathrm{in}}$ on $\Gamma_L$. -/
def IsViscousFingeringBVP (a₀ b₀ a₁ b₁ : ℝ) (mob : ℝ → ℝ)
    (g_in p_out c_in c p : ℝ → Euc(2) → ℝ) (I_t : Set ℝ) : Prop :=
  let R := planarRect a₀ b₀ a₁ b₁
  ∀ t ∈ I_t,
    let v := viscousDarcyVelocity mob (c t) (p t)
    ContinuousOn (p t) R ∧ ContinuousOn (c t) R ∧
      TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (p t) (fderiv ℝ (p t)) ∧
      TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (c t) (fderiv ℝ (c t)) ∧
      IntegrableOn v R volume ∧
      (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ (p t) x ∧
        DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
        deriv (fun τ ↦ c τ x) t + ⟪v x, gradient (c t) x⟫_ℝ = 0) ∧
      (∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
        (∀ x₁ ∈ Set.Icc a₁ b₁, q (planarPt b₀ x₁) = 0) →
        ∫ x in R, ⟪v x, gradient q x⟫_ℝ =
          ∫ x₁ in a₁..b₁, g_in t (planarPt a₀ x₁) * q (planarPt a₀ x₁)) ∧
      ∀ x₁ ∈ Set.Icc a₁ b₁,
        p t (planarPt b₀ x₁) = p_out t (planarPt b₀ x₁) ∧
          c t (planarPt a₀ x₁) = c_in t (planarPt a₀ x₁)

/-- Definitional formula for `IsViscousFingeringBVP`. -/
theorem isViscousFingeringBVP_def (a₀ b₀ a₁ b₁ : ℝ) (mob : ℝ → ℝ)
    (g_in p_out c_in c p : ℝ → Euc(2) → ℝ) (I_t : Set ℝ) :
    IsViscousFingeringBVP a₀ b₀ a₁ b₁ mob g_in p_out c_in c p I_t =
      (let R := planarRect a₀ b₀ a₁ b₁
      ∀ t ∈ I_t,
        let v := viscousDarcyVelocity mob (c t) (p t)
        ContinuousOn (p t) R ∧ ContinuousOn (c t) R ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (p t) (fderiv ℝ (p t)) ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (c t) (fderiv ℝ (c t)) ∧
          IntegrableOn v R volume ∧
          (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ (p t) x ∧
            DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
            deriv (fun τ ↦ c τ x) t + ⟪v x, gradient (c t) x⟫_ℝ = 0) ∧
          (∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
            (∀ x₁ ∈ Set.Icc a₁ b₁, q (planarPt b₀ x₁) = 0) →
            ∫ x in R, ⟪v x, gradient q x⟫_ℝ =
              ∫ x₁ in a₁..b₁, g_in t (planarPt a₀ x₁) * q (planarPt a₀ x₁)) ∧
          ∀ x₁ ∈ Set.Icc a₁ b₁,
            p t (planarPt b₀ x₁) = p_out t (planarPt b₀ x₁) ∧
              c t (planarPt a₀ x₁) = c_in t (planarPt a₀ x₁)) := rfl

/-- Unfolding characterization of `IsViscousFingeringBVP`. -/
@[simp, grind =]
theorem isViscousFingeringBVP_iff {a₀ b₀ a₁ b₁ : ℝ} {mob : ℝ → ℝ}
    {g_in p_out c_in c p : ℝ → Euc(2) → ℝ} {I_t : Set ℝ} :
    IsViscousFingeringBVP a₀ b₀ a₁ b₁ mob g_in p_out c_in c p I_t ↔
      let R := planarRect a₀ b₀ a₁ b₁
      ∀ t ∈ I_t,
        let v := viscousDarcyVelocity mob (c t) (p t)
        ContinuousOn (p t) R ∧ ContinuousOn (c t) R ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (p t) (fderiv ℝ (p t)) ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (c t) (fderiv ℝ (c t)) ∧
          IntegrableOn v R volume ∧
          (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ (p t) x ∧
            DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
            deriv (fun τ ↦ c τ x) t + ⟪v x, gradient (c t) x⟫_ℝ = 0) ∧
          (∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
            (∀ x₁ ∈ Set.Icc a₁ b₁, q (planarPt b₀ x₁) = 0) →
            ∫ x in R, ⟪v x, gradient q x⟫_ℝ =
              ∫ x₁ in a₁..b₁, g_in t (planarPt a₀ x₁) * q (planarPt a₀ x₁)) ∧
          ∀ x₁ ∈ Set.Icc a₁ b₁,
            p t (planarPt b₀ x₁) = p_out t (planarPt b₀ x₁) ∧
              c t (planarPt a₀ x₁) = c_in t (planarPt a₀ x₁) := Iff.rfl

/-- Weak Galerkin elliptic fine-scale interface flattening boundary-value problem on
$R = [a_0, b_0] \times [a_1, b_1]$ (`paper6.tex`, lines 1052–1072): across discontinuous
high-contrast mobility $\lambda(c)$,
requires continuous $H^1_{\mathrm{loc}}$ fields $(p(t), c(t))$, integrable Darcy velocity
$v = -\lambda(c)\nabla p$, a.e. differentiability and advective transport
$c_t + \langle v, \nabla c \rangle = 0$, the weak elliptic variational equation
$\int_R \lambda(c)\langle \nabla p, \nabla q \rangle = 0$ (encoding natural no-flux walls on
$\Gamma_B \cup \Gamma_T$) for all $C^1$ test functions $q$ vanishing on $\Gamma_L \cup \Gamma_R$,
Dirichlet pressures $p_{\mathrm{in}}, p_{\mathrm{out}}$ on $\Gamma_L, \Gamma_R$, and inlet
concentration $c_{\mathrm{in}}$ on $\Gamma_L$. -/
def IsInterfaceFlatteningBVP (a₀ b₀ a₁ b₁ : ℝ) (mob : ℝ → ℝ)
    (p_in p_out c_in c p : ℝ → Euc(2) → ℝ) (I_t : Set ℝ) : Prop :=
  let R := planarRect a₀ b₀ a₁ b₁
  ∀ t ∈ I_t,
    let v := viscousDarcyVelocity mob (c t) (p t)
    ContinuousOn (p t) R ∧ ContinuousOn (c t) R ∧
      TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (p t) (fderiv ℝ (p t)) ∧
      TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (c t) (fderiv ℝ (c t)) ∧
      IntegrableOn v R volume ∧
      (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ (p t) x ∧
        DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
        deriv (fun τ ↦ c τ x) t + ⟪v x, gradient (c t) x⟫_ℝ = 0) ∧
      (∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
        (∀ x₁ ∈ Set.Icc a₁ b₁, q (planarPt a₀ x₁) = 0 ∧ q (planarPt b₀ x₁) = 0) →
        ∫ x in R, mob (c t x) * ⟪gradient (p t) x, gradient q x⟫_ℝ = 0) ∧
      ∀ x₁ ∈ Set.Icc a₁ b₁,
        p t (planarPt a₀ x₁) = p_in t (planarPt a₀ x₁) ∧
          p t (planarPt b₀ x₁) = p_out t (planarPt b₀ x₁) ∧
          c t (planarPt a₀ x₁) = c_in t (planarPt a₀ x₁)

/-- Definitional formula for `IsInterfaceFlatteningBVP`. -/
theorem isInterfaceFlatteningBVP_def (a₀ b₀ a₁ b₁ : ℝ) (mob : ℝ → ℝ)
    (p_in p_out c_in c p : ℝ → Euc(2) → ℝ) (I_t : Set ℝ) :
    IsInterfaceFlatteningBVP a₀ b₀ a₁ b₁ mob p_in p_out c_in c p I_t =
      (let R := planarRect a₀ b₀ a₁ b₁
      ∀ t ∈ I_t,
        let v := viscousDarcyVelocity mob (c t) (p t)
        ContinuousOn (p t) R ∧ ContinuousOn (c t) R ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (p t) (fderiv ℝ (p t)) ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (c t) (fderiv ℝ (c t)) ∧
          IntegrableOn v R volume ∧
          (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ (p t) x ∧
            DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
            deriv (fun τ ↦ c τ x) t + ⟪v x, gradient (c t) x⟫_ℝ = 0) ∧
          (∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
            (∀ x₁ ∈ Set.Icc a₁ b₁, q (planarPt a₀ x₁) = 0 ∧ q (planarPt b₀ x₁) = 0) →
            ∫ x in R, mob (c t x) * ⟪gradient (p t) x, gradient q x⟫_ℝ = 0) ∧
          ∀ x₁ ∈ Set.Icc a₁ b₁,
            p t (planarPt a₀ x₁) = p_in t (planarPt a₀ x₁) ∧
              p t (planarPt b₀ x₁) = p_out t (planarPt b₀ x₁) ∧
              c t (planarPt a₀ x₁) = c_in t (planarPt a₀ x₁)) := rfl

/-- Unfolding characterization of `IsInterfaceFlatteningBVP`. -/
@[simp, grind =]
theorem isInterfaceFlatteningBVP_iff {a₀ b₀ a₁ b₁ : ℝ} {mob : ℝ → ℝ}
    {p_in p_out c_in c p : ℝ → Euc(2) → ℝ} {I_t : Set ℝ} :
    IsInterfaceFlatteningBVP a₀ b₀ a₁ b₁ mob p_in p_out c_in c p I_t ↔
      let R := planarRect a₀ b₀ a₁ b₁
      ∀ t ∈ I_t,
        let v := viscousDarcyVelocity mob (c t) (p t)
        ContinuousOn (p t) R ∧ ContinuousOn (c t) R ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (p t) (fderiv ℝ (p t)) ∧
          TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ (c t) (fderiv ℝ (c t)) ∧
          IntegrableOn v R volume ∧
          (∀ᵐ x ∂volume, x ∈ R → DifferentiableAt ℝ (p t) x ∧
            DifferentiableAt ℝ (fun τ ↦ c τ x) t ∧ DifferentiableAt ℝ (c t) x ∧
            deriv (fun τ ↦ c τ x) t + ⟪v x, gradient (c t) x⟫_ℝ = 0) ∧
          (∀ q : Euc(2) → ℝ, ContDiff ℝ 1 q →
            (∀ x₁ ∈ Set.Icc a₁ b₁, q (planarPt a₀ x₁) = 0 ∧ q (planarPt b₀ x₁) = 0) →
            ∫ x in R, mob (c t x) * ⟪gradient (p t) x, gradient q x⟫_ℝ = 0) ∧
          ∀ x₁ ∈ Set.Icc a₁ b₁,
            p t (planarPt a₀ x₁) = p_in t (planarPt a₀ x₁) ∧
              p t (planarPt b₀ x₁) = p_out t (planarPt b₀ x₁) ∧
              c t (planarPt a₀ x₁) = c_in t (planarPt a₀ x₁) := Iff.rfl

/-- Borel measurability of `highContrastMobility`. -/
theorem measurable_highContrastMobility : Measurable highContrastMobility := by
  have heq : highContrastMobility =
      fun s ↦ Set.indicator (dualContinuumIntervals 0) (fun _ ↦ (999 : ℝ)) s + 1 := by
    ext s
    by_cases hs : s ∈ dualContinuumIntervals 0
    · rw [Set.indicator_of_mem hs, highContrastMobility_of_mem_zero hs]; norm_num
    · rw [Set.indicator_of_notMem hs, highContrastMobility_def]
      rw [dualContinuumIntervals_zero, Set.mem_Icc] at hs
      split_ifs with h
      · exact absurd h hs
      · norm_num
  rw [heq]
  exact (measurable_const.indicator
    (dualContinuumIntervals_zero ▸ isClosed_Icc.measurableSet)).add measurable_const

private lemma hasWeakFDerivOn_of_contDiff_bench {R : Set Euc(2)} {u : Euc(2) → ℝ}
    (hu : ContDiff ℝ 1 u) :
    TauCeti.HasWeakFDerivOn volume ⟨interior R, isOpen_interior⟩ u (fderiv ℝ u) :=
  TauCeti.hasWeakFDerivOn_of_differentiableOn
    (((hu.continuous_fderiv one_ne_zero).continuousOn).locallyIntegrableOn
      isOpen_interior.measurableSet)
    (fun x _ ↦ hu.differentiable one_ne_zero x)

private lemma ae_coord_ne_bench (m : Fin 2) (r : ℝ) : ∀ᵐ x : Euc(2) ∂volume, x m ≠ r := by
  rw [MeasureTheory.ae_iff]
  have hker : LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single m (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap := by rw [htop]; trivial
    simp at hmem
  have haa := MeasureTheory.Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap) hker
  have hshift : {x : Euc(2) | ¬ x m ≠ r} =
      (fun x : Euc(2) ↦ x + r • EuclideanSpace.single m (1 : ℝ)) ''
        (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) m).toLinearMap : Set Euc(2)) := by
    ext x; simp only [not_not, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    refine ⟨fun hxr ↦ ⟨x - r • EuclideanSpace.single m (1 : ℝ), ?_, by simp⟩,
      fun ⟨y, hy, hx⟩ ↦ ?_⟩
    · change (x - r • EuclideanSpace.single m (1 : ℝ)) m = 0; simp [hxr]
    · subst hx; change y m = 0 at hy; simp [hy]
  rw [hshift, Set.image_add_right, MeasureTheory.measure_preimage_add_right]
  exact haa

private lemma mem_interior_planarRect_bench {a₀ b₀ a₁ b₁ : ℝ} {x : Euc(2)}
    (h0 : x 0 ∈ Set.Ioo a₀ b₀) (h1 : x 1 ∈ Set.Ioo a₁ b₁) :
    x ∈ interior (planarRect a₀ b₀ a₁ b₁) := by
  let U : Set Euc(2) := {y | y 0 ∈ Set.Ioo a₀ b₀ ∧ y 1 ∈ Set.Ioo a₁ b₁}
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  exact mem_interior.mpr ⟨U, fun y hy ↦ ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩, hU,
    ⟨h0, h1⟩⟩

private lemma hasGradientAt_affine_coord (m : Fin 2) (a b : ℝ) (x : Euc(2)) :
    HasGradientAt (fun y : Euc(2) ↦ a + b * y m) (b • EuclideanSpace.single m 1) x := by
  have hd : HasDerivAt (fun s : ℝ ↦ a + b * s) b (x m) :=
    ((hasDerivAt_id (x m)).const_mul b |>.const_add a).congr_deriv (by ring)
  simpa [Function.comp_def] using
    HasDerivAt.comp_hasGradientAt (g := fun y : Euc(2) ↦ y m) (x := x) hd
      (hasGradientAt_fin2_proj m x)

private lemma setIntegral_horizProfile_inner_gradient_planarRect
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {w : ℝ → ℝ} (hw_meas : Measurable w) {M : ℝ} (hM : ∀ x₁, |w x₁| ≤ M)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : ContDiff ℝ 1 q) :
    (∫ x in planarRect a₀ b₀ a₁ b₁,
      w (x 1) * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), gradient q x⟫_ℝ) =
      ∫ x₁ in a₁..b₁, w x₁ * (q (planarPt b₀ x₁) - q (planarPt a₀ x₁)) := by
  have hq_diff : Differentiable ℝ q := hq.differentiable one_ne_zero
  have hq0_cont : Continuous (fun x ↦ TauCeti.PDE.coordPartial q 0 x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).continuous.comp
      (hq.continuous_fderiv one_ne_zero)
  have hin : ∀ x, ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), gradient q x⟫_ℝ =
      TauCeti.PDE.coordPartial q 0 x := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, TauCeti.PDE.gradient_apply_eq_coordPartial]
    ring
  simp_rw [hin]
  rw [setIntegral_planarRect_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hK : IsCompact (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bq, hBq⟩ := hK.exists_bound_of_continuousOn
    (hq0_cont.comp contDiff_planarPt.continuous).continuousOn
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ w p.2 * TauCeti.PDE.coordPartial q 0 (planarPt p.1 p.2))
      ((volume.restrict (Set.Icc a₀ b₀)).prod (volume.restrict (Set.Icc a₁ b₁))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne ?_
      (M := (|M| + 1) * (|Bq| + 1)) ?_
    · exact ((hw_meas.comp measurable_snd).mul
        (hq0_cont.comp contDiff_planarPt.continuous).measurable).aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_mem hK.measurableSet).mono fun p hp ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hw_le : |w p.2| ≤ |M| + 1 := (hM p.2).trans (by linarith [le_abs_self M])
      have hq_le : |TauCeti.PDE.coordPartial q 0 (planarPt p.1 p.2)| ≤ |Bq| + 1 := by
        have hb := hBq p hp
        rw [Real.norm_eq_abs] at hb
        exact hb.trans (by linarith [le_abs_self Bq])
      exact mul_le_mul hw_le hq_le (abs_nonneg _) (by positivity)
  have hpt : (fun p : ℝ × ℝ ↦ w (planarPt p.1 p.2 1) *
      TauCeti.PDE.coordPartial q 0 (planarPt p.1 p.2)) =
      fun p : ℝ × ℝ ↦ w p.2 * TauCeti.PDE.coordPartial q 0 (planarPt p.1 p.2) := by
    ext p; simp [planarPt_one]
  rw [hpt, MeasureTheory.integral_prod_symm _ hprod_int,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₁]
  refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
  dsimp only
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₀]
  congr 1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x₀ ↦ q (planarPt x₀ x₁)) (fun x₀ _ ↦ ?_) ?_
  · have hc0 := HasFDerivAt.comp_hasDerivAt x₀ (hq_diff (planarPt x₀ x₁)).hasFDerivAt
      (hasDerivAt_planarPt_fst x₀ x₁)
    simpa [TauCeti.PDE.coordPartial_def, Function.comp_def] using hc0
  · exact ((hq0_cont.comp contDiff_planarPt.continuous).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable a₀ b₀

/-- **Smooth 2D high-contrast channel witness for `IsInterfaceFlatteningBVP`** on `targetDomain`
($[0, 9] \times [0, 3]$) with `highContrastMobility`, $c \equiv 1$, $p_{\mathrm{in}} = 1$,
$p_{\mathrm{out}} = 0$, $p(x) = 1 - x_0 / 9$, and constant horizontal high-contrast Darcy velocity
$v = (1000 / 9, 0)$. -/
theorem isInterfaceFlatteningBVP_poiseuille_witness :
    let c : ℝ → Euc(2) → ℝ := fun _ _ ↦ 1
    let p : ℝ → Euc(2) → ℝ := fun _ x ↦ 1 - x 0 / 9
    IsInterfaceFlatteningBVP 0 9 0 3 highContrastMobility
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 1) c p Set.univ ∧
      ∀ t x, viscousDarcyVelocity highContrastMobility (c t) (p t) x =
        (1000 / 9 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
  intro c p
  have hp_grad : ∀ t x, gradient (p t) x = -(1 / 9 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
    intro t x
    have hfun : p t = fun y : Euc(2) ↦ 1 + (-1 / 9 : ℝ) * y 0 := by ext y; dsimp [p]; ring
    rw [hfun, (hasGradientAt_affine_coord 0 1 (-1 / 9) x).gradient]; simp [neg_div]
  have hmob : highContrastMobility 1 = 1000 :=
    highContrastMobility_of_mem_zero (by rw [dualContinuumIntervals_zero]; norm_num)
  have hv_const : ∀ t x, viscousDarcyVelocity highContrastMobility (c t) (p t) x =
      (1000 / 9 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := fun t x ↦ by
    rw [viscousDarcyVelocity_def, show c t x = 1 from rfl, hmob, hp_grad t x]
    ext i; fin_cases i <;> simp; norm_num
  have hp_cd : ∀ t, ContDiff ℝ 1 (p t) := fun _ ↦
    contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 1)).div_const 9)
  refine ⟨fun t _ ↦ ?_, hv_const⟩
  have hv_eq : viscousDarcyVelocity highContrastMobility (c t) (p t) =
      fun _ ↦ (1000 / 9 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := funext (hv_const t)
  refine ⟨(hp_cd t).continuous.continuousOn, continuousOn_const,
    hasWeakFDerivOn_of_contDiff_bench (hp_cd t), hasWeakFDerivOn_of_contDiff_bench contDiff_const,
    hv_eq ▸ continuous_const.continuousOn.integrableOn_compact (isCompact_planarRect 0 9 0 3),
    Filter.Eventually.of_forall fun x _ ↦ ⟨(hp_cd t).differentiable one_ne_zero x,
      differentiableAt_const _, differentiableAt_const _, by simp [c]⟩,
    fun q hq hbc ↦ ?_, fun x₁ _ ↦ by simp [p, c, planarPt_zero]⟩
  have hcongr : (fun x ↦ highContrastMobility (c t x) * ⟪gradient (p t) x, gradient q x⟫_ℝ) =
      fun x ↦ (-1000 / 9 : ℝ) * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), gradient q x⟫_ℝ := by
    ext x; rw [show c t x = 1 from rfl, hmob, hp_grad t x, real_inner_smul_left]; ring
  rw [hcongr, setIntegral_horizProfile_inner_gradient_planarRect (w := fun _ ↦ (-1000 / 9 : ℝ))
    (by norm_num) (by norm_num) measurable_const (M := 1000) (fun _ ↦ by norm_num) hq]
  refine (intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_).trans intervalIntegral.integral_zero
  rw [Set.uIcc_of_le (by norm_num)] at hx₁; rw [(hbc x₁ hx₁).1, (hbc x₁ hx₁).2, sub_self, mul_zero]

/-- **Smooth 2D high-contrast channel witness for `IsViscousFingeringBVP`** on `rightExtDomain`
($[0, 63/5] \times [0, 3]$) with `highContrastMobility`, $g_{\mathrm{in}} = -1$,
$p_{\mathrm{out}} = 0$, $c \equiv 1$, $p(x) = (63/5 - x_0) / 1000$, and $v = e_1$. -/
theorem isViscousFingeringBVP_channel_witness :
    let c : ℝ → Euc(2) → ℝ := fun _ _ ↦ 1
    let p : ℝ → Euc(2) → ℝ := fun _ x ↦ (63 / 5 - x 0) / 1000
    IsViscousFingeringBVP 0 (63 / 5) 0 3 highContrastMobility
        (fun _ _ ↦ -1) (fun _ _ ↦ 0) (fun _ _ ↦ 1) c p Set.univ ∧
      ∀ t x, viscousDarcyVelocity highContrastMobility (c t) (p t) x =
        EuclideanSpace.single (0 : Fin 2) 1 := by
  intro c p
  have hp_grad : ∀ t x,
      gradient (p t) x = -(1 / 1000 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := fun t x ↦ by
    have hfun : p t = fun y : Euc(2) ↦ 63 / 5000 + (-1 / 1000 : ℝ) * y 0 := by
      ext y; dsimp [p]; ring
    rw [hfun, (hasGradientAt_affine_coord 0 (63 / 5000) (-1 / 1000) x).gradient]; simp [neg_div]
  have hmob : highContrastMobility 1 = 1000 :=
    highContrastMobility_of_mem_zero (by rw [dualContinuumIntervals_zero]; norm_num)
  have hv_const : ∀ t x, viscousDarcyVelocity highContrastMobility (c t) (p t) x =
      EuclideanSpace.single (0 : Fin 2) 1 := fun t x ↦ by
    rw [viscousDarcyVelocity_def, show c t x = 1 from rfl, hmob, hp_grad t x]
    ext i; fin_cases i <;> simp
  have hp_cd : ∀ t, ContDiff ℝ 1 (p t) := fun _ ↦
    (contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 1))).div_const
      1000
  refine ⟨fun t _ ↦ ?_, hv_const⟩
  have hv_eq : viscousDarcyVelocity highContrastMobility (c t) (p t) =
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1 := funext (hv_const t)
  refine ⟨(hp_cd t).continuous.continuousOn, continuousOn_const,
    hasWeakFDerivOn_of_contDiff_bench (hp_cd t), hasWeakFDerivOn_of_contDiff_bench contDiff_const,
    hv_eq ▸ continuous_const.continuousOn.integrableOn_compact
      (isCompact_planarRect 0 (63 / 5) 0 3),
    Filter.Eventually.of_forall fun x _ ↦ ⟨(hp_cd t).differentiable one_ne_zero x,
      differentiableAt_const _, differentiableAt_const _, by simp [c]⟩,
    fun q hq hbc ↦ ?_, fun x₁ _ ↦ by simp [p, c, planarPt_zero]⟩
  have hcongr : (fun x ↦ ⟪viscousDarcyVelocity highContrastMobility (c t) (p t) x, gradient q x⟫_ℝ)
      = fun x ↦ (1 : ℝ) * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), gradient q x⟫_ℝ := by
    ext x; rw [hv_const t x, one_mul]
  rw [hcongr, setIntegral_horizProfile_inner_gradient_planarRect (w := fun _ ↦ (1 : ℝ))
    (by norm_num) (by norm_num) measurable_const (M := 1) (fun _ ↦ by norm_num) hq]
  refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx₁; rw [hbc x₁ hx₁]; ring

/-- **Two-continuum $1000:1$ high-contrast witness for `IsInterfaceFlatteningBVP`** on
`targetDomain` ($[0, 9] \times [0, 3]$) with `highContrastMobility`, stratified concentration
$c(t, x) = 1 - x_1 / 3$ spanning both continua ($|\Omega_0| = |\Omega_1| = 27 / 2 > 0$), and
pressure $p(t, x) = 1 - x_0 / 9$ with $\nabla p = (-1/9, 0) \neq 0$ along the interface
$x_1 = 3 / 2$, so the Darcy velocity jumps from $(1000/9, 0)$ to $(1/9, 0)$ across $x_1 = 3 / 2$
(hence is **not** classically differentiable at $(9/2, 3/2) \in \mathrm{int}(\Omega)$) while
solving `IsInterfaceFlatteningBVP`. -/
theorem isInterfaceFlatteningBVP_twoContinuum_witness :
    let c : ℝ → Euc(2) → ℝ := fun _ x ↦ 1 - x 1 / 3
    let p : ℝ → Euc(2) → ℝ := fun _ x ↦ 1 - x 0 / 9
    let x_int := planarPt (9 / 2) (3 / 2)
    continuumVolume dualContinuumIntervals targetDomain (c 0) 0 = 27 / 2 ∧
      continuumVolume dualContinuumIntervals targetDomain (c 0) 1 = 27 / 2 ∧
      x_int ∈ interior targetDomain ∧
      ¬ DifferentiableAt ℝ (viscousDarcyVelocity highContrastMobility (c 0) (p 0)) x_int ∧
      IsInterfaceFlatteningBVP 0 9 0 3 highContrastMobility
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ x ↦ 1 - x 1 / 3) c p Set.univ := by
  intro c p x_int
  have hp_grad : ∀ t x, gradient (p t) x = -(1 / 9 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
    intro t x
    have hfun : p t = fun y : Euc(2) ↦ 1 + (-1 / 9 : ℝ) * y 0 := by ext y; dsimp [p]; ring
    rw [hfun, (hasGradientAt_affine_coord 0 1 (-1 / 9) x).gradient]; simp [neg_div]
  have hc_grad : ∀ t x, gradient (c t) x = -(1 / 3 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    intro t x
    have hfun : c t = fun y : Euc(2) ↦ 1 + (-1 / 3 : ℝ) * y 1 := by ext y; dsimp [c]; ring
    rw [hfun, (hasGradientAt_affine_coord 1 1 (-1 / 3) x).gradient]; simp [neg_div]
  have hv_form : ∀ t x, viscousDarcyVelocity highContrastMobility (c t) (p t) x =
      (highContrastMobility (1 - x 1 / 3) / 9) • EuclideanSpace.single (0 : Fin 2) 1 := fun t x ↦ by
    rw [viscousDarcyVelocity_def, hp_grad t x, smul_smul, ← neg_smul]
    dsimp only [c]; congr 1; ring
  have hvol0 : continuumVolume dualContinuumIntervals targetDomain (c 0) 0 = 27 / 2 := by
    rw [continuumVolume_def, targetDomain_def]
    have hsub : planarRect 0 9 0 (3 / 2) ⊆ planarRect 0 9 0 3 := fun x hx ↦ by
      rw [mem_planarRect_iff] at hx ⊢; exact ⟨hx.1, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
        rw [mem_planarRect_iff] at hxR hxnot
        have hgt : 3 / 2 < x 1 := by by_contra hle; exact hxnot ⟨hxR.1, ⟨hxR.2.1, not_lt.mp hle⟩⟩
        refine continuumIndicator_notMem fun hm ↦ ?_
        rw [dualContinuumIntervals_zero, Set.mem_Icc] at hm; dsimp [c] at hm; linarith [hm.1])]
    have hcongr : (∫ x in planarRect 0 9 0 (3 / 2),
        continuumIndicator dualContinuumIntervals 0 (c 0 x)) =
        ∫ _ in planarRect 0 9 0 (3 / 2), (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ by
        rw [mem_planarRect_iff] at hx; refine continuumIndicator_mem ?_
        rw [dualContinuumIntervals_zero, Set.mem_Icc]; dsimp [c]
        exact ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hvol1 : continuumVolume dualContinuumIntervals targetDomain (c 0) 1 = 27 / 2 := by
    rw [continuumVolume_def, targetDomain_def]
    have hsub : planarRect 0 9 (3 / 2) 3 ⊆ planarRect 0 9 0 3 := fun x hx ↦ by
      rw [mem_planarRect_iff] at hx ⊢; exact ⟨hx.1, ⟨by linarith [hx.2.1], hx.2.2⟩⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
        rw [mem_planarRect_iff] at hxR hxnot
        have hlt : x 1 < 3 / 2 := by by_contra hge; exact hxnot ⟨hxR.1, ⟨not_lt.mp hge, hxR.2.2⟩⟩
        refine continuumIndicator_notMem fun hm ↦ ?_
        rw [dualContinuumIntervals_one, Set.mem_Ico] at hm; dsimp [c] at hm; linarith [hm.2])]
    have hcongr : (∫ x in planarRect 0 9 (3 / 2) 3,
        continuumIndicator dualContinuumIntervals 1 (c 0 x)) =
        ∫ _ in planarRect 0 9 (3 / 2) 3, (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect _ _ _ _) ?_
      filter_upwards [ae_coord_ne_bench 1 (3 / 2)] with x hx_ne hx
      rw [mem_planarRect_iff] at hx
      have hgt : 3 / 2 < x 1 := lt_of_le_of_ne hx.2.1 hx_ne.symm
      refine continuumIndicator_mem ?_
      rw [dualContinuumIntervals_one, Set.mem_Ico]; dsimp [c]
      exact ⟨by linarith [hx.2.2], by linarith⟩
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]; norm_num
  have hx_int : x_int ∈ interior targetDomain := by
    rw [targetDomain_def]
    exact mem_interior_planarRect_bench
      (by simp only [x_int, Set.mem_Ioo, planarPt_zero]; norm_num)
      (by simp only [x_int, Set.mem_Ioo, planarPt_one]; norm_num)
  have hnot_diff : ¬ DifferentiableAt ℝ
      (viscousDarcyVelocity highContrastMobility (c 0) (p 0)) x_int := by
    intro hd
    have hcont : ContinuousAt
        (fun s : ℝ ↦ (viscousDarcyVelocity highContrastMobility (c 0) (p 0)
          (planarPt (9 / 2) (3 / 2 + s))) 0) 0 := by
      have hpath : ContinuousAt (fun s : ℝ ↦ planarPt (9 / 2) (3 / 2 + s)) 0 :=
        (contDiff_planarPt.continuous.comp (continuous_const.prodMk (continuous_const.add
          continuous_id))).continuousAt
      have hpath0 : planarPt (9 / 2) (3 / 2 + (0 : ℝ)) = x_int := by simp [x_int]
      have h2 : ContinuousAt (fun s : ℝ ↦
          viscousDarcyVelocity highContrastMobility (c 0) (p 0)
            (planarPt (9 / 2) (3 / 2 + s))) 0 :=
        ContinuousAt.comp (g := viscousDarcyVelocity highContrastMobility (c 0) (p 0))
          (f := fun s : ℝ ↦ planarPt (9 / 2) (3 / 2 + s)) (hpath0 ▸ hd.continuousAt) hpath
      exact ContinuousAt.comp (g := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (f := fun s : ℝ ↦ viscousDarcyVelocity highContrastMobility (c 0) (p 0)
          (planarPt (9 / 2) (3 / 2 + s)))
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt h2
    have hval0 : (viscousDarcyVelocity highContrastMobility (c 0) (p 0)
        (planarPt (9 / 2) (3 / 2 + 0))) 0 = 1000 / 9 := by
      rw [hv_form 0 (planarPt (9 / 2) (3 / 2 + 0)), planarPt_one]
      have hm : highContrastMobility (1 - (3 / 2 + (0 : ℝ)) / 3) = 1000 :=
        highContrastMobility_of_mem_zero (by rw [dualContinuumIntervals_zero]; norm_num)
      rw [hm]; simp
    have hlim1 : Filter.Tendsto
        (fun s : ℝ ↦ (viscousDarcyVelocity highContrastMobility (c 0) (p 0)
          (planarPt (9 / 2) (3 / 2 + s))) 0)
        (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 / 9)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s ⟨hs0, hs1⟩
      rw [hv_form 0 (planarPt (9 / 2) (3 / 2 + s)), planarPt_one]
      have hm : highContrastMobility (1 - (3 / 2 + s) / 3) = 1 :=
        highContrastMobility_of_mem_one (by
          rw [dualContinuumIntervals_one, Set.mem_Ico]; exact ⟨by linarith, by linarith⟩)
      rw [hm]; simp
    have hlim0 : Filter.Tendsto
        (fun s : ℝ ↦ (viscousDarcyVelocity highContrastMobility (c 0) (p 0)
          (planarPt (9 / 2) (3 / 2 + s))) 0)
        (𝓝[Set.Ioo 0 1] 0) (𝓝 (1000 / 9)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hval0 ▸ hcont.tendsto)
    have : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
    have heq := tendsto_nhds_unique hlim0 hlim1
    norm_num at heq
  have hp_cd : ∀ t, ContDiff ℝ 1 (p t) := fun _ ↦
    contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 1)).div_const 9)
  have hc_cd : ∀ t, ContDiff ℝ 1 (c t) := fun _ ↦
    contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := 1)).div_const 3)
  refine ⟨hvol0, hvol1, hx_int, hnot_diff, fun t _ ↦ ?_⟩
  have hw_meas : Measurable (fun x₁ : ℝ ↦ highContrastMobility (1 - x₁ / 3)) :=
    measurable_highContrastMobility.comp
      (continuous_const.sub (continuous_id.div_const 3)).measurable
  have hv_int : IntegrableOn (viscousDarcyVelocity highContrastMobility (c t) (p t))
      (planarRect 0 9 0 3) volume := by
    rw [show viscousDarcyVelocity highContrastMobility (c t) (p t) =
      fun x ↦ (highContrastMobility (1 - x 1 / 3) / 9) • EuclideanSpace.single (0 : Fin 2) 1 from
      funext (hv_form t)]
    refine Measure.integrableOn_of_bounded (isCompact_planarRect 0 9 0 3).measure_lt_top.ne
      ((((hw_meas.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
        |>.div_const 9).smul_const _).aestronglyMeasurable) (M := 1000) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_div,
      abs_of_pos (highContrastMobility_pos _), show |(9 : ℝ)| = 9 by norm_num]
    linarith [highContrastMobility_le_thousand (1 - x 1 / 3)]
  refine ⟨(hp_cd t).continuous.continuousOn, (hc_cd t).continuous.continuousOn,
    hasWeakFDerivOn_of_contDiff_bench (hp_cd t), hasWeakFDerivOn_of_contDiff_bench (hc_cd t),
    hv_int, Filter.Eventually.of_forall fun x _ ↦ ⟨(hp_cd t).differentiable one_ne_zero x,
      differentiableAt_const _, (hc_cd t).differentiable one_ne_zero x, ?_⟩,
    fun q hq hbc ↦ ?_, fun x₁ _ ↦ by simp [p, c, planarPt_zero, planarPt_one]⟩
  · rw [deriv_const', hv_form t x, hc_grad t x, zero_add, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  · have hcongr : (fun x ↦ highContrastMobility (c t x) * ⟪gradient (p t) x, gradient q x⟫_ℝ) =
        fun x ↦ (-highContrastMobility (1 - x 1 / 3) / 9) *
          ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), gradient q x⟫_ℝ := by
      ext x; rw [hp_grad t x, real_inner_smul_left]; dsimp [c]; ring
    rw [hcongr, setIntegral_horizProfile_inner_gradient_planarRect
      (w := fun x₁ ↦ -highContrastMobility (1 - x₁ / 3) / 9)
      (by norm_num) (by norm_num) (hw_meas.neg.div_const 9) (M := 1000)
      (fun x₁ ↦ by
        rw [abs_div, abs_neg, abs_of_pos (highContrastMobility_pos _),
          show |(9 : ℝ)| = 9 by norm_num]
        linarith [highContrastMobility_le_thousand (1 - x₁ / 3)]) hq]
    refine (intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by norm_num)] at hx₁
    rw [(hbc x₁ hx₁).1, (hbc x₁ hx₁).2, sub_self, mul_zero]

/-- **Two-continuum moving-front $1000:1$ high-contrast witness for `IsViscousFingeringBVP`** on
`rightExtDomain` ($[0, 63/5] \times [0, 3]$) for $t \in [0, 1]$: concentration
$c(t, x) = (14 - (x_0 - t)) / 16$ crosses $c = 1 / 2$ along the moving vertical interface
$x_0 = 6 + t \in (0, 63 / 5)$, both continua have strictly positive 2D volume ($3(6 + t) \ge 18$
and $3(33/5 - t) \ge 84/5$), and the piecewise-affine Lipschitz pressure $p(t, x)$ exhibits a
$1000:1$ gradient kink along $x_0 = 6 + t$ (hence is **not** classically differentiable at
$(6 + t, 3 / 2) \in \mathrm{int}(\Omega_{\mathrm{ext}}^{\mathrm{(R)}})$) while producing
uniform Darcy velocity $v = e_1$ a.e. and solving `IsViscousFingeringBVP`. -/
theorem isViscousFingeringBVP_twoContinuum_witness :
    let c : ℝ → Euc(2) → ℝ := fun t x ↦ (14 - (x 0 - t)) / 16
    let p : ℝ → Euc(2) → ℝ := fun t x ↦
      (33 / 5 - t) - (if x 0 ≤ 6 + t then (x 0 - (6 + t)) / 1000 else x 0 - (6 + t))
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < continuumVolume dualContinuumIntervals rightExtDomain (c t) 0 ∧
        0 < continuumVolume dualContinuumIntervals rightExtDomain (c t) 1 ∧
        planarPt (6 + t) (3 / 2) ∈ interior rightExtDomain ∧
        ¬ DifferentiableAt ℝ (p t) (planarPt (6 + t) (3 / 2))) ∧
    IsViscousFingeringBVP 0 (63 / 5) 0 3 highContrastMobility
      (fun _ _ ↦ -1) (fun _ _ ↦ 0) (fun t _ ↦ (14 + t) / 16) c p (Set.Icc 0 1) := by
  intro c p
  have hp_lip : ∀ t, LipschitzWith 1 (p t) := fun t ↦ by
    let σ : ℝ → ℝ := fun s ↦ if s ≤ 0 then s / 1000 else s
    have hσ : ∀ a b : ℝ, |σ a - σ b| ≤ |a - b| := fun a b ↦ by
      dsimp [σ]
      by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp only [ha, hb, ↓reduceIte]
      · rw [show a / 1000 - b / 1000 = (a - b) / 1000 by ring, abs_div,
          show |(1000 : ℝ)| = 1000 by norm_num]; linarith [abs_nonneg (a - b)]
      · have hb0 : 0 < b := not_le.mp hb
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have ha0 : 0 < a := not_le.mp ha
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · exact le_rfl
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsub : p t x - p t y = -(σ (x 0 - (6 + t)) - σ (y 0 - (6 + t))) := by
      dsimp [p, σ]
      simp only [show x 0 ≤ 6 + t ↔ x 0 - (6 + t) ≤ 0 from sub_nonpos.symm,
        show y 0 ≤ 6 + t ↔ y 0 - (6 + t) ≤ 0 from sub_nonpos.symm]; ring
    rw [hsub, abs_neg]
    have hab : (x 0 - (6 + t)) - (y 0 - (6 + t)) = x 0 - y 0 := by ring
    exact (hab ▸ hσ (x 0 - (6 + t)) (y 0 - (6 + t))).trans
      ((Real.norm_eq_abs _).symm.le.trans
        (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) (0 : Fin 2)))
  have hae_vel : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ planarRect 0 (63 / 5) 0 3, x 0 ≠ 6 + t →
      DifferentiableAt ℝ (p t) x ∧
        viscousDarcyVelocity highContrastMobility (c t) (p t) x =
          EuclideanSpace.single (0 : Fin 2) 1 := by
    intro t ht x hxR hx_ne
    rw [mem_planarRect_iff] at hxR
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev : p t =ᶠ[𝓝 x] fun y ↦ ((33 / 5 - t) + (6 + t) / 1000) + (-1 / 1000 : ℝ) * y 0 := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          continuous_const).mem_nhds hlt] with y hy
        change y 0 < 6 + t at hy; dsimp [p]; simp only [hy.le, ↓reduceIte]; ring
      have hg := (hasGradientAt_affine_coord 0 ((33 / 5 - t) + (6 + t) / 1000)
        (-1 / 1000) x).congr_of_eventuallyEq hev
      have hmob : highContrastMobility (c t x) = 1000 :=
        highContrastMobility_of_mem_zero (by
          rw [dualContinuumIntervals_zero, Set.mem_Icc]
          dsimp [c]; exact ⟨by linarith, by linarith [hxR.1.1, ht.2]⟩)
      refine ⟨hg.differentiableAt, ?_⟩
      rw [viscousDarcyVelocity_def, hmob, hg.gradient]; ext i; fin_cases i <;> simp; norm_num
    · have hev : p t =ᶠ[𝓝 x] fun y ↦ (63 / 5 : ℝ) + (-1 : ℝ) * y 0 := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hgt] with y hy
        change 6 + t < y 0 at hy
        have hnle : ¬ y 0 ≤ 6 + t := not_le.mpr hy
        dsimp [p]; simp only [hnle, ↓reduceIte]; ring
      have hg := (hasGradientAt_affine_coord 0 (63 / 5) (-1) x).congr_of_eventuallyEq hev
      have hmob : highContrastMobility (c t x) = 1 :=
        highContrastMobility_of_mem_one (by
          rw [dualContinuumIntervals_one, Set.mem_Ico]
          dsimp [c]; exact ⟨by linarith [hxR.1.2, ht.1], by linarith⟩)
      refine ⟨hg.differentiableAt, ?_⟩
      rw [viscousDarcyVelocity_def, hmob, hg.gradient]; ext i; fin_cases i <;> simp
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hvol0 : continuumVolume dualContinuumIntervals rightExtDomain (c t) 0 = 3 * (6 + t) := by
      rw [continuumVolume_def, rightExtDomain_def]
      have hsub : planarRect 0 (6 + t) 0 3 ⊆ planarRect 0 (63 / 5) 0 3 := fun x hx ↦ by
        rw [mem_planarRect_iff] at hx ⊢; exact ⟨⟨hx.1.1, by linarith [hx.1.2, ht.2]⟩, hx.2⟩
      rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
        (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
          rw [mem_planarRect_iff] at hxR hxnot
          have hgt : 6 + t < x 0 := by by_contra hle; exact hxnot ⟨⟨hxR.1.1, not_lt.mp hle⟩, hxR.2⟩
          refine continuumIndicator_notMem fun hm ↦ ?_
          rw [dualContinuumIntervals_zero, Set.mem_Icc] at hm; dsimp [c] at hm; linarith [hm.1])]
      have hcongr : (∫ x in planarRect 0 (6 + t) 0 3,
          continuumIndicator dualContinuumIntervals 0 (c t x)) =
          ∫ _ in planarRect 0 (6 + t) 0 3, (1 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ by
          rw [mem_planarRect_iff] at hx; refine continuumIndicator_mem ?_
          rw [dualContinuumIntervals_zero, Set.mem_Icc]
          dsimp [c]; exact ⟨by linarith [hx.1.2], by linarith [hx.1.1, ht.2]⟩
      rw [hcongr, setIntegral_const_planarRect (by linarith [ht.1]) (by norm_num)]; ring
    have hvol1 : continuumVolume dualContinuumIntervals rightExtDomain (c t) 1 =
        3 * (63 / 5 - (6 + t)) := by
      rw [continuumVolume_def, rightExtDomain_def]
      have hsub : planarRect (6 + t) (63 / 5) 0 3 ⊆ planarRect 0 (63 / 5) 0 3 := fun x hx ↦ by
        rw [mem_planarRect_iff] at hx ⊢; exact ⟨⟨by linarith [hx.1.1, ht.1], hx.1.2⟩, hx.2⟩
      rw [MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
        (Filter.Eventually.of_forall fun x ⟨hxR, hxnot⟩ ↦ by
          rw [mem_planarRect_iff] at hxR hxnot
          have hlt : x 0 < 6 + t := by by_contra hge; exact hxnot ⟨⟨not_lt.mp hge, hxR.1.2⟩, hxR.2⟩
          refine continuumIndicator_notMem fun hm ↦ ?_
          rw [dualContinuumIntervals_one, Set.mem_Ico] at hm; dsimp [c] at hm; linarith [hm.2])]
      have hcongr : (∫ x in planarRect (6 + t) (63 / 5) 0 3,
          continuumIndicator dualContinuumIntervals 1 (c t x)) =
          ∫ _ in planarRect (6 + t) (63 / 5) 0 3, (1 : ℝ) := by
        refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect _ _ _ _) ?_
        filter_upwards [ae_coord_ne_bench 0 (6 + t)] with x hx_ne hx
        rw [mem_planarRect_iff] at hx
        have hgt : 6 + t < x 0 := lt_of_le_of_ne hx.1.1 hx_ne.symm
        refine continuumIndicator_mem ?_
        rw [dualContinuumIntervals_one, Set.mem_Ico]
        dsimp [c]; exact ⟨by linarith [hx.1.2, ht.1], by linarith⟩
      rw [hcongr, setIntegral_const_planarRect (by linarith [ht.2]) (by norm_num)]; ring
    have hx_int : planarPt (6 + t) (3 / 2) ∈ interior rightExtDomain := by
      rw [rightExtDomain_def]
      exact mem_interior_planarRect_bench
        (by simp only [Set.mem_Ioo, planarPt_zero]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (by simp only [Set.mem_Ioo, planarPt_one]; norm_num)
    have hnot_diff : ¬ DifferentiableAt ℝ (p t) (planarPt (6 + t) (3 / 2)) := by
      intro hd
      let x₀ := planarPt (6 + t) (3 / 2)
      let γ : ℝ → Euc(2) := fun s ↦ x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have hγ : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add x₀
      have hcomp : DifferentiableAt ℝ (p t ∘ γ) 0 :=
        DifferentiableAt.comp 0 (by simpa [γ, x₀] using hd) hγ.differentiableAt
      obtain ⟨hl, hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hcomp.hasDerivAt
      have hγ0 : (p t ∘ γ) 0 = 33 / 5 - t := by simp [Function.comp_apply, p, γ, x₀]
      have hγs : ∀ s : ℝ, (γ s) 0 = 6 + t + s := fun s ↦ by simp [γ, x₀]
      have hl_lim : Filter.Tendsto (slope (p t ∘ γ) 0) (𝓝[<] 0) (𝓝 (-1 / 1000)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        have hval : (p t ∘ γ) s = (33 / 5 - t) - s / 1000 := by
          dsimp only [Function.comp_apply, p]; rw [hγs s]
          have hle : 6 + t + s ≤ 6 + t := by linarith
          simp only [hle, ↓reduceIte]; ring
        rw [slope_def_field, hval, hγ0]; field_simp [hs.ne]; ring
      have hr_lim : Filter.Tendsto (slope (p t ∘ γ) 0) (𝓝[>] 0) (𝓝 (-1)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hval : (p t ∘ γ) s = (33 / 5 - t) - s := by
          dsimp only [Function.comp_apply, p]; rw [hγs s]
          have hnle : ¬ (6 + t + s ≤ 6 + t) := by linarith
          simp only [hnle, ↓reduceIte]; ring
        rw [slope_def_field, hval, hγ0]; field_simp [hs.ne']; ring
      linarith [tendsto_nhds_unique hl hl_lim, tendsto_nhds_unique hr hr_lim]
    exact ⟨by rw [hvol0]; linarith [ht.1], by rw [hvol1]; linarith [ht.2], hx_int, hnot_diff⟩
  · have hc_cd : ContDiff ℝ 1 (c t) :=
      ((contDiff_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 1)).sub
        contDiff_const)).div_const 16)
    have hc_grad : ∀ x, gradient (c t) x =
        (-1 / 16 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := fun x ↦ by
      have hfun : c t = fun y : Euc(2) ↦ (14 + t) / 16 + (-1 / 16 : ℝ) * y 0 := by
        ext y; dsimp [c]; ring
      rw [hfun, (hasGradientAt_affine_coord 0 ((14 + t) / 16) (-1 / 16) x).gradient]
    have hct_deriv : ∀ x, HasDerivAt (fun τ ↦ c τ x) (1 / 16) t := fun x ↦
      ((((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)).const_sub 14).div_const
        16).congr_deriv (by ring)
    let R := planarRect 0 (63 / 5) 0 3
    have hv_ae_e1 : ∀ᵐ x ∂volume.restrict R,
        viscousDarcyVelocity highContrastMobility (c t) (p t) x =
          EuclideanSpace.single (0 : Fin 2) 1 := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae (ae_coord_ne_bench 0 (6 + t)),
        MeasureTheory.ae_restrict_mem (measurableSet_planarRect 0 (63 / 5) 0 3)] with x hx_ne hxR
      exact (hae_vel t ht x hxR hx_ne).2
    have hv_int : IntegrableOn (viscousDarcyVelocity highContrastMobility (c t) (p t)) R
        volume :=
      (continuous_const.continuousOn.integrableOn_compact
        (isCompact_planarRect 0 (63 / 5) 0 3)).congr (hv_ae_e1.mono fun _ h ↦ h.symm)
    refine ⟨(hp_lip t).continuous.continuousOn, hc_cd.continuous.continuousOn,
      LocallyLipschitzOn.hasWeakFDerivOn_fderiv
        (Ω := ⟨interior R, isOpen_interior⟩) (hp_lip t).locallyLipschitz.locallyLipschitzOn,
      hasWeakFDerivOn_of_contDiff_bench hc_cd, hv_int, ?_, fun q hq hbc ↦ ?_, fun x₁ _ ↦ ?_⟩
    · filter_upwards [ae_coord_ne_bench 0 (6 + t)] with x hx_ne hxR
      obtain ⟨hp_d, hv_e1⟩ := hae_vel t ht x hxR hx_ne
      refine ⟨hp_d, (hct_deriv x).differentiableAt, hc_cd.differentiable one_ne_zero x, ?_⟩
      rw [(hct_deriv x).deriv, hv_e1, hc_grad x, real_inner_smul_right,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]; ring
    · have hcongr : (∫ x in R,
          ⟪viscousDarcyVelocity highContrastMobility (c t) (p t) x, gradient q x⟫_ℝ) =
          ∫ x in R, (1 : ℝ) * ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), gradient q x⟫_ℝ := by
        refine MeasureTheory.setIntegral_congr_ae (measurableSet_planarRect 0 (63 / 5) 0 3) ?_
        filter_upwards [ae_coord_ne_bench 0 (6 + t)] with x hx_ne hxR
        rw [(hae_vel t ht x hxR hx_ne).2, one_mul]
      rw [hcongr, setIntegral_horizProfile_inner_gradient_planarRect (w := fun _ ↦ (1 : ℝ))
        (by norm_num) (by norm_num) measurable_const (M := 1) (fun _ ↦ by norm_num) hq]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx₁; rw [hbc x₁ hx₁]; ring
    · constructor
      · dsimp only [p]; rw [planarPt_zero]
        have hnle : ¬ (63 / 5 : ℝ) ≤ 6 + t := by linarith [ht.2]
        simp only [hnle, ↓reduceIte]; ring
      · dsimp [c]; simp

end HighContrastAndBenchmarkBVPs

end Papers.arxiv_2511_11874

end
