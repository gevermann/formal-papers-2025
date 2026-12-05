module

public import PaperLib.Topology.Cardinal.Homogeneous
public import Papers.arxiv_2512_22776.BijectionApproximation
public import Papers.arxiv_2512_22776.EquicardinalGH
import Mathlib.Analysis.Real.Cardinality

/-!
# Cardinality-Homogeneous Gromov–Hausdorff Bijections

Formalization of Subsection 4.2 (`BijectionDistortion`: Proposition `\ref{prop:dis}` and Theorem
`\ref{cor:dis}`) of S. A. Bogatyĭ, E. A. Reznichenko, and A. A. Tuzhilin,
*Surjective Mappings in the Hyers--Ulam Theorem and the Gromov--Hausdorff Distance*
(`arXiv:2512.22776`, `ghm-10english.tex`, staged `2025-12-28`).

We work natively in $[0, \infty]$ (`ℝ≥0∞`) over arbitrary `PseudoEMetricSpace` carriers,
handling empty spaces and infinite distances without truncation artifacts.

## Main declarations

- **Cover-preserving bijection distortion bounds (Proposition `\ref{prop:dis}`)**:
  `Papers.arxiv_2512_22776.edist_map_approxBijection_le_of_branchI`,
  `Papers.arxiv_2512_22776.edist_map_approxBijection_le_of_branchII`,
  `Papers.arxiv_2512_22776.edist_approxBijection_bounds`,
  `Papers.arxiv_2512_22776.half_emetricDistortion_approxBijection_le`,
  `Papers.arxiv_2512_22776.exists_equiv_emetricDistortion_le_of_cover`.
- **Equicardinal Gromov–Hausdorff chain for cardinality-homogeneous spaces
  (Theorem `\ref{cor:dis}`)**:
  `Papers.arxiv_2512_22776.exists_equiv_emetricDistortion_le_of_eball_cover`,
  `Papers.arxiv_2512_22776.eghDist_eq_chain_of_isCardinalityHomogeneous_lift`,
  `Papers.arxiv_2512_22776.eghDist_eq_chain_of_isCardinalityHomogeneous`.
- **Non-vacuity witness**:
  `Papers.arxiv_2512_22776.eghDist_eq_chain_Ioo_witness`.

## Source correspondence

In `ghm-10english.tex`, Subsection 4.2:

- Proposition `\label{prop:dis}` (lines 382–425):
  `Papers.arxiv_2512_22776.edist_map_approxBijection_le_of_branchI`,
  `Papers.arxiv_2512_22776.edist_map_approxBijection_le_of_branchII`,
  `Papers.arxiv_2512_22776.edist_approxBijection_bounds`,
  `Papers.arxiv_2512_22776.half_emetricDistortion_approxBijection_le`,
  `Papers.arxiv_2512_22776.exists_equiv_emetricDistortion_le_of_cover`.
- Theorem `\label{cor:dis}` (lines 427–439):
  `Papers.arxiv_2512_22776.exists_equiv_emetricDistortion_le_of_eball_cover`,
  `Papers.arxiv_2512_22776.eghDist_eq_chain_of_isCardinalityHomogeneous_lift`,
  `Papers.arxiv_2512_22776.eghDist_eq_chain_of_isCardinalityHomogeneous`,
  `Papers.arxiv_2512_22776.eghDist_eq_chain_Ioo_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Metric PaperLib
open scoped Cardinal ENNReal NNReal

section BijectionDistortion

universe u v

/-- Pointwise branch-$I$ distance bound between $f(x)$ and an approximating map $f'(x)$ when
both lie in a common cover member of extended diameter at most $\mathrm{ofReal}(\varepsilon_Y)$. -/
theorem edist_map_approxBijection_le_of_branchI {X Y : Type*}
    [PseudoEMetricSpace Y] {ℒY : Set (Set Y)} {εY : ℝ}
    (hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal εY) {f f' : X → Y} {x : X}
    (hx : x ∈ approxBranchI ℒY f f') :
    edist (f x) (f' x) ≤ ENNReal.ofReal εY := by
  obtain ⟨U, hU, hf'x, hfx⟩ := mem_approxBranchI_iff.mp hx
  exact (edist_le_ediam_of_mem hfx hf'x).trans (hℒY U hU)

/-- Pointwise branch-$II$ distance bound between $f(x)$ and an approximating map $f'(x)$ when
$g(f'(x))$ and $x$ lie in a common cover member of extended diameter at most
$\mathrm{ofReal}(\varepsilon_X)$. -/
theorem edist_map_approxBijection_le_of_branchII {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ℒX : Set (Set X)} {εX : ℝ}
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX) {f : X → Y} {g : Y → X} {f' : X → Y} {x : X}
    (hx : x ∈ approxBranchII ℒX g f') :
    edist (f x) (f' x) ≤ ecodistPlus f g + ENNReal.ofReal εX := by
  obtain ⟨V, hV, hgV, hxV⟩ := mem_approxBranchII_iff.mp hx
  calc
    edist (f x) (f' x)
      ≤ edist x (g (f' x)) + ecodistPlus f g := edist_map_le_edist_add_ecodistPlus f g x (f' x)
    _ ≤ ediam V + ecodistPlus f g := by gcongr; exact edist_le_ediam_of_mem hxV hgV
    _ ≤ ENNReal.ofReal εX + ecodistPlus f g := by gcongr; exact hℒX V hV
    _ = ecodistPlus f g + ENNReal.ofReal εX := add_comm _ _

private lemma edist_approxBijection_branchII_mem {X Y : Type*} [PseudoEMetricSpace X]
    {ℒX : Set (Set X)} {εX : ℝ}
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX) {g : Y → X} {f' : X → Y} {x : X}
    (hx : x ∈ approxBranchII ℒX g f') :
    edist x (g (f' x)) ≤ ENNReal.ofReal εX := by
  obtain ⟨V, hV, hgV, hxV⟩ := mem_approxBranchII_iff.mp hx
  exact (edist_le_ediam_of_mem hxV hgV).trans (hℒX V hV)

private lemma edist_approxBijection_branchI_branchI {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ℒY : Set (Set Y)} {εY : ℝ}
    (hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal εY) {f f' : X → Y} {x x' : X}
    (hx : x ∈ approxBranchI ℒY f f') (hx' : x' ∈ approxBranchI ℒY f f') :
    edist x x' ≤ edist (f' x) (f' x') + (edistMinus f + 2 * ENNReal.ofReal εY) ∧
    edist (f' x) (f' x') ≤ edist x x' + (edistPlus f + 2 * ENNReal.ofReal εY) := by
  have hx0 := edist_map_approxBijection_le_of_branchI hℒY hx
  have hx'0 := edist_map_approxBijection_le_of_branchI hℒY hx'
  refine ⟨?_, ?_⟩
  · calc
      edist x x' ≤ edist (f x) (f x') + edistMinus f := edist_le_edist_map_add_edistMinus f x x'
      _ ≤ (edist (f x) (f' x) + edist (f' x) (f' x') + edist (f' x') (f x')) + edistMinus f := by
          gcongr; exact edist_triangle4 _ _ _ _
      _ ≤ (ENNReal.ofReal εY + edist (f' x) (f' x') + ENNReal.ofReal εY) + edistMinus f := by
          rw [edist_comm (f' x') (f x')]
          gcongr
      _ = edist (f' x) (f' x') + (edistMinus f + 2 * ENNReal.ofReal εY) := by
          rw [two_mul]; ac_rfl
  · calc
      edist (f' x) (f' x')
        ≤ edist (f' x) (f x) + edist (f x) (f x') + edist (f x') (f' x') :=
          edist_triangle4 _ _ _ _
      _ ≤ ENNReal.ofReal εY + (edist x x' + edistPlus f) + ENNReal.ofReal εY := by
          rw [edist_comm (f' x) (f x)]
          gcongr
          exact edist_map_le_edist_add_edistPlus f x x'
      _ = edist x x' + (edistPlus f + 2 * ENNReal.ofReal εY) := by
          rw [two_mul]; ac_rfl

private lemma edist_approxBijection_branchII_branchII {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ℒX : Set (Set X)} {εX : ℝ}
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX) {g : Y → X} {f' : X → Y} {x x' : X}
    (hx : x ∈ approxBranchII ℒX g f')
    (hx' : x' ∈ approxBranchII ℒX g f') :
    edist x x' ≤ edist (f' x) (f' x') + (edistPlus g + 2 * ENNReal.ofReal εX) ∧
    edist (f' x) (f' x') ≤ edist x x' + (edistMinus g + 2 * ENNReal.ofReal εX) := by
  have hx0 := edist_approxBijection_branchII_mem hℒX hx
  have hx'0 := edist_approxBijection_branchII_mem hℒX hx'
  refine ⟨?_, ?_⟩
  · calc
      edist x x'
        ≤ edist x (g (f' x)) + edist (g (f' x)) (g (f' x')) + edist (g (f' x')) x' :=
          edist_triangle4 _ _ _ _
      _ ≤ ENNReal.ofReal εX + (edist (f' x) (f' x') + edistPlus g) + ENNReal.ofReal εX := by
          rw [edist_comm (g (f' x')) x']
          gcongr
          exact edist_map_le_edist_add_edistPlus g (f' x) (f' x')
      _ = edist (f' x) (f' x') + (edistPlus g + 2 * ENNReal.ofReal εX) := by
          rw [two_mul]; ac_rfl
  · calc
      edist (f' x) (f' x')
        ≤ edist (g (f' x)) (g (f' x')) + edistMinus g :=
          edist_le_edist_map_add_edistMinus g (f' x) (f' x')
      _ ≤ (edist (g (f' x)) x + edist x x' + edist x' (g (f' x'))) + edistMinus g := by
          gcongr; exact edist_triangle4 _ _ _ _
      _ ≤ (ENNReal.ofReal εX + edist x x' + ENNReal.ofReal εX) + edistMinus g := by
          rw [edist_comm (g (f' x)) x]
          gcongr
      _ = edist x x' + (edistMinus g + 2 * ENNReal.ofReal εX) := by
          rw [two_mul]; ac_rfl

private lemma edist_approxBijection_branchI_branchII {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ℒX : Set (Set X)} {ℒY : Set (Set Y)} {εX εY : ℝ}
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX)
    (hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal εY)
    {f : X → Y} {g : Y → X} {f' : X → Y} {x x' : X}
    (hx : x ∈ approxBranchI ℒY f f')
    (hx' : x' ∈ approxBranchII ℒX g f') :
    edist x x' ≤ edist (f' x) (f' x') +
      (ecodistMinus f g + ENNReal.ofReal εX + ENNReal.ofReal εY) ∧
    edist (f' x) (f' x') ≤ edist x x' +
      (ecodistPlus f g + ENNReal.ofReal εX + ENNReal.ofReal εY) := by
  have hx0 := edist_map_approxBijection_le_of_branchI hℒY hx
  have hx'0 := edist_approxBijection_branchII_mem hℒX hx'
  refine ⟨?_, ?_⟩
  · calc
      edist x x' ≤ edist x (g (f' x')) + edist (g (f' x')) x' := edist_triangle _ _ _
      _ ≤ (edist (f x) (f' x') + ecodistMinus f g) + ENNReal.ofReal εX := by
          rw [edist_comm (g (f' x')) x']
          gcongr
          exact edist_le_edist_map_add_ecodistMinus f g x (f' x')
      _ ≤ (edist (f x) (f' x) + edist (f' x) (f' x') + ecodistMinus f g) + ENNReal.ofReal εX := by
          gcongr; exact edist_triangle _ _ _
      _ ≤ (ENNReal.ofReal εY + edist (f' x) (f' x') + ecodistMinus f g) + ENNReal.ofReal εX := by
          gcongr
      _ = edist (f' x) (f' x') +
            (ecodistMinus f g + ENNReal.ofReal εX + ENNReal.ofReal εY) := by
          ac_rfl
  · calc
      edist (f' x) (f' x') ≤ edist (f' x) (f x) + edist (f x) (f' x') := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal εY + (edist x (g (f' x')) + ecodistPlus f g) := by
          rw [edist_comm (f' x) (f x)]
          gcongr
          exact edist_map_le_edist_add_ecodistPlus f g x (f' x')
      _ ≤ ENNReal.ofReal εY + ((edist x x' + edist x' (g (f' x'))) + ecodistPlus f g) := by
          gcongr; exact edist_triangle _ _ _
      _ ≤ ENNReal.ofReal εY + ((edist x x' + ENNReal.ofReal εX) + ecodistPlus f g) := by
          gcongr
      _ = edist x x' + (ecodistPlus f g + ENNReal.ofReal εX + ENNReal.ofReal εY) := by
          ac_rfl

/-- Branch-pair and global metric bounds for any cover-preserving approximation $f' : X \to Y$ of
$(f, g)$ relative to covers of extended diameters at most $\mathrm{ofReal}(\varepsilon_X)$ and
$\mathrm{ofReal}(\varepsilon_Y)$. -/
theorem edist_approxBijection_bounds {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ℒX : Set (Set X)} {ℒY : Set (Set Y)} {εX εY : ℝ}
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX)
    (hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal εY)
    {f : X → Y} {g : Y → X} {f' : X → Y}
    (hbranch : ∀ x : X,
      x ∈ approxBranchI ℒY f f' ∨ x ∈ approxBranchII ℒX g f') :
    (∀ x x' : X, x ∈ approxBranchI ℒY f f' → x' ∈ approxBranchI ℒY f f' →
      edist x x' ≤ edist (f' x) (f' x') + (edistMinus f + 2 * ENNReal.ofReal εY) ∧
      edist (f' x) (f' x') ≤ edist x x' + (edistPlus f + 2 * ENNReal.ofReal εY)) ∧
    (∀ x x' : X, x ∈ approxBranchII ℒX g f' → x' ∈ approxBranchII ℒX g f' →
      edist x x' ≤ edist (f' x) (f' x') + (edistPlus g + 2 * ENNReal.ofReal εX) ∧
      edist (f' x) (f' x') ≤ edist x x' + (edistMinus g + 2 * ENNReal.ofReal εX)) ∧
    (∀ x x' : X, x ∈ approxBranchI ℒY f f' → x' ∈ approxBranchII ℒX g f' →
      edist x x' ≤ edist (f' x) (f' x') +
        (ecodistMinus f g + ENNReal.ofReal εX + ENNReal.ofReal εY) ∧
      edist (f' x) (f' x') ≤ edist x x' +
        (ecodistPlus f g + ENNReal.ofReal εX + ENNReal.ofReal εY)) ∧
    (∀ x x' : X,
      edist x x' ≤ edist (f' x) (f' x') +
        (max (edistMinus f) (max (edistPlus g) (ecodistMinus f g)) +
          2 * ENNReal.ofReal (max εX εY)) ∧
      edist (f' x) (f' x') ≤ edist x x' +
        (max (edistPlus f) (max (edistMinus g) (ecodistPlus f g)) +
          2 * ENNReal.ofReal (max εX εY))) := by
  refine ⟨fun x x' hx hx' ↦ edist_approxBijection_branchI_branchI hℒY hx hx',
    fun x x' hx hx' ↦ edist_approxBijection_branchII_branchII hℒX hx hx',
    fun x x' hx hx' ↦ edist_approxBijection_branchI_branchII hℒX hℒY hx hx', ?_⟩
  have hεX : ENNReal.ofReal εX ≤ ENNReal.ofReal (max εX εY) :=
    ENNReal.ofReal_le_ofReal (le_max_left εX εY)
  have hεY : ENNReal.ofReal εY ≤ ENNReal.ofReal (max εX εY) :=
    ENNReal.ofReal_le_ofReal (le_max_right εX εY)
  have hεXY : ENNReal.ofReal εX + ENNReal.ofReal εY ≤ 2 * ENNReal.ofReal (max εX εY) := by
    rw [two_mul]
    exact add_le_add hεX hεY
  intro x x'
  rcases hbranch x with hxI | hxII <;> rcases hbranch x' with hx'I | hx'II
  · obtain ⟨h1, h2⟩ := edist_approxBijection_branchI_branchI hℒY hxI hx'I
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · obtain ⟨h1, h2⟩ := edist_approxBijection_branchI_branchII hℒX hℒY hxI hx'II
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [add_assoc (ecodistMinus f g)]
      gcongr
      exact le_max_of_le_right (le_max_right _ _)
    · rw [add_assoc (ecodistPlus f g)]
      gcongr
      exact le_max_of_le_right (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := edist_approxBijection_branchI_branchII hℒX hℒY hx'I hxII
    rw [edist_comm x' x, edist_comm (f' x') (f' x)] at h1 h2
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [add_assoc (ecodistMinus f g)]
      gcongr
      exact le_max_of_le_right (le_max_right _ _)
    · rw [add_assoc (ecodistPlus f g)]
      gcongr
      exact le_max_of_le_right (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := edist_approxBijection_branchII_branchII hℒX hxII hx'II
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> gcongr
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_left _ _)

/-- Half the extended distortion of a cover-preserving approximation $f'$ satisfies
$\frac{1}{2}\mathrm{edis}(f') \le d_{GH}(f, g) +
\mathrm{ofReal}(\max\{\varepsilon_X, \varepsilon_Y\})$. -/
theorem half_emetricDistortion_approxBijection_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ℒX : Set (Set X)} {ℒY : Set (Set Y)} {εX εY : ℝ}
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX)
    (hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal εY)
    {f : X → Y} {g : Y → X} {f' : X → Y}
    (hbranch : ∀ x : X,
      x ∈ approxBranchI ℒY f f' ∨ x ∈ approxBranchII ℒX g f') :
    emetricDistortion f' / 2 ≤ eghDistPair f g + ENNReal.ofReal (max εX εY) := by
  have hbounds := (edist_approxBijection_bounds hℒX hℒY hbranch).2.2.2
  have hdis : emetricDistortion f' ≤
      max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g)) +
        2 * ENNReal.ofReal (max εX εY) := by
    rw [emetricDistortion_le_iff]
    intro x x'
    obtain ⟨h1, h2⟩ := hbounds x x'
    refine max_le (tsub_le_iff_left.mpr (h2.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))))
      (tsub_le_iff_left.mpr (h1.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))))
    · exact max_le ((edistPlus_le_emetricDistortion f).trans (le_max_left _ _))
        (max_le ((edistMinus_le_emetricDistortion g).trans
            (le_max_of_le_right (le_max_right _ _)))
          ((ecodistPlus_le_emetricCodistortion f g).trans
            (le_max_of_le_right (le_max_left _ _))))
    · exact max_le ((edistMinus_le_emetricDistortion f).trans (le_max_left _ _))
        (max_le ((edistPlus_le_emetricDistortion g).trans
            (le_max_of_le_right (le_max_right _ _)))
          ((ecodistMinus_le_emetricCodistortion f g).trans
            (le_max_of_le_right (le_max_left _ _))))
  calc
    emetricDistortion f' / 2
      ≤ (max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g)) +
          2 * ENNReal.ofReal (max εX εY)) / 2 := ENNReal.div_le_div_right hdis 2
    _ = eghDistPair f g + (2 * ENNReal.ofReal (max εX εY)) / 2 := by
        rw [ENNReal.add_div, eghDistPair_def]
    _ = eghDistPair f g + ENNReal.ofReal (max εX εY) := by
        rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]

/-- Existence of a cover-preserving bijection $f' : X \simeq Y$ approximating $(f, g)$ with
$\frac{1}{2}\mathrm{edis}(f') \le d_{GH}(f, g) +
\mathrm{ofReal}(\max\{\varepsilon_X, \varepsilon_Y\})$. -/
theorem exists_equiv_emetricDistortion_le_of_cover {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (ℒX : Set (Set X)) (ℒY : Set (Set Y)) {εX εY : ℝ}
    (hcovX : ⋃₀ ℒX = Set.univ) (hcovY : ⋃₀ ℒY = Set.univ)
    (hcardV : ∀ V ∈ ℒX, #V = #X) (hcardU : ∀ U ∈ ℒY, #U = #Y)
    (hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal εX)
    (hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal εY)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y) (f : X → Y) (g : Y → X) :
    ∃ f' : X ≃ Y,
      (∀ x : X,
        x ∈ approxBranchI ℒY f f' ∨ x ∈ approxBranchII ℒX g f') ∧
      emetricDistortion (f' : X → Y) / 2 ≤ eghDistPair f g + ENNReal.ofReal (max εX εY) := by
  obtain ⟨f', hf'⟩ :=
    exists_bijection_mem_cover_lift ℒX ℒY hcovX hcovY hcardV hcardU hcardXY f g
  exact ⟨f', hf', half_emetricDistortion_approxBijection_le hℒX hℒY hf'⟩

/-- Existence of an open-ball cover-preserving bijection $f' : X \simeq Y$ approximating $(f, g)$
between cardinality-homogeneous pseudoemetric spaces of equal cardinality, using open balls of
radius $\mathrm{ofReal}(\varepsilon / 2)$, with
$\frac{1}{2}\mathrm{edis}(f') \le d_{GH}(f, g) + \mathrm{ofReal}(\varepsilon)$. -/
theorem exists_equiv_emetricDistortion_le_of_eball_cover {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y)
    {ε : ℝ} (hε : 0 < ε) (f : X → Y) (g : Y → X) :
    let r : ℝ := ε / 2
    let ℒX : Set (Set X) := Set.range fun x : X ↦ eball x (ENNReal.ofReal r)
    let ℒY : Set (Set Y) := Set.range fun y : Y ↦ eball y (ENNReal.ofReal r)
    ∃ f' : X ≃ Y,
      (∀ x : X,
        x ∈ approxBranchI ℒY f f' ∨ x ∈ approxBranchII ℒX g f') ∧
      emetricDistortion (f' : X → Y) / 2 ≤ eghDistPair f g + ENNReal.ofReal ε := by
  intro r ℒX ℒY
  have hr : 0 < r := half_pos hε
  have hr_enn : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hcovX : ⋃₀ ℒX = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_sUnion.mpr ⟨eball x (ENNReal.ofReal r), ⟨x, rfl⟩, mem_eball_self hr_enn⟩
  have hcovY : ⋃₀ ℒY = Set.univ := Set.eq_univ_of_forall fun y ↦
    Set.mem_sUnion.mpr ⟨eball y (ENNReal.ofReal r), ⟨y, rfl⟩, mem_eball_self hr_enn⟩
  have hcardV : ∀ V ∈ ℒX, #V = #X := by
    rintro V ⟨x, rfl⟩
    exact hX.mk_eball_eq x hr_enn
  have hcardU : ∀ U ∈ ℒY, #U = #Y := by
    rintro U ⟨y, rfl⟩
    exact hY.mk_eball_eq y hr_enn
  have hdiam_eq : 2 * ENNReal.ofReal r = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp only [r]
    ring
  have hℒX : ∀ V ∈ ℒX, ediam V ≤ ENNReal.ofReal ε := by
    rintro V ⟨x, rfl⟩
    exact ediam_eball_le.trans hdiam_eq.le
  have hℒY : ∀ U ∈ ℒY, ediam U ≤ ENNReal.ofReal ε := by
    rintro U ⟨y, rfl⟩
    exact ediam_eball_le.trans hdiam_eq.le
  simpa only [max_self] using
    exists_equiv_emetricDistortion_le_of_cover ℒX ℒY hcovX hcovY hcardV hcardU hℒX hℒY hcardXY f g

private lemma eghDistInv_le_eghDist_of_isCardinalityHomogeneous {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y) :
    eghDistInv X Y ≤ eghDist X Y := by
  rw [eghDist_eq_iInf]
  refine le_iInf₂ fun f g ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨f', -, hf'⟩ := exists_equiv_emetricDistortion_le_of_eball_cover
    hX hY hcardXY (NNReal.coe_pos.mpr hε) f g
  have hinv_le : eghDistInv X Y ≤ emetricDistortion (f' : X → Y) / 2 := by
    rw [eghDistInv_eq_half_iInf_equiv, ENNReal.iInf_div_of_ne two_ne_zero ENNReal.ofNat_ne_top]
    exact iInf_le (fun e : X ≃ Y ↦ emetricDistortion (e : X → Y) / 2) f'
  refine hinv_le.trans (hf'.trans ?_)
  simp

/-- Equicardinal Gromov–Hausdorff chain for cardinality-homogeneous pseudoemetric spaces
(cross-universe version): $d_{GH} = d_{GH}^{\mathrm{in}} = d_{GH}^{\mathrm{sur}} =
d_{GH}^{\mathrm{bi}} = d_{GH}^i = \frac{1}{2}\inf_{f : X \simeq Y} \mathrm{edis}(f)$. -/
theorem eghDist_eq_chain_of_isCardinalityHomogeneous_lift {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y) :
    eghDist X Y = eghDistIn X Y ∧
    eghDistIn X Y = eghDistSurj X Y ∧
    eghDistSurj X Y = eghDistBij X Y ∧
    eghDistBij X Y = eghDistInv X Y ∧
    eghDistInv X Y = (⨅ f : X ≃ Y, emetricDistortion (f : X → Y)) / 2 := by
  have hinv_le : eghDistInv X Y ≤ eghDist X Y :=
    eghDistInv_le_eghDist_of_isCardinalityHomogeneous hX hY hcardXY
  have h_in : eghDist X Y = eghDistIn X Y :=
    le_antisymm (eghDist_le_eghDistIn X Y)
      ((eghDistIn_le_eghDistBij X Y).trans ((eghDistBij_le_eghDistInv X Y).trans hinv_le))
  have h_bij : eghDistBij X Y = eghDistInv X Y :=
    (eghDistBij_eq_emghDistBij X Y).trans (emghDistBij_eq_eghDistInv X Y)
  have h_sur : eghDist X Y = eghDistSurj X Y :=
    le_antisymm (eghDist_le_eghDistSurj X Y)
      ((eghDistSurj_le_eghDistBij X Y).trans ((eghDistBij_le_eghDistInv X Y).trans hinv_le))
  have h_in_eq_bij : eghDistIn X Y = eghDistBij X Y :=
    le_antisymm (eghDistIn_le_eghDistBij X Y)
      (h_bij.le.trans (hinv_le.trans (eghDist_le_eghDistIn X Y)))
  have h_sur_eq_bij : eghDistSurj X Y = eghDistBij X Y :=
    le_antisymm (eghDistSurj_le_eghDistBij X Y)
      (h_bij.le.trans (hinv_le.trans (eghDist_le_eghDistSurj X Y)))
  exact ⟨h_in, h_in.symm.trans h_sur, h_sur_eq_bij, h_bij, eghDistInv_eq_half_iInf_equiv X Y⟩

/-- Equicardinal Gromov–Hausdorff chain for cardinality-homogeneous pseudoemetric spaces
(same-universe version): $d_{GH} = d_{GH}^{\mathrm{in}} = d_{GH}^{\mathrm{sur}} =
d_{GH}^{\mathrm{bi}} = d_{GH}^i = \frac{1}{2}\inf_{f : X \simeq Y} \mathrm{edis}(f)$. -/
theorem eghDist_eq_chain_of_isCardinalityHomogeneous {X Y : Type u}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (hX : TopologicalSpace.IsCardinalityHomogeneous X)
    (hY : TopologicalSpace.IsCardinalityHomogeneous Y)
    (hcardXY : #X = #Y) :
    eghDist X Y = eghDistIn X Y ∧
    eghDistIn X Y = eghDistSurj X Y ∧
    eghDistSurj X Y = eghDistBij X Y ∧
    eghDistBij X Y = eghDistInv X Y ∧
    eghDistInv X Y = (⨅ f : X ≃ Y, emetricDistortion (f : X → Y)) / 2 :=
  eghDist_eq_chain_of_isCardinalityHomogeneous_lift hX hY (by rw [hcardXY])

/-- Non-degenerate witness for Theorem `\ref{cor:dis}`: the distinct open intervals $(0, 1)$ and
$(0, 2)$ in $\mathbb{R}$ are cardinality homogeneous of equal cardinality and realize the full
equicardinal Gromov–Hausdorff chain. -/
theorem eghDist_eq_chain_Ioo_witness :
    TopologicalSpace.IsCardinalityHomogeneous (Set.Ioo (0 : ℝ) 1) ∧
    TopologicalSpace.IsCardinalityHomogeneous (Set.Ioo (0 : ℝ) 2) ∧
    #(Set.Ioo (0 : ℝ) 1) = #(Set.Ioo (0 : ℝ) 2) ∧
    (eghDist (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) =
        eghDistIn (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) ∧
      eghDistIn (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) =
        eghDistSurj (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) ∧
      eghDistSurj (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) =
        eghDistBij (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) ∧
      eghDistBij (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) =
        eghDistInv (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) ∧
      eghDistInv (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 2) =
        (⨅ f : Set.Ioo (0 : ℝ) 1 ≃ Set.Ioo (0 : ℝ) 2,
          emetricDistortion (f : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 2)) / 2) := by
  have h1 : TopologicalSpace.IsCardinalityHomogeneous (Set.Ioo (0 : ℝ) 1) :=
    TopologicalSpace.isCardinalityHomogeneous_real.of_isOpen isOpen_Ioo
  have h2 : TopologicalSpace.IsCardinalityHomogeneous (Set.Ioo (0 : ℝ) 2) :=
    TopologicalSpace.isCardinalityHomogeneous_real.of_isOpen isOpen_Ioo
  have hcard : #(Set.Ioo (0 : ℝ) 1) = #(Set.Ioo (0 : ℝ) 2) := by
    rw [Cardinal.mk_Ioo_real (by norm_num), Cardinal.mk_Ioo_real (by norm_num)]
  exact ⟨h1, h2, hcard, eghDist_eq_chain_of_isCardinalityHomogeneous h1 h2 hcard⟩

end BijectionDistortion

end Papers.arxiv_2512_22776
