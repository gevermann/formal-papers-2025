module

public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# One-Sided Distortions, Codistortions, Graphs, and Pair Distances

This module formalizes one-sided distortions and codistortions, relational distortions and
codistortions, graph and converse-graph correspondences, and pair Gromov–Hausdorff distances from
Section 2 and Section 4 of Bogatyĭ–Reznichenko–Tuzhilin,
*Surjective Mappings in the Hyers–Ulam Theorem and the Gromov–Hausdorff Distance*
(`arXiv:2512.22776`, `ghm-10english.tex`, staged `2025-12-28`).

We work natively in `[0, ∞]` (`ℝ≥0∞`) over arbitrary `PseudoEMetricSpace` carriers (allowing
infinite distances as in the source paper and avoiding finite-truncation junk values) and bridge
to `PaperLib.Topology.MetricSpace.Correspondence` on `PseudoMetricSpace` carriers under
standard Lean axioms.

## Main declarations

- **One-sided distortions and codistortions (Section 4, `(eq:d2)`–`(eq:d4)`)**:
  `Papers.arxiv_2512_22776.edistMinus`, `Papers.arxiv_2512_22776.edistPlus`,
  `Papers.arxiv_2512_22776.ecodistMinus`, `Papers.arxiv_2512_22776.ecodistPlus`,
  `Papers.arxiv_2512_22776.emetricDistortion`,
  `Papers.arxiv_2512_22776.emetricCodistortion`, distance bounds, and swap laws.
- **Relational distortion and codistortion (Section 2)**:
  `Papers.arxiv_2512_22776.eRelEDistortion`,
  `Papers.arxiv_2512_22776.eRelECodistortion`, monotonicity, inversion invariance,
  composition subadditivity, and symmetry.
- **Correspondence bridges**:
  `Papers.arxiv_2512_22776.emetricDistortion_eq_mapEDistortion`,
  `Papers.arxiv_2512_22776.emetricCodistortion_eq_pairECodistortion`,
  `Papers.arxiv_2512_22776.eRelEDistortion_eq_edistortion`.
- **Graphs, converse graphs, and pair Gromov–Hausdorff distances (Sections 2 & 4)**:
  `Papers.arxiv_2512_22776.graphSet`, `Papers.arxiv_2512_22776.invGraphSet`,
  `Papers.arxiv_2512_22776.isCorrespondence_graphSet_union_invGraphSet`,
  `Papers.arxiv_2512_22776.isCorrespondence_iff_exists_graphs`,
  `Papers.arxiv_2512_22776.eRelEDistortion_graphSet`,
  `Papers.arxiv_2512_22776.eRelEDistortion_invGraphSet`,
  `Papers.arxiv_2512_22776.eRelECodistortion_graphSet_invGraphSet`,
  `Papers.arxiv_2512_22776.eRelEDistortion_union`,
  `Papers.arxiv_2512_22776.eghDistPair`, `Papers.arxiv_2512_22776.emghDistPair`,
  `Papers.arxiv_2512_22776.emghDistPair_le_eghDistPair`,
  `Papers.arxiv_2512_22776.eghDistPair_eq_half_max_six`, and
  `Papers.arxiv_2512_22776.emghDistPair_eq_half_max_four`.

## Source correspondence

- Section 2 (`ghm-10english.tex`, lines 120–180): `eRelEDistortion`, `eRelECodistortion`,
  `emetricDistortion`, `emetricCodistortion`, `graphSet`, `invGraphSet`,
  `isCorrespondence_iff_exists_graphs`, `eRelEDistortion_graphSet`,
  `eRelEDistortion_invGraphSet`, `eRelECodistortion_graphSet_invGraphSet`,
  `eRelEDistortion_union`, `eghDistPair`.
- Section 4 (`\label{sec:pmcms}`, `ghm-10english.tex`, lines 230–256): `edistMinus`,
  `edistPlus`, `ecodistMinus`, `ecodistPlus`, `(eq:d2)`–`(eq:d4)`
  (`edist_le_edist_map_add_edistMinus`, `edist_map_le_edist_add_edistPlus`,
  `edist_map_le_edist_add_ecodistPlus`, `edist_le_edist_map_add_ecodistMinus`),
  `ecodistPlus_swap`, `ecodistMinus_swap`, `eghDistPair_eq_half_max_six`, `emghDistPair`,
  `emghDistPair_eq_half_max_four`, `emghDistPair_le_eghDistPair`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22776

open Metric
open scoped ENNReal NNReal

section Distortions

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- One-sided contractive distortion
$d_f^- = \sup_{x, x' \in X} (\mathrm{edist}(x, x') - \mathrm{edist}(f(x), f(x')))$. -/
noncomputable def edistMinus (f : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (x' : X), edist x x' - edist (f x) (f x')

theorem edistMinus_def (f : X → Y) :
    edistMinus f = ⨆ (x : X) (x' : X), edist x x' - edist (f x) (f x') := by
  rfl

/-- One-sided expansive distortion
$d_f^+ = \sup_{x, x' \in X} (\mathrm{edist}(f(x), f(x')) - \mathrm{edist}(x, x'))$. -/
noncomputable def edistPlus (f : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (x' : X), edist (f x) (f x') - edist x x'

theorem edistPlus_def (f : X → Y) :
    edistPlus f = ⨆ (x : X) (x' : X), edist (f x) (f x') - edist x x' := by
  rfl

/-- One-sided lower codistortion
$d_{(f, g)}^- = \sup_{x \in X, y \in Y} (\mathrm{edist}(x, g(y)) - \mathrm{edist}(f(x), y))$. -/
noncomputable def ecodistMinus (f : X → Y) (g : Y → X) : ℝ≥0∞ :=
  ⨆ (x : X) (y : Y), edist x (g y) - edist (f x) y

theorem ecodistMinus_def (f : X → Y) (g : Y → X) :
    ecodistMinus f g = ⨆ (x : X) (y : Y), edist x (g y) - edist (f x) y := by
  rfl

/-- One-sided upper codistortion
$d_{(f, g)}^+ = \sup_{x \in X, y \in Y} (\mathrm{edist}(f(x), y) - \mathrm{edist}(x, g(y)))$. -/
noncomputable def ecodistPlus (f : X → Y) (g : Y → X) : ℝ≥0∞ :=
  ⨆ (x : X) (y : Y), edist (f x) y - edist x (g y)

theorem ecodistPlus_def (f : X → Y) (g : Y → X) :
    ecodistPlus f g = ⨆ (x : X) (y : Y), edist (f x) y - edist x (g y) := by
  rfl

theorem edist_sub_edist_map_le_edistMinus (f : X → Y) (x x' : X) :
    edist x x' - edist (f x) (f x') ≤ edistMinus f :=
  le_iSup₂ (f := fun a a' ↦ edist a a' - edist (f a) (f a')) x x'

theorem edistMinus_le_iff {f : X → Y} {c : ℝ≥0∞} :
    edistMinus f ≤ c ↔ ∀ x x' : X, edist x x' - edist (f x) (f x') ≤ c := by
  simp only [edistMinus_def, iSup_le_iff]

/-- Contractive distortion bound in $[0, \infty]$:
$\mathrm{edist}(x, x') \le \mathrm{edist}(f(x), f(x')) + d_f^-$. -/
theorem edist_le_edist_map_add_edistMinus (f : X → Y) (x x' : X) :
    edist x x' ≤ edist (f x) (f x') + edistMinus f :=
  tsub_le_iff_left.mp (edist_sub_edist_map_le_edistMinus f x x')

theorem edist_map_sub_edist_le_edistPlus (f : X → Y) (x x' : X) :
    edist (f x) (f x') - edist x x' ≤ edistPlus f :=
  le_iSup₂ (f := fun a a' ↦ edist (f a) (f a') - edist a a') x x'

theorem edistPlus_le_iff {f : X → Y} {c : ℝ≥0∞} :
    edistPlus f ≤ c ↔ ∀ x x' : X, edist (f x) (f x') - edist x x' ≤ c := by
  simp only [edistPlus_def, iSup_le_iff]

/-- Expansive distortion bound in $[0, \infty]$:
$\mathrm{edist}(f(x), f(x')) \le \mathrm{edist}(x, x') + d_f^+$. -/
theorem edist_map_le_edist_add_edistPlus (f : X → Y) (x x' : X) :
    edist (f x) (f x') ≤ edist x x' + edistPlus f :=
  tsub_le_iff_left.mp (edist_map_sub_edist_le_edistPlus f x x')

theorem edist_sub_edist_map_le_ecodistMinus (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    edist x (g y) - edist (f x) y ≤ ecodistMinus f g :=
  le_iSup₂ (f := fun a b ↦ edist a (g b) - edist (f a) b) x y

theorem ecodistMinus_le_iff {f : X → Y} {g : Y → X} {c : ℝ≥0∞} :
    ecodistMinus f g ≤ c ↔ ∀ x : X, ∀ y : Y, edist x (g y) - edist (f x) y ≤ c := by
  simp only [ecodistMinus_def, iSup_le_iff]

/-- Lower codistortion bound in $[0, \infty]$:
$\mathrm{edist}(x, g(y)) \le \mathrm{edist}(f(x), y) + d_{(f, g)}^-$. -/
theorem edist_le_edist_map_add_ecodistMinus (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    edist x (g y) ≤ edist (f x) y + ecodistMinus f g :=
  tsub_le_iff_left.mp (edist_sub_edist_map_le_ecodistMinus f g x y)

theorem edist_map_sub_edist_le_ecodistPlus (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    edist (f x) y - edist x (g y) ≤ ecodistPlus f g :=
  le_iSup₂ (f := fun a b ↦ edist (f a) b - edist a (g b)) x y

theorem ecodistPlus_le_iff {f : X → Y} {g : Y → X} {c : ℝ≥0∞} :
    ecodistPlus f g ≤ c ↔ ∀ x : X, ∀ y : Y, edist (f x) y - edist x (g y) ≤ c := by
  simp only [ecodistPlus_def, iSup_le_iff]

/-- Upper codistortion bound in $[0, \infty]$:
$\mathrm{edist}(f(x), y) \le \mathrm{edist}(x, g(y)) + d_{(f, g)}^+$. -/
theorem edist_map_le_edist_add_ecodistPlus (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    edist (f x) y ≤ edist x (g y) + ecodistPlus f g :=
  tsub_le_iff_left.mp (edist_map_sub_edist_le_ecodistPlus f g x y)

/-- Swapping $(g, f)$ exchanges upper and lower one-sided codistortions:
$d_{(g, f)}^+ = d_{(f, g)}^-$. -/
theorem ecodistPlus_swap (f : X → Y) (g : Y → X) :
    ecodistPlus g f = ecodistMinus f g := by
  rw [ecodistPlus_def, ecodistMinus_def, iSup_comm]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ ?_
  rw [edist_comm (g y) x, edist_comm y (f x)]

/-- Swapping $(g, f)$ exchanges lower and upper one-sided codistortions:
$d_{(g, f)}^- = d_{(f, g)}^+$. -/
theorem ecodistMinus_swap (f : X → Y) (g : Y → X) :
    ecodistMinus g f = ecodistPlus f g :=
  (ecodistPlus_swap g f).symm

/-- Extended metric distortion $\mathrm{edis}(f) = \max(d_f^+, d_f^-) \in [0, \infty]$. -/
noncomputable def emetricDistortion (f : X → Y) : ℝ≥0∞ :=
  max (edistPlus f) (edistMinus f)

theorem emetricDistortion_def (f : X → Y) :
    emetricDistortion f = max (edistPlus f) (edistMinus f) := by
  rfl

theorem edistPlus_le_emetricDistortion (f : X → Y) : edistPlus f ≤ emetricDistortion f :=
  le_max_left _ _

theorem edistMinus_le_emetricDistortion (f : X → Y) : edistMinus f ≤ emetricDistortion f :=
  le_max_right _ _

/-- Supremum formula for `Papers.arxiv_2512_22776.emetricDistortion`. -/
theorem emetricDistortion_eq_iSup (f : X → Y) :
    emetricDistortion f =
      ⨆ (x : X) (x' : X), max (edist (f x) (f x') - edist x x')
        (edist x x' - edist (f x) (f x')) := by
  refine le_antisymm ?_ (iSup₂_le fun x x' ↦ max_le
    ((edist_map_sub_edist_le_edistPlus f x x').trans (edistPlus_le_emetricDistortion f))
    ((edist_sub_edist_map_le_edistMinus f x x').trans (edistMinus_le_emetricDistortion f)))
  rw [emetricDistortion_def, max_le_iff]
  exact ⟨edistPlus_le_iff.mpr (iSup₂_le_iff.mp (iSup₂_mono fun _ _ ↦ le_max_left _ _)),
    edistMinus_le_iff.mpr (iSup₂_le_iff.mp (iSup₂_mono fun _ _ ↦ le_max_right _ _))⟩

theorem emetricDistortion_le_iff {f : X → Y} {c : ℝ≥0∞} :
    emetricDistortion f ≤ c ↔
      ∀ x x' : X, max (edist (f x) (f x') - edist x x') (edist x x' - edist (f x) (f x')) ≤ c := by
  rw [emetricDistortion_eq_iSup, iSup₂_le_iff]

end Distortions

@[simp]
theorem emetricDistortion_id (X : Type*) [PseudoEMetricSpace X] :
    emetricDistortion (id : X → X) = 0 := by
  rw [← nonpos_iff_eq_zero, emetricDistortion_le_iff]
  intro x x'; simp

section Distortions

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Extended metric codistortion
$\mathrm{ecodis}(f, g) = \max(d_{(f, g)}^+, d_{(f, g)}^-) \in [0, \infty]$. -/
noncomputable def emetricCodistortion (f : X → Y) (g : Y → X) : ℝ≥0∞ :=
  max (ecodistPlus f g) (ecodistMinus f g)

theorem emetricCodistortion_def (f : X → Y) (g : Y → X) :
    emetricCodistortion f g = max (ecodistPlus f g) (ecodistMinus f g) := by
  rfl

theorem ecodistPlus_le_emetricCodistortion (f : X → Y) (g : Y → X) :
    ecodistPlus f g ≤ emetricCodistortion f g := le_max_left _ _

theorem ecodistMinus_le_emetricCodistortion (f : X → Y) (g : Y → X) :
    ecodistMinus f g ≤ emetricCodistortion f g := le_max_right _ _

/-- Supremum formula for `Papers.arxiv_2512_22776.emetricCodistortion`. -/
theorem emetricCodistortion_eq_iSup (f : X → Y) (g : Y → X) :
    emetricCodistortion f g =
      ⨆ (x : X) (y : Y), max (edist (f x) y - edist x (g y)) (edist x (g y) - edist (f x) y) := by
  refine le_antisymm ?_ (iSup₂_le fun x y ↦ max_le
    ((edist_map_sub_edist_le_ecodistPlus f g x y).trans (ecodistPlus_le_emetricCodistortion f g))
    ((edist_sub_edist_map_le_ecodistMinus f g x y).trans
      (ecodistMinus_le_emetricCodistortion f g)))
  rw [emetricCodistortion_def, max_le_iff]
  exact ⟨ecodistPlus_le_iff.mpr (iSup₂_le_iff.mp (iSup₂_mono fun _ _ ↦ le_max_left _ _)),
    ecodistMinus_le_iff.mpr (iSup₂_le_iff.mp (iSup₂_mono fun _ _ ↦ le_max_right _ _))⟩

theorem emetricCodistortion_le_iff {f : X → Y} {g : Y → X} {c : ℝ≥0∞} :
    emetricCodistortion f g ≤ c ↔
      ∀ x : X, ∀ y : Y,
        max (edist (f x) y - edist x (g y)) (edist x (g y) - edist (f x) y) ≤ c := by
  rw [emetricCodistortion_eq_iSup, iSup₂_le_iff]

/-- Symmetry of `Papers.arxiv_2512_22776.emetricCodistortion` under swapping
$(f, g) \leftrightarrow (g, f)$. -/
theorem emetricCodistortion_comm (f : X → Y) (g : Y → X) :
    emetricCodistortion g f = emetricCodistortion f g := by
  rw [emetricCodistortion_def, emetricCodistortion_def, ecodistPlus_swap g f,
    ecodistMinus_swap g f, max_comm]

/-- Relational extended distortion $\mathrm{edis}(R) \in [0, \infty]$ of a binary relation
$R \subseteq X \times Y$. -/
noncomputable def eRelEDistortion (R : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ p ∈ R, ⨆ q ∈ R, max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1)

theorem eRelEDistortion_def (R : Set (X × Y)) :
    eRelEDistortion R =
      ⨆ p ∈ R, ⨆ q ∈ R, max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1) := by
  rfl

@[simp]
theorem eRelEDistortion_empty : eRelEDistortion (∅ : Set (X × Y)) = 0 := by
  simp [eRelEDistortion_def]

theorem le_eRelEDistortion {R : Set (X × Y)} {p q : X × Y} (hp : p ∈ R) (hq : q ∈ R) :
    max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1) ≤ eRelEDistortion R :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)

theorem eRelEDistortion_le_iff {R : Set (X × Y)} {c : ℝ≥0∞} :
    eRelEDistortion R ≤ c ↔
      ∀ p ∈ R, ∀ q ∈ R,
        max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1) ≤ c := by
  simp only [eRelEDistortion_def, iSup_le_iff]

/-- Relational extended distortion is monotone under set inclusion. -/
theorem eRelEDistortion_mono {R₁ R₂ : Set (X × Y)} (h : R₁ ⊆ R₂) :
    eRelEDistortion R₁ ≤ eRelEDistortion R₂ :=
  eRelEDistortion_le_iff.mpr fun _ hp _ hq ↦ le_eRelEDistortion (h hp) (h hq)

private lemma eRelEDistortion_inv_le (R : Set (X × Y)) :
    eRelEDistortion (SetRel.inv R) ≤ eRelEDistortion R := by
  rw [eRelEDistortion_le_iff]
  rintro ⟨y, x⟩ hp ⟨y', x'⟩ hq
  rw [max_comm]
  exact le_eRelEDistortion (p := (x, y)) (q := (x', y')) hp hq

@[simp]
theorem eRelEDistortion_inv (R : Set (X × Y)) :
    eRelEDistortion (SetRel.inv R) = eRelEDistortion R :=
  le_antisymm (eRelEDistortion_inv_le R)
    (by simpa only [SetRel.inv_inv] using eRelEDistortion_inv_le (SetRel.inv R))

/-- Subadditivity of `Papers.arxiv_2512_22776.eRelEDistortion` under relational composition. -/
theorem eRelEDistortion_comp_le {Z : Type*} [PseudoEMetricSpace Z]
    (R : Set (X × Y)) (S : Set (Y × Z)) :
    eRelEDistortion (SetRel.comp R S) ≤ eRelEDistortion R + eRelEDistortion S := by
  rw [eRelEDistortion_le_iff]
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩ ⟨x', z'⟩ ⟨y', hxy', hyz'⟩
  have hR := max_le_iff.mp (le_eRelEDistortion hxy hxy')
  have hS := max_le_iff.mp (le_eRelEDistortion hyz hyz')
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · calc
      edist x x' ≤ edist y y' + eRelEDistortion R := tsub_le_iff_left.mp hR.1
      _ ≤ (edist z z' + eRelEDistortion S) + eRelEDistortion R := by
        gcongr; exact tsub_le_iff_left.mp hS.1
      _ = edist z z' + (eRelEDistortion R + eRelEDistortion S) := by ac_rfl
  · calc
      edist z z' ≤ edist y y' + eRelEDistortion S := tsub_le_iff_left.mp hS.2
      _ ≤ (edist x x' + eRelEDistortion R) + eRelEDistortion S := by
        gcongr; exact tsub_le_iff_left.mp hR.2
      _ = edist x x' + (eRelEDistortion R + eRelEDistortion S) := by ac_rfl

/-- Relational extended codistortion $\mathrm{ecodis}(R, R') \in [0, \infty]$. -/
noncomputable def eRelECodistortion (R R' : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ p ∈ R, ⨆ q ∈ R', max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1)

theorem eRelECodistortion_def (R R' : Set (X × Y)) :
    eRelECodistortion R R' =
      ⨆ p ∈ R, ⨆ q ∈ R', max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1) := by
  rfl

@[simp]
theorem eRelECodistortion_empty_left (R' : Set (X × Y)) :
    eRelECodistortion (∅ : Set (X × Y)) R' = 0 := by simp [eRelECodistortion_def]

@[simp]
theorem eRelECodistortion_empty_right (R : Set (X × Y)) :
    eRelECodistortion R (∅ : Set (X × Y)) = 0 := by simp [eRelECodistortion_def]

theorem le_eRelECodistortion {R R' : Set (X × Y)} {p q : X × Y} (hp : p ∈ R) (hq : q ∈ R') :
    max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1) ≤ eRelECodistortion R R' :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)

theorem eRelECodistortion_le_iff {R R' : Set (X × Y)} {c : ℝ≥0∞} :
    eRelECodistortion R R' ≤ c ↔
      ∀ p ∈ R, ∀ q ∈ R',
        max (edist p.1 q.1 - edist p.2 q.2) (edist p.2 q.2 - edist p.1 q.1) ≤ c := by
  simp only [eRelECodistortion_def, iSup_le_iff]

/-- Relational extended codistortion is monotone in both arguments under set inclusion. -/
theorem eRelECodistortion_mono {R₁ R₂ R₁' R₂' : Set (X × Y)} (h₁ : R₁ ⊆ R₂) (h₂ : R₁' ⊆ R₂') :
    eRelECodistortion R₁ R₁' ≤ eRelECodistortion R₂ R₂' :=
  eRelECodistortion_le_iff.mpr fun _ hp _ hq ↦ le_eRelECodistortion (h₁ hp) (h₂ hq)

private lemma eRelECodistortion_comm_le (R R' : Set (X × Y)) :
    eRelECodistortion R' R ≤ eRelECodistortion R R' := by
  rw [eRelECodistortion_le_iff]
  intro q hq p hp
  rw [edist_comm q.1 p.1, edist_comm q.2 p.2]
  exact le_eRelECodistortion hp hq

/-- Symmetry of relational extended codistortion:
$\mathrm{ecodis}(R', R) = \mathrm{ecodis}(R, R')$. -/
theorem eRelECodistortion_comm (R R' : Set (X × Y)) :
    eRelECodistortion R' R = eRelECodistortion R R' :=
  le_antisymm (eRelECodistortion_comm_le R R') (eRelECodistortion_comm_le R' R)

end Distortions

section CorrespondenceBridge

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma edist_dist_eq_max_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    edist a b =
      max (ENNReal.ofReal b - ENNReal.ofReal a) (ENNReal.ofReal a - ENNReal.ofReal b) := by
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_sub _ ha, ← ENNReal.ofReal_sub _ hb,
    ← ENNReal.ofReal_max, max_comm, ← neg_sub a b, ← abs_eq_max_neg]

/-- On pseudometric spaces, `Papers.arxiv_2512_22776.emetricDistortion` coincides with
`Metric.mapEDistortion`. -/
theorem emetricDistortion_eq_mapEDistortion (f : X → Y) :
    emetricDistortion f = mapEDistortion f := by
  refine le_antisymm ?_ ?_
  · rw [emetricDistortion_le_iff]
    intro x x'
    have h := edist_dist_le_mapEDistortion f x x'
    rwa [edist_dist_eq_max_sub dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist] at h
  · rw [mapEDistortion_le_iff]
    intro x x'
    rw [edist_dist_eq_max_sub dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    exact (le_iSup₂ (f := fun a a' ↦
      max (edist (f a) (f a') - edist a a') (edist a a' - edist (f a) (f a'))) x x').trans
      (emetricDistortion_eq_iSup f).ge

/-- On pseudometric spaces, `Papers.arxiv_2512_22776.emetricCodistortion` coincides with
`Metric.pairECodistortion`. -/
theorem emetricCodistortion_eq_pairECodistortion (f : X → Y) (g : Y → X) :
    emetricCodistortion f g = pairECodistortion f g := by
  refine le_antisymm ?_ ?_
  · rw [emetricCodistortion_le_iff]
    intro x y
    have h := edist_dist_le_pairECodistortion f g x y
    rwa [edist_dist_eq_max_sub dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist] at h
  · rw [pairECodistortion_le_iff]
    intro x y
    rw [edist_dist_eq_max_sub dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist]
    exact (le_iSup₂ (f := fun a b ↦
      max (edist (f a) b - edist a (g b)) (edist a (g b) - edist (f a) b)) x y).trans
      (emetricCodistortion_eq_iSup f g).ge

/-- On pseudometric spaces, `Papers.arxiv_2512_22776.eRelEDistortion` coincides with
`Metric.edistortion`. -/
theorem eRelEDistortion_eq_edistortion (R : Set (X × Y)) :
    eRelEDistortion R = edistortion R := by
  refine le_antisymm ?_ ?_
  · rw [eRelEDistortion_le_iff]
    intro p hp q hq
    have h := edist_dist_le_edistortion hp hq
    rw [edist_dist_eq_max_sub dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist, max_comm] at h
    exact h
  · rw [edistortion_le_iff]
    intro p hp q hq
    rw [edist_dist_eq_max_sub dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist, max_comm]
    exact le_eRelEDistortion hp hq

end CorrespondenceBridge

section GraphsAndPairs

/-- The graph $\mathrm{Gr}(f) = \{(x, f(x)) : x \in X\} \subseteq X \times Y$ of $f : X \to Y$. -/
def graphSet {X Y : Type*} (f : X → Y) : Set (X × Y) :=
  {(x, f x) | x : X}

theorem graphSet_def {X Y : Type*} (f : X → Y) : graphSet f = {(x, f x) | x : X} := by
  rfl

@[simp, grind =]
theorem mem_graphSet_iff {X Y : Type*} {f : X → Y} {p : X × Y} :
    p ∈ graphSet f ↔ p.2 = f p.1 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩

/-- The converse graph $\mathrm{Gr}^{-1}(g) = \{(g(y), y) : y \in Y\} \subseteq X \times Y$. -/
def invGraphSet {X Y : Type*} (g : Y → X) : Set (X × Y) :=
  {(g y, y) | y : Y}

theorem invGraphSet_def {X Y : Type*} (g : Y → X) : invGraphSet g = {(g y, y) | y : Y} := by
  rfl

@[simp, grind =]
theorem mem_invGraphSet_iff {X Y : Type*} {g : Y → X} {p : X × Y} :
    p ∈ invGraphSet g ↔ p.1 = g p.2 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hp ↦ ⟨p.2, Prod.ext hp.symm rfl⟩⟩

/-- For any maps $f : X \to Y$ and $g : Y \to X$, $\mathrm{Gr}(f) \cup \mathrm{Gr}^{-1}(g)$ is a
correspondence between $X$ and $Y$. -/
theorem isCorrespondence_graphSet_union_invGraphSet {X Y : Type*} (f : X → Y) (g : Y → X) :
    IsCorrespondence (graphSet f ∪ invGraphSet g) :=
  ⟨fun x ↦ ⟨f x, Or.inl (mem_graphSet_iff.mpr rfl)⟩,
   fun y ↦ ⟨g y, Or.inr (mem_invGraphSet_iff.mpr rfl)⟩⟩

/-- A relation $R \subseteq X \times Y$ is a correspondence if and only if it contains
$\mathrm{Gr}(f) \cup \mathrm{Gr}^{-1}(g)$ for some maps $f : X \to Y$ and $g : Y \to X$. -/
theorem isCorrespondence_iff_exists_graphs {X Y : Type*} {R : Set (X × Y)} :
    IsCorrespondence R ↔ ∃ f : X → Y, ∃ g : Y → X, graphSet f ∪ invGraphSet g ⊆ R := by
  classical
  constructor
  · intro hR
    refine ⟨fun x ↦ (hR.exists_right x).choose, fun y ↦ (hR.exists_left y).choose, ?_⟩
    rintro ⟨x, y⟩ (h | h)
    · rw [mem_graphSet_iff] at h; dsimp only at h; rw [h]; exact (hR.exists_right x).choose_spec
    · rw [mem_invGraphSet_iff] at h; dsimp only at h; rw [h]; exact (hR.exists_left y).choose_spec
  · rintro ⟨f, g, hsub⟩
    exact ⟨fun x ↦ ⟨f x, hsub (Or.inl (mem_graphSet_iff.mpr rfl))⟩,
      fun y ↦ ⟨g y, hsub (Or.inr (mem_invGraphSet_iff.mpr rfl))⟩⟩

section PseudoEMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The relational distortion of the graph $\mathrm{Gr}(f)$ equals $\mathrm{edis}(f)$. -/
theorem eRelEDistortion_graphSet (f : X → Y) :
    eRelEDistortion (graphSet f) = emetricDistortion f := by
  refine le_antisymm ?_ ?_
  · rw [eRelEDistortion_le_iff]
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
    rw [mem_graphSet_iff] at hp hq; dsimp only at hp hq
    rw [hp, hq, max_comm]
    exact (le_iSup₂ (f := fun a a' ↦
      max (edist (f a) (f a') - edist a a') (edist a a' - edist (f a) (f a'))) x x').trans
      (emetricDistortion_eq_iSup f).ge
  · rw [emetricDistortion_le_iff]
    intro x x'
    rw [max_comm]
    exact le_eRelEDistortion (p := (x, f x)) (q := (x', f x'))
      (mem_graphSet_iff.mpr rfl) (mem_graphSet_iff.mpr rfl)

/-- The relational distortion of the converse graph $\mathrm{Gr}^{-1}(g)$ equals
$\mathrm{edis}(g)$. -/
theorem eRelEDistortion_invGraphSet (g : Y → X) :
    eRelEDistortion (invGraphSet g) = emetricDistortion g := by
  refine le_antisymm ?_ ?_
  · rw [eRelEDistortion_le_iff]
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
    rw [mem_invGraphSet_iff] at hp hq; dsimp only at hp hq
    rw [hp, hq]
    exact (le_iSup₂ (f := fun b b' ↦
      max (edist (g b) (g b') - edist b b') (edist b b' - edist (g b) (g b'))) y y').trans
      (emetricDistortion_eq_iSup g).ge
  · rw [emetricDistortion_le_iff]
    intro y y'
    exact le_eRelEDistortion (p := (g y, y)) (q := (g y', y'))
      (mem_invGraphSet_iff.mpr rfl) (mem_invGraphSet_iff.mpr rfl)

/-- The relational codistortion between $\mathrm{Gr}(f)$ and $\mathrm{Gr}^{-1}(g)$ equals
$\mathrm{ecodis}(f, g)$. -/
theorem eRelECodistortion_graphSet_invGraphSet (f : X → Y) (g : Y → X) :
    eRelECodistortion (graphSet f) (invGraphSet g) = emetricCodistortion f g := by
  refine le_antisymm ?_ ?_
  · rw [eRelECodistortion_le_iff]
    rintro ⟨x, y₁⟩ hp ⟨x₂, y⟩ hq
    rw [mem_graphSet_iff] at hp; rw [mem_invGraphSet_iff] at hq; dsimp only at hp hq
    rw [hp, hq, max_comm]
    exact (le_iSup₂ (f := fun a b ↦
      max (edist (f a) b - edist a (g b)) (edist a (g b) - edist (f a) b)) x y).trans
      (emetricCodistortion_eq_iSup f g).ge
  · rw [emetricCodistortion_le_iff]
    intro x y
    rw [max_comm]
    exact le_eRelECodistortion (p := (x, f x)) (q := (g y, y))
      (mem_graphSet_iff.mpr rfl) (mem_invGraphSet_iff.mpr rfl)

/-- The relational distortion of a union $R \cup R'$ is
$\max\{\mathrm{edis}(R), \mathrm{ecodis}(R, R'), \mathrm{edis}(R')\}$. -/
theorem eRelEDistortion_union (R R' : Set (X × Y)) :
    eRelEDistortion (R ∪ R') =
      max (eRelEDistortion R) (max (eRelECodistortion R R') (eRelEDistortion R')) := by
  refine le_antisymm ?_ ?_
  · rw [eRelEDistortion_le_iff]
    rintro p (hp | hp) q (hq | hq)
    · exact (le_eRelEDistortion hp hq).trans (le_max_left _ _)
    · exact (le_eRelECodistortion hp hq).trans (le_max_of_le_right (le_max_left _ _))
    · rw [edist_comm p.1 q.1, edist_comm p.2 q.2]
      exact (le_eRelECodistortion hq hp).trans (le_max_of_le_right (le_max_left _ _))
    · exact (le_eRelEDistortion hp hq).trans (le_max_of_le_right (le_max_right _ _))
  · refine max_le (eRelEDistortion_mono Set.subset_union_left) (max_le ?_ ?_)
    · exact eRelECodistortion_le_iff.mpr fun _ hp _ hq ↦
        le_eRelEDistortion (Set.mem_union_left R' hp) (Set.mem_union_right R hq)
    · exact eRelEDistortion_mono Set.subset_union_right

/-- Extended Gromov–Hausdorff distance of a pair $(f, g)$:
$d_{GH}(f, g) = \frac{1}{2}\max\{\mathrm{edis}(f), \mathrm{ecodis}(f, g), \mathrm{edis}(g)\}$. -/
noncomputable def eghDistPair (f : X → Y) (g : Y → X) : ℝ≥0∞ :=
  (max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g))) / 2

theorem eghDistPair_def (f : X → Y) (g : Y → X) :
    eghDistPair f g =
      (max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g))) / 2 := by
  rfl

/-- Symmetry of `Papers.arxiv_2512_22776.eghDistPair` under swapping
$(f, g) \leftrightarrow (g, f)$. -/
theorem eghDistPair_comm (f : X → Y) (g : Y → X) :
    eghDistPair g f = eghDistPair f g := by
  rw [eghDistPair_def, eghDistPair_def, emetricCodistortion_comm]
  congr 1; ac_rfl

/-- Modified extended Gromov–Hausdorff distance of a pair $(f, g)$:
$md_{GH}(f, g) = \frac{1}{2}\max\{\mathrm{edis}(f), \mathrm{edis}(g)\}$. -/
noncomputable def emghDistPair (f : X → Y) (g : Y → X) : ℝ≥0∞ :=
  (max (emetricDistortion f) (emetricDistortion g)) / 2

theorem emghDistPair_def (f : X → Y) (g : Y → X) :
    emghDistPair f g = (max (emetricDistortion f) (emetricDistortion g)) / 2 := by
  rfl

/-- Symmetry of `Papers.arxiv_2512_22776.emghDistPair` under swapping
$(f, g) \leftrightarrow (g, f)$. -/
theorem emghDistPair_comm (f : X → Y) (g : Y → X) :
    emghDistPair g f = emghDistPair f g := by
  rw [emghDistPair_def, emghDistPair_def, max_comm]

/-- The modified pair distance never exceeds the pair Gromov–Hausdorff distance:
$md_{GH}(f, g) \le d_{GH}(f, g)$. -/
theorem emghDistPair_le_eghDistPair (f : X → Y) (g : Y → X) :
    emghDistPair f g ≤ eghDistPair f g := by
  rw [emghDistPair_def, eghDistPair_def]
  exact ENNReal.div_le_div_right (max_le (le_max_left (emetricDistortion f) _)
    (le_max_of_le_right (le_max_right (emetricCodistortion f g) (emetricDistortion g)))) 2

/-- Six-term one-sided expansion of `Papers.arxiv_2512_22776.eghDistPair`. -/
theorem eghDistPair_eq_half_max_six (f : X → Y) (g : Y → X) :
    eghDistPair f g =
      (max (edistMinus f) (max (edistPlus f) (max (edistMinus g)
        (max (edistPlus g) (max (ecodistPlus f g) (ecodistMinus f g)))))) / 2 := by
  rw [eghDistPair_def, emetricDistortion_def, emetricDistortion_def, emetricCodistortion_def]
  congr 1; ac_rfl

/-- Four-term one-sided expansion of `Papers.arxiv_2512_22776.emghDistPair`. -/
theorem emghDistPair_eq_half_max_four (f : X → Y) (g : Y → X) :
    emghDistPair f g =
      (max (edistMinus f) (max (edistPlus f) (max (edistMinus g) (edistPlus g)))) / 2 := by
  rw [emghDistPair_def, emetricDistortion_def, emetricDistortion_def]
  congr 1; ac_rfl

end PseudoEMetric

@[simp]
theorem eghDistPair_id (X : Type*) [PseudoEMetricSpace X] :
    eghDistPair (id : X → X) (id : X → X) = 0 := by
  rw [eghDistPair_def, emetricDistortion_id]
  have hcod : emetricCodistortion (id : X → X) (id : X → X) = 0 := by
    rw [← nonpos_iff_eq_zero, emetricCodistortion_le_iff]
    intro x y; simp
  simp [hcod]

@[simp]
theorem emghDistPair_id (X : Type*) [PseudoEMetricSpace X] :
    emghDistPair (id : X → X) (id : X → X) = 0 := by
  simp [emghDistPair_def]

end GraphsAndPairs

end Papers.arxiv_2512_22776
