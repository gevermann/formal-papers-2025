module

public import Papers.arxiv_2512_22776.Pseudometrics

/-!
# $\delta$-Surjective Mappings and $d$-Isometries

This module formalizes Section 5 (up to Corollary `\ref{cor:H}`) of S. A. Bogatyĭ,
E. A. Reznichenko, and A. A. Tuzhilin, *Surjective Mappings in the Hyers–Ulam Theorem and the
Gromov–Hausdorff Distance* (`arXiv:2512.22776`,
`ghm-10english.tex`, staged `2025-12-28`).

## Main declarations

- **$\delta$-surjectivity and $d$-isometries**: `Papers.arxiv_2512_22776.IsDeltaSurjective`,
  `Papers.arxiv_2512_22776.IsDeltaSurjectiveOnto`, `Papers.arxiv_2512_22776.IsDIsometry`,
  positivity/nonnegativity, monotonicity, point-approximation lemmas, and the pseudometric
  characterization `Papers.arxiv_2512_22776.isDIsometry_iff_abs_dist_sub_le`.
- **Codistortion and inverse-map bounds**:
  `Papers.arxiv_2512_22776.hausdorffEDist_range_univ_le_ecodistPlus`,
  `Papers.arxiv_2512_22776.isDeltaSurjective_of_ecodistPlus_lt` (Proposition `\ref{prop:H}`), and
  `Papers.arxiv_2512_22776.exists_map_bounds_of_isDeltaSurjective` (Proposition `\ref{prop:Hg}`).
- **Gromov–Hausdorff extraction, literal refutation, and sharpness (Proposition `\ref{prop:Hg2}`)**:
  `Papers.arxiv_2512_22776.exists_isDeltaSurjective_isDIsometry_of_eghDist_lt` (repaired
  $(2d)$-surjective $(2d)$-isometry extraction),
  `Papers.arxiv_2512_22776.not_exists_isDeltaSurjective_of_eghDist_lt_witness` (concrete
  counterexample on $\{0\}, \{0, 2\} \subset \mathbb{R}$),
  `Papers.arxiv_2512_22776.prop_Hg2_literal_false` (direct refutation of the literal
  $d$-surjectivity claim), and
  `Papers.arxiv_2512_22776.sharpness_isDeltaSurjective_of_eghDist_lt` (sharpness of the constant
  $2$ for every $c < 2$).
- **Finiteness equivalence (Corollary `\ref{cor:H}`)**:
  `Papers.arxiv_2512_22776.eghDist_lt_top_tfae`.

## Source correspondence

- Section 5 definitions (`ghm-10english.tex`, Section 5):
  `IsDeltaSurjective`, `IsDeltaSurjectiveOnto`, `IsDIsometry`,
  `isDIsometry_iff_abs_dist_sub_le`.
- Proposition `\ref{prop:H}`: `hausdorffEDist_range_univ_le_ecodistPlus`,
  `isDeltaSurjective_of_ecodistPlus_lt`.
- Proposition `\ref{prop:Hg}`: `exists_map_bounds_of_isDeltaSurjective`.
- Proposition `\ref{prop:Hg2}` (repaired statement, literal refutation, and sharpness):
  `exists_isDeltaSurjective_isDIsometry_of_eghDist_lt`,
  `not_exists_isDeltaSurjective_of_eghDist_lt_witness`, `prop_Hg2_literal_false`,
  `sharpness_isDeltaSurjective_of_eghDist_lt`.
- Corollary `\ref{cor:H}`: `eghDist_lt_top_tfae`.

## Formalization notes

- Proposition `\ref{prop:Hg2}` (`ghm-10english.tex:489–494`) states that $d_{GH}(X, Y) < d$
  yields a $d$-surjective $(2d)$-isometry $f : X \to Y$. Since $d_{GH}(f, g) < d$ yields
  $d_{(f, g)}^+ < 2d$ rather than $d_{(f, g)}^+ < d$, the sharp conclusion is
  $(2d)$-surjectivity; see `Papers/arxiv_2512_22776/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_22776

open Metric
open scoped ENNReal NNReal

section DeltaSurjectiveDefs

/-- A map $f : X \to Y$ is *$\delta$-surjective* if
$\mathrm{hausdorffEDist}(\mathrm{range}\,f, \mathrm{univ}) < \mathrm{ofReal}(\delta)$. -/
def IsDeltaSurjective {X Y : Type*} [PseudoEMetricSpace Y] (δ : ℝ) (f : X → Y) : Prop :=
  hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ

/-- Equational unfolding of `Papers.arxiv_2512_22776.IsDeltaSurjective`. -/
theorem isDeltaSurjective_def {X Y : Type*} [PseudoEMetricSpace Y] (δ : ℝ) (f : X → Y) :
    IsDeltaSurjective δ f = (hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ) := by
  rfl

/-- Characterization of `Papers.arxiv_2512_22776.IsDeltaSurjective`. -/
@[simp, grind =]
theorem isDeltaSurjective_iff {X Y : Type*} [PseudoEMetricSpace Y] {δ : ℝ} {f : X → Y} :
    IsDeltaSurjective δ f ↔ hausdorffEDist (Set.range f) Set.univ < ENNReal.ofReal δ :=
  Iff.rfl

/-- Every $\delta$-surjective map satisfies $0 < \delta$. -/
theorem IsDeltaSurjective.pos {X Y : Type*} [PseudoEMetricSpace Y] {δ : ℝ} {f : X → Y}
    (hf : IsDeltaSurjective δ f) : 0 < δ :=
  ENNReal.ofReal_pos.mp (zero_le.trans_lt (isDeltaSurjective_iff.mp hf))

/-- If $f : X \to Y$ is $\delta$-surjective, every $y \in Y$ lies at extended distance strictly
less than $\mathrm{ofReal}(\delta)$ from some $f(x)$. -/
theorem IsDeltaSurjective.exists_edist_lt {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} (hf : IsDeltaSurjective δ f) (y : Y) :
    ∃ x : X, edist (f x) y < ENNReal.ofReal δ := by
  have hcom : hausdorffEDist Set.univ (Set.range f) < ENNReal.ofReal δ := by
    rw [hausdorffEDist_comm]
    exact isDeltaSurjective_iff.mp hf
  obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ y) hcom
  exact ⟨x, by rwa [edist_comm]⟩

/-- If $f : X \to Y$ is $\delta$-surjective, then $X$ is nonempty if and only if $Y$ is
nonempty. -/
theorem IsDeltaSurjective.nonempty_iff {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} (hf : IsDeltaSurjective δ f) :
    Nonempty X ↔ Nonempty Y := by
  have hne : hausdorffEDist (Set.range f) Set.univ ≠ ⊤ :=
    ((isDeltaSurjective_iff.mp hf).trans ENNReal.ofReal_lt_top).ne
  rcases empty_or_nonempty_of_hausdorffEDist_ne_top hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rintro ⟨x⟩; exact absurd (Set.mem_range_self x) (h1 ▸ Set.notMem_empty _)
    · rintro ⟨y⟩; exact absurd (Set.mem_univ y) (h2 ▸ Set.notMem_empty _)
  · exact ⟨fun _ ↦ Set.nonempty_iff_univ_nonempty.mpr h2,
      fun _ ↦ let ⟨_, x, _⟩ := h1; ⟨x⟩⟩

/-- Monotonicity of `Papers.arxiv_2512_22776.IsDeltaSurjective` in $\delta$. -/
theorem IsDeltaSurjective.mono {X Y : Type*} [PseudoEMetricSpace Y] {δ₁ δ₂ : ℝ} {f : X → Y}
    (hδ : δ₁ ≤ δ₂) (hf : IsDeltaSurjective δ₁ f) : IsDeltaSurjective δ₂ f :=
  isDeltaSurjective_iff.mpr ((isDeltaSurjective_iff.mp hf).trans_le (ENNReal.ofReal_le_ofReal hδ))

/-- A map $f : X \to Y$ maps $X$ *$\delta$-surjectively onto $L \subseteq Y$* if
$\mathrm{hausdorffEDist}(\mathrm{range}\,f, L) < \mathrm{ofReal}(\delta)$. -/
def IsDeltaSurjectiveOnto {X Y : Type*} [PseudoEMetricSpace Y]
    (δ : ℝ) (f : X → Y) (L : Set Y) : Prop :=
  hausdorffEDist (Set.range f) L < ENNReal.ofReal δ

/-- Equational unfolding of `Papers.arxiv_2512_22776.IsDeltaSurjectiveOnto`. -/
theorem isDeltaSurjectiveOnto_def {X Y : Type*} [PseudoEMetricSpace Y]
    (δ : ℝ) (f : X → Y) (L : Set Y) :
    IsDeltaSurjectiveOnto δ f L = (hausdorffEDist (Set.range f) L < ENNReal.ofReal δ) := by
  rfl

/-- Characterization of `Papers.arxiv_2512_22776.IsDeltaSurjectiveOnto`. -/
@[simp, grind =]
theorem isDeltaSurjectiveOnto_iff {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} {L : Set Y} :
    IsDeltaSurjectiveOnto δ f L ↔ hausdorffEDist (Set.range f) L < ENNReal.ofReal δ :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2512_22776.IsDeltaSurjectiveOnto δ f Set.univ` and
`Papers.arxiv_2512_22776.IsDeltaSurjective δ f`. -/
theorem isDeltaSurjectiveOnto_univ_iff {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} :
    IsDeltaSurjectiveOnto δ f Set.univ ↔ IsDeltaSurjective δ f :=
  Iff.rfl

/-- Every map $\delta$-surjective onto $L$ satisfies $0 < \delta$. -/
theorem IsDeltaSurjectiveOnto.pos {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} {L : Set Y} (hf : IsDeltaSurjectiveOnto δ f L) : 0 < δ :=
  ENNReal.ofReal_pos.mp (zero_le.trans_lt (isDeltaSurjectiveOnto_iff.mp hf))

/-- If $f : X \to Y$ is $\delta$-surjective onto $L$, every $y \in L$ lies at extended distance
strictly less than $\mathrm{ofReal}(\delta)$ from some $f(x)$. -/
theorem IsDeltaSurjectiveOnto.exists_edist_lt {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} {L : Set Y} (hf : IsDeltaSurjectiveOnto δ f L) {y : Y} (hy : y ∈ L) :
    ∃ x : X, edist (f x) y < ENNReal.ofReal δ := by
  have hcom : hausdorffEDist L (Set.range f) < ENNReal.ofReal δ := by
    rw [hausdorffEDist_comm]
    exact isDeltaSurjectiveOnto_iff.mp hf
  obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hy hcom
  exact ⟨x, by rwa [edist_comm]⟩

/-- If $f : X \to Y$ is $\delta$-surjective onto $L$, every $x \in X$ has a point $y \in L$ at
extended distance strictly less than $\mathrm{ofReal}(\delta)$ from $f(x)$. -/
theorem IsDeltaSurjectiveOnto.exists_mem_edist_lt {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} {L : Set Y} (hf : IsDeltaSurjectiveOnto δ f L) (x : X) :
    ∃ y ∈ L, edist (f x) y < ENNReal.ofReal δ :=
  exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) (isDeltaSurjectiveOnto_iff.mp hf)

/-- If $f : X \to Y$ is $\delta$-surjective onto $L$, then $X$ is nonempty if and only if $L$ is
nonempty. -/
theorem IsDeltaSurjectiveOnto.nonempty_iff {X Y : Type*} [PseudoEMetricSpace Y]
    {δ : ℝ} {f : X → Y} {L : Set Y} (hf : IsDeltaSurjectiveOnto δ f L) :
    Nonempty X ↔ L.Nonempty := by
  have hne : hausdorffEDist (Set.range f) L ≠ ⊤ :=
    ((isDeltaSurjectiveOnto_iff.mp hf).trans ENNReal.ofReal_lt_top).ne
  rcases empty_or_nonempty_of_hausdorffEDist_ne_top hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rintro ⟨x⟩; exact absurd (Set.mem_range_self x) (h1 ▸ Set.notMem_empty _)
    · intro ⟨y, hy⟩; exact absurd hy (h2 ▸ Set.notMem_empty _)
  · exact ⟨fun _ ↦ h2, fun _ ↦ let ⟨_, x, _⟩ := h1; ⟨x⟩⟩

/-- Monotonicity of `Papers.arxiv_2512_22776.IsDeltaSurjectiveOnto` in $\delta$. -/
theorem IsDeltaSurjectiveOnto.mono {X Y : Type*} [PseudoEMetricSpace Y]
    {δ₁ δ₂ : ℝ} {f : X → Y} {L : Set Y}
    (hδ : δ₁ ≤ δ₂) (hf : IsDeltaSurjectiveOnto δ₁ f L) : IsDeltaSurjectiveOnto δ₂ f L :=
  isDeltaSurjectiveOnto_iff.mpr
    ((isDeltaSurjectiveOnto_iff.mp hf).trans_le (ENNReal.ofReal_le_ofReal hδ))

/-- A map $f : X \to Y$ is a *$d$-isometry* if $0 \le d$ and
$\mathrm{edis}(f) \le \mathrm{ofReal}(d)$. -/
def IsDIsometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (d : ℝ) (f : X → Y) : Prop :=
  0 ≤ d ∧ emetricDistortion f ≤ ENNReal.ofReal d

/-- Equational unfolding of `Papers.arxiv_2512_22776.IsDIsometry`. -/
theorem isDIsometry_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (d : ℝ) (f : X → Y) :
    IsDIsometry d f = (0 ≤ d ∧ emetricDistortion f ≤ ENNReal.ofReal d) := by
  rfl

/-- Characterization of `Papers.arxiv_2512_22776.IsDIsometry`. -/
@[simp, grind =]
theorem isDIsometry_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {d : ℝ} {f : X → Y} :
    IsDIsometry d f ↔ 0 ≤ d ∧ emetricDistortion f ≤ ENNReal.ofReal d :=
  Iff.rfl

/-- A $d$-isometry has parameter $0 \le d$. -/
theorem IsDIsometry.nonneg {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {d : ℝ} {f : X → Y} (hf : IsDIsometry d f) : 0 ≤ d :=
  hf.1

/-- Upper distance bound for a $d$-isometry:
$\mathrm{edist}(f(x), f(x')) \le \mathrm{edist}(x, x') + \mathrm{ofReal}(d)$. -/
theorem IsDIsometry.edist_map_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {d : ℝ} {f : X → Y} (hf : IsDIsometry d f) (x x' : X) :
    edist (f x) (f x') ≤ edist x x' + ENNReal.ofReal d :=
  (edist_map_le_edist_add_edistPlus f x x').trans
    (add_le_add le_rfl ((edistPlus_le_emetricDistortion f).trans (isDIsometry_iff.mp hf).2))

/-- Lower distance bound for a $d$-isometry:
$\mathrm{edist}(x, x') \le \mathrm{edist}(f(x), f(x')) + \mathrm{ofReal}(d)$. -/
theorem IsDIsometry.le_edist_map {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {d : ℝ} {f : X → Y} (hf : IsDIsometry d f) (x x' : X) :
    edist x x' ≤ edist (f x) (f x') + ENNReal.ofReal d :=
  (edist_le_edist_map_add_edistMinus f x x').trans
    (add_le_add le_rfl ((edistMinus_le_emetricDistortion f).trans (isDIsometry_iff.mp hf).2))

/-- Monotonicity of `Papers.arxiv_2512_22776.IsDIsometry` in $d$. -/
theorem IsDIsometry.mono {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {d₁ d₂ : ℝ} {f : X → Y} (hd : d₁ ≤ d₂) (hf : IsDIsometry d₁ f) :
    IsDIsometry d₂ f :=
  isDIsometry_iff.mpr
    ⟨hf.nonneg.trans hd, (isDIsometry_iff.mp hf).2.trans (ENNReal.ofReal_le_ofReal hd)⟩

/-- On pseudometric spaces, `Papers.arxiv_2512_22776.IsDIsometry d f` holds if and only if
$0 \le d$ and $|\mathrm{dist}(f(x), f(x')) - \mathrm{dist}(x, x')| \le d$ for all
$x, x' \in X$. -/
theorem isDIsometry_iff_abs_dist_sub_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {d : ℝ} {f : X → Y} :
    IsDIsometry d f ↔ 0 ≤ d ∧ ∀ x x' : X, |dist (f x) (f x') - dist x x'| ≤ d := by
  rw [isDIsometry_iff, emetricDistortion_eq_mapEDistortion, mapEDistortion_le_iff]
  refine and_congr_right fun hd ↦ ?_
  refine forall₂_congr fun x x' ↦ ?_
  rw [edist_dist, Real.dist_eq, abs_sub_comm (dist x x'), ENNReal.ofReal_le_ofReal_iff hd]

end DeltaSurjectiveDefs

section DeltaSurjectiveApproximation

/-- Hausdorff extended distance from $\mathrm{range}\,f$ to $\mathrm{univ}$ is at most
$d_{(f, g)}^+$ (Proposition `\ref{prop:H}`). -/
theorem hausdorffEDist_range_univ_le_ecodistPlus {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) (g : Y → X) :
    hausdorffEDist (Set.range f) Set.univ ≤ ecodistPlus f g := by
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro y _
    exact ⟨y, Set.mem_univ y, by simp⟩
  · intro y _
    refine ⟨f (g y), Set.mem_range_self (g y), ?_⟩
    rw [edist_comm]
    calc
      edist (f (g y)) y ≤ edist (g y) (g y) + ecodistPlus f g :=
        edist_map_le_edist_add_ecodistPlus f g (g y) y
      _ = ecodistPlus f g := by simp

/-- If $d_{(f, g)}^+ < \mathrm{ofReal}(\delta)$, then $f$ is $\delta$-surjective
(Proposition `\ref{prop:H}`). -/
theorem isDeltaSurjective_of_ecodistPlus_lt {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f : X → Y} {g : Y → X} {δ : ℝ}
    (h : ecodistPlus f g < ENNReal.ofReal δ) :
    IsDeltaSurjective δ f :=
  isDeltaSurjective_iff.mpr ((hausdorffEDist_range_univ_le_ecodistPlus f g).trans_lt h)

/-- Given a $\delta$-surjective map $f : X \to Y$, there exists $g : Y \to X$ with controlled
one-sided distortions and $d_{GH}(X, Y) \le d_{GH}(f, g) \le \frac{1}{2}\mathrm{edis}(f) +
\mathrm{ofReal}(\delta)$ (Proposition `\ref{prop:Hg}`). -/
theorem exists_map_bounds_of_isDeltaSurjective {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {δ : ℝ} {f : X → Y}
    (hf : IsDeltaSurjective δ f) :
    ∃ g : Y → X,
      edistPlus g ≤ edistMinus f + 2 * ENNReal.ofReal δ ∧
      edistMinus g ≤ edistPlus f + 2 * ENNReal.ofReal δ ∧
      ecodistPlus f g ≤ edistPlus f + ENNReal.ofReal δ ∧
      ecodistMinus f g ≤ edistMinus f + ENNReal.ofReal δ ∧
      eghDist X Y ≤ eghDistPair f g ∧
      eghDistPair f g ≤ emetricDistortion f / 2 + ENNReal.ofReal δ := by
  classical
  let g : Y → X := fun y ↦ (hf.exists_edist_lt y).choose
  have hg : ∀ y : Y, edist (f (g y)) y ≤ ENNReal.ofReal δ :=
    fun y ↦ (hf.exists_edist_lt y).choose_spec.le
  have hgPlus : edistPlus g ≤ edistMinus f + 2 * ENNReal.ofReal δ := by
    rw [edistPlus_le_iff]
    intro y₁ y₂
    refine tsub_le_iff_left.mpr ?_
    calc
      edist (g y₁) (g y₂)
        ≤ edist (f (g y₁)) (f (g y₂)) + edistMinus f :=
          edist_le_edist_map_add_edistMinus f (g y₁) (g y₂)
      _ ≤ (edist (f (g y₁)) y₁ + edist y₁ y₂ + edist y₂ (f (g y₂))) + edistMinus f := by
          gcongr; exact edist_triangle4 _ _ _ _
      _ ≤ (ENNReal.ofReal δ + edist y₁ y₂ + ENNReal.ofReal δ) + edistMinus f := by
          rw [edist_comm y₂ (f (g y₂))]
          gcongr
          · exact hg y₁
          · exact hg y₂
      _ = edist y₁ y₂ + (edistMinus f + 2 * ENNReal.ofReal δ) := by
          rw [two_mul]; ac_rfl
  have hgMinus : edistMinus g ≤ edistPlus f + 2 * ENNReal.ofReal δ := by
    rw [edistMinus_le_iff]
    intro y₁ y₂
    refine tsub_le_iff_left.mpr ?_
    calc
      edist y₁ y₂
        ≤ edist y₁ (f (g y₁)) + edist (f (g y₁)) (f (g y₂)) + edist (f (g y₂)) y₂ :=
          edist_triangle4 _ _ _ _
      _ ≤ ENNReal.ofReal δ + (edist (g y₁) (g y₂) + edistPlus f) + ENNReal.ofReal δ := by
          rw [edist_comm y₁ (f (g y₁))]
          gcongr
          · exact hg y₁
          · exact edist_map_le_edist_add_edistPlus f (g y₁) (g y₂)
          · exact hg y₂
      _ = edist (g y₁) (g y₂) + (edistPlus f + 2 * ENNReal.ofReal δ) := by
          rw [two_mul]; ac_rfl
  have hcoPlus : ecodistPlus f g ≤ edistPlus f + ENNReal.ofReal δ := by
    rw [ecodistPlus_le_iff]
    intro x y
    refine tsub_le_iff_left.mpr ?_
    calc
      edist (f x) y ≤ edist (f x) (f (g y)) + edist (f (g y)) y := edist_triangle _ _ _
      _ ≤ (edist x (g y) + edistPlus f) + ENNReal.ofReal δ :=
          add_le_add (edist_map_le_edist_add_edistPlus f x (g y)) (hg y)
      _ = edist x (g y) + (edistPlus f + ENNReal.ofReal δ) := add_assoc _ _ _
  have hcoMinus : ecodistMinus f g ≤ edistMinus f + ENNReal.ofReal δ := by
    rw [ecodistMinus_le_iff]
    intro x y
    refine tsub_le_iff_left.mpr ?_
    calc
      edist x (g y) ≤ edist (f x) (f (g y)) + edistMinus f :=
        edist_le_edist_map_add_edistMinus f x (g y)
      _ ≤ (edist (f x) y + edist y (f (g y))) + edistMinus f := by
          gcongr; exact edist_triangle _ _ _
      _ ≤ (edist (f x) y + ENNReal.ofReal δ) + edistMinus f := by
          rw [edist_comm y (f (g y))]; gcongr; exact hg y
      _ = edist (f x) y + (edistMinus f + ENNReal.ofReal δ) := by ac_rfl
  have heghPair : eghDistPair f g ≤ emetricDistortion f / 2 + ENNReal.ofReal δ := by
    have hδ_le : ENNReal.ofReal δ ≤ 2 * ENNReal.ofReal δ := by
      rw [two_mul]; exact le_self_add
    have hg_dis : emetricDistortion g ≤ emetricDistortion f + 2 * ENNReal.ofReal δ := by
      rw [emetricDistortion_def]
      exact max_le (hgPlus.trans (add_le_add (edistMinus_le_emetricDistortion f) le_rfl))
        (hgMinus.trans (add_le_add (edistPlus_le_emetricDistortion f) le_rfl))
    have hfg_cod : emetricCodistortion f g ≤ emetricDistortion f + 2 * ENNReal.ofReal δ := by
      rw [emetricCodistortion_def]
      exact max_le
        (hcoPlus.trans (add_le_add (edistPlus_le_emetricDistortion f) hδ_le))
        (hcoMinus.trans (add_le_add (edistMinus_le_emetricDistortion f) hδ_le))
    have hmax :
        max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g)) ≤
          emetricDistortion f + 2 * ENNReal.ofReal δ :=
      max_le le_self_add (max_le hfg_cod hg_dis)
    calc
      eghDistPair f g
        ≤ (emetricDistortion f + 2 * ENNReal.ofReal δ) / 2 := by
            rw [eghDistPair_def]; exact ENNReal.div_le_div_right hmax 2
      _ = emetricDistortion f / 2 + (2 * ENNReal.ofReal δ) / 2 := ENNReal.add_div
      _ = emetricDistortion f / 2 + ENNReal.ofReal δ := by
            rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  exact ⟨g, hgPlus, hgMinus, hcoPlus, hcoMinus, eghDist_le f g, heghPair⟩

/-- Repaired Proposition `\ref{prop:Hg2}`: if $d_{GH}(X, Y) < \mathrm{ofReal}(d)$, then there
exists a $(2d)$-surjective $(2d)$-isometry $f : X \to Y$. -/
theorem exists_isDeltaSurjective_isDIsometry_of_eghDist_lt {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {d : ℝ}
    (h : eghDist X Y < ENNReal.ofReal d) :
    ∃ f : X → Y, IsDeltaSurjective (2 * d) f ∧ IsDIsometry (2 * d) f := by
  have hd_pos : 0 < d := ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  rw [eghDist_eq_iInf] at h
  obtain ⟨f, h⟩ := iInf_lt_iff.mp h
  obtain ⟨g, hfg⟩ := iInf_lt_iff.mp h
  have h2d : ENNReal.ofReal (2 * d) = 2 * ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  have hmax_lt :
      max (emetricDistortion f) (max (emetricCodistortion f g) (emetricDistortion g)) <
        ENNReal.ofReal (2 * d) := by
    rw [eghDistPair_def, ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      at hfg
    rwa [h2d, mul_comm]
  have hcod_lt : ecodistPlus f g < ENNReal.ofReal (2 * d) :=
    (ecodistPlus_le_emetricCodistortion f g).trans_lt
      ((le_max_of_le_right (le_max_left _ _)).trans_lt hmax_lt)
  have hdis_le : emetricDistortion f ≤ ENNReal.ofReal (2 * d) :=
    (le_max_left _ _).trans hmax_lt.le
  exact ⟨f, isDeltaSurjective_of_ecodistPlus_lt hcod_lt,
    isDIsometry_iff.mpr ⟨by linarith, hdis_le⟩⟩

private lemma eghDist_singleton_zero_pair_zero_two :
    eghDist ({0} : Set ℝ) ({0, 2} : Set ℝ) ≤ 1 := by
  let X := ({0} : Set ℝ)
  let Y := ({0, 2} : Set ℝ)
  let f : X → Y := fun _ ↦ ⟨0, Or.inl rfl⟩
  let g : Y → X := fun _ ↦ ⟨0, rfl⟩
  have hf_dis : emetricDistortion f = 0 := by
    rw [← nonpos_iff_eq_zero, emetricDistortion_le_iff]
    intro x x'
    have hx : x = x' := Subtype.ext (by rw [x.2, x'.2])
    subst hx
    simp
  have hg_dis : emetricDistortion g ≤ 2 := by
    rw [emetricDistortion_le_iff]
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    have hgy : g ⟨y₁, hy₁⟩ = g ⟨y₂, hy₂⟩ := rfl
    rw [hgy, edist_self, tsub_zero, zero_tsub, zero_max]
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
      simp [edist_dist, Subtype.dist_eq, Real.dist_eq]
  have hfg_cod : emetricCodistortion f g ≤ 2 := by
    rw [emetricCodistortion_le_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx0 : x = 0 := hx
    subst hx0
    have hgx : (⟨0, rfl⟩ : X) = g ⟨y, hy⟩ := rfl
    rw [← hgx, edist_self, tsub_zero, zero_tsub, max_zero]
    rcases hy with rfl | rfl <;> simp [f, edist_dist, Subtype.dist_eq, Real.dist_eq]
  refine (eghDist_le f g).trans ?_
  rw [eghDistPair_def, hf_dis]
  calc
    max 0 (max (emetricCodistortion f g) (emetricDistortion g)) / 2
      ≤ (2 : ℝ≥0∞) / 2 := ENNReal.div_le_div_right (max_le (by norm_num) (max_le hfg_cod hg_dis)) 2
    _ = 1 := by rw [ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]

private lemma not_isDeltaSurjective_singleton_zero_pair_zero_two {δ : ℝ} (hδ : δ ≤ 2)
    (f : ({0} : Set ℝ) → ({0, 2} : Set ℝ)) :
    ¬ IsDeltaSurjective δ f := by
  intro hf
  have hcom : hausdorffEDist Set.univ (Set.range f) < ENNReal.ofReal δ := by
    rw [hausdorffEDist_comm]
    exact isDeltaSurjective_iff.mp hf
  rcases (f ⟨0, rfl⟩).2 with hf0 | hf2
  · obtain ⟨y, ⟨x, hfx⟩, hy⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ (⟨2, Or.inr rfl⟩ : ({0, 2} : Set ℝ)))
        hcom
    have hx0 : x = ⟨0, rfl⟩ := Subtype.ext x.2
    rw [hx0] at hfx
    have hval : (y : ℝ) = 0 := by rw [← hfx, hf0]
    have hed : (2 : ℝ≥0∞) < ENNReal.ofReal δ := by
      have h2 : edist (⟨2, Or.inr rfl⟩ : ({0, 2} : Set ℝ)) y = 2 := by
        rw [Subtype.edist_eq, hval, edist_dist]
        norm_num
      rwa [h2] at hy
    exact hed.not_ge ((ENNReal.ofReal_le_ofReal hδ).trans (by norm_num))
  · obtain ⟨y, ⟨x, hfx⟩, hy⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ (⟨0, Or.inl rfl⟩ : ({0, 2} : Set ℝ)))
        hcom
    have hx0 : x = ⟨0, rfl⟩ := Subtype.ext x.2
    rw [hx0] at hfx
    have hval : (y : ℝ) = 2 := by rw [← hfx, hf2]
    have hed : (2 : ℝ≥0∞) < ENNReal.ofReal δ := by
      have h2 : edist (⟨0, Or.inl rfl⟩ : ({0, 2} : Set ℝ)) y = 2 := by
        rw [Subtype.edist_eq, hval, edist_dist]
        norm_num
      rwa [h2] at hy
    exact hed.not_ge ((ENNReal.ofReal_le_ofReal hδ).trans (by norm_num))

/-- Counterexample showing $d_{GH}(X, Y) < d$ does not yield a $d$-surjective map $X \to Y$:
for $X = \{0\} \subset \mathbb{R}$, $Y = \{0, 2\} \subset \mathbb{R}$, and $d = 3/2$, we have
$d_{GH}(X, Y) < \mathrm{ofReal}(3/2)$ yet no map $f : X \to Y$ is $(3/2)$-surjective. -/
theorem not_exists_isDeltaSurjective_of_eghDist_lt_witness :
    eghDist ({0} : Set ℝ) ({0, 2} : Set ℝ) < ENNReal.ofReal (3 / 2) ∧
    ¬ ∃ f : ({0} : Set ℝ) → ({0, 2} : Set ℝ), IsDeltaSurjective (3 / 2) f := by
  refine ⟨?_, ?_⟩
  · refine eghDist_singleton_zero_pair_zero_two.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  · rintro ⟨f, hf⟩
    exact not_isDeltaSurjective_singleton_zero_pair_zero_two (by norm_num) f hf

/-- Direct refutation of the literal statement of Proposition `\ref{prop:Hg2}`
(`ghm-10english.tex:489–494`): it is false that for all metric spaces $X, Y$ and $d > 0$,
$d_{GH}(X, Y) < d$ implies the existence of a $d$-surjective $(2d)$-isometry
$f : X \to Y$. -/
theorem prop_Hg2_literal_false :
    ¬ (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (d : ℝ),
      0 < d → eghDist X Y < ENNReal.ofReal d →
      ∃ f : X → Y, IsDeltaSurjective d f ∧ IsDIsometry (2 * d) f) := by
  intro h
  obtain ⟨f, hfδ, -⟩ :=
    h ({0} : Set ℝ) ({0, 2} : Set ℝ) (3 / 2) (by norm_num)
      not_exists_isDeltaSurjective_of_eghDist_lt_witness.1
  exact not_exists_isDeltaSurjective_of_eghDist_lt_witness.2 ⟨f, hfδ⟩

/-- Sharpness of the $(2d)$-surjectivity factor in
`Papers.arxiv_2512_22776.exists_isDeltaSurjective_isDIsometry_of_eghDist_lt`: for every $c < 2$,
there exist metric spaces $X, Y$ and $d > 0$ with $d_{GH}(X, Y) < \mathrm{ofReal}(d)$ such that no
map $f : X \to Y$ is $(c \cdot d)$-surjective. -/
theorem sharpness_isDeltaSurjective_of_eghDist_lt {c : ℝ} (hc : c < 2) :
    ∃ d : ℝ,
      eghDist ({0} : Set ℝ) ({0, 2} : Set ℝ) < ENNReal.ofReal d ∧
      ¬ ∃ f : ({0} : Set ℝ) → ({0, 2} : Set ℝ), IsDeltaSurjective (c * d) f := by
  by_cases hc0 : c ≤ 0
  · refine ⟨3 / 2, not_exists_isDeltaSurjective_of_eghDist_lt_witness.1, ?_⟩
    rintro ⟨f, hf⟩
    have hpos : 0 < c * (3 / 2) := hf.pos
    nlinarith
  · push Not at hc0
    let d : ℝ := 1 / 2 + 1 / c
    have hd1 : 1 < d := by
      have hhalf : (1 / 2 : ℝ) < 1 / c := one_div_lt_one_div_of_lt hc0 hc
      dsimp only [d]
      linarith
    have hcd : c * d ≤ 2 := by
      have hcd_eq : c * d = c / 2 + 1 := by
        dsimp only [d]
        field_simp [hc0.ne']
      linarith
    refine ⟨d, eghDist_singleton_zero_pair_zero_two.trans_lt ?_, ?_⟩
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hd1
    · rintro ⟨f, hf⟩
      exact not_isDeltaSurjective_singleton_zero_pair_zero_two hcd f hf

private lemma eghDist_lt_top_iff_exists_isDeltaSurjective_isDIsometry (A B : Type*)
    [PseudoEMetricSpace A] [PseudoEMetricSpace B] :
    eghDist A B < ⊤ ↔
      ∃ (d δ : ℝ) (f : A → B), IsDeltaSurjective δ f ∧ IsDIsometry d f := by
  constructor
  · intro htop
    let d : ℝ := (eghDist A B).toReal + 1
    have hd_pos : 0 < d := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    have hd : eghDist A B < ENNReal.ofReal d := by
      calc
        eghDist A B = ENNReal.ofReal (eghDist A B).toReal := (ENNReal.ofReal_toReal htop.ne).symm
        _ < ENNReal.ofReal d :=
            (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (lt_add_one _)
    obtain ⟨f, hfδ, hfd⟩ := exists_isDeltaSurjective_isDIsometry_of_eghDist_lt hd
    exact ⟨2 * d, 2 * d, f, hfδ, hfd⟩
  · rintro ⟨d, δ, f, hfδ, hfd⟩
    obtain ⟨g, -, -, -, -, hle, hpair⟩ := exists_map_bounds_of_isDeltaSurjective hfδ
    calc
      eghDist A B ≤ eghDistPair f g := hle
      _ ≤ emetricDistortion f / 2 + ENNReal.ofReal δ := hpair
      _ ≤ ENNReal.ofReal d / 2 + ENNReal.ofReal δ := by
          gcongr; exact (isDIsometry_iff.mp hfd).2
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.div_lt_top ENNReal.ofReal_ne_top two_ne_zero, ENNReal.ofReal_lt_top⟩

/-- Finiteness of Gromov–Hausdorff distance is equivalent to existence of a $\delta$-surjective
$d$-isometry in either direction (Corollary `\ref{cor:H}`). -/
theorem eghDist_lt_top_tfae (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    [eghDist X Y < ⊤,
      ∃ (d δ : ℝ) (f : X → Y), IsDeltaSurjective δ f ∧ IsDIsometry d f,
      ∃ (d' δ' : ℝ) (g : Y → X), IsDeltaSurjective δ' g ∧ IsDIsometry d' g].TFAE := by
  tfae_have 1 ↔ 2 := eghDist_lt_top_iff_exists_isDeltaSurjective_isDIsometry X Y
  tfae_have 1 ↔ 3 := by
    rw [eghDist_comm X Y]
    exact eghDist_lt_top_iff_exists_isDeltaSurjective_isDIsometry Y X
  tfae_finish

end DeltaSurjectiveApproximation

end Papers.arxiv_2512_22776
