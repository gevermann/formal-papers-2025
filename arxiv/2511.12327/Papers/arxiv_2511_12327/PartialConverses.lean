module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.BaumgartnerAxiom
public import Papers.arxiv_2511_12327.Defs
public import Papers.arxiv_2511_12327.SetProperties

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2511_12327.MonotoneExtension

/-!
# Partial Converses to Przymusiński's Theorem, Baumgartner's Axiom, and $\lambda$-Sets

This module formalizes the partial converses to Przymusiński's theorem on normality of the
Sorgenfrey square $(X[\leq])^2$, the consequence of Baumgartner's Axiom (`Order.BaumgartnerAxiom`)
producing uncountable $Q$-sets inside uncountable sets with normal Sorgenfrey square, the
characterization of pseudonormality of $(X[\leq])^2$ for $\lambda$-sets and its partial converse,
and classical non-vacuity and non-normality benchmarks (including Sorgenfrey's theorem on the full
Sorgenfrey plane), all proved under standard Lean axioms:

- **Relative $F_\sigma$ separation on strictly decreasing graphs**:
  `closure_sorgenfreyLevel_subset_of_strictAnti_homeomorph_prod_separated` and
  `isRelativelyFσ_of_strictAnti_homeomorph_prod_separated` establish `\label{clm:closure}` and
  `\label{lem:fsigma}` for a strictly decreasing Euclidean homeomorphism $f : X \simeq_t Y$
  between arbitrary $X, Y \subseteq \mathbb{R}$ when the Sorgenfrey graphs of $f|_A$ and
  $f|_{X \setminus A}$ are separated by disjoint open subsets of $X[\leq] \times Y[\leq]$;
  `isRelativelyFσ_of_separated_sorgenfreyGraph` and
  `isRelativelyFσ_of_strictAnti_homeomorph_separated` provide the diagonal `SorgenfreySquare X`
  specializations.
- **Normality partial converses and Baumgartner's Axiom**:
  `hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph` and
  `isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph` prove that if $(X[\leq])^2$ is
  normal and $X$ admits a strictly decreasing self-homeomorphism, then every subset of $X$ is
  relatively $G_\delta$ (and $X$ is a $Q$-set when $X$ is uncountable);
  `exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti`
  and `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti` (together with
  their subspace forms) remove Euclidean continuity at the cost of a countable subset
  $C \subseteq X$; `not_isQSet_rat_with_strictAnti_homeomorph` witnesses that uncountability is
  necessary for `IsQSet` on $\mathbb{Q}$; and
  `exists_uncountable_isQSet_subset_of_baumgartnerAxiom` deduces under `Order.BaumgartnerAxiom` that
  every uncountable $X \subseteq \mathbb{R}$ with $(X[\leq])^2$ normal contains an uncountable
  $Q$-set.
- **$\lambda$-sets and pseudonormality of $(X[\leq])^2$**:
  `hasCoveringProperty_sdiff_proj_of_isLambdaSet` and
  `isPseudonormalSpace_sorgenfreySquare_of_isLambdaSet` prove that $(X[\leq])^2$ is pseudonormal
  whenever $X$ is a $\lambda$-set, while
  `isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph` establishes the
  converse when $X$ admits a strictly decreasing Euclidean self-homeomorphism.
- **Classical and non-vacuity benchmarks**:
  `not_isPseudonormalSpace_sorgenfreySquare_univ` and `not_normalSpace_sorgenfreySquare_univ`
  recover Sorgenfrey's theorem that $(\mathbb{R}[\leq])^2$ is neither pseudonormal nor normal, while
  `normalSpace_sorgenfreySquare_countable`, `normalSpace_sorgenfreySquare_rat`,
  `isPseudonormalSpace_sorgenfreySquare_rat`, `not_isQSet_rat_with_strictAnti_homeomorph`, and
  `exists_infinite_normalSpace_sorgenfreySquare_strictAnti_homeomorph` witness joint non-vacuity on
  countable dense subsets such as $\mathbb{Q} \subseteq \mathbb{R}$.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2511_12327`:

- `sorgenfreyProdBasicNhds`, `sorgenfreyProdGraph`
- `closure_sorgenfreyLevel_subset_of_strictAnti_homeomorph_prod_separated`
- `isRelativelyFσ_of_strictAnti_homeomorph_prod_separated`
- `isRelativelyFσ_of_separated_sorgenfreyGraph`
- `isRelativelyFσ_of_strictAnti_homeomorph_separated`
- `hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`
- `isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`
- `exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normal_sorgenfrey_subset_strictAnti`
- `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_subset_strictAnti`
- `exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti`
- `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti`
- `exists_uncountable_isQSet_subset_of_baumgartnerAxiom`
- `hasCoveringProperty_sdiff_proj_of_isLambdaSet`
- `isPseudonormalSpace_sorgenfreySquare_of_isLambdaSet`
- `isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph`
- `not_isPseudonormalSpace_sorgenfreySquare_univ`
- `not_normalSpace_sorgenfreySquare_univ`
- `normalSpace_sorgenfreySquare_countable`
- `normalSpace_sorgenfreySquare_rat`
- `isPseudonormalSpace_sorgenfreySquare_rat`
- `not_isQSet_rat_with_strictAnti_homeomorph`
- `exists_infinite_normalSpace_sorgenfreySquare_strictAnti_homeomorph`

## Source correspondence

- Section 2 (`main.tex`, lines 299–369):
  - `\label{clm:closure}` (`main.tex:315-317`):
    `closure_sorgenfreyLevel_subset_of_strictAnti_homeomorph_prod_separated`.
  - `\label{lem:fsigma}` (`main.tex:299-333`):
    `isRelativelyFσ_of_strictAnti_homeomorph_prod_separated`,
    `isRelativelyFσ_of_separated_sorgenfreyGraph`,
    `isRelativelyFσ_of_strictAnti_homeomorph_separated`.
  - `\label{normalconverse}` (`main.tex:335-340`):
    `hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`,
    `isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph`,
    `not_isQSet_rat_with_strictAnti_homeomorph`.
  - `\label{Prop2.5}` (`main.tex:342-364`):
    `exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normal_sorgenfrey_subset_strictAnti`,
    `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_subset_strictAnti`,
    `exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti`, and
  `exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti`.
  - `\label{BA}` (`main.tex:366-369`):
    `exists_uncountable_isQSet_subset_of_baumgartnerAxiom`.
- Section 3 (`main.tex`, lines 603–657):
  - $\lambda$-set pseudonormality theorem and internal covering claim (`main.tex:603-649`):
    `hasCoveringProperty_sdiff_proj_of_isLambdaSet`,
    `isPseudonormalSpace_sorgenfreySquare_of_isLambdaSet`.
  - Strictly decreasing Euclidean homeomorphism converse (`main.tex:652-657`):
    `isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph`.

## Formalization notes

Under the paper's uncountable definition of $Q$-set (`main.tex:247`, `IsQSet`), countable subsets
such as $\mathbb{Q} \subseteq \mathbb{R}$ have normal Sorgenfrey square and admit strictly
decreasing Euclidean self-homeomorphisms, yet fail `IsQSet` (see
`not_isQSet_rat_with_strictAnti_homeomorph`). Accordingly, we formalize both the unguarded relative
$G_\delta$ statements (`HasEverySubsetRelativelyGδ`) and the `IsQSet` statements with the tacit
uncountability hypothesis made explicit.
-/

public section

namespace Papers.arxiv_2511_12327

open Filter _root_.Set Topology PaperLib
open scoped Cardinal

/-! ### Relative $F_\sigma$ Separation on Strictly Decreasing Graphs -/

/-- The basic Sorgenfrey rectangle $U(z, r) \cap (X \times Y)$ inside the product
`SorgenfreySubspace X × SorgenfreySubspace Y`. -/
def sorgenfreyProdBasicNhds (X Y : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    Set (SorgenfreySubspace X × SorgenfreySubspace Y) :=
  {w | (w.1.valReal, w.2.valReal) ∈ sorgenfreyBasicNhds z r}

lemma sorgenfreyProdBasicNhds_def (X Y : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    sorgenfreyProdBasicNhds X Y z r =
      {w | (w.1.valReal, w.2.valReal) ∈ sorgenfreyBasicNhds z r} := by rfl

@[simp, grind =] lemma mem_sorgenfreyProdBasicNhds_iff {X Y : Set ℝ} {z : ℝ × ℝ} {r : ℝ}
    {w : SorgenfreySubspace X × SorgenfreySubspace Y} :
    w ∈ sorgenfreyProdBasicNhds X Y z r ↔
      (z.1 ≤ w.1.valReal ∧ w.1.valReal < z.1 + r) ∧
        (z.2 ≤ w.2.valReal ∧ w.2.valReal < z.2 + r) := by rfl

/-- On the diagonal $Y = X$, `sorgenfreyProdBasicNhds` coincides with
`sorgenfreySquareBasicNhds`. -/
lemma sorgenfreyProdBasicNhds_self (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    sorgenfreyProdBasicNhds X X z r = sorgenfreySquareBasicNhds X z r := by rfl

/-- Monotonicity of `sorgenfreyProdBasicNhds` in the radius $r$. -/
theorem sorgenfreyProdBasicNhds_mono {X Y : Set ℝ} {z : ℝ × ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    sorgenfreyProdBasicNhds X Y z r₁ ⊆ sorgenfreyProdBasicNhds X Y z r₂ := by
  intro w hw
  simp only [mem_sorgenfreyProdBasicNhds_iff] at hw ⊢
  exact ⟨⟨hw.1.1, by linarith⟩, ⟨hw.2.1, by linarith⟩⟩

/-- At every point $w \in X[\leq] \times Y[\leq]$, the basic Sorgenfrey rectangles
`sorgenfreyProdBasicNhds X Y (w.1.valReal, w.2.valReal) r` ($r > 0$) form a neighborhood basis of
$w$. -/
theorem hasBasis_nhds_sorgenfreyProdBasicNhds {X Y : Set ℝ}
    (w : SorgenfreySubspace X × SorgenfreySubspace Y) :
    (𝓝 w).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ sorgenfreyProdBasicNhds X Y (w.1.valReal, w.2.valReal) r) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [nhds_prod_eq, isInducing_point.nhds_eq_comap, isInducing_point.nhds_eq_comap,
    ((TopologicalSpace.SorgenfreyLine.hasBasis_nhds_Ico w.1.point).comap _).prod
      ((TopologicalSpace.SorgenfreyLine.hasBasis_nhds_Ico w.2.point).comap _) |>.mem_iff]
  constructor
  · rintro ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hsub⟩
    let r : ℝ := min (b₁.toReal - w.1.valReal) (b₂.toReal - w.2.valReal)
    refine ⟨r, lt_min (sub_pos.mpr hb₁) (sub_pos.mpr hb₂), fun u hu ↦ hsub ⟨?_, ?_⟩⟩
    · simp only [Set.mem_preimage, Set.mem_Ico,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal]
      have hle : r ≤ b₁.toReal - w.1.valReal := min_le_left _ _
      simp only [mem_sorgenfreyProdBasicNhds_iff, SorgenfreySubspace.valReal_def] at hu hle
      exact ⟨hu.1.1, by linarith [hu.1.2]⟩
    · simp only [Set.mem_preimage, Set.mem_Ico,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal]
      have hle : r ≤ b₂.toReal - w.2.valReal := min_le_right _ _
      simp only [mem_sorgenfreyProdBasicNhds_iff, SorgenfreySubspace.valReal_def] at hu hle
      exact ⟨hu.2.1, by linarith [hu.2.2]⟩
  · rintro ⟨r, hr, hsub⟩
    refine ⟨(w.1.point + TopologicalSpace.SorgenfreyLine.ofReal r,
        w.2.point + TopologicalSpace.SorgenfreyLine.ofReal r), ⟨?_, ?_⟩, ?_⟩
    · rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add, TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
    · rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add, TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
    · intro u hu
      apply hsub
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_Ico,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hu
      exact hu

/-- Countable neighborhood basis of $w \in X[\leq] \times Y[\leq]$ with radii $\frac{1}{n + 1}$
($n \in \mathbb{N}$). -/
theorem hasBasis_nhds_sorgenfreyProdBasicNhds_nat {X Y : Set ℝ}
    (w : SorgenfreySubspace X × SorgenfreySubspace Y) :
    (𝓝 w).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ sorgenfreyProdBasicNhds X Y (w.1.valReal, w.2.valReal) (1 / ((n : ℝ) + 1))) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [(hasBasis_nhds_sorgenfreyProdBasicNhds w).mem_iff]
  constructor
  · rintro ⟨r, hr, hsub⟩
    rcases exists_nat_one_div_lt hr with ⟨n, hn⟩
    exact ⟨n, trivial, (sorgenfreyProdBasicNhds_mono hn.le).trans hsub⟩
  · rintro ⟨n, -, hsub⟩
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩

/-- Openness in `SorgenfreySubspace X × SorgenfreySubspace Y` characterized via positive-radius
basic Sorgenfrey rectangles. -/
theorem isOpen_sorgenfreyProd_iff {X Y : Set ℝ}
    {U : Set (SorgenfreySubspace X × SorgenfreySubspace Y)} :
    IsOpen U ↔ ∀ w ∈ U, ∃ r > 0, sorgenfreyProdBasicNhds X Y (w.1.valReal, w.2.valReal) r ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun w _ ↦ by simpa using (hasBasis_nhds_sorgenfreyProdBasicNhds w).mem_iff

/-- Openness in `SorgenfreySubspace X × SorgenfreySubspace Y` characterized via basic Sorgenfrey
rectangles of radius $\frac{1}{n + 1}$ ($n \in \mathbb{N}$). -/
theorem isOpen_sorgenfreyProd_iff_nat {X Y : Set ℝ}
    {U : Set (SorgenfreySubspace X × SorgenfreySubspace Y)} :
    IsOpen U ↔
      ∀ w ∈ U, ∃ n : ℕ,
        sorgenfreyProdBasicNhds X Y (w.1.valReal, w.2.valReal) (1 / ((n : ℝ) + 1)) ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun w _ ↦ ?_
  simpa using (hasBasis_nhds_sorgenfreyProdBasicNhds_nat w).mem_iff

/-- The graph $G_f = \{(a, f(a)) \mid a \in A\}$ inside
`SorgenfreySubspace X × SorgenfreySubspace Y` of a function $f : A \to \mathbb{R}$ with
$A \subseteq X$ and $f(A) \subseteq Y$. -/
def sorgenfreyProdGraph {X Y A : Set ℝ} (hAX : A ⊆ X) (f : A → ℝ) (hfY : ∀ a : A, f a ∈ Y) :
    Set (SorgenfreySubspace X × SorgenfreySubspace Y) :=
  {z | ∃ a : A, z = (mkOfMem a.1 (hAX a.2), mkOfMem (f a) (hfY a))}

lemma sorgenfreyProdGraph_def {X Y A : Set ℝ} (hAX : A ⊆ X) (f : A → ℝ)
    (hfY : ∀ a : A, f a ∈ Y) :
    sorgenfreyProdGraph hAX f hfY =
      {z | ∃ a : A, z = (mkOfMem a.1 (hAX a.2), mkOfMem (f a) (hfY a))} := by rfl

@[simp, grind =] lemma mem_sorgenfreyProdGraph_iff {X Y A : Set ℝ} {hAX : A ⊆ X} {f : A → ℝ}
    {hfY : ∀ a : A, f a ∈ Y} {z : SorgenfreySubspace X × SorgenfreySubspace Y} :
    z ∈ sorgenfreyProdGraph hAX f hfY ↔ ∃ a : A, z.1.valReal = a.1 ∧ z.2.valReal = f a := by
  simp only [sorgenfreyProdGraph, Set.mem_ofPred_eq]
  refine exists_congr fun a ↦ ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact Prod.ext (SorgenfreySubspace.valReal_injective h₁)
    (SorgenfreySubspace.valReal_injective h₂)

/-- On the diagonal $Y = X$, `sorgenfreyProdGraph` coincides with `sorgenfreyGraph`. -/
lemma sorgenfreyProdGraph_self {X A : Set ℝ} (hAX : A ⊆ X) (f : A → ℝ)
    (hfX : ∀ a : A, f a ∈ X) :
    sorgenfreyProdGraph hAX f hfX = sorgenfreyGraph hAX f hfX := by rfl

/-- Internal Euclidean closure claim for strictly decreasing homeomorphisms between subsets of
$\mathbb{R}$: if $f : X \simeq_t Y$ is strictly decreasing, $U$ and $V$ are disjoint subsets of
$X[\leq] \times Y[\leq]$ with $V$ open and containing the Sorgenfrey graph of $f|_{X \setminus A}$,
then for every $m \in \mathbb{N}$ the Euclidean closure in $X$ of the level set
$A_m = \{x \in X \cap A \mid U((x, f(x)), \frac{1}{m + 1}) \subseteq U\}$ is contained in
$X \cap A$. -/
theorem closure_sorgenfreyLevel_subset_of_strictAnti_homeomorph_prod_separated
    {X Y A : Set ℝ} (f : X ≃ₜ Y) (hf : StrictAnti f)
    {U V : Set (SorgenfreySubspace X × SorgenfreySubspace Y)} (hV : IsOpen V)
    (hGB : sorgenfreyProdGraph Set.sdiff_subset (fun b : ↥(X \ A) ↦ (f ⟨b.1, b.2.1⟩ : ℝ))
      (fun b : ↥(X \ A) ↦ (f ⟨b.1, b.2.1⟩).2) ⊆ V)
    (hdisj : Disjoint U V) (m : ℕ) :
    closure ({x : X | (x : ℝ) ∈ A ∧
      sorgenfreyProdBasicNhds X Y (x.1, (f x : ℝ)) (1 / ((m : ℝ) + 1)) ⊆ U} : Set X) ⊆
      {x : X | (x : ℝ) ∈ A} := by
  intro b hb_cl
  change (b : ℝ) ∈ A
  by_contra hb_notA
  let b' : ↥(X \ A) := ⟨b.1, b.2, hb_notA⟩
  have hb'b : (⟨b'.1, b'.2.1⟩ : X) = b := Subtype.ext rfl
  let q₀ : SorgenfreySubspace X × SorgenfreySubspace Y :=
    (mkOfMem b.1 b.2, mkOfMem (f b : ℝ) (f b).2)
  have hq₀GB : q₀ ∈ sorgenfreyProdGraph Set.sdiff_subset
      (fun x : ↥(X \ A) ↦ (f ⟨x.1, x.2.1⟩ : ℝ))
      (fun x : ↥(X \ A) ↦ (f ⟨x.1, x.2.1⟩).2) := by
    refine mem_sorgenfreyProdGraph_iff.mpr ⟨b', ?_, ?_⟩
    · simp [q₀, b']
    · simp [q₀, hb'b]
  rcases isOpen_sorgenfreyProd_iff.mp hV q₀ (hGB hq₀GB) with ⟨r, hr_pos, hrV⟩
  have hrV' : sorgenfreyProdBasicNhds X Y (b.1, (f b : ℝ)) r ⊆ V := by
    simpa [q₀] using hrV
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let ε : ℝ := min δ r
  have hε_pos : 0 < ε := lt_min hδ_pos hr_pos
  have hε_δ : ε ≤ δ := min_le_left δ r
  have hε_r : ε ≤ r := min_le_right δ r
  have hf_cont : Continuous (fun x : X ↦ (f x : ℝ)) := continuous_subtype_val.comp f.continuous
  let W : Set X := {x : X | |x.1 - b.1| < ε ∧ |(f x : ℝ) - (f b : ℝ)| < ε}
  have hW_open : IsOpen W :=
    (isOpen_Iio.preimage (continuous_subtype_val.sub continuous_const).abs).inter
      (isOpen_Iio.preimage (hf_cont.sub continuous_const).abs)
  have hbW : b ∈ W := by
    change |b.1 - b.1| < ε ∧ |(f b : ℝ) - (f b : ℝ)| < ε
    simp [hε_pos]
  rcases mem_closure_iff.mp hb_cl W hW_open hbW with ⟨a, haW, haAm⟩
  rcases abs_lt.mp haW.1 with ⟨hab_lo, hab_hi⟩
  rcases abs_lt.mp haW.2 with ⟨hfab_lo, hfab_hi⟩
  have haA : (a : ℝ) ∈ A := haAm.1
  have haU : sorgenfreyProdBasicNhds X Y (a.1, (f a : ℝ)) δ ⊆ U := haAm.2
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · have hba_real : b.1 < a.1 := Subtype.coe_lt_coe.mpr hlt
    have hfab : (f a : ℝ) < (f b : ℝ) := hf hlt
    let p : SorgenfreySubspace X × SorgenfreySubspace Y :=
      (mkOfMem a.1 a.2, mkOfMem (f b : ℝ) (f b).2)
    have hpU : p ∈ U := by
      apply haU
      simp only [p, mem_sorgenfreyProdBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨hfab.le, by linarith⟩⟩
    have hpV : p ∈ V := by
      apply hrV'
      simp only [p, mem_sorgenfreyProdBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
      exact ⟨⟨hba_real.le, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    exact Set.disjoint_left.mp hdisj hpU hpV
  · exact hb_notA haA
  · have hab_real : a.1 < b.1 := Subtype.coe_lt_coe.mpr hgt
    have hfba : (f b : ℝ) < (f a : ℝ) := hf hgt
    let q : SorgenfreySubspace X × SorgenfreySubspace Y :=
      (mkOfMem b.1 b.2, mkOfMem (f a : ℝ) (f a).2)
    have hqU : q ∈ U := by
      apply haU
      simp only [q, mem_sorgenfreyProdBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
      exact ⟨⟨hab_real.le, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have hqV : q ∈ V := by
      apply hrV'
      simp only [q, mem_sorgenfreyProdBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨hfba.le, by linarith⟩⟩
    exact Set.disjoint_left.mp hdisj hqU hqV

/-- Relative $F_\sigma$ separation lemma for strictly decreasing Euclidean homeomorphisms
$f : X \simeq_t Y$ between subsets $X, Y \subseteq \mathbb{R}$: if $A \subseteq X$ and the
Sorgenfrey graphs of $f|_A$ and $f|_{X \setminus A}$ inside
`SorgenfreySubspace X × SorgenfreySubspace Y` are separated by disjoint Sorgenfrey-open sets
$U$ and $V$, then $A$ is relatively $F_\sigma$ in $X$ in the Euclidean topology. -/
theorem isRelativelyFσ_of_strictAnti_homeomorph_prod_separated {X Y A : Set ℝ} (f : X ≃ₜ Y)
    (hf : StrictAnti f) (hAX : A ⊆ X)
    {U V : Set (SorgenfreySubspace X × SorgenfreySubspace Y)} (hU : IsOpen U) (hV : IsOpen V)
    (hGA : sorgenfreyProdGraph hAX (fun a : A ↦ (f ⟨a.1, hAX a.2⟩ : ℝ))
      (fun a : A ↦ (f ⟨a.1, hAX a.2⟩).2) ⊆ U)
    (hGB : sorgenfreyProdGraph Set.sdiff_subset (fun b : ↥(X \ A) ↦ (f ⟨b.1, b.2.1⟩ : ℝ))
      (fun b : ↥(X \ A) ↦ (f ⟨b.1, b.2.1⟩).2) ⊆ V)
    (hdisj : Disjoint U V) :
    IsRelativelyFσ X A := by
  let A_m : ℕ → Set X := fun m ↦
    {x : X | (x : ℝ) ∈ A ∧
      sorgenfreyProdBasicNhds X Y (x.1, (f x : ℝ)) (1 / ((m : ℝ) + 1)) ⊆ U}
  rw [isRelativelyFσ_iff]
  refine ⟨fun m ↦ closure (A_m m), fun _ ↦ isClosed_closure, Set.Subset.antisymm ?_ ?_⟩
  · intro x hxA
    let a : A := ⟨x.1, hxA⟩
    have hax : (⟨a.1, hAX a.2⟩ : X) = x := Subtype.ext rfl
    let p : SorgenfreySubspace X × SorgenfreySubspace Y :=
      (mkOfMem x.1 x.2, mkOfMem (f x : ℝ) (f x).2)
    have hpGA : p ∈ sorgenfreyProdGraph hAX (fun a : A ↦ (f ⟨a.1, hAX a.2⟩ : ℝ))
        (fun a : A ↦ (f ⟨a.1, hAX a.2⟩).2) :=
      mem_sorgenfreyProdGraph_iff.mpr ⟨a, rfl, by simp [p, hax]⟩
    rcases isOpen_sorgenfreyProd_iff_nat.mp hU p (hGA hpGA) with ⟨m, hmU⟩
    have hmU' : sorgenfreyProdBasicNhds X Y (x.1, (f x : ℝ)) (1 / ((m : ℝ) + 1)) ⊆ U := by
      simpa [p] using hmU
    exact Set.mem_iUnion.mpr ⟨m, subset_closure ⟨hxA, hmU'⟩⟩
  · exact Set.iUnion_subset fun m ↦
      closure_sorgenfreyLevel_subset_of_strictAnti_homeomorph_prod_separated
        f hf hV hGB hdisj m

/-- For a subset $Y \subseteq X$ of $\mathbb{R}$, a strictly decreasing map $f : Y \to \mathbb{R}$
with $f(Y) \subseteq X$, and any subset $A \subseteq Y$, the restricted Sorgenfrey graphs of
$f|_A$ and $f|_{Y \setminus A}$ are closed and disjoint in `SorgenfreySquare X`. -/
private lemma isClosed_and_disjoint_restricted_sorgenfreyGraph {X Y A : Set ℝ} (hYX : Y ⊆ X)
    (hAY : A ⊆ Y) {f : Y → ℝ} (hfX : ∀ y : Y, f y ∈ X) (hf : StrictAnti f) :
    IsClosed (sorgenfreyGraph (hAY.trans hYX) (fun a : A ↦ f ⟨a.1, hAY a.2⟩)
      (fun a : A ↦ hfX ⟨a.1, hAY a.2⟩)) ∧
    IsClosed (sorgenfreyGraph (Set.sdiff_subset.trans hYX)
      (fun b : ↥(Y \ A) ↦ f ⟨b.1, b.2.1⟩) (fun b : ↥(Y \ A) ↦ hfX ⟨b.1, b.2.1⟩)) ∧
    Disjoint
      (sorgenfreyGraph (hAY.trans hYX) (fun a : A ↦ f ⟨a.1, hAY a.2⟩)
        (fun a : A ↦ hfX ⟨a.1, hAY a.2⟩))
      (sorgenfreyGraph (Set.sdiff_subset.trans hYX)
        (fun b : ↥(Y \ A) ↦ f ⟨b.1, b.2.1⟩) (fun b : ↥(Y \ A) ↦ hfX ⟨b.1, b.2.1⟩)) := by
  have hsubA :
      sorgenfreyGraph (hAY.trans hYX) (fun a : A ↦ f ⟨a.1, hAY a.2⟩)
        (fun a : A ↦ hfX ⟨a.1, hAY a.2⟩) ⊆
      sorgenfreyGraph hYX f hfX := by
    intro z hz
    rcases mem_sorgenfreyGraph_iff.mp hz with ⟨a, hz₁, hz₂⟩
    exact mem_sorgenfreyGraph_iff.mpr ⟨⟨a.1, hAY a.2⟩, hz₁, hz₂⟩
  have hsubB :
      sorgenfreyGraph (Set.sdiff_subset.trans hYX) (fun b : ↥(Y \ A) ↦ f ⟨b.1, b.2.1⟩)
        (fun b : ↥(Y \ A) ↦ hfX ⟨b.1, b.2.1⟩) ⊆
      sorgenfreyGraph hYX f hfX := by
    intro z hz
    rcases mem_sorgenfreyGraph_iff.mp hz with ⟨b, hz₁, hz₂⟩
    exact mem_sorgenfreyGraph_iff.mpr ⟨⟨b.1, b.2.1⟩, hz₁, hz₂⟩
  refine ⟨isClosed_of_subset_sorgenfreyGraph_of_strictAnti hYX hfX hf hsubA,
    isClosed_of_subset_sorgenfreyGraph_of_strictAnti hYX hfX hf hsubB, ?_⟩
  rw [Set.disjoint_left]
  intro z hzA hzB
  rcases mem_sorgenfreyGraph_iff.mp hzA with ⟨a, hz₁a, -⟩
  rcases mem_sorgenfreyGraph_iff.mp hzB with ⟨b, hz₁b, -⟩
  have hba : b.1 = a.1 := hz₁b.symm.trans hz₁a
  exact b.2.2 (hba ▸ a.2)

/-- Relative $F_\sigma$ separation principle for strictly decreasing maps: let $Y \subseteq X$ be
subsets of $\mathbb{R}$, let $f : Y \to \mathbb{R}$ be strictly decreasing and Euclidean-continuous
with $f(Y) \subseteq X$, and let $A \subseteq Y$. If the Sorgenfrey graphs of $f|_A$ and
$f|_{Y \setminus A}$ inside `SorgenfreySquare X` are contained in disjoint open sets $U$ and $V$,
then $A$ is relatively $F_\sigma$ in $Y$. -/
theorem isRelativelyFσ_of_separated_sorgenfreyGraph {X Y A : Set ℝ} (hYX : Y ⊆ X) (hAY : A ⊆ Y)
    {f : Y → ℝ} (hfX : ∀ y : Y, f y ∈ X) (hf_anti : StrictAnti f) (hf_cont : Continuous f)
    {U V : Set (SorgenfreySquare X)} (hU : IsOpen U) (hV : IsOpen V)
    (hGA : sorgenfreyGraph (hAY.trans hYX) (fun a : A ↦ f ⟨a.1, hAY a.2⟩)
      (fun a : A ↦ hfX ⟨a.1, hAY a.2⟩) ⊆ U)
    (hGB : sorgenfreyGraph (Set.sdiff_subset.trans hYX) (fun b : ↥(Y \ A) ↦ f ⟨b.1, b.2.1⟩)
      (fun b : ↥(Y \ A) ↦ hfX ⟨b.1, b.2.1⟩) ⊆ V)
    (hdisj : Disjoint U V) :
    IsRelativelyFσ Y A := by
  let A_n : ℕ → Set Y := fun n ↦
    {y : Y | (y : ℝ) ∈ A ∧
      sorgenfreySquareBasicNhds X (y.1, f y) (1 / ((n : ℝ) + 1)) ⊆ U}
  rw [isRelativelyFσ_iff]
  refine ⟨fun n ↦ closure (A_n n), fun _ ↦ isClosed_closure, Set.Subset.antisymm ?_ ?_⟩
  · intro y hyA
    let a : A := ⟨y.1, hyA⟩
    have hay : (⟨a.1, hAY a.2⟩ : Y) = y := Subtype.ext rfl
    let p : SorgenfreySquare X := (mkOfMem y.1 (hYX y.2), mkOfMem (f y) (hfX y))
    have hpGA : p ∈ sorgenfreyGraph (hAY.trans hYX) (fun a : A ↦ f ⟨a.1, hAY a.2⟩)
        (fun a : A ↦ hfX ⟨a.1, hAY a.2⟩) :=
      mem_sorgenfreyGraph_iff.mpr ⟨a, rfl, by simp [p, hay]⟩
    rcases isOpen_sorgenfreySquare_iff_nat.mp hU p (hGA hpGA) with ⟨n, hnU⟩
    have hnU' : sorgenfreySquareBasicNhds X (y.1, f y) (1 / ((n : ℝ) + 1)) ⊆ U := by
      simpa [p] using hnU
    exact Set.mem_iUnion.mpr ⟨n, subset_closure ⟨hyA, hnU'⟩⟩
  · refine Set.iUnion_subset fun n b hb_cl ↦ ?_
    change (b : ℝ) ∈ A
    by_contra hb_notA
    let b' : ↥(Y \ A) := ⟨b.1, b.2, hb_notA⟩
    have hb'b : (⟨b'.1, b'.2.1⟩ : Y) = b := Subtype.ext rfl
    let q₀ : SorgenfreySquare X := (mkOfMem b.1 (hYX b.2), mkOfMem (f b) (hfX b))
    have hq₀GB : q₀ ∈ sorgenfreyGraph (Set.sdiff_subset.trans hYX)
        (fun x : ↥(Y \ A) ↦ f ⟨x.1, x.2.1⟩) (fun x : ↥(Y \ A) ↦ hfX ⟨x.1, x.2.1⟩) := by
      refine mem_sorgenfreyGraph_iff.mpr ⟨b', ?_, ?_⟩
      · simp [q₀, b']
      · simp [q₀, hb'b]
    rcases isOpen_sorgenfreySquare_iff.mp hV q₀ (hGB hq₀GB) with ⟨r, hr_pos, hrV⟩
    have hrV' : sorgenfreySquareBasicNhds X (b.1, f b) r ⊆ V := by
      simpa [q₀] using hrV
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let ε : ℝ := min δ r
    have hε_pos : 0 < ε := lt_min hδ_pos hr_pos
    have hε_δ : ε ≤ δ := min_le_left δ r
    have hε_r : ε ≤ r := min_le_right δ r
    let W : Set Y := {y : Y | |y.1 - b.1| < ε ∧ |f y - f b| < ε}
    have hW_open : IsOpen W :=
      (isOpen_Iio.preimage (continuous_subtype_val.sub continuous_const).abs).inter
        (isOpen_Iio.preimage (hf_cont.sub continuous_const).abs)
    have hbW : b ∈ W := by
      change |b.1 - b.1| < ε ∧ |f b - f b| < ε
      simp [hε_pos]
    rcases mem_closure_iff.mp hb_cl W hW_open hbW with ⟨y, hyW, hyAn⟩
    rcases abs_lt.mp hyW.1 with ⟨hyb_lo, hyb_hi⟩
    rcases abs_lt.mp hyW.2 with ⟨hfyb_lo, hfyb_hi⟩
    have hyA : (y : ℝ) ∈ A := hyAn.1
    have hyU : sorgenfreySquareBasicNhds X (y.1, f y) δ ⊆ U := hyAn.2
    rcases lt_trichotomy b y with hlt | rfl | hgt
    · have hby_real : b.1 < y.1 := Subtype.coe_lt_coe.mpr hlt
      have hfyb : f y < f b := hf_anti hlt
      let p : SorgenfreySquare X := (mkOfMem y.1 (hYX y.2), mkOfMem (f b) (hfX b))
      have hpU : p ∈ U := by
        apply hyU
        simp only [p, mem_sorgenfreySquareBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
        exact ⟨⟨le_rfl, by linarith⟩, ⟨hfyb.le, by linarith⟩⟩
      have hpV : p ∈ V := by
        apply hrV'
        simp only [p, mem_sorgenfreySquareBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
        exact ⟨⟨hby_real.le, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      exact Set.disjoint_left.mp hdisj hpU hpV
    · exact hb_notA hyA
    · have hyb_real : y.1 < b.1 := Subtype.coe_lt_coe.mpr hgt
      have hfby : f b < f y := hf_anti hgt
      let q : SorgenfreySquare X := (mkOfMem b.1 (hYX b.2), mkOfMem (f y) (hfX y))
      have hqU : q ∈ U := by
        apply hyU
        simp only [q, mem_sorgenfreySquareBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
        exact ⟨⟨hyb_real.le, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      have hqV : q ∈ V := by
        apply hrV'
        simp only [q, mem_sorgenfreySquareBasicNhds_iff, SorgenfreySubspace.valReal_mkOfMem]
        exact ⟨⟨le_rfl, by linarith⟩, ⟨hfby.le, by linarith⟩⟩
      exact Set.disjoint_left.mp hdisj hqU hqV

/-- If $X \subseteq \mathbb{R}$ admits a strictly decreasing Euclidean self-homeomorphism
$f : X \simeq_t X$, and for a subset $A \subseteq X$ the Sorgenfrey graphs of $f|_A$ and
$f|_{X \setminus A}$ are separated by disjoint open subsets $U, V$ of `SorgenfreySquare X`, then $A$
is relatively $F_\sigma$ in $X$. -/
theorem isRelativelyFσ_of_strictAnti_homeomorph_separated {X A : Set ℝ} (f : X ≃ₜ X)
    (hf : StrictAnti f) (hAX : A ⊆ X) {U V : Set (SorgenfreySquare X)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hGA : sorgenfreyGraph hAX (fun a : A ↦ (f ⟨a.1, hAX a.2⟩ : ℝ))
      (fun a : A ↦ (f ⟨a.1, hAX a.2⟩).2) ⊆ U)
    (hGB : sorgenfreyGraph Set.sdiff_subset (fun b : ↥(X \ A) ↦ (f ⟨b.1, b.2.1⟩ : ℝ))
      (fun b : ↥(X \ A) ↦ (f ⟨b.1, b.2.1⟩).2) ⊆ V)
    (hdisj : Disjoint U V) :
    IsRelativelyFσ X A :=
  isRelativelyFσ_of_strictAnti_homeomorph_prod_separated f hf hAX hU hV hGA hGB hdisj

/-! ### Partial Converses to Przymusiński's Theorem and Baumgartner's Axiom -/

/-- Universal relative-$G_\delta$ partial converse to Przymusiński's theorem for strictly decreasing
self-homeomorphisms: if `SorgenfreySquare X` is normal and $X \subseteq \mathbb{R}$ admits a
strictly decreasing Euclidean homeomorphism $f : X \simeq_t X$, then every subset of $X$ is
relatively $G_\delta$ in $X$ (without requiring $X$ to be uncountable). -/
theorem hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph
    {X : Set ℝ} (hNorm : NormalSpace (SorgenfreySquare X)) (f : X ≃ₜ X) (hf : StrictAnti f) :
    HasEverySubsetRelativelyGδ X := by
  rw [hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ]
  intro A hAX
  obtain ⟨hGA_cl, hGB_cl, hAB_disj⟩ :=
    isClosed_and_disjoint_restricted_sorgenfreyGraph (X := X) (Y := X) Subset.rfl hAX
      (f := fun x : X ↦ (f x : ℝ)) (fun x ↦ (f x).2) (fun _ _ hlt ↦ hf hlt)
  have : NormalSpace (SorgenfreySquare X) := hNorm
  rcases normal_separation hGA_cl hGB_cl hAB_disj with ⟨U, V, hU, hV, hGAU, hGBV, hUV⟩
  exact isRelativelyFσ_of_strictAnti_homeomorph_separated f hf hAX hU hV hGAU hGBV hUV

/-- Partial converse to Przymusiński's theorem for strictly decreasing self-homeomorphisms: if
$X \subseteq \mathbb{R}$ is uncountable, `SorgenfreySquare X` is normal, and $X$ admits a strictly
decreasing Euclidean homeomorphism $f : X \simeq_t X$, then $X$ is a $Q$-set. -/
theorem isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph {X : Set ℝ}
    (hX : ¬ X.Countable) (hNorm : NormalSpace (SorgenfreySquare X)) (f : X ≃ₜ X)
    (hf : StrictAnti f) :
    IsQSet X :=
  isQSet_iff_not_countable_and_hasEverySubsetRelativelyGδ.mpr
    ⟨hX, hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph hNorm
      f hf⟩

/-- Relative universal-$G_\delta$ partial converse for arbitrary strictly decreasing maps: if
`SorgenfreySquare X` is normal, $Y \subseteq X$, and $f : Y \to X$ is strictly decreasing (not
necessarily Euclidean-continuous), then there exists a countable subset $C \subseteq Y$ such that
every subset of $Y \setminus C$ is relatively $G_\delta$ in $Y \setminus C$. -/
theorem exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normal_sorgenfrey_subset_strictAnti
    {X Y : Set ℝ} (hNorm : NormalSpace (SorgenfreySquare X)) (hYX : Y ⊆ X) (f : Y → X)
    (hf : StrictAnti f) :
    ∃ C : Set ℝ, C ⊆ Y ∧ C.Countable ∧ HasEverySubsetRelativelyGδ (Y \ C) := by
  have hfR : StrictAnti (fun y : Y ↦ (f y : ℝ)) := fun _ _ hlt ↦ hf hlt
  obtain ⟨C, Z, e, hCY, hC_cnt, -, he_eq⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hfR
  refine ⟨C, hCY, hC_cnt, ?_⟩
  let Y' : Set ℝ := Y \ C
  have hY'X : Y' ⊆ X := Set.sdiff_subset.trans hYX
  let g : Y' → ℝ := fun y ↦ (f ⟨y.1, y.2.1⟩ : ℝ)
  have hgX : ∀ y : Y', g y ∈ X := fun y ↦ (f ⟨y.1, y.2.1⟩).2
  have hg_anti : StrictAnti g := fun _ _ hlt ↦ hf (Subtype.mk_lt_mk.mpr hlt)
  have hg_cont : Continuous g :=
    (continuous_subtype_val.comp e.continuous).congr fun y ↦ he_eq y
  rw [hasEverySubsetRelativelyGδ_iff_forall_isRelativelyFσ]
  intro A hAY'
  obtain ⟨hGA_cl, hGB_cl, hAB_disj⟩ :=
    isClosed_and_disjoint_restricted_sorgenfreyGraph hY'X hAY' hgX hg_anti
  have : NormalSpace (SorgenfreySquare X) := hNorm
  rcases normal_separation hGA_cl hGB_cl hAB_disj with ⟨U, V, hU, hV, hGAU, hGBV, hUV⟩
  exact isRelativelyFσ_of_separated_sorgenfreyGraph hY'X hAY' hgX hg_anti hg_cont
    hU hV hGAU hGBV hUV

/-- Relative normality partial converse for arbitrary strictly decreasing maps: if
`SorgenfreySquare X` is normal, $Y \subseteq X$ is uncountable, and $f : Y \to X$ is strictly
decreasing (not necessarily Euclidean-continuous), then there exists a countable subset
$C \subseteq Y$ such that $Y \setminus C$ is a $Q$-set. -/
theorem exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_subset_strictAnti
    {X Y : Set ℝ} (hY : ¬ Y.Countable) (hNorm : NormalSpace (SorgenfreySquare X)) (hYX : Y ⊆ X)
    (f : Y → X) (hf : StrictAnti f) :
    ∃ C : Set ℝ, C ⊆ Y ∧ C.Countable ∧ IsQSet (Y \ C) := by
  obtain ⟨C, hCY, hC_cnt, hGδ⟩ :=
    exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normal_sorgenfrey_subset_strictAnti
      hNorm hYX f hf
  refine ⟨C, hCY, hC_cnt, isQSet_iff_not_countable_and_hasEverySubsetRelativelyGδ.mpr ⟨?_, hGδ⟩⟩
  intro hYC_cnt
  exact hY ((hYC_cnt.union hC_cnt).mono (Set.subset_sdiff_union Y C))

/-- Universal relative-$G_\delta$ partial converse to Przymusiński's theorem for arbitrary strictly
decreasing self-maps: if `SorgenfreySquare X` is normal and $f : X \to X$ is strictly decreasing
(not necessarily Euclidean-continuous), then every subset of $X \setminus C$ is relatively
$G_\delta$ in $X \setminus C$ for some countable subset $C \subseteq X$. -/
theorem
  exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti
    {X : Set ℝ} (hNorm : NormalSpace (SorgenfreySquare X)) (f : X → X) (hf : StrictAnti f) :
    ∃ C : Set ℝ, C ⊆ X ∧ C.Countable ∧ HasEverySubsetRelativelyGδ (X \ C) :=
  exists_countable_sdiff_hasEverySubsetRelativelyGδ_of_normal_sorgenfrey_subset_strictAnti
    hNorm Subset.rfl f hf

/-- Partial converse to Przymusiński's theorem for arbitrary strictly decreasing self-maps: if
$X \subseteq \mathbb{R}$ is uncountable, `SorgenfreySquare X` is normal, and $f : X \to X$ is
strictly decreasing (not necessarily Euclidean-continuous), then $X \setminus C$ is a $Q$-set for
some countable subset $C \subseteq X$. -/
theorem exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_strictAnti {X : Set ℝ}
    (hX : ¬ X.Countable) (hNorm : NormalSpace (SorgenfreySquare X)) (f : X → X)
    (hf : StrictAnti f) :
    ∃ C : Set ℝ, C ⊆ X ∧ C.Countable ∧ IsQSet (X \ C) :=
  exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_subset_strictAnti
    hX hNorm Subset.rfl f hf

/-- Under Baumgartner's Axiom (`Order.BaumgartnerAxiom`), every uncountable subset
$X \subseteq \mathbb{R}$ whose Sorgenfrey square `SorgenfreySquare X` is normal contains an
uncountable $Q$-set $Y \subseteq X$. -/
theorem exists_uncountable_isQSet_subset_of_baumgartnerAxiom (hBA : Order.BaumgartnerAxiom)
    {X : Set ℝ} (hX : ¬ X.Countable) (hNorm : NormalSpace (SorgenfreySquare X)) :
    ∃ Y : Set ℝ, Y ⊆ X ∧ ¬ Y.Countable ∧ IsQSet Y := by
  obtain ⟨Y₀, f₀, hY₀_sub, hY₀_mk, hf₀_anti, -⟩ :=
    hBA.exists_subset_mk_eq_aleph_one_strictAnti_bijective hX
  have hY₀_unc : ¬ Y₀.Countable := by
    intro hY₀_cnt
    have hle : Cardinal.mk Y₀ ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hY₀_cnt
    rw [hY₀_mk] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  let f : Y₀ → X := fun y ↦ ⟨(f₀ y : ℝ), hY₀_sub (f₀ y).2⟩
  have hf_anti : StrictAnti f := fun _ _ hlt ↦ hf₀_anti hlt
  obtain ⟨C, -, -, hQ⟩ :=
    exists_countable_sdiff_isQSet_of_normalSpace_sorgenfreySquare_of_subset_strictAnti
      hY₀_unc hNorm hY₀_sub f hf_anti
  exact ⟨Y₀ \ C, Set.sdiff_subset.trans hY₀_sub, hQ.not_countable, hQ⟩

/-! ### $\lambda$-Sets and Pseudonormality of the Sorgenfrey Square -/

/-- Off-projection covering lemma for $\lambda$-sets: if $X \subseteq \mathbb{R}$ is a $\lambda$-set
and $B \subseteq (X[\leq])^2$ is closed and countable, then for any subset
$A \subseteq (X[\leq])^2$, the remainder $W = A \setminus (A_0 \cup A_1)$ obtained by removing the
points whose first or second coordinate meets the corresponding coordinate projection of $B$ has the
covering property with respect to $B$. -/
theorem hasCoveringProperty_sdiff_proj_of_isLambdaSet {X : Set ℝ} (hX : IsLambdaSet X)
    {A B : Set (SorgenfreySquare X)} (hB : IsClosed B) (hB_cnt : B.Countable) :
    HasCoveringProperty
      (A \ ({z ∈ A | z.1.valReal ∈ (fun w : SorgenfreySquare X ↦ w.1.valReal) '' B} ∪
            {z ∈ A | z.2.valReal ∈ (fun w : SorgenfreySquare X ↦ w.2.valReal) '' B}))
      B := by
  let B₀ : Set ℝ := (fun w : SorgenfreySquare X ↦ w.1.valReal) '' B
  let B₁ : Set ℝ := (fun w : SorgenfreySquare X ↦ w.2.valReal) '' B
  let A₀ : Set (SorgenfreySquare X) := {z ∈ A | z.1.valReal ∈ B₀}
  let A₁ : Set (SorgenfreySquare X) := {z ∈ A | z.2.valReal ∈ B₁}
  let W : Set (SorgenfreySquare X) := A \ (A₀ ∪ A₁)
  have hB₀_sub : B₀ ⊆ X := by
    rintro _ ⟨w, -, rfl⟩
    exact w.1.valReal_mem
  have hB₁_sub : B₁ ⊆ X := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2.valReal_mem
  have hB₀_fσ : IsRelativelyFσ X (X \ B₀) :=
    (isRelativelyGδ_iff_isRelativelyFσ_sdiff hB₀_sub).mp
      (isLambdaSet_iff.mp hX B₀ hB₀_sub (hB_cnt.image _))
  have hB₁_fσ : IsRelativelyFσ X (X \ B₁) :=
    (isRelativelyGδ_iff_isRelativelyFσ_sdiff hB₁_sub).mp
      (isLambdaSet_iff.mp hX B₁ hB₁_sub (hB_cnt.image _))
  obtain ⟨F, hF_closed, hF_eq⟩ := isRelativelyFσ_iff.mp hB₀_fσ
  obtain ⟨H, hH_closed, hH_eq⟩ := isRelativelyFσ_iff.mp hB₁_fσ
  have hex_rad : ∀ z : W, ∃ s > 0,
      sorgenfreySquareBasicNhds X z.1.valRealPair s ⊆ Bᶜ := by
    intro z
    have hzBc : z.1 ∈ Bᶜ := fun hzB ↦
      z.2.2 (Or.inl ⟨z.2.1, ⟨z.1, hzB, rfl⟩⟩)
    exact isOpen_sorgenfreySquare_iff.mp hB.isOpen_compl z.1 hzBc
  choose rad hrad_pos hrad_sub using hex_rad
  let W_nm : ℕ → ℕ → Set (SorgenfreySquare X) := fun n m ↦
    ⋃ (z : W) (_ : z.1.1.toEuclideanSubspace ∈ F n ∧ z.1.2.toEuclideanSubspace ∈ H m),
      sorgenfreySquareBasicNhds X z.1.valRealPair (rad z)
  have hW_open : ∀ n m : ℕ, IsOpen (W_nm n m) := fun n m ↦
    isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦
      isOpen_sorgenfreySquareBasicNhds X z.1.valRealPair (rad z)
  have hW_disj : ∀ n m : ℕ, closure (W_nm n m) ∩ B = ∅ := by
    intro n m
    refine Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp_cl, hpB⟩ ↦ ?_
    have hpF : p.1.toEuclideanSubspace ∉ F n := by
      intro hpFn
      have hmem : p.1.toEuclideanSubspace ∈ ⋃ k, F k := Set.mem_iUnion.mpr ⟨n, hpFn⟩
      rw [← hF_eq] at hmem
      exact hmem.2 ⟨p, hpB, rfl⟩
    have hpH : p.2.toEuclideanSubspace ∉ H m := by
      intro hpHm
      have hmem : p.2.toEuclideanSubspace ∈ ⋃ k, H k := Set.mem_iUnion.mpr ⟨m, hpHm⟩
      rw [← hH_eq] at hmem
      exact hmem.2 ⟨p, hpB, rfl⟩
    obtain ⟨O₁, hO₁_open, hO₁_pre⟩ := isOpen_induced_iff.mp (hF_closed n).isOpen_compl
    have hpO₁ : p.1.valReal ∈ O₁ := by
      change p.1.toEuclideanSubspace ∈ Subtype.val ⁻¹' O₁
      rw [hO₁_pre]
      exact hpF
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hO₁_open p.1.valReal hpO₁
    rw [Real.ball_eq_Ioo] at hδ₁_sub
    obtain ⟨O₂, hO₂_open, hO₂_pre⟩ := isOpen_induced_iff.mp (hH_closed m).isOpen_compl
    have hpO₂ : p.2.valReal ∈ O₂ := by
      change p.2.toEuclideanSubspace ∈ Subtype.val ⁻¹' O₂
      rw [hO₂_pre]
      exact hpH
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hO₂_open p.2.valReal hpO₂
    rw [Real.ball_eq_Ioo] at hδ₂_sub
    let ε : ℝ := min δ₁ δ₂
    have hε_pos : 0 < ε := lt_min hδ₁_pos hδ₂_pos
    have hε₁ : ε ≤ δ₁ := min_le_left δ₁ δ₂
    have hε₂ : ε ≤ δ₂ := min_le_right δ₁ δ₂
    rcases mem_closure_sorgenfreySquare_iff.mp hp_cl ε hε_pos with ⟨u, hu_p, hu_W⟩
    rcases Set.mem_iUnion.mp hu_W with ⟨z, hu_W'⟩
    rcases Set.mem_iUnion.mp hu_W' with ⟨⟨hzFn, hzHm⟩, hu_z⟩
    simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
      SorgenfreySquare.snd_valRealPair] at hu_p hu_z
    have hzx_lt : z.1.1.valReal < p.1.valReal := by
      by_contra! hpz₁
      have hzO₁ : z.1.1.valReal ∈ O₁ :=
        hδ₁_sub ⟨by linarith [hu_z.1.1], by linarith [hu_z.1.1, hu_p.1.2]⟩
      have hzFc : z.1.1.toEuclideanSubspace ∈ (F n)ᶜ := by
        rw [← hO₁_pre]
        exact hzO₁
      exact hzFc hzFn
    have hzy_lt : z.1.2.valReal < p.2.valReal := by
      by_contra! hpz₂
      have hzO₂ : z.1.2.valReal ∈ O₂ :=
        hδ₂_sub ⟨by linarith [hu_z.2.1], by linarith [hu_z.2.1, hu_p.2.2]⟩
      have hzHc : z.1.2.toEuclideanSubspace ∈ (H m)ᶜ := by
        rw [← hO₂_pre]
        exact hzO₂
      exact hzHc hzHm
    have hp_in_z : p ∈ sorgenfreySquareBasicNhds X z.1.valRealPair (rad z) := by
      simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
        SorgenfreySquare.snd_valRealPair]
      exact ⟨⟨hzx_lt.le, by linarith [hu_p.1.1, hu_z.1.2]⟩,
        ⟨hzy_lt.le, by linarith [hu_p.2.1, hu_z.2.2]⟩⟩
    exact hrad_sub z hp_in_z hpB
  rw [hasCoveringProperty_iff]
  refine ⟨fun k ↦ W_nm (Nat.unpair k).1 (Nat.unpair k).2, ?_, fun k ↦
    ⟨hW_open (Nat.unpair k).1 (Nat.unpair k).2, hW_disj (Nat.unpair k).1 (Nat.unpair k).2⟩⟩
  intro w hw
  have hwB₀ : w.1.valReal ∉ B₀ := fun h0 ↦ hw.2 (Or.inl ⟨hw.1, h0⟩)
  have hwB₁ : w.2.valReal ∉ B₁ := fun h1 ↦ hw.2 (Or.inr ⟨hw.1, h1⟩)
  have hwF : w.1.toEuclideanSubspace ∈ ⋃ n, F n := by
    rw [← hF_eq]
    exact ⟨w.1.valReal_mem, hwB₀⟩
  have hwH : w.2.toEuclideanSubspace ∈ ⋃ m, H m := by
    rw [← hH_eq]
    exact ⟨w.2.valReal_mem, hwB₁⟩
  rcases Set.mem_iUnion.mp hwF with ⟨n, hwn⟩
  rcases Set.mem_iUnion.mp hwH with ⟨m, hwm⟩
  let z : W := ⟨w, hw⟩
  refine Set.mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
  simp only [Nat.unpair_pair]
  exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨⟨hwn, hwm⟩,
    mem_sorgenfreySquareBasicNhds_self w (hrad_pos z)⟩⟩

/-- If $X \subseteq \mathbb{R}$ is a $\lambda$-set, then its Sorgenfrey square `SorgenfreySquare X`
is pseudonormal. -/
theorem isPseudonormalSpace_sorgenfreySquare_of_isLambdaSet {X : Set ℝ}
    (hX : IsLambdaSet X) :
    IsPseudonormalSpace (SorgenfreySquare X) := by
  rw [isPseudonormalSpace_iff_countable_right]
  intro A B hA hB hdisj hB_cnt
  rw [separatedNhds_iff_hasCoveringProperty]
  refine ⟨?_, Set.Countable.hasCoveringProperty_sorgenfreySquare hB_cnt hA hdisj.symm⟩
  let B₀ : Set ℝ := (fun w : SorgenfreySquare X ↦ w.1.valReal) '' B
  let B₁ : Set ℝ := (fun w : SorgenfreySquare X ↦ w.2.valReal) '' B
  let A₀ : Set (SorgenfreySquare X) := {z ∈ A | z.1.valReal ∈ B₀}
  let A₁ : Set (SorgenfreySquare X) := {z ∈ A | z.2.valReal ∈ B₁}
  have hA₀_cov : HasCoveringProperty A₀ B :=
    IsLindelof.hasCoveringProperty_sorgenfreySquare
      (isLindelof_fst_mem_of_countable (S := A₀) (hB_cnt.image _) fun _ hz ↦ hz.2)
      hB (hdisj.mono_left fun _ hz ↦ hz.1)
  have hA₁_cov : HasCoveringProperty A₁ B :=
    IsLindelof.hasCoveringProperty_sorgenfreySquare
      (isLindelof_snd_mem_of_countable (S := A₁) (hB_cnt.image _) fun _ hz ↦ hz.2)
      hB (hdisj.mono_left fun _ hz ↦ hz.1)
  have hW_cov : HasCoveringProperty (A \ (A₀ ∪ A₁)) B :=
    hasCoveringProperty_sdiff_proj_of_isLambdaSet hX hB hB_cnt
  exact (hW_cov.union (hA₀_cov.union hA₁_cov)).mono
    (Set.subset_sdiff_union A (A₀ ∪ A₁)) Subset.rfl

/-- Partial converse for pseudonormality of the Sorgenfrey square: if `SorgenfreySquare X` is
pseudonormal and $X \subseteq \mathbb{R}$ admits a strictly decreasing Euclidean self-homeomorphism
$f : X \simeq_t X$, then $X$ is a $\lambda$-set. -/
theorem isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph {X : Set ℝ}
    (hpseudo : IsPseudonormalSpace (SorgenfreySquare X)) (f : X ≃ₜ X) (hf : StrictAnti f) :
    IsLambdaSet X := by
  rw [isLambdaSet_iff]
  intro A hAX hA_cnt
  rw [isRelativelyGδ_iff_isRelativelyFσ_sdiff hAX]
  let B : Set ℝ := X \ A
  have hBX : B ⊆ X := Set.sdiff_subset
  have hXB_eq : X \ B = A := Set.sdiff_sdiff_cancel_left hAX
  obtain ⟨hGB_cl, hGXB_cl, h_disj⟩ :=
    isClosed_and_disjoint_restricted_sorgenfreyGraph (X := X) (Y := X) Subset.rfl hBX
      (f := fun x : X ↦ (f x : ℝ)) (fun x ↦ (f x).2) (fun _ _ hlt ↦ hf hlt)
  have hGXB_cnt :
      (sorgenfreyGraph Set.sdiff_subset (fun a : ↥(X \ B) ↦ (f ⟨a.1, a.2.1⟩ : ℝ))
        (fun a : ↥(X \ B) ↦ (f ⟨a.1, a.2.1⟩).2)).Countable := by
    have : Countable ↥(X \ B) := (hXB_eq.symm ▸ hA_cnt).to_subtype
    rw [sorgenfreyGraph_def]
    have hrange :
        {z : SorgenfreySquare X | ∃ a : ↥(X \ B),
          z = (mkOfMem a.1 a.2.1, mkOfMem (f ⟨a.1, a.2.1⟩ : ℝ) (f ⟨a.1, a.2.1⟩).2)} =
        Set.range (fun a : ↥(X \ B) ↦
          (mkOfMem a.1 a.2.1, mkOfMem (f ⟨a.1, a.2.1⟩ : ℝ) (f ⟨a.1, a.2.1⟩).2)) := by
      ext z
      simp [eq_comm]
    rw [hrange]
    exact Set.countable_range _
  rcases isPseudonormalSpace_iff.mp hpseudo hGB_cl hGXB_cl h_disj (Or.inr hGXB_cnt) with
    ⟨U, V, hU, hV, hGBU, hGXBV, hUV⟩
  exact isRelativelyFσ_of_strictAnti_homeomorph_separated f hf hBX hU hV hGBU hGXBV hUV

/-! ### Classical Non-Normality of the Sorgenfrey Plane and Non-Vacuity Benchmarks -/

/-- Negation self-homeomorphism $x \mapsto -x$ on any negation-invariant subset
$X \subseteq \mathbb{R}$. -/
private def negHomeomorphSubspace {X : Set ℝ} (hneg : ∀ x ∈ X, -x ∈ X) : X ≃ₜ X where
  toFun x := ⟨-x.1, hneg x.1 x.2⟩
  invFun x := ⟨-x.1, hneg x.1 x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

private lemma strictAnti_negHomeomorphSubspace {X : Set ℝ} (hneg : ∀ x ∈ X, -x ∈ X) :
    StrictAnti (negHomeomorphSubspace hneg) :=
  fun _ _ hlt ↦ neg_lt_neg hlt

/-- The full Sorgenfrey plane $(\mathbb{R}[\leq])^2$ (`SorgenfreySquare Set.univ`) is not
pseudonormal. -/
theorem not_isPseudonormalSpace_sorgenfreySquare_univ :
    ¬ IsPseudonormalSpace (SorgenfreySquare Set.univ) := by
  intro hpseudo
  have hneg : ∀ x ∈ (Set.univ : Set ℝ), -x ∈ (Set.univ : Set ℝ) := fun _ _ ↦ trivial
  exact not_isLambdaSet_univ
    (isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph
      hpseudo (negHomeomorphSubspace hneg) (strictAnti_negHomeomorphSubspace hneg))

/-- **Sorgenfrey's theorem**: the full Sorgenfrey plane $(\mathbb{R}[\leq])^2$
(`SorgenfreySquare Set.univ`) is not normal. -/
theorem not_normalSpace_sorgenfreySquare_univ :
    ¬ NormalSpace (SorgenfreySquare Set.univ) := fun _ ↦
  not_isPseudonormalSpace_sorgenfreySquare_univ
    (IsPseudonormalSpace.of_normalSpace (SorgenfreySquare Set.univ))

/-- For every countable subset $X \subseteq \mathbb{R}$, the Sorgenfrey square
`SorgenfreySquare X` is a normal space. -/
theorem normalSpace_sorgenfreySquare_countable {X : Set ℝ} (hX : X.Countable) :
    NormalSpace (SorgenfreySquare X) where
  normal A B hA hB hdisj := by
    have : Countable X := hX.to_subtype
    have : Countable (SorgenfreySquare X) := (toEuclideanSquare_injective (X := X)).countable
    exact separatedNhds_iff_hasCoveringProperty.mpr
      ⟨Set.Countable.hasCoveringProperty_sorgenfreySquare (Set.to_countable A) hB hdisj,
       Set.Countable.hasCoveringProperty_sorgenfreySquare (Set.to_countable B) hA hdisj.symm⟩

/-- The rational Sorgenfrey square $(\mathbb{Q}[\leq])^2$ is a normal space. -/
theorem normalSpace_sorgenfreySquare_rat :
    NormalSpace (SorgenfreySquare (Set.range ((↑) : ℚ → ℝ))) :=
  normalSpace_sorgenfreySquare_countable (Set.countable_range _)

/-- The rational Sorgenfrey square $(\mathbb{Q}[\leq])^2$ is pseudonormal. -/
theorem isPseudonormalSpace_sorgenfreySquare_rat :
    IsPseudonormalSpace (SorgenfreySquare (Set.range ((↑) : ℚ → ℝ))) :=
  isPseudonormalSpace_sorgenfreySquare_of_isLambdaSet
    (Set.Countable.isLambdaSet (Set.countable_range _))

/-- Countable counterexample to the literal unguarded normality partial converses under the
uncountable definition of $Q$-set (`IsQSet`): for $Q = \mathbb{Q} \subseteq \mathbb{R}$, the
Sorgenfrey square $(Q[\leq])^2$ is normal and $Q$ admits a strictly decreasing Euclidean
self-homeomorphism $f : Q \simeq_t Q$ (namely $x \mapsto -x$), yet neither $Q$ nor any subset
$Q \setminus C$ is a $Q$-set because $Q$ is countable. -/
theorem not_isQSet_rat_with_strictAnti_homeomorph :
    ∃ f : ↥(Set.range ((↑) : ℚ → ℝ)) ≃ₜ ↥(Set.range ((↑) : ℚ → ℝ)),
      NormalSpace (SorgenfreySquare (Set.range ((↑) : ℚ → ℝ))) ∧
      StrictAnti f ∧
      ¬ IsQSet (Set.range ((↑) : ℚ → ℝ)) ∧
      ∀ C : Set ℝ, ¬ IsQSet (Set.range ((↑) : ℚ → ℝ) \ C) := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ_cnt : Q.Countable := Set.countable_range _
  have hneg : ∀ x ∈ Q, -x ∈ Q := by
    rintro _ ⟨q, rfl⟩
    exact ⟨-q, by push_cast; rfl⟩
  exact ⟨negHomeomorphSubspace hneg, normalSpace_sorgenfreySquare_rat,
    strictAnti_negHomeomorphSubspace hneg, not_isQSet_of_countable hQ_cnt,
    fun C ↦ not_isQSet_of_countable (hQ_cnt.mono Set.sdiff_subset)⟩

/-- Joint non-vacuity benchmark: the infinite dense subset $\mathbb{Q} \subseteq \mathbb{R}$
simultaneously satisfies normality and pseudonormality of $(X[\leq])^2$, admits a strictly
decreasing Euclidean self-homeomorphism $f : X \simeq_t X$, has every subset relatively $G_\delta$
(`HasEverySubsetRelativelyGδ X`), and is a $\lambda$-set. -/
theorem exists_infinite_normalSpace_sorgenfreySquare_strictAnti_homeomorph :
    ∃ (X : Set ℝ) (f : X ≃ₜ X), X.Infinite ∧ NormalSpace (SorgenfreySquare X) ∧
      IsPseudonormalSpace (SorgenfreySquare X) ∧ StrictAnti f ∧
      HasEverySubsetRelativelyGδ X ∧ IsLambdaSet X := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQ_inf : Q.Infinite := Set.infinite_range_of_injective Rat.cast_injective
  have hneg : ∀ x ∈ Q, -x ∈ Q := by
    rintro _ ⟨q, rfl⟩
    exact ⟨-q, by push_cast; rfl⟩
  have hNorm : NormalSpace (SorgenfreySquare Q) := normalSpace_sorgenfreySquare_rat
  let f : Q ≃ₜ Q := negHomeomorphSubspace hneg
  have hf : StrictAnti f := strictAnti_negHomeomorphSubspace hneg
  have hGδ : HasEverySubsetRelativelyGδ Q :=
    hasEverySubsetRelativelyGδ_of_normalSpace_sorgenfreySquare_of_strictAnti_homeomorph hNorm f hf
  have hpseudo : IsPseudonormalSpace (SorgenfreySquare Q) :=
    isPseudonormalSpace_sorgenfreySquare_rat
  have hlam : IsLambdaSet Q :=
    isLambdaSet_of_isPseudonormalSpace_sorgenfreySquare_of_strictAnti_homeomorph hpseudo f hf
  exact ⟨Q, f, hQ_inf, hNorm, hpseudo, hf, hGδ, hlam⟩

end Papers.arxiv_2511_12327
