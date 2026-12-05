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

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Monotone Homeomorphism Restrictions, Closure Extensions, and $G_\delta$ Extensions

This module formalizes the monotone restriction and extension results, Kuratowski's $G_\delta$
oscillation extension theorem on finite powers of $\mathbb{R}$, continuum cardinality bounds for
families of open sets and continuous functions on $G_\delta$ subsets, and Baire category fiber and
residual uncountability lemmas used in `arXiv:2511.12327v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12327.exists_countable_diff_preimage_homeomorph_apply_of_antitone`,
  `Papers.arxiv_2511_12327.exists_countable_diff_preimage_homeomorph_of_antitone`, and
  `Papers.arxiv_2511_12327.exists_countable_diff_preimage_homeomorph_real_of_antitone`:
  any monotone decreasing map $f : A \to B$ between subsets of $\mathbb{R}$ restricts to a
  Euclidean homeomorphism $A \setminus f^{-1}(B_0) \to f(A) \setminus B_0$ for some countable
  subset $B_0 \subseteq B$.
- `Papers.arxiv_2511_12327.exists_countable_diff_homeomorph_of_strictAnti` and
  `Papers.arxiv_2511_12327.exists_countable_diff_homeomorph_apply_of_strictAnti`:
  any strictly decreasing map $f : A \to B$ between subsets of $\mathbb{R}$ restricts to a
  homeomorphism after removing a countable subset $A_0 \subseteq A$ (together with `ℝ`-codomain
  and strictly increasing companions).
- `Papers.arxiv_2511_12327.exists_countable_closure_diff_strictAnti_extension_general`,
  `Papers.arxiv_2511_12327.exists_countable_closure_diff_strictAnti_extension`, and
  `Papers.arxiv_2511_12327.exists_countable_closure_diff_strictAnti_homeomorph_extension`:
  any strictly decreasing function $f : A \to \mathbb{R}$ extends to a strictly decreasing
  function on $\overline{A} \setminus C$ (and, for uncountable $A$, agrees on $A \setminus C$
  with a strictly decreasing Euclidean homeomorphism on $\overline{A} \setminus C$) for some
  countable set $C$ (together with strictly increasing companions).
- `Papers.arxiv_2511_12327.exists_isGδ_continuous_strictAnti_agree_uncountable` and
  `Papers.arxiv_2511_12327.exists_isGδ_continuous_strictMono_agree_uncountable`:
  any strictly monotone function on an uncountable subset $D \subseteq \mathbb{R}$ agrees on an
  uncountable subset $D' \subseteq D$ with a continuous strictly monotone function defined on a
  $G_\delta$ subset $U \subseteq \mathbb{R}$.
- `Papers.arxiv_2511_12327.exists_isGδ_continuous_extension_pi` and
  `Papers.arxiv_2511_12327.exists_isGδ_continuous_extension_real`:
  every continuous function $g : A \to \mathbb{R}$ on $A \subseteq \mathbb{R}^n$ extends
  continuously to a $G_\delta$ superset $U \supseteq A$.
- `Papers.arxiv_2511_12327.card_open_supersets_rat_le_continuum`,
  `Papers.arxiv_2511_12327.card_sigma_nat_gdelta_continuousMap_pi_le_continuum`, and
  `Papers.arxiv_2511_12327.card_sigma_gdelta_continuous_strictAnti_le_continuum`:
  continuum cardinality bounds for open supersets of $\mathbb{Q}$ and continuous maps on $G_\delta$
  subsets of $\mathbb{R}^n$ and $\mathbb{R}$.
- `Papers.arxiv_2511_12327.exists_rat_Ioo_diff_isMeagre_of_not_isMeagre_fiber`,
  `Papers.arxiv_2511_12327.countable_nonmeagre_fibers_gdelta_continuous`, and
  `Papers.arxiv_2511_12327.not_countable_iInter_open_rat_diff_countable`:
  Baire category structure of non-meager fibers of continuous functions on $G_\delta$ subsets and
  uncountability of countable intersections of open supersets of $\mathbb{Q}$ modulo countable
  sets.

## Source correspondence

- `\label{lem:homeo}` (`main.tex`, lines 286–290):
  `exists_countable_diff_preimage_homeomorph_apply_of_antitone`,
  `exists_countable_diff_preimage_homeomorph_of_antitone`,
  `exists_countable_diff_preimage_homeomorph_real_of_antitone`,
  `exists_countable_diff_preimage_homeomorph_apply_real_of_antitone`,
  `exists_countable_diff_homeomorph_of_strictAnti`,
  `exists_countable_diff_homeomorph_apply_of_strictAnti`,
  `exists_countable_diff_homeomorph_real_of_strictAnti`,
  `exists_countable_diff_homeomorph_apply_real_of_strictAnti`.
- `\label{lem:extend}` (`main.tex`, lines 375–382):
  `exists_countable_closure_diff_strictAnti_extension_general`,
  `exists_countable_closure_diff_strictAnti_extension`,
  `exists_countable_closure_diff_strictAnti_homeomorph_extension`.
- Supporting $G_\delta$, cardinality, and Baire category infrastructure (`main.tex:425-445`,
  `main.tex:462`, `main.tex:575-597`):
  `exists_isGδ_continuous_extension_pi`, `card_open_supersets_rat_le_continuum`,
  `card_sigma_nat_gdelta_continuousMap_pi_le_continuum`,
  `exists_rat_Ioo_diff_isMeagre_of_not_isMeagre_fiber`,
  `countable_nonmeagre_fibers_gdelta_continuous`,
  `not_countable_iInter_open_rat_diff_countable`,
  `exists_isGδ_continuous_strictAnti_agree_uncountable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_12327

open Set Filter Topology TopologicalSpace
open scoped Cardinal

/-! ### Homeomorphic restrictions of monotone and strictly monotone functions -/

/-- For an antitone function on a subset of `ℝ`, the set of discontinuity points in the subspace
topology is countable. -/
private lemma countable_not_continuousAt_of_antitone {S : Set ℝ} {g : S → ℝ}
    (hg : Antitone g) : {x : S | ¬ ContinuousAt g x}.Countable := by
  classical
  let G : ℝ → ℝ := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0
  have hanti : AntitoneOn G S := by
    intro x hx y hy hxy
    have hxy' : (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ := hxy
    simpa only [G, hx, hy, ↓reduceDIte] using hg hxy'
  have hrestr : S.domRestrict G = g := by
    ext ⟨x, hx⟩
    simp [Set.domRestrict, G, hx]
  have hcnt : {z ∈ S | ¬ ContinuousWithinAt G S z}.Countable :=
    hanti.countable_not_continuousWithinAt
  have hsub : {x : S | ¬ ContinuousAt g x} ⊆
      Subtype.val ⁻¹' {z ∈ S | ¬ ContinuousWithinAt G S z} := by
    intro x hx
    refine ⟨x.2, fun hcw ↦ hx ?_⟩
    rw [← hrestr]
    exact (continuousWithinAt_iff_continuousAt_domRestrict G x.2).mp hcw
  exact (hcnt.preimage Subtype.coe_injective).mono hsub

/-- Every monotone decreasing function `f : A → ℝ` on `A ⊆ ℝ` restricts to a homeomorphism onto
`f(A) \ B₀` after removing `f ⁻¹' B₀` for a countable subset `B₀ ⊆ f(A)`, with explicit evaluation
identity. -/
theorem exists_countable_diff_preimage_homeomorph_apply_real_of_antitone {A : Set ℝ}
    {f : A → ℝ} (hf : Antitone f) :
    ∃ (B₀ Y : Set ℝ) (h : ↥(A \ (Subtype.val '' (f ⁻¹' B₀))) ≃ₜ ↥Y),
      B₀ ⊆ f '' Set.univ ∧ B₀.Countable ∧ Y = (f '' Set.univ) \ B₀ ∧
      ∀ x, (h x : ℝ) = f ⟨x.1, x.2.1⟩ := by
  classical
  let F : ℝ → ℝ := fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else 0
  have hF_anti : AntitoneOn F A := by
    intro x hx y hy hxy
    have hxy' : (⟨x, hx⟩ : A) ≤ ⟨y, hy⟩ := hxy
    simpa only [F, hx, hy, ↓reduceDIte] using hf hxy'
  let B_mult : Set ℝ := {y : ℝ | ∃ x₁ x₂ : A, x₁ < x₂ ∧ f x₁ = y ∧ f x₂ = y}
  have hB_mult_sub_two : B_mult ⊆
      {c | ∃ x y, x ∈ A ∧ y ∈ A ∧ x < y ∧ F x = c ∧ F y = c} := by
    rintro y ⟨x₁, x₂, hlt, hx₁, hx₂⟩
    refine ⟨x₁.1, x₂.1, x₁.2, x₂.2, hlt, ?_, ?_⟩
    · simpa [F, x₁.2] using hx₁
    · simpa [F, x₂.2] using hx₂
  have hB_mult_cnt : B_mult.Countable :=
    hF_anti.countable_setOfPred_two_preimages.mono hB_mult_sub_two
  have hB_mult_img : B_mult ⊆ f '' Set.univ := by
    rintro y ⟨x₁, -, -, hx₁, -⟩
    exact ⟨x₁, Set.mem_univ x₁, hx₁⟩
  let D₁ : Set A := {x : A | ¬ ContinuousAt f x}
  have hD₁_cnt : D₁.Countable := countable_not_continuousAt_of_antitone hf
  let B₁ : Set ℝ := f '' D₁
  have hB₁_cnt : B₁.Countable := hD₁_cnt.image f
  have hB₁_img : B₁ ⊆ f '' Set.univ := Set.image_mono (Set.subset_univ D₁)
  let Y₁ : Set ℝ := (f '' Set.univ) \ (B_mult ∪ B₁)
  have hex_pre : ∀ y : Y₁, ∃ x : A, f x = y.1 := by
    intro y
    rcases y.2.1 with ⟨x, -, hx⟩
    exact ⟨x, hx⟩
  let pre : Y₁ → A := fun y ↦ Classical.choose (hex_pre y)
  have hpre_apply : ∀ y : Y₁, f (pre y) = y.1 := fun y ↦ Classical.choose_spec (hex_pre y)
  have hpre_unique : ∀ (y : Y₁) (x : A), f x = y.1 → pre y = x := by
    intro y x hfx
    rcases lt_trichotomy (pre y) x with hlt | heq | hgt
    · exact absurd ⟨pre y, x, hlt, hpre_apply y, hfx⟩ (fun h ↦ y.2.2 (Or.inl h))
    · exact heq
    · exact absurd ⟨x, pre y, hgt, hfx, hpre_apply y⟩ (fun h ↦ y.2.2 (Or.inl h))
  let gInv : Y₁ → ℝ := fun y ↦ (pre y : ℝ)
  have hgInv_anti : StrictAnti gInv := by
    intro y₁ y₂ hy
    change (pre y₂ : ℝ) < (pre y₁ : ℝ)
    by_contra! hle
    have hle' : pre y₁ ≤ pre y₂ := hle
    have hfle : f (pre y₂) ≤ f (pre y₁) := hf hle'
    rw [hpre_apply, hpre_apply] at hfle
    exact not_lt_of_ge hfle hy
  let D₂ : Set Y₁ := {y : Y₁ | ¬ ContinuousAt gInv y}
  have hD₂_cnt : D₂.Countable := countable_not_continuousAt_of_antitone hgInv_anti.antitone
  let B₀ : Set ℝ := B_mult ∪ B₁ ∪ (Subtype.val : Y₁ → ℝ) '' D₂
  have hB₀_cnt : B₀.Countable := (hB_mult_cnt.union hB₁_cnt).union (hD₂_cnt.image Subtype.val)
  have hB₀_img : B₀ ⊆ f '' Set.univ := by
    refine Set.union_subset (Set.union_subset hB_mult_img hB₁_img) ?_
    rintro y ⟨u, -, rfl⟩
    exact u.2.1
  let S : Set ℝ := A \ (Subtype.val '' (f ⁻¹' B₀))
  let Y : Set ℝ := (f '' Set.univ) \ B₀
  let ιA : ↥S → A := fun x ↦ ⟨x.1, x.2.1⟩
  have hιA_cont : Continuous ιA := continuous_subtype_val.subtype_mk _
  let ιY : ↥Y → Y₁ := fun y ↦ ⟨y.1, y.2.1, fun h ↦ y.2.2 (Or.inl h)⟩
  have hιY_cont : Continuous ιY := continuous_subtype_val.subtype_mk _
  have hfwd_mem : ∀ x : ↥S, f (ιA x) ∈ Y := by
    intro x
    refine ⟨⟨ιA x, Set.mem_univ _, rfl⟩, fun hB₀ ↦ ?_⟩
    exact x.2.2 ⟨ιA x, hB₀, rfl⟩
  let fwd : ↥S → ↥Y := fun x ↦ ⟨f (ιA x), hfwd_mem x⟩
  have hbwd_mem : ∀ y : ↥Y, gInv (ιY y) ∈ S := by
    intro y
    refine ⟨(pre (ιY y)).2, ?_⟩
    rintro ⟨x₀, hx₀, hx₀_eq⟩
    have hx₀_eq' : x₀ = pre (ιY y) := Subtype.ext hx₀_eq
    have hfy : f (pre (ιY y)) ∈ B₀ := hx₀_eq' ▸ hx₀
    rw [hpre_apply] at hfy
    exact y.2.2 hfy
  let bwd : ↥Y → ↥S := fun y ↦ ⟨gInv (ιY y), hbwd_mem y⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    apply Subtype.ext
    change (pre (ιY (fwd x)) : ℝ) = x.1
    have hpre_eq : pre (ιY (fwd x)) = ιA x := hpre_unique (ιY (fwd x)) (ιA x) rfl
    rw [hpre_eq]
  have hright : Function.RightInverse bwd fwd := by
    intro y
    apply Subtype.ext
    change f (ιA (bwd y)) = y.1
    have hι : ιA (bwd y) = pre (ιY y) := Subtype.ext rfl
    rw [hι, hpre_apply]
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hcont_f : ContinuousAt f (ιA x) := by
      by_contra hnc
      have hmemB₀ : f (ιA x) ∈ B₀ := Or.inl (Or.inr ⟨ιA x, hnc, rfl⟩)
      exact x.2.2 ⟨ιA x, hmemB₀, rfl⟩
    exact hcont_f.comp hιA_cont.continuousAt
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hcont_g : ContinuousAt gInv (ιY y) := by
      by_contra hnc
      have hmemB₀ : y.1 ∈ B₀ := Or.inr ⟨ιY y, hnc, rfl⟩
      exact y.2.2 hmemB₀
    exact hcont_g.comp hιY_cont.continuousAt
  refine ⟨B₀, Y, ⟨⟨fwd, bwd, hleft, hright⟩, hfwd_cont, hbwd_cont⟩, hB₀_img, hB₀_cnt, rfl, ?_⟩
  intro x
  rfl

/-- Every monotone decreasing function `f : A → ℝ` on `A ⊆ ℝ` restricts to a homeomorphism onto
`f(A) \ B₀` after removing `f ⁻¹' B₀` for a countable subset `B₀ ⊆ ℝ`. -/
theorem exists_countable_diff_preimage_homeomorph_real_of_antitone {A : Set ℝ} {f : A → ℝ}
    (hf : Antitone f) :
    ∃ (B₀ : Set ℝ) (h : ↥(A \ (Subtype.val '' (f ⁻¹' B₀))) ≃ₜ ↥((f '' Set.univ) \ B₀)),
      B₀.Countable ∧ ∀ x, (h x : ℝ) = f ⟨x.1, x.2.1⟩ := by
  obtain ⟨B₀, Y, h, -, hcnt, rfl, happ⟩ :=
    exists_countable_diff_preimage_homeomorph_apply_real_of_antitone hf
  exact ⟨B₀, h, hcnt, happ⟩

/-- Every monotone decreasing function `f : A → B` between subsets of `ℝ` restricts to a
homeomorphism onto `f(A) \ B₀` after removing `f ⁻¹' B₀` for a countable subset `B₀ ⊆ B`, with
explicit evaluation identity. -/
theorem exists_countable_diff_preimage_homeomorph_apply_of_antitone {A B : Set ℝ} {f : A → B}
    (hf : Antitone f) :
    ∃ (B₀ Y : Set ℝ)
      (h : ↥(A \ (Subtype.val '' (f ⁻¹' {b : B | (b : ℝ) ∈ B₀}))) ≃ₜ ↥Y),
      B₀ ⊆ B ∧ B₀.Countable ∧ Y ⊆ B ∧
      Y = ((fun x : A ↦ (f x : ℝ)) '' Set.univ) \ B₀ ∧
      ∀ x, (h x : ℝ) = (f ⟨x.1, x.2.1⟩ : ℝ) := by
  have hfR : Antitone (fun x : A ↦ (f x : ℝ)) := fun x y hxy ↦ hf hxy
  obtain ⟨B₀, Y, h, hB₀_img, hcnt, hYeq, happ⟩ :=
    exists_countable_diff_preimage_homeomorph_apply_real_of_antitone hfR
  have himg_sub : ((fun x : A ↦ (f x : ℝ)) '' Set.univ) ⊆ B := by
    rintro _ ⟨x, -, rfl⟩
    exact (f x).2
  have hB₀_sub : B₀ ⊆ B := hB₀_img.trans himg_sub
  have hYB : Y ⊆ B := by
    rw [hYeq]
    exact Set.sdiff_subset.trans himg_sub
  exact ⟨B₀, Y, h, hB₀_sub, hcnt, hYB, hYeq, happ⟩

/-- Every monotone decreasing function `f : A → B` between subsets of `ℝ` restricts to a
homeomorphism onto `f(A) \ B₀` after removing `f ⁻¹' B₀` for a countable subset `B₀ ⊆ B`. -/
theorem exists_countable_diff_preimage_homeomorph_of_antitone {A B : Set ℝ} {f : A → B}
    (hf : Antitone f) :
    ∃ (B₀ : Set ℝ)
      (h : ↥(A \ (Subtype.val '' (f ⁻¹' {b : B | (b : ℝ) ∈ B₀}))) ≃ₜ
        ↥(((fun x : A ↦ (f x : ℝ)) '' Set.univ) \ B₀)),
      B₀ ⊆ B ∧ B₀.Countable ∧ ∀ x, (h x : ℝ) = (f ⟨x.1, x.2.1⟩ : ℝ) := by
  obtain ⟨B₀, Y, h, hsub, hcnt, -, rfl, happ⟩ :=
    exists_countable_diff_preimage_homeomorph_apply_of_antitone hf
  exact ⟨B₀, h, hsub, hcnt, happ⟩

/-- Every strictly decreasing function `f : A → ℝ` on `A ⊆ ℝ` restricts to a homeomorphism onto
its image after removing a countable subset `A₀ ⊆ A`, with explicit evaluation identity. -/
theorem exists_countable_diff_homeomorph_apply_real_of_strictAnti {A : Set ℝ} {f : A → ℝ}
    (hf : StrictAnti f) :
    ∃ (A₀ Y : Set ℝ) (h : ↥(A \ A₀) ≃ₜ ↥Y),
      A₀ ⊆ A ∧ A₀.Countable ∧ Y = f '' {x : A | (x : ℝ) ∈ A \ A₀} ∧
      ∀ x : ↥(A \ A₀), (h x : ℝ) = f ⟨x.1, x.2.1⟩ := by
  let Y₀ : Set ℝ := Set.range f
  let e : A ≃ Y₀ := Equiv.ofInjective f hf.injective
  have he_apply : ∀ x : A, (e x : ℝ) = f x := fun _ ↦ rfl
  have he_symm_apply : ∀ y : Y₀, f (e.symm y) = (y : ℝ) := fun y ↦ by
    have h1 := he_apply (e.symm y)
    rw [e.apply_symm_apply] at h1
    exact h1.symm
  let gInv : Y₀ → ℝ := fun y ↦ (e.symm y : ℝ)
  have hgInv_anti : StrictAnti gInv := by
    intro y₁ y₂ hy
    change (e.symm y₂ : ℝ) < (e.symm y₁ : ℝ)
    by_contra! hle
    have hle' : e.symm y₁ ≤ e.symm y₂ := hle
    have hfle : f (e.symm y₂) ≤ f (e.symm y₁) := hf.antitone hle'
    rw [he_symm_apply, he_symm_apply] at hfle
    have hy' : (y₁ : ℝ) < (y₂ : ℝ) := hy
    exact not_lt_of_ge hfle hy'
  let D₁ : Set A := {x : A | ¬ ContinuousAt f x}
  let D₂ : Set Y₀ := {y : Y₀ | ¬ ContinuousAt gInv y}
  have hD₁ : D₁.Countable := countable_not_continuousAt_of_antitone hf.antitone
  have hD₂ : D₂.Countable := countable_not_continuousAt_of_antitone hgInv_anti.antitone
  let A₀ : Set ℝ := Subtype.val '' (D₁ ∪ e ⁻¹' D₂)
  have hA₀_sub : A₀ ⊆ A := Subtype.coe_image_subset A _
  have hA₀_cnt : A₀.Countable :=
    (hD₁.union (hD₂.preimage e.injective)).image Subtype.val
  let S' : Set A := {x : A | (x : ℝ) ∈ A \ A₀}
  let Y : Set ℝ := f '' S'
  have hY_sub : Y ⊆ Y₀ := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  let ιA : ↥(A \ A₀) → A := fun x ↦ ⟨x.1, x.2.1⟩
  have hιA_cont : Continuous ιA := continuous_subtype_val.subtype_mk _
  let ιY : ↥Y → Y₀ := fun y ↦ ⟨y.1, hY_sub y.2⟩
  have hιY_cont : Continuous ιY := continuous_subtype_val.subtype_mk _
  let fwd : ↥(A \ A₀) → ↥Y := fun x ↦ ⟨f (ιA x), ιA x, x.2, rfl⟩
  have hbwd_mem : ∀ y : ↥Y, gInv (ιY y) ∈ A \ A₀ := by
    intro y
    rcases y.2 with ⟨x₀, hx₀, hfx₀⟩
    have hex₀ : e x₀ = ιY y := Subtype.ext ((he_apply x₀).trans hfx₀)
    have hsymm : e.symm (ιY y) = x₀ := by rw [← hex₀, e.symm_apply_apply]
    change (e.symm (ιY y) : ℝ) ∈ A \ A₀
    rw [hsymm]
    exact hx₀
  let bwd : ↥Y → ↥(A \ A₀) := fun y ↦ ⟨gInv (ιY y), hbwd_mem y⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    apply Subtype.ext
    have hex : ιY (fwd x) = e (ιA x) := Subtype.ext (he_apply (ιA x)).symm
    change gInv (ιY (fwd x)) = x.1
    rw [hex]
    simp [gInv, ιA]
  have hright : Function.RightInverse bwd fwd := by
    intro y
    apply Subtype.ext
    change f (ιA (bwd y)) = y.1
    have hι : ιA (bwd y) = e.symm (ιY y) := Subtype.ext rfl
    rw [hι, he_symm_apply]
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hcont_f : ContinuousAt f (ιA x) := by
      by_contra hnc
      have hmem : (ιA x : ℝ) ∈ A₀ := ⟨ιA x, Or.inl hnc, rfl⟩
      exact x.2.2 hmem
    exact hcont_f.comp hιA_cont.continuousAt
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hcont_g : ContinuousAt gInv (ιY y) := by
      by_contra hnc
      rcases y.2 with ⟨x₀, hx₀, hfx₀⟩
      have hex₀ : e x₀ = ιY y := Subtype.ext ((he_apply x₀).trans hfx₀)
      have hmemD₂ : e x₀ ∈ D₂ := by rwa [hex₀]
      have hmemA₀ : (x₀ : ℝ) ∈ A₀ := ⟨x₀, Or.inr hmemD₂, rfl⟩
      exact hx₀.2 hmemA₀
    exact hcont_g.comp hιY_cont.continuousAt
  refine ⟨A₀, Y, ⟨⟨fwd, bwd, hleft, hright⟩, hfwd_cont, hbwd_cont⟩, hA₀_sub, hA₀_cnt, rfl, ?_⟩
  intro x
  rfl

/-- Every strictly decreasing function `f : A → ℝ` on `A ⊆ ℝ` restricts to a homeomorphism onto
its image after removing a countable subset `A₀ ⊆ A`. -/
theorem exists_countable_diff_homeomorph_real_of_strictAnti {A : Set ℝ} {f : A → ℝ}
    (hf : StrictAnti f) :
    ∃ (A₀ : Set ℝ) (h : ↥(A \ A₀) ≃ₜ ↥(f '' {x : A | (x : ℝ) ∈ A \ A₀})),
      A₀ ⊆ A ∧ A₀.Countable ∧ ∀ x : ↥(A \ A₀), (h x : ℝ) = f ⟨x.1, x.2.1⟩ := by
  obtain ⟨A₀, Y, h, hsub, hcnt, rfl, happ⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hf
  exact ⟨A₀, h, hsub, hcnt, happ⟩

/-- Every strictly decreasing function `f : A → B` between subsets of `ℝ` restricts to a
homeomorphism onto its image after removing a countable subset `A₀ ⊆ A`, with explicit evaluation
identity. -/
theorem exists_countable_diff_homeomorph_apply_of_strictAnti {A B : Set ℝ} {f : A → B}
    (hf : StrictAnti f) :
    ∃ (A₀ Y : Set ℝ) (h : ↥(A \ A₀) ≃ₜ ↥Y),
      A₀ ⊆ A ∧ A₀.Countable ∧ Y ⊆ B ∧
      Y = (fun x : A ↦ (f x : ℝ)) '' {x : A | (x : ℝ) ∈ A \ A₀} ∧
      ∀ x : ↥(A \ A₀), (h x : ℝ) = (f ⟨x.1, x.2.1⟩ : ℝ) := by
  have hfR : StrictAnti (fun x : A ↦ (f x : ℝ)) := fun x y hxy ↦ hf hxy
  obtain ⟨A₀, Y, h, hsub, hcnt, hYeq, happ⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hfR
  have hYB : Y ⊆ B := by
    rw [hYeq]
    rintro _ ⟨x, -, rfl⟩
    exact (f x).2
  exact ⟨A₀, Y, h, hsub, hcnt, hYB, hYeq, happ⟩

/-- Every strictly decreasing function `f : A → B` between subsets of `ℝ` restricts to a
homeomorphism onto its image after removing a countable subset `A₀ ⊆ A`. -/
theorem exists_countable_diff_homeomorph_of_strictAnti {A B : Set ℝ} {f : A → B}
    (hf : StrictAnti f) :
    ∃ (A₀ : Set ℝ)
      (h : ↥(A \ A₀) ≃ₜ ↥((fun x : A ↦ (f x : ℝ)) '' {x : A | (x : ℝ) ∈ A \ A₀})),
      A₀ ⊆ A ∧ A₀.Countable ∧ ∀ x : ↥(A \ A₀), (h x : ℝ) = (f ⟨x.1, x.2.1⟩ : ℝ) := by
  obtain ⟨A₀, Y, h, hsub, hcnt, -, rfl, happ⟩ :=
    exists_countable_diff_homeomorph_apply_of_strictAnti hf
  exact ⟨A₀, h, hsub, hcnt, happ⟩

/-- Every strictly increasing function `f : A → ℝ` on `A ⊆ ℝ` restricts to a homeomorphism onto
its image after removing a countable subset `A₀ ⊆ A`, with explicit evaluation identity. -/
theorem exists_countable_diff_homeomorph_apply_real_of_strictMono {A : Set ℝ} {f : A → ℝ}
    (hf : StrictMono f) :
    ∃ (A₀ Y : Set ℝ) (h : ↥(A \ A₀) ≃ₜ ↥Y),
      A₀ ⊆ A ∧ A₀.Countable ∧ Y = f '' {x : A | (x : ℝ) ∈ A \ A₀} ∧
      ∀ x : ↥(A \ A₀), (h x : ℝ) = f ⟨x.1, x.2.1⟩ := by
  have hneg : StrictAnti (fun x : A ↦ -f x) := fun x y hxy ↦ neg_lt_neg (hf hxy)
  obtain ⟨A₀, Yneg, h₁, hsub, hcnt, hYneg, happ⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hneg
  let Y : Set ℝ := f '' {x : A | (x : ℝ) ∈ A \ A₀}
  have hneg_mem : ∀ z : ↥Yneg, -z.1 ∈ Y := by
    intro z
    let zval : ℝ := z.1
    have hz : zval ∈ Yneg := z.2
    rw [hYneg] at hz
    rcases hz with ⟨x, hx, hzx⟩
    refine ⟨x, hx, ?_⟩
    change f x = -zval
    linarith
  have hpos_mem : ∀ w : ↥Y, -w.1 ∈ Yneg := by
    intro w
    rcases w.2 with ⟨x, hx, hwx⟩
    rw [hYneg]
    exact ⟨x, hx, by linarith⟩
  let negHomeo : ↥Yneg ≃ₜ ↥Y :=
    { toFun := fun z ↦ ⟨-z.1, hneg_mem z⟩
      invFun := fun w ↦ ⟨-w.1, hpos_mem w⟩
      left_inv := fun z ↦ Subtype.ext (neg_neg z.1)
      right_inv := fun w ↦ Subtype.ext (neg_neg w.1)
      continuous_toFun := continuous_subtype_val.neg.subtype_mk _
      continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
  refine ⟨A₀, Y, h₁.trans negHomeo, hsub, hcnt, rfl, ?_⟩
  intro x
  change -(h₁ x : ℝ) = f ⟨x.1, x.2.1⟩
  rw [happ x, neg_neg]

/-- Every strictly increasing function `f : A → B` between subsets of `ℝ` restricts to a
homeomorphism onto its image after removing a countable subset `A₀ ⊆ A`. -/
theorem exists_countable_diff_homeomorph_of_strictMono {A B : Set ℝ} {f : A → B}
    (hf : StrictMono f) :
    ∃ (A₀ : Set ℝ)
      (h : ↥(A \ A₀) ≃ₜ ↥((fun x : A ↦ (f x : ℝ)) '' {x : A | (x : ℝ) ∈ A \ A₀})),
      A₀ ⊆ A ∧ A₀.Countable ∧ ∀ x : ↥(A \ A₀), (h x : ℝ) = (f ⟨x.1, x.2.1⟩ : ℝ) := by
  have hfR : StrictMono (fun x : A ↦ (f x : ℝ)) := fun x y hxy ↦ hf hxy
  obtain ⟨A₀, Y, h, hsub, hcnt, rfl, happ⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictMono hfR
  exact ⟨A₀, h, hsub, hcnt, happ⟩

/-! ### Closure extensions of strictly monotone functions -/

/-- The subset of `closure A` consisting of points not bounded on both sides by elements of `A`
has at most two elements and is therefore countable. -/
private lemma countable_closure_diff_amid (A : Set ℝ) :
    (closure A \ {x ∈ closure A | (∃ a₁ ∈ A, a₁ ≤ x) ∧ (∃ a₂ ∈ A, x ≤ a₂)}).Countable := by
  let L : Set ℝ := {x ∈ closure A | ∀ a ∈ A, x < a}
  let R : Set ℝ := {x ∈ closure A | ∀ a ∈ A, a < x}
  have hL : L.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · obtain ⟨a, haI, haA⟩ := mem_closure_iff.mp hx₁.1 (Set.Iio x₂) isOpen_Iio hlt
      exact absurd haI (not_lt.mpr (hx₂.2 a haA).le)
    · rfl
    · obtain ⟨a, haI, haA⟩ := mem_closure_iff.mp hx₂.1 (Set.Iio x₁) isOpen_Iio hgt
      exact absurd haI (not_lt.mpr (hx₁.2 a haA).le)
  have hR : R.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · obtain ⟨a, haI, haA⟩ := mem_closure_iff.mp hx₂.1 (Set.Ioi x₁) isOpen_Ioi hlt
      exact absurd haI (not_lt.mpr (hx₁.2 a haA).le)
    · rfl
    · obtain ⟨a, haI, haA⟩ := mem_closure_iff.mp hx₁.1 (Set.Ioi x₂) isOpen_Ioi hgt
      exact absurd haI (not_lt.mpr (hx₂.2 a haA).le)
  have hsub : closure A \ {x ∈ closure A | (∃ a₁ ∈ A, a₁ ≤ x) ∧ (∃ a₂ ∈ A, x ≤ a₂)} ⊆ L ∪ R := by
    rintro x ⟨hxcl, hnot⟩
    have hnot' : ¬ ((∃ a₁ ∈ A, a₁ ≤ x) ∧ (∃ a₂ ∈ A, x ≤ a₂)) := fun h ↦ hnot ⟨hxcl, h⟩
    rw [not_and_or] at hnot'
    rcases hnot' with h1 | h2
    · push Not at h1
      exact Or.inl ⟨hxcl, h1⟩
    · push Not at h2
      exact Or.inr ⟨hxcl, h2⟩
  exact (hL.countable.union hR.countable).mono hsub

/-- Every strictly decreasing function `f : A → ℝ` on a subset `A ⊆ ℝ` extends to a strictly
decreasing function on `closure A \ C` for some countable set `C` disjoint from `A`. -/
theorem exists_countable_closure_diff_strictAnti_extension_general {A : Set ℝ} {f : A → ℝ}
    (hf : StrictAnti f) :
    ∃ (C : Set ℝ) (g : ↥(closure A \ C) → ℝ), C.Countable ∧ Disjoint A C ∧ StrictAnti g ∧
      ∀ (x : A) (hx : x.1 ∈ closure A \ C), g ⟨x.1, hx⟩ = f x := by
  let Amid : Set ℝ := {x ∈ closure A | (∃ a₁ ∈ A, a₁ ≤ x) ∧ (∃ a₂ ∈ A, x ≤ a₂)}
  have hA_sub : A ⊆ Amid := fun a ha ↦ ⟨subset_closure ha, ⟨a, ha, le_rfl⟩, ⟨a, ha, le_rfl⟩⟩
  let Sx : ℝ → Set ℝ := fun x ↦ f '' {a : A | (a : ℝ) ≤ x}
  have hSx_ne : ∀ {x : ℝ}, x ∈ Amid → (Sx x).Nonempty := by
    rintro x ⟨-, ⟨a₁, ha₁, hle⟩, -⟩
    exact ⟨f ⟨a₁, ha₁⟩, ⟨a₁, ha₁⟩, hle, rfl⟩
  have hSx_bdd : ∀ {x : ℝ}, x ∈ Amid → BddBelow (Sx x) := by
    rintro x ⟨-, -, ⟨a₂, ha₂, hle⟩⟩
    refine ⟨f ⟨a₂, ha₂⟩, ?_⟩
    rintro _ ⟨a, ha_le, rfl⟩
    have ha_le' : (a : ℝ) ≤ x := ha_le
    have ha_a₂_real : (a : ℝ) ≤ a₂ := le_trans ha_le' hle
    have ha_a₂ : a ≤ ⟨a₂, ha₂⟩ := ha_a₂_real
    exact hf.antitone ha_a₂
  let F : ℝ → ℝ := fun x ↦ sInf (Sx x)
  have hF_eq : ∀ a : A, F a.1 = f a := by
    intro a
    have ha_mid : a.1 ∈ Amid := hA_sub a.2
    apply le_antisymm
    · exact csInf_le (hSx_bdd ha_mid) ⟨a, le_refl (a : ℝ), rfl⟩
    · refine le_csInf (hSx_ne ha_mid) ?_
      rintro _ ⟨a', ha', rfl⟩
      have ha'' : a' ≤ a := ha'
      exact hf.antitone ha''
  have hF_anti : AntitoneOn F Amid := by
    intro x hx y hy hxy
    refine csInf_le_csInf (hSx_bdd hy) (hSx_ne hx) ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : (a : ℝ) ≤ x := ha
    exact ⟨a, le_trans ha' hxy, rfl⟩
  have hfiber_fin : ∀ b : ℝ, (Amid ∩ F ⁻¹' {b}).Finite := by
    intro b
    by_contra hinf
    have hinf' : (Amid ∩ F ⁻¹' {b}).Infinite := hinf
    obtain ⟨s, hs_sub, hscard⟩ := hinf'.exists_subset_card_eq 4
    let emb : Fin 4 ↪o ℝ := s.orderEmbOfFin hscard
    have hemb_mem : ∀ i : Fin 4, emb i ∈ Amid ∩ F ⁻¹' {b} :=
      fun i ↦ hs_sub (s.orderEmbOfFin_mem hscard i)
    have hxy : emb 0 < emb 1 := emb.strictMono (by decide)
    have hyz : emb 1 < emb 2 := emb.strictMono (by decide)
    have hzw : emb 2 < emb 3 := emb.strictMono (by decide)
    have hym : emb 1 < (emb 1 + emb 2) / 2 := by linarith
    have hmz : (emb 1 + emb 2) / 2 < emb 2 := by linarith
    have hyI : emb 1 ∈ Set.Ioo (emb 0) ((emb 1 + emb 2) / 2) := ⟨hxy, hym⟩
    have hzI : emb 2 ∈ Set.Ioo ((emb 1 + emb 2) / 2) (emb 3) := ⟨hmz, hzw⟩
    obtain ⟨a₁, ha₁I, ha₁A⟩ :=
      mem_closure_iff.mp (hemb_mem 1).1.1
        (Set.Ioo (emb 0) ((emb 1 + emb 2) / 2)) isOpen_Ioo hyI
    obtain ⟨a₂, ha₂I, ha₂A⟩ :=
      mem_closure_iff.mp (hemb_mem 2).1.1
        (Set.Ioo ((emb 1 + emb 2) / 2) (emb 3)) isOpen_Ioo hzI
    have ha₁₂_real : a₁ < a₂ := lt_trans ha₁I.2 ha₂I.1
    have ha₁₂ : (⟨a₁, ha₁A⟩ : A) < ⟨a₂, ha₂A⟩ := ha₁₂_real
    have hFw_le : b ≤ f ⟨a₂, ha₂A⟩ := by
      have h1 : F (emb 3) ≤ F a₂ := hF_anti (hA_sub ha₂A) (hemb_mem 3).1 ha₂I.2.le
      rw [(hemb_mem 3).2, hF_eq ⟨a₂, ha₂A⟩] at h1
      exact h1
    have hFa_le : f ⟨a₁, ha₁A⟩ ≤ b := by
      have h1 : F a₁ ≤ F (emb 0) := hF_anti (hemb_mem 0).1 (hA_sub ha₁A) ha₁I.1.le
      rw [(hemb_mem 0).2, hF_eq ⟨a₁, ha₁A⟩] at h1
      exact h1
    have hlt_f : f ⟨a₂, ha₂A⟩ < f ⟨a₁, ha₁A⟩ := hf ha₁₂
    linarith
  let B₂ : Set ℝ := {b : ℝ | ∃ x y, x ∈ Amid ∧ y ∈ Amid ∧ x < y ∧ F x = b ∧ F y = b}
  have hB₂_cnt : B₂.Countable := hF_anti.countable_setOfPred_two_preimages
  have hpreB₂_cnt : {x ∈ Amid | F x ∈ B₂}.Countable := by
    have heq : {x ∈ Amid | F x ∈ B₂} = ⋃ b ∈ B₂, (Amid ∩ F ⁻¹' {b}) := by
      ext x
      simp
    rw [heq]
    exact hB₂_cnt.biUnion fun b _ ↦ (hfiber_fin b).countable
  let Cmid : Set ℝ := {x ∈ Amid | F x ∈ B₂} \ A
  let C : Set ℝ := (closure A \ Amid) ∪ Cmid
  have hC_cnt : C.Countable :=
    (countable_closure_diff_amid A).union (hpreB₂_cnt.mono Set.sdiff_subset)
  have hAC_disj : Disjoint A C := by
    rw [Set.disjoint_left]
    rintro a ha (⟨-, hnamid⟩ | ⟨-, hnA⟩)
    · exact hnamid (hA_sub ha)
    · exact hnA ha
  have hsub_mid : closure A \ C ⊆ Amid := by
    rintro x ⟨hxcl, hxC⟩
    by_contra hnamid
    exact hxC (Or.inl ⟨hxcl, hnamid⟩)
  let g : ↥(closure A \ C) → ℝ := fun x ↦ F x.1
  have hg_anti : StrictAnti g := by
    intro u v huv
    have hu_mid : u.1 ∈ Amid := hsub_mid u.2
    have hv_mid : v.1 ∈ Amid := hsub_mid v.2
    have hle : g v ≤ g u := hF_anti hu_mid hv_mid huv.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have heqF : F v.1 = F u.1 := heq
    have hb_mem : F u.1 ∈ B₂ := ⟨u.1, v.1, hu_mid, hv_mid, huv, rfl, heqF⟩
    have hv_mem : F v.1 ∈ B₂ := ⟨u.1, v.1, hu_mid, hv_mid, huv, heqF.symm, rfl⟩
    have huA : u.1 ∈ A := by
      by_contra hnuA
      exact u.2.2 (Or.inr ⟨⟨hu_mid, hb_mem⟩, hnuA⟩)
    have hvA : v.1 ∈ A := by
      by_contra hnvA
      exact v.2.2 (Or.inr ⟨⟨hv_mid, hv_mem⟩, hnvA⟩)
    have hlt_uv : (⟨u.1, huA⟩ : A) < ⟨v.1, hvA⟩ := huv
    have hlt_f : f ⟨v.1, hvA⟩ < f ⟨u.1, huA⟩ := hf hlt_uv
    have heq' : f ⟨v.1, hvA⟩ = f ⟨u.1, huA⟩ := by
      rw [← hF_eq ⟨v.1, hvA⟩, ← hF_eq ⟨u.1, huA⟩]
      exact heqF
    exact ne_of_lt hlt_f heq'
  refine ⟨C, g, hC_cnt, hAC_disj, hg_anti, ?_⟩
  intro x _
  exact hF_eq x

/-- Every strictly decreasing function `f : A → ℝ` on an uncountable subset `A ⊆ ℝ` extends to a
strictly decreasing function on an uncountable subset `closure A \ C` for some countable set `C`
disjoint from `A`. -/
theorem exists_countable_closure_diff_strictAnti_extension {A : Set ℝ} (hA : ¬ A.Countable)
    {f : A → ℝ} (hf : StrictAnti f) :
    ∃ (C : Set ℝ) (g : ↥(closure A \ C) → ℝ),
      C.Countable ∧ ¬ (closure A \ C).Countable ∧ Disjoint A C ∧ StrictAnti g ∧
      ∀ (x : A) (hx : x.1 ∈ closure A \ C), g ⟨x.1, hx⟩ = f x := by
  obtain ⟨C, g, hC, hAC, hg, hext⟩ :=
    exists_countable_closure_diff_strictAnti_extension_general hf
  have huncnt : ¬ (closure A \ C).Countable := by
    intro hcnt
    have hsub : A ⊆ closure A \ C := fun a ha ↦
      ⟨subset_closure ha, hAC.notMem_of_mem_left ha⟩
    exact hA (hcnt.mono hsub)
  exact ⟨C, g, hC, huncnt, hAC, hg, hext⟩

/-- Every strictly decreasing function `f : A → ℝ` on an uncountable subset `A ⊆ ℝ` agrees on
`A \ C` with a strictly decreasing Euclidean homeomorphism on `closure A \ C` for some countable
set `C`. -/
theorem exists_countable_closure_diff_strictAnti_homeomorph_extension {A : Set ℝ}
    (hA : ¬ A.Countable) {f : A → ℝ} (hf : StrictAnti f) :
    ∃ (C Y : Set ℝ) (F : ↥(closure A \ C) ≃ₜ ↥Y),
      C.Countable ∧ ¬ (closure A \ C).Countable ∧ StrictAnti F ∧
      ∀ (x : A) (hx : x.1 ∈ closure A \ C), (F ⟨x.1, hx⟩ : ℝ) = f x := by
  obtain ⟨C₁, g, hC₁, -, _, hg, hext⟩ :=
    exists_countable_closure_diff_strictAnti_extension hA hf
  obtain ⟨C₂, Y, h₂, -, hC₂, -, hh₂⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hg
  let C : Set ℝ := C₁ ∪ C₂
  have hC : C.Countable := hC₁.union hC₂
  have huncnt : ¬ (closure A \ C).Countable := fun hcnt ↦
    hA (((hcnt.mono (Set.sdiff_subset_sdiff_left subset_closure)).union hC).mono
      (Set.subset_sdiff_union A C))
  let eDom : ↥(closure A \ C) ≃ₜ ↥((closure A \ C₁) \ C₂) :=
    { toFun := fun x ↦ ⟨x.1, ⟨x.2.1, fun h ↦ x.2.2 (Or.inl h)⟩, fun h ↦ x.2.2 (Or.inr h)⟩
      invFun := fun x ↦ ⟨x.1, x.2.1.1, fun h ↦ h.elim x.2.1.2 x.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let F : ↥(closure A \ C) ≃ₜ ↥Y := eDom.trans h₂
  have hF_anti : StrictAnti F := by
    intro x y hxy
    have hxy' : (⟨x.1, x.2.1, fun h ↦ x.2.2 (Or.inl h)⟩ : ↥(closure A \ C₁)) <
        ⟨y.1, y.2.1, fun h ↦ y.2.2 (Or.inl h)⟩ := Subtype.coe_lt_coe.mpr hxy
    change (h₂ (eDom y) : ℝ) < (h₂ (eDom x) : ℝ)
    rw [hh₂ (eDom y), hh₂ (eDom x)]
    exact hg hxy'
  refine ⟨C, Y, F, hC, huncnt, hF_anti, ?_⟩
  intro x hx
  change (h₂ (eDom ⟨x.1, hx⟩) : ℝ) = f x
  rw [hh₂ (eDom ⟨x.1, hx⟩)]
  exact hext x ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩

/-- Every strictly increasing function `f : A → ℝ` on a subset `A ⊆ ℝ` extends to a strictly
increasing function on `closure A \ C` for some countable set `C` disjoint from `A`. -/
theorem exists_countable_closure_diff_strictMono_extension_general {A : Set ℝ} {f : A → ℝ}
    (hf : StrictMono f) :
    ∃ (C : Set ℝ) (g : ↥(closure A \ C) → ℝ), C.Countable ∧ Disjoint A C ∧ StrictMono g ∧
      ∀ (x : A) (hx : x.1 ∈ closure A \ C), g ⟨x.1, hx⟩ = f x := by
  have hneg : StrictAnti (fun x : A ↦ -f x) := fun x y hxy ↦ neg_lt_neg (hf hxy)
  obtain ⟨C, g, hC, hAC, hg, hext⟩ :=
    exists_countable_closure_diff_strictAnti_extension_general hneg
  refine ⟨C, fun x ↦ -g x, hC, hAC, fun x y hxy ↦ neg_lt_neg (hg hxy), ?_⟩
  intro x hx
  change -g ⟨x.1, hx⟩ = f x
  rw [hext x hx, neg_neg]

/-! ### Continuous $G_\delta$ restrictions on uncountable domains -/

/-- For any uncountable subset `D ⊆ ℝ` and strictly decreasing function `g : D → ℝ`, there exist
a `Gδ` set `U ⊆ ℝ`, a continuous strictly decreasing function `h : C(U, ℝ)`, and an uncountable
subset `D' ⊆ D ∩ U` on which `h` agrees with `g`. -/
theorem exists_isGδ_continuous_strictAnti_agree_uncountable {D : Set ℝ} (hD : ¬ D.Countable)
    {g : D → ℝ} (hg : StrictAnti g) :
    ∃ (U : Set ℝ) (h : C(U, ℝ)) (D' : Set ℝ),
      IsGδ U ∧ StrictAnti h ∧ D' ⊆ D ∧ D' ⊆ U ∧ ¬ D'.Countable ∧
      ∀ (x : ℝ) (hxD : x ∈ D) (hxU : x ∈ U), x ∈ D' → h ⟨x, hxU⟩ = g ⟨x, hxD⟩ := by
  obtain ⟨C₁, g₁, hC₁, -, _, hg₁, hext⟩ :=
    exists_countable_closure_diff_strictAnti_extension hD hg
  obtain ⟨C₂, Y, e, _, hC₂, -, he⟩ :=
    exists_countable_diff_homeomorph_apply_real_of_strictAnti hg₁
  let U : Set ℝ := (closure D \ C₁) \ C₂
  have hU_eq : U = closure D ∩ (C₁ ∪ C₂)ᶜ := by
    ext x
    simp [U, and_assoc]
  have hU_gdelta : IsGδ U := by
    rw [hU_eq]
    exact isClosed_closure.isGδ.inter (hC₁.union hC₂).isGδ_compl
  let h : C(U, ℝ) := ⟨fun x ↦ (e x : ℝ), continuous_subtype_val.comp e.continuous⟩
  have hh_anti : StrictAnti h := by
    intro x y hxy
    have hxy' : (⟨x.1, x.2.1⟩ : ↥(closure D \ C₁)) < ⟨y.1, y.2.1⟩ := hxy
    change (e y : ℝ) < (e x : ℝ)
    rw [he y, he x]
    exact hg₁ hxy'
  let D' : Set ℝ := D \ (C₁ ∪ C₂)
  have hD'_sub_D : D' ⊆ D := Set.sdiff_subset
  have hD'_sub_U : D' ⊆ U := by
    rintro x ⟨hxD, hxC⟩
    rw [Set.mem_union, not_or] at hxC
    exact ⟨⟨subset_closure hxD, hxC.1⟩, hxC.2⟩
  have hD'_uncnt : ¬ D'.Countable := by
    intro hcnt
    have hD_sub : D ⊆ D' ∪ (C₁ ∪ C₂) := Set.subset_sdiff_union D (C₁ ∪ C₂)
    exact hD ((hcnt.union (hC₁.union hC₂)).mono hD_sub)
  refine ⟨U, h, D', hU_gdelta, hh_anti, hD'_sub_D, hD'_sub_U, hD'_uncnt, ?_⟩
  intro x hxD hxU _
  change (e ⟨x, hxU⟩ : ℝ) = g ⟨x, hxD⟩
  rw [he ⟨x, hxU⟩]
  exact hext ⟨x, hxD⟩ hxU.1

/-- For any uncountable subset `D ⊆ ℝ` and strictly increasing function `g : D → ℝ`, there exist
a `Gδ` set `U ⊆ ℝ`, a continuous strictly increasing function `h : C(U, ℝ)`, and an uncountable
subset `D' ⊆ D ∩ U` on which `h` agrees with `g`. -/
theorem exists_isGδ_continuous_strictMono_agree_uncountable {D : Set ℝ} (hD : ¬ D.Countable)
    {g : D → ℝ} (hg : StrictMono g) :
    ∃ (U : Set ℝ) (h : C(U, ℝ)) (D' : Set ℝ),
      IsGδ U ∧ StrictMono h ∧ D' ⊆ D ∧ D' ⊆ U ∧ ¬ D'.Countable ∧
      ∀ (x : ℝ) (hxD : x ∈ D) (hxU : x ∈ U), x ∈ D' → h ⟨x, hxU⟩ = g ⟨x, hxD⟩ := by
  have hneg : StrictAnti (fun x : D ↦ -g x) := fun x y hxy ↦ neg_lt_neg (hg hxy)
  obtain ⟨U, h₁, D', hU, hh₁, hD'D, hD'U, hD'uncnt, hagree⟩ :=
    exists_isGδ_continuous_strictAnti_agree_uncountable hD hneg
  let h : C(U, ℝ) := ⟨fun x ↦ -h₁ x, h₁.continuous.neg⟩
  refine ⟨U, h, D', hU, fun x y hxy ↦ neg_lt_neg (hh₁ hxy), hD'D, hD'U, hD'uncnt, ?_⟩
  intro x hxD hxU hxD'
  change -h₁ ⟨x, hxU⟩ = g ⟨x, hxD⟩
  rw [hagree x hxD hxU hxD', neg_neg]

/-! ### Kuratowski's $G_\delta$ oscillation extension theorem -/

/-- Kuratowski's $G_\delta$ extension theorem for real-valued functions on subsets of `ℝ^n`:
every continuous function `g : C(A, ℝ)` on `A ⊆ Fin n → ℝ` extends continuously to a `Gδ`
superset `U ⊇ A`. -/
theorem exists_isGδ_continuous_extension_pi {n : ℕ} {A : Set (Fin n → ℝ)} (g : C(A, ℝ)) :
    ∃ (U : Set (Fin n → ℝ)) (hAU : A ⊆ U) (f : C(U, ℝ)),
      IsGδ U ∧ ∀ x : A, f ⟨x.1, hAU x.2⟩ = g x := by
  let O : ℕ → Set (Fin n → ℝ) := fun k ↦
    {z : Fin n → ℝ | ∃ V : Set (Fin n → ℝ), IsOpen V ∧ z ∈ V ∧
      ∀ x y : A, x.1 ∈ V → y.1 ∈ V → dist (g x) (g y) < 1 / ((k : ℝ) + 1)}
  have hO_open : ∀ k : ℕ, IsOpen (O k) := by
    intro k
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨V, hVo, hzV, hV⟩
    exact Filter.mem_of_superset (hVo.mem_nhds hzV) fun w hwV ↦ ⟨V, hVo, hwV, hV⟩
  let U : Set (Fin n → ℝ) := closure A ∩ ⋂ k : ℕ, O k
  have hU_gdelta : IsGδ U :=
    isClosed_closure.isGδ.inter (IsGδ.iInter_of_isOpen hO_open)
  have hAU : A ⊆ U := by
    intro a ha
    refine ⟨subset_closure ha, Set.mem_iInter.mpr fun k ↦ ?_⟩
    let ε : ℝ := (1 / ((k : ℝ) + 1)) / 2
    have hε : 0 < ε := by positivity
    let x₀ : A := ⟨a, ha⟩
    have hnhds : {x : A | dist (g x) (g x₀) < ε} ∈ 𝓝 x₀ :=
      (g.continuous.tendsto x₀) (Metric.ball_mem_nhds (g x₀) hε)
    rw [nhds_induced, Filter.mem_comap] at hnhds
    rcases hnhds with ⟨W, hW_nhds, hW_sub⟩
    rcases mem_nhds_iff.mp hW_nhds with ⟨V, hVW, hVo, haV⟩
    refine ⟨V, hVo, haV, fun x y hxV hyV ↦ ?_⟩
    have hxε : dist (g x) (g x₀) < ε := hW_sub (hVW hxV)
    have hyε : dist (g y) (g x₀) < ε := hW_sub (hVW hyV)
    have htri : dist (g x) (g y) ≤ dist (g x) (g x₀) + dist (g y) (g x₀) :=
      dist_triangle_right (g x) (g y) (g x₀)
    have hsum : ε + ε = 1 / ((k : ℝ) + 1) := add_halves (1 / ((k : ℝ) + 1))
    linarith
  let ι : A → U := fun x ↦ ⟨x.1, hAU x.2⟩
  have hι_ind : IsInducing ι :=
    Topology.IsInducing.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val Topology.IsInducing.subtypeVal
  have hι_dense : DenseRange ι := by
    intro u
    rw [mem_closure_iff]
    intro W hWo huW
    rw [isOpen_induced_iff] at hWo
    rcases hWo with ⟨W₀, hW₀o, rfl⟩
    obtain ⟨a, haW₀, haA⟩ := mem_closure_iff.mp u.2.1 W₀ hW₀o huW
    exact ⟨⟨a, hAU haA⟩, haW₀, ⟨a, haA⟩, rfl⟩
  have hdi : IsDenseInducing ι := ⟨hι_ind, hι_dense⟩
  have hcauchy : ∀ u : U, Cauchy (Filter.map g (Filter.comap ι (𝓝 u))) := by
    intro u
    have hne : (Filter.comap ι (𝓝 u)).NeBot := hdi.comap_nhds_neBot u
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨V, hVo, huV, hVosc⟩ := Set.mem_iInter.mp u.2.2 k
    have hVU : (Subtype.val ⁻¹' V : Set U) ∈ 𝓝 u :=
      (hVo.preimage continuous_subtype_val).mem_nhds huV
    have hSA : {x : A | x.1 ∈ V} ∈ Filter.comap ι (𝓝 u) :=
      Filter.preimage_mem_comap hVU
    refine ⟨g '' {x : A | x.1 ∈ V}, Filter.image_mem_map hSA, ?_⟩
    rintro _ ⟨x, hxV, rfl⟩ _ ⟨y, hyV, rfl⟩
    exact lt_trans (hVosc x y hxV hyV) hk
  let f : C(U, ℝ) := ⟨hdi.extend g, hdi.continuous_extend_of_cauchy hcauchy⟩
  refine ⟨U, hAU, f, hU_gdelta, ?_⟩
  intro x
  exact hdi.extend_eq g.continuous x

/-- One-dimensional specialization of Kuratowski's $G_\delta$ continuous extension theorem:
every continuous function `g : C(A, ℝ)` on `A ⊆ ℝ` extends continuously to a `Gδ` superset
`U ⊇ A`. -/
theorem exists_isGδ_continuous_extension_real {A : Set ℝ} (g : C(A, ℝ)) :
    ∃ (U : Set ℝ) (hAU : A ⊆ U) (f : C(U, ℝ)),
      IsGδ U ∧ ∀ x : A, f ⟨x.1, hAU x.2⟩ = g x := by
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  let A₁ : Set (Fin 1 → ℝ) := e ⁻¹' A
  let eA : A₁ → A := fun z ↦ ⟨e z.1, z.2⟩
  have heA_cont : Continuous eA := (e.continuous.comp continuous_subtype_val).subtype_mk _
  let g₁ : C(A₁, ℝ) := ⟨fun z ↦ g (eA z), g.continuous.comp heA_cont⟩
  obtain ⟨U₁, hA₁U₁, f₁, hU₁_gdelta, hf₁_ext⟩ := exists_isGδ_continuous_extension_pi g₁
  let U : Set ℝ := e.symm ⁻¹' U₁
  have hU_gdelta : IsGδ U := hU₁_gdelta.preimage e.symm.continuous
  have hAU : A ⊆ U := by
    intro a ha
    have hmem : e.symm a ∈ A₁ := by
      change e (e.symm a) ∈ A
      simpa using ha
    exact hA₁U₁ hmem
  let eU : U → U₁ := fun u ↦ ⟨e.symm u.1, u.2⟩
  have heU_cont : Continuous eU := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let f : C(U, ℝ) := ⟨fun u ↦ f₁ (eU u), f₁.continuous.comp heU_cont⟩
  refine ⟨U, hAU, f, hU_gdelta, ?_⟩
  intro x
  have hmem : e.symm x.1 ∈ A₁ := by
    change e (e.symm x.1) ∈ A
    simp
  have h1 := hf₁_ext ⟨e.symm x.1, hmem⟩
  have hx_eq : eA ⟨e.symm x.1, hmem⟩ = x := by
    apply Subtype.ext
    exact e.apply_symm_apply x.1
  simpa [f, eU, g₁, hx_eq] using h1

/-! ### Continuum cardinality bounds -/

/-- In any second-countable topological space, the collection of open subsets has cardinality at
most the continuum. -/
private lemma card_isOpen_le_continuum (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] :
    Cardinal.mk {O : Set X // IsOpen O} ≤ Cardinal.continuum := by
  let B : Set (Set X) := TopologicalSpace.countableBasis X
  have hB_cnt : Countable B := (TopologicalSpace.countable_countableBasis X).to_subtype
  have hB_basis : IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
  let φ : {O : Set X // IsOpen O} → Set B := fun O ↦ {b : B | b.1 ⊆ O.1}
  have hφ_inj : Function.Injective φ := by
    intro O₁ O₂ hφ
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      obtain ⟨b, hbB, hxb, hbO₁⟩ := hB_basis.mem_nhds_iff.mp (O₁.2.mem_nhds hx)
      have hb_mem : (⟨b, hbB⟩ : B) ∈ φ O₁ := hbO₁
      rw [hφ] at hb_mem
      exact hb_mem hxb
    · intro hx
      obtain ⟨b, hbB, hxb, hbO₂⟩ := hB_basis.mem_nhds_iff.mp (O₂.2.mem_nhds hx)
      have hb_mem : (⟨b, hbB⟩ : B) ∈ φ O₂ := hbO₂
      rw [← hφ] at hb_mem
      exact hb_mem hxb
  calc
    Cardinal.mk {O : Set X // IsOpen O} ≤ Cardinal.mk (Set B) :=
      Cardinal.mk_le_of_injective hφ_inj
    _ = 2 ^ Cardinal.mk B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

/-- In any second-countable topological space, the collection of `Gδ` subsets has cardinality at
most the continuum. -/
private lemma card_isGδ_le_continuum (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] :
    Cardinal.mk {U : Set X // IsGδ U} ≤ Cardinal.continuum := by
  have hex : ∀ U : {U : Set X // IsGδ U},
      ∃ f : ℕ → {O : Set X // IsOpen O}, U.1 = ⋂ k : ℕ, (f k).1 := by
    intro U
    obtain ⟨f, hf_open, hf_eq⟩ := isGδ_iff_eq_iInter_nat.mp U.2
    exact ⟨fun k ↦ ⟨f k, hf_open k⟩, hf_eq⟩
  choose Φ hΦ using hex
  have hΦ_inj : Function.Injective Φ := by
    intro U₁ U₂ h
    apply Subtype.ext
    rw [hΦ U₁, hΦ U₂, h]
  calc
    Cardinal.mk {U : Set X // IsGδ U} ≤ Cardinal.mk (ℕ → {O : Set X // IsOpen O}) :=
      Cardinal.mk_le_of_injective hΦ_inj
    _ = Cardinal.mk {O : Set X // IsOpen O} ^ ℵ₀ := by
      simp
    _ ≤ Cardinal.continuum ^ ℵ₀ :=
      Cardinal.power_le_power_right (card_isOpen_le_continuum X)
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

/-- On any separable space `Y`, the type `C(Y, ℝ)` of real-valued continuous functions has
cardinality at most the continuum. -/
private lemma card_continuousMap_real_le_continuum (Y : Type) [TopologicalSpace Y]
    [SeparableSpace Y] :
    Cardinal.mk C(Y, ℝ) ≤ Cardinal.continuum := by
  rcases isEmpty_or_nonempty Y with hEmp | hNe
  · have hsub : Subsingleton C(Y, ℝ) :=
      ⟨fun f₁ f₂ ↦ ContinuousMap.ext fun y ↦ isEmptyElim y⟩
    exact le_trans (Cardinal.le_one_iff_subsingleton.mpr hsub)
      (le_trans Cardinal.one_le_aleph0 Cardinal.aleph0_le_continuum)
  · let d : ℕ → Y := TopologicalSpace.denseSeq Y
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Y
    let ψ : C(Y, ℝ) → (ℕ → ℝ) := fun f k ↦ f (d k)
    have hψ_inj : Function.Injective ψ := by
      intro f₁ f₂ h
      ext y
      have hclosed : IsClosed {z : Y | f₁ z = f₂ z} :=
        isClosed_eq f₁.continuous f₂.continuous
      have hrange : Set.range d ⊆ {z : Y | f₁ z = f₂ z} := by
        rintro _ ⟨k, rfl⟩
        exact congrFun h k
      have huniv : closure (Set.range d) ⊆ {z : Y | f₁ z = f₂ z} :=
        closure_minimal hrange hclosed
      rw [hd.closure_range] at huniv
      exact huniv (Set.mem_univ y)
    calc
      Cardinal.mk C(Y, ℝ) ≤ Cardinal.mk (ℕ → ℝ) := Cardinal.mk_le_of_injective hψ_inj
      _ = Cardinal.continuum ^ ℵ₀ := by
        simp [Cardinal.mk_real]
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

/-- The family of open subsets of `ℝ` containing `ℚ` has cardinality at most the continuum. -/
theorem card_open_supersets_rat_le_continuum :
    Cardinal.mk {O : Set ℝ // IsOpen O ∧ Set.range ((↑) : ℚ → ℝ) ⊆ O} ≤ Cardinal.continuum := by
  let ι : {O : Set ℝ // IsOpen O ∧ Set.range ((↑) : ℚ → ℝ) ⊆ O} → {O : Set ℝ // IsOpen O} :=
    fun O ↦ ⟨O.1, O.2.1⟩
  have hι_inj : Function.Injective ι := by
    intro O₁ O₂ h
    exact Subtype.ext (congrArg (fun x : {O : Set ℝ // IsOpen O} ↦ x.1) h)
  exact le_trans (Cardinal.mk_le_of_injective hι_inj) (card_isOpen_le_continuum ℝ)

/-- The dependent sum over `n : ℕ` and `Gδ` subsets `U ⊆ Fin n → ℝ` of continuous functions
`C(U, ℝ)` has cardinality at most the continuum. -/
theorem card_sigma_nat_gdelta_continuousMap_pi_le_continuum :
    Cardinal.mk (Σ (n : ℕ) (U : {U : Set (Fin n → ℝ) // IsGδ U}), C(U.1, ℝ)) ≤
      Cardinal.continuum := by
  have h_inner : ∀ n : ℕ,
      Cardinal.mk (Σ (U : {U : Set (Fin n → ℝ) // IsGδ U}), C(U.1, ℝ)) ≤
        Cardinal.continuum := by
    intro n
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun U : {U : Set (Fin n → ℝ) // IsGδ U} ↦ Cardinal.mk C(U.1, ℝ)) ≤
          Cardinal.sum (fun _ : {U : Set (Fin n → ℝ) // IsGδ U} ↦ Cardinal.continuum) :=
        Cardinal.sum_le_sum _ _ fun U ↦ card_continuousMap_real_le_continuum U.1
      _ = Cardinal.mk {U : Set (Fin n → ℝ) // IsGδ U} * Cardinal.continuum :=
        Cardinal.sum_const' _ _
      _ ≤ Cardinal.continuum * Cardinal.continuum :=
        mul_le_mul' (card_isGδ_le_continuum (Fin n → ℝ)) le_rfl
      _ = Cardinal.continuum := Cardinal.continuum_mul_self
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun n : ℕ ↦
        Cardinal.mk (Σ (U : {U : Set (Fin n → ℝ) // IsGδ U}), C(U.1, ℝ))) ≤
        Cardinal.sum (fun _ : ℕ ↦ Cardinal.continuum) :=
      Cardinal.sum_le_sum _ _ h_inner
    _ = ℵ₀ * Cardinal.continuum := by rw [Cardinal.sum_const', Cardinal.mk_nat]
    _ = Cardinal.continuum := Cardinal.aleph0_mul_continuum

/-- The dependent sum over `Gδ` subsets `U ⊆ ℝ` of continuous strictly decreasing functions
`f : C(U, ℝ)` has cardinality at most the continuum. -/
theorem card_sigma_gdelta_continuous_strictAnti_le_continuum :
    Cardinal.mk (Σ (U : {U : Set ℝ // IsGδ U}), {f : C(U.1, ℝ) // StrictAnti f}) ≤
      Cardinal.continuum := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun U : {U : Set ℝ // IsGδ U} ↦
        Cardinal.mk {f : C(U.1, ℝ) // StrictAnti f}) ≤
        Cardinal.sum (fun _ : {U : Set ℝ // IsGδ U} ↦ Cardinal.continuum) := by
      refine Cardinal.sum_le_sum _ _ fun U ↦ ?_
      exact le_trans (Cardinal.mk_subtype_le _) (card_continuousMap_real_le_continuum U.1)
    _ = Cardinal.mk {U : Set ℝ // IsGδ U} * Cardinal.continuum := Cardinal.sum_const' _ _
    _ ≤ Cardinal.continuum * Cardinal.continuum :=
      mul_le_mul' (card_isGδ_le_continuum ℝ) le_rfl
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

/-! ### Baire category fiber and uncountability lemmas -/

/-- Any `Gδ` subset of a topological space is Baire measurable. -/
private lemma baireMeasurableSet_of_isGδ {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsGδ s) : BaireMeasurableSet s := by
  obtain ⟨V, hVo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hs
  exact BaireMeasurableSet.iInter fun n ↦ (hVo n).baireMeasurableSet

/-- For a `Gδ` subset `U` of a metrizable space `X` and `ψ : C(U, ℝ)`, the ambient image of every
fiber `ψ ⁻¹' {y}` is a `Gδ` set in `X`, hence Baire measurable. -/
private lemma isGδ_image_fiber {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {U : Set X} (hU : IsGδ U) (ψ : C(U, ℝ)) (y : ℝ) :
    IsGδ ((Subtype.val : U → X) '' (ψ ⁻¹' {y})) := by
  have hclosed : IsClosed (ψ ⁻¹' ({y} : Set ℝ)) := isClosed_singleton.preimage ψ.continuous
  obtain ⟨K, hKc, hKeq⟩ := isClosed_induced_iff.mp hclosed
  have himg : (Subtype.val : U → X) '' (ψ ⁻¹' {y}) = U ∩ K := by
    rw [← hKeq, Subtype.image_preimage_coe]
  rw [himg]
  exact hU.inter hKc.isGδ

/-- If two sets agree modulo the residual filter, both set differences are meager. -/
private lemma isMeagre_diff_of_residualEq {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s =ᵇ t) : IsMeagre (s \ t) ∧ IsMeagre (t \ s) := by
  have hmem : {x : X | x ∈ s ↔ x ∈ t} ∈ residual X := Filter.eventuallyEqSet_iff.mp h
  constructor
  · refine Filter.mem_of_superset hmem fun x hx hdiff ↦ ?_
    exact hdiff.2 (hx.mp hdiff.1)
  · refine Filter.mem_of_superset hmem fun x hx hdiff ↦ ?_
    exact hdiff.2 (hx.mpr hdiff.1)

/-- If a fiber `ψ ⁻¹' {y}` of a continuous function `ψ : C(U, ℝ)` on a `Gδ` set `U ⊆ ℝ` has
non-meager image in `ℝ`, then it is comeager in some nonempty open interval `(p, q)` with
rational endpoints `p < q`. -/
theorem exists_rat_Ioo_diff_isMeagre_of_not_isMeagre_fiber {U : Set ℝ} (hU : IsGδ U)
    (ψ : C(U, ℝ)) {y : ℝ}
    (hy : ¬ IsMeagre ((Subtype.val : U → ℝ) '' (ψ ⁻¹' {y}))) :
    ∃ p q : ℚ, (p : ℝ) < q ∧
      IsMeagre (Set.Ioo (p : ℝ) q \ ((Subtype.val : U → ℝ) '' (ψ ⁻¹' {y}))) := by
  let F : Set ℝ := (Subtype.val : U → ℝ) '' (ψ ⁻¹' {y})
  have hF_bm : BaireMeasurableSet F :=
    baireMeasurableSet_of_isGδ (isGδ_image_fiber hU ψ y)
  obtain ⟨W, hWo, hFW⟩ := hF_bm.residualEq_isOpen
  obtain ⟨hFW_diff, hWF_diff⟩ := isMeagre_diff_of_residualEq hFW
  have hW_ne : W.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Set.sdiff_empty] at hFW_diff
    exact hy hFW_diff
  rcases hW_ne with ⟨x₀, hx₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo x₀ hx₀
  obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (sub_lt_self x₀ hr)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right x₀ hr)
  have hpq : (p : ℝ) < q := lt_trans hp₂ hq₁
  have hIoo_sub : Set.Ioo (p : ℝ) q ⊆ W := by
    intro z hz
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨lt_trans hp₁ hz.1, lt_trans hz.2 hq₂⟩
  refine ⟨p, q, hpq, ?_⟩
  exact hWF_diff.mono (Set.sdiff_subset_sdiff_left hIoo_sub)

/-- If every non-meager fiber image of `ψ : C(U, ℝ)` in a Baire space `X` is comeager in some
member of a countable family `O` of nonempty open sets, then only countably many fibers have
non-meager image. -/
private lemma countable_nonmeagre_fibers_of_open_witness {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Countable ι] {U : Set X} (ψ : C(U, ℝ)) (O : ι → Set X)
    (hOo : ∀ i, IsOpen (O i)) (hOne : ∀ i, (O i).Nonempty)
    (hwit : ∀ y : {y : ℝ | ¬ IsMeagre ((Subtype.val : U → X) '' (ψ ⁻¹' {y}))},
      ∃ i : ι, IsMeagre (O i \ ((Subtype.val : U → X) '' (ψ ⁻¹' {y.1})))) :
    {y : ℝ | ¬ IsMeagre ((Subtype.val : U → X) '' (ψ ⁻¹' {y}))}.Countable := by
  choose Φ hΦ using hwit
  have hΦ_inj : Function.Injective Φ := by
    intro y₁ y₂ hEq
    by_contra hne
    have hy_ne : y₁.1 ≠ y₂.1 := fun h ↦ hne (Subtype.ext h)
    let F₁ : Set X := (Subtype.val : U → X) '' (ψ ⁻¹' {y₁.1})
    let F₂ : Set X := (Subtype.val : U → X) '' (ψ ⁻¹' {y₂.1})
    have hM₂ : IsMeagre (O (Φ y₁) \ F₂) := hEq ▸ hΦ y₂
    have hsub : O (Φ y₁) ⊆ (O (Φ y₁) \ F₁) ∪ (O (Φ y₁) \ F₂) := by
      intro x hxO
      by_cases hx₁ : x ∈ F₁
      · refine Or.inr ⟨hxO, fun hx₂ ↦ ?_⟩
        rcases hx₁ with ⟨u₁, hu₁, hu₁x⟩
        rcases hx₂ with ⟨u₂, hu₂, hu₂x⟩
        have hu_eq : u₁ = u₂ := Subtype.ext (hu₁x.trans hu₂x.symm)
        exact hy_ne ((hu_eq ▸ hu₁).symm.trans hu₂)
      · exact Or.inl ⟨hxO, hx₁⟩
    exact not_isMeagre_of_isOpen (hOo (Φ y₁)) (hOne (Φ y₁)) (((hΦ y₁).union hM₂).mono hsub)
  exact Set.countable_coe_iff.mp hΦ_inj.countable

/-- For any `Gδ` subset `U ⊆ ℝ` and continuous function `ψ : C(U, ℝ)`, only countably many values
`y ∈ ℝ` have non-meager fiber image in `ℝ`. -/
theorem countable_nonmeagre_fibers_gdelta_continuous {U : Set ℝ} (hU : IsGδ U)
    (ψ : C(U, ℝ)) :
    {y : ℝ | ¬ IsMeagre ((Subtype.val : U → ℝ) '' (ψ ⁻¹' {y}))}.Countable := by
  refine countable_nonmeagre_fibers_of_open_witness ψ
    (fun pq : {pq : ℚ × ℚ // (pq.1 : ℝ) < pq.2} ↦ Set.Ioo (pq.1.1 : ℝ) pq.1.2)
    (fun _ ↦ isOpen_Ioo) (fun pq ↦ Set.nonempty_Ioo.mpr pq.2) fun y ↦ ?_
  obtain ⟨p, q, hpq, hM⟩ := exists_rat_Ioo_diff_isMeagre_of_not_isMeagre_fiber hU ψ y.2
  exact ⟨⟨(p, q), hpq⟩, hM⟩

/-- If a fiber `ψ ⁻¹' {y}` of `ψ : C(U, ℝ)` on a `Gδ` subset `U ⊆ Fin n → ℝ` has non-meager image
in `Fin n → ℝ`, then it is comeager in some nonempty rational open box. -/
theorem exists_rat_pi_Ioo_diff_isMeagre_of_not_isMeagre_fiber {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsGδ U) (ψ : C(U, ℝ)) {y : ℝ}
    (hy : ¬ IsMeagre ((Subtype.val : U → Fin n → ℝ) '' (ψ ⁻¹' {y}))) :
    ∃ p q : Fin n → ℚ, (∀ i : Fin n, (p i : ℝ) < q i) ∧
      IsMeagre ((Set.univ.pi fun i : Fin n ↦ Set.Ioo (p i : ℝ) (q i)) \
        ((Subtype.val : U → Fin n → ℝ) '' (ψ ⁻¹' {y}))) := by
  let F : Set (Fin n → ℝ) := (Subtype.val : U → Fin n → ℝ) '' (ψ ⁻¹' {y})
  have hF_bm : BaireMeasurableSet F :=
    baireMeasurableSet_of_isGδ (isGδ_image_fiber hU ψ y)
  obtain ⟨W, hWo, hFW⟩ := hF_bm.residualEq_isOpen
  obtain ⟨hFW_diff, hWF_diff⟩ := isMeagre_diff_of_residualEq hFW
  have hW_ne : W.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Set.sdiff_empty] at hFW_diff
    exact hy hFW_diff
  rcases hW_ne with ⟨x₀, hx₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo x₀ hx₀
  have hex_pq : ∀ i : Fin n, ∃ pq : ℚ × ℚ,
      x₀ i - r < (pq.1 : ℝ) ∧ (pq.1 : ℝ) < x₀ i ∧
      x₀ i < (pq.2 : ℝ) ∧ (pq.2 : ℝ) < x₀ i + r := by
    intro i
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (sub_lt_self (x₀ i) hr)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (x₀ i) hr)
    exact ⟨(p, q), hp₁, hp₂, hq₁, hq₂⟩
  choose pq hp₁ hp₂ hq₁ hq₂ using hex_pq
  let p : Fin n → ℚ := fun i ↦ (pq i).1
  let q : Fin n → ℚ := fun i ↦ (pq i).2
  have hpq : ∀ i : Fin n, (p i : ℝ) < q i := fun i ↦ lt_trans (hp₂ i) (hq₁ i)
  have hbox_sub : (Set.univ.pi fun i : Fin n ↦ Set.Ioo (p i : ℝ) (q i)) ⊆ W := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    have hzi : z i ∈ Set.Ioo (p i : ℝ) (q i) := hz i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hp₁ i, hzi.1], by linarith [hq₂ i, hzi.2]⟩
  exact ⟨p, q, hpq, hWF_diff.mono (Set.sdiff_subset_sdiff_left hbox_sub)⟩

/-- For any `Gδ` subset `U ⊆ Fin n → ℝ` and continuous function `ψ : C(U, ℝ)`, only countably many
values `y ∈ ℝ` have non-meager fiber image in `Fin n → ℝ`. -/
theorem countable_nonmeagre_fibers_gdelta_continuous_pi {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsGδ U) (ψ : C(U, ℝ)) :
    {y : ℝ | ¬ IsMeagre ((Subtype.val : U → Fin n → ℝ) '' (ψ ⁻¹' {y}))}.Countable := by
  refine countable_nonmeagre_fibers_of_open_witness ψ
    (fun pq : {pq : (Fin n → ℚ) × (Fin n → ℚ) // ∀ i : Fin n, (pq.1 i : ℝ) < pq.2 i} ↦
      Set.univ.pi fun i : Fin n ↦ Set.Ioo (pq.1.1 i : ℝ) (pq.1.2 i))
    (fun _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    (fun pq ↦ ⟨fun i ↦ ((pq.1.1 i : ℝ) + (pq.1.2 i : ℝ)) / 2, fun i _ ↦ by
      have hi := pq.2 i
      exact ⟨by linarith, by linarith⟩⟩) fun y ↦ ?_
  obtain ⟨p, q, hpq, hM⟩ := exists_rat_pi_Ioo_diff_isMeagre_of_not_isMeagre_fiber hU ψ y.2
  exact ⟨⟨(p, q), hpq⟩, hM⟩

/-- Every singleton in `ℝ` is nowhere dense and therefore meager. -/
private lemma isMeagre_singleton_real (x : ℝ) : IsMeagre ({x} : Set ℝ) := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense, isClosed_singleton.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  rcases hy with ⟨r, hr, hball⟩
  have h1 : y + r / 2 = x := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hpos : |r / 2| < r := by
      rw [abs_of_pos (by linarith)]
      linarith
    simpa using hpos
  have h2 : y - r / 2 = x := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hpos : |-(r / 2)| < r := by
      rw [abs_neg, abs_of_pos (by linarith)]
      linarith
    have heq : y - r / 2 - y = -(r / 2) := by ring
    rwa [heq]
  linarith

/-- Every countable subset of `ℝ` is meager in the Euclidean topology. -/
theorem isMeagre_of_countable_real {S : Set ℝ} (hS : S.Countable) : IsMeagre S := by
  have heq : S = ⋃ x ∈ S, ({x} : Set ℝ) := (Set.biUnion_of_singleton S).symm
  rw [heq]
  exact isMeagre_biUnion hS fun x _ ↦ isMeagre_singleton_real x

/-- Any non-meager subset of `ℝ` is uncountable. -/
theorem not_countable_of_not_isMeagre_real {S : Set ℝ} (hS : ¬ IsMeagre S) : ¬ S.Countable :=
  fun hcnt ↦ hS (isMeagre_of_countable_real hcnt)

/-- Any nonempty open subset of `ℝ` minus a meager set is uncountable. -/
theorem not_countable_open_diff_isMeagre_real {O M : Set ℝ} (hO : IsOpen O) (hOne : O.Nonempty)
    (hM : IsMeagre M) : ¬ (O \ M).Countable := by
  intro hcnt
  have hO_sub : O ⊆ (O \ M) ∪ M := Set.subset_sdiff_union O M
  have hO_meagre : IsMeagre O := ((isMeagre_of_countable_real hcnt).union hM).mono hO_sub
  exact not_isMeagre_of_isOpen hO hOne hO_meagre

/-- For any countable family of open subsets of `ℝ` containing `ℚ` and any countable set `C ⊆ ℝ`,
the intersection `(⋂ i, U i) \ C` is uncountable on every nonempty open subset `O ⊆ ℝ`. -/
theorem not_countable_open_inter_iInter_open_rat_diff_countable {ι : Type*} [Countable ι]
    {U : ι → Set ℝ} {C O : Set ℝ} (hUo : ∀ i, IsOpen (U i))
    (hUQ : ∀ i, Set.range ((↑) : ℚ → ℝ) ⊆ U i) (hC : C.Countable)
    (hO : IsOpen O) (hOne : O.Nonempty) :
    ¬ (O ∩ ((⋂ i, U i) \ C)).Countable := by
  have hU_dense : ∀ i, Dense (U i) := fun i ↦ Rat.denseRange_cast.mono (hUQ i)
  have hInter_gdelta : IsGδ (⋂ i, U i) := IsGδ.iInter_of_isOpen hUo
  have hInter_dense : Dense (⋂ i, U i) :=
    dense_iInter_of_Gδ (fun i ↦ (hUo i).isGδ) hU_dense
  have hInter_compl_meagre : IsMeagre (⋂ i, U i)ᶜ := by
    rw [IsMeagre, compl_compl]
    exact residual_of_dense_Gδ hInter_gdelta hInter_dense
  have hM : IsMeagre ((⋂ i, U i)ᶜ ∪ C) :=
    hInter_compl_meagre.union (isMeagre_of_countable_real hC)
  have heq : O \ ((⋂ i, U i)ᶜ ∪ C) = O ∩ ((⋂ i, U i) \ C) := by
    ext x
    simp
  rw [← heq]
  exact not_countable_open_diff_isMeagre_real hO hOne hM

/-- For any countable family of open subsets of `ℝ` containing `ℚ` and any countable set `C ⊆ ℝ`,
`(⋂ i, U i) \ C` is uncountable. -/
theorem not_countable_iInter_open_rat_diff_countable {ι : Type*} [Countable ι]
    {U : ι → Set ℝ} {C : Set ℝ} (hUo : ∀ i, IsOpen (U i))
    (hUQ : ∀ i, Set.range ((↑) : ℚ → ℝ) ⊆ U i) (hC : C.Countable) :
    ¬ ((⋂ i, U i) \ C).Countable := by
  have h := not_countable_open_inter_iInter_open_rat_diff_countable hUo hUQ hC
    isOpen_univ Set.univ_nonempty
  simpa using h

end Papers.arxiv_2511_12327

end
