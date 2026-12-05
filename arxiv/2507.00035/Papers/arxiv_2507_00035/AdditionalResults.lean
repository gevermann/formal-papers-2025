module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alemayehu Negash, Meaza Bogale, "Weakly
   Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions",
   arXiv:2507.00035 (v1), https://arxiv.org/abs/2507.00035v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00035.Defs
public import Papers.arxiv_2507_00035.ControlLemmas
public import Papers.arxiv_2507_00035.Introduction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Section 4: Additional Results — Iterated Mappings, Sequences of Self-Maps, and Examples

This module formalizes Section 4 (*Additional Results*) of Alemayehu Negash and Meaza Bogale,
*"Weakly Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions"*
(`arXiv:2507.00035v1`), including the errata counterexamples and sharp repairs documented in
`README.md#formalization-notes`:

* **Theorem 4.1** (`errata_theorem_4_1_counterexample_without_inclusion`,
  `theorem_4_1_iterate`, `theorem_4_1`): counterexample showing that the literal statement without
  $T^m(K) \subseteq f(K)$ fails, followed by the repaired common fixed-point theorem for an
  iterate $T^m$ and for $(T, f)$ when $T$ and $f$ commute on $F(T^m) \cap F(f)$.
* **Example 4.2** (`ex42K`, `ex42T`, `ex42f`, `errata_example_4_2_iterated_formula`,
  `example_4_2`): exact computation of $T^2$ correcting the paper's piecewise formula on
  $[1/3, 15/23)$, together with full verification of all conclusions of Example 4.2.
* **Remark 4.3 & Example 4.4** (`ex44K`, `ex44T`, `ex44f`, `errata_example_4_4_counterexample`,
  `remark_4_3_repaired_example_4_4`): refutation of the literal Example 4.4 (where $T^2(3/2) = 2$
  and inequality (4.1.1) fails for every control function $\varphi$), paired with a repaired
  example rigorously establishing Remark 4.3.
* **Theorem 4.5** (`theorem_4_5`): unique common fixed point for a sequence of self-maps
  $\{T_n\}$ and a self-map $f$ under $T_1(K) \subseteq f(K)$, inequality (4.5.2), completeness of
  $T_1(K)$ or $f(K)$, and weak compatibility of $(T_1, f)$.
* **Remark 4.6** (`remark_4_6`, `remark_4_6_som_from_theorem_4_5`): derivation of inequality
  (4.5.2) with $\varphi(t) = (a_1 + a_2 + a_3 + a_4 + a_5)t$ from Som's five-term contraction
  (1.6.1), and the resulting common fixed-point corollary via Theorem 4.5 without requiring
  $T_n(K) \subseteq f(K)$ for $n > 1$ or continuity of $f$.
* **Example 4.7** (`ex47K`, `ex47T`, `ex47f`, `example_4_7`): sequence of self-maps on
  $(1/3, 1] \subseteq (0, 1]$ satisfying all hypotheses of Theorem 4.5 with unique common fixed
  point $2/3$, while $(T_j, f)$ is neither compatible nor reciprocally continuous on $K$ for
  every $j$.

All proofs depend only on standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2507_00035

open Filter Topology Set Function

variable {X : Type*}

/-! ## Compact-Interval Completeness Helper for Real Subtypes -/

private lemma isComplete_subtype_Icc {P : ℝ → Prop} {a b : ℝ}
    (hsub : ∀ t : ℝ, a ≤ t → t ≤ b → P t) :
    IsComplete {x : Subtype P | a ≤ x.1 ∧ x.1 ≤ b} := by
  let g : Icc a b → Subtype P := fun t ↦ ⟨t.1, hsub t.1 t.2.1 t.2.2⟩
  have hg_cont : Continuous g := continuous_subtype_val.subtype_mk _
  have hrange : range g = {x : Subtype P | a ≤ x.1 ∧ x.1 ≤ b} := by
    ext x
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
  rw [← hrange]
  exact (isCompact_range hg_cont).isComplete

/-! ## Theorem 4.1: Iterated Mapping Common Fixed-Point Theorem -/

/-- Counterexample showing that the literal statement of Theorem 4.1 (which omits the image
inclusion $T^m(K) \subseteq f(K)$) fails: on $K = \{0, 1\} \subseteq \mathbb{R}$ with
$T(x) = 0$, $f(x) = 1$, $m = 1$, and $\varphi(t) = \tfrac{1}{2}t$, every explicitly stated
hypothesis holds, yet $F(T^1) \cap F(f) = \emptyset$. -/
theorem errata_theorem_4_1_counterexample_without_inclusion :
    ∃ (K : Set ℝ) (T f φ : ℝ → ℝ) (m : ℕ),
      K.Nonempty ∧ 0 < m ∧ MapsTo T K K ∧ MapsTo f K K ∧ IsControlFunction φ ∧
      (∀ x ∈ K, ∀ y ∈ K, dist (T^[m] x) (T^[m] y) ≤ φ (pairMax T^[m] f x y)) ∧
      IsComplete (T^[m] '' K) ∧ IsComplete (f '' K) ∧
      WeaklyCompatibleOn K T^[m] f ∧
      fixedPointsOn K T^[m] ∩ fixedPointsOn K f = ∅ := by
  let K : Set ℝ := ({0, 1} : Set ℝ)
  let T : ℝ → ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t
  have hT_img : T^[1] '' K = {0} := by ext z; simp [K, T]
  have hf_img : f '' K = {1} := by ext z; simp [K, f]
  refine ⟨K, T, f, φ, 1, ⟨0, by simp [K]⟩, zero_lt_one,
    fun _ _ ↦ by simp [K, T], fun _ _ ↦ by simp [K, f],
    isControlFunction_const_mul (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y _
    simp only [iterate_one, T, dist_self, φ]
    exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
  · rw [hT_img]; exact isClosed_singleton.isComplete
  · rw [hf_img]; exact isClosed_singleton.isComplete
  · rw [weaklyCompatibleOn_iff]
    intro x _ hEq
    simp only [iterate_one, T, f] at hEq
    norm_num at hEq
  · ext x
    simp only [mem_inter_iff, mem_fixedPointsOn_iff, iterate_one, T, f, mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    linarith

/-- Part 1 of Theorem 4.1 (repaired with $T^m(K) \subseteq f(K)$): if $T$ and $f$ are self-maps
of a nonempty subset $K$ of a metric space $(X, d)$ with $T^m(K) \subseteq f(K)$, satisfying
inequality (4.1.1) for a control function $\varphi$, with either $T^m(K)$ or $f(K)$ complete and
$(T^m, f)$ weakly compatible on $K$, then $T^m$ and $f$ have a unique common fixed point in $K$.
(The proof holds for every $m \in \mathbb{N}$, in particular for all $m \ge 1$.) -/
theorem theorem_4_1_iterate [MetricSpace X] {K : Set X} {T f : X → X} {φ : ℝ → ℝ} {m : ℕ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : T^[m] '' K ⊆ f '' K) (hφ : IsControlFunction φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T^[m] x) (T^[m] y) ≤ φ (pairMax T^[m] f x y))
    (hcomp : IsComplete (T^[m] '' K) ∨ IsComplete (f '' K))
    (hwc : WeaklyCompatibleOn K T^[m] f) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T^[m] ∩ fixedPointsOn K f = {z} :=
  unique_commonFixedPt_of_pairMax_control_image_subset hK (hTK.iterate m) hfK hsub hφ hcontr
    hcomp hwc

/-- Theorem 4.1 (repaired with $T^m(K) \subseteq f(K)$): under the hypotheses of
`theorem_4_1_iterate`, if moreover $T$ and $f$ commute on $F(T^m) \cap F(f)$, then $T$ and $f$
have a unique common fixed point in $K$. -/
theorem theorem_4_1 [MetricSpace X] {K : Set X} {T f : X → X} {φ : ℝ → ℝ} {m : ℕ}
    (hK : K.Nonempty) (hTK : MapsTo T K K) (hfK : MapsTo f K K)
    (hsub : T^[m] '' K ⊆ f '' K) (hφ : IsControlFunction φ)
    (hcontr : ∀ x ∈ K, ∀ y ∈ K, dist (T^[m] x) (T^[m] y) ≤ φ (pairMax T^[m] f x y))
    (hcomp : IsComplete (T^[m] '' K) ∨ IsComplete (f '' K))
    (hwc : WeaklyCompatibleOn K T^[m] f)
    (hcomm : CommuteOn (fixedPointsOn K T^[m] ∩ fixedPointsOn K f) T f) :
    ∃! z : X, z ∈ K ∧ fixedPointsOn K T ∩ fixedPointsOn K f = {z} := by
  obtain ⟨z, ⟨hzK, hset_m⟩, _⟩ :=
    theorem_4_1_iterate hK hTK hfK hsub hφ hcontr hcomp hwc
  have hz_mem_m : z ∈ fixedPointsOn K T^[m] ∩ fixedPointsOn K f := by
    rw [hset_m]; exact mem_singleton z
  have hTmz : T^[m] z = z := (mem_fixedPointsOn_iff.mp hz_mem_m.1).2
  have hfz : f z = z := (mem_fixedPointsOn_iff.mp hz_mem_m.2).2
  have hTmTz : T^[m] (T z) = T z := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hTmz]
  have hfTz : f (T z) = T z := by
    have hc := commuteOn_iff.mp hcomm z hz_mem_m
    rw [hfz] at hc
    exact hc.symm
  have hTz : T z = z := by
    have hstep := hcontr (T z) (hTK hzK) z hzK
    rw [hTmTz, hTmz, pairMax_apply, hfTz, hfz, hTmTz, hTmz, dist_self, dist_self,
      dist_comm z (T z)] at hstep
    have hhalf : (dist (T z) z + dist (T z) z) / 2 = dist (T z) z := by ring
    have hmax : max (dist (T z) z) (max 0 (max 0 ((dist (T z) z + dist (T z) z) / 2))) =
        dist (T z) z := by
      rw [hhalf]; simp [dist_nonneg]
    rw [hmax] at hstep
    exact dist_eq_zero.mp (hφ.eq_zero_of_le dist_nonneg hstep)
  have hset : fixedPointsOn K T ∩ fixedPointsOn K f = {z} := by
    ext w
    simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_singleton_iff]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨⟨hwK, hTw⟩, ⟨_, hfw⟩⟩
      have hw_m : w ∈ fixedPointsOn K T^[m] ∩ fixedPointsOn K f :=
        ⟨mem_fixedPointsOn_iff.mpr ⟨hwK, Function.IsFixedPt.iterate hTw m⟩,
          mem_fixedPointsOn_iff.mpr ⟨hwK, hfw⟩⟩
      rwa [hset_m, mem_singleton_iff] at hw_m
    · subst hw
      exact ⟨⟨hzK, hTz⟩, ⟨hzK, hfz⟩⟩
  refine ⟨z, ⟨hzK, hset⟩, ?_⟩
  rintro w ⟨_, hw_eq⟩
  have hw_mem : w ∈ ({w} : Set X) := mem_singleton w
  rw [← hw_eq, hset, mem_singleton_iff] at hw_mem
  exact hw_mem

/-! ## Example 4.2: Iterated Contraction on $(1/4, 3] \subseteq (1/4, 4)$ -/

/-- The subset $K = (1/4, 3]$ inside $X = (1/4, 4)$ in Example 4.2. -/
def ex42K : Set (Ioo (1 / 4 : ℝ) 4) :=
  {x | x.1 ≤ 3}

lemma ex42K_def : ex42K = {x : Ioo (1 / 4 : ℝ) 4 | x.1 ≤ 3} := by rfl

@[simp]
lemma mem_ex42K_iff {x : Ioo (1 / 4 : ℝ) 4} : x ∈ ex42K ↔ x.1 ≤ 3 := by rfl

/-- The self-map $T$ of Example 4.2 on $X = (1/4, 4)$: $T(x) = 1/x$ for
$1/3 \le x \le 23/15$, and $T(x) = 1$ otherwise. -/
def ex42T (x : Ioo (1 / 4 : ℝ) 4) : Ioo (1 / 4 : ℝ) 4 :=
  if h : 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 then
    ⟨1 / x.1, by
      have hx_pos : (0 : ℝ) < x.1 := by linarith [h.1]
      exact ⟨(lt_div_iff₀ hx_pos).mpr (by linarith [h.2]),
        (div_lt_iff₀ hx_pos).mpr (by linarith [h.1])⟩⟩
  else
    ⟨1, by norm_num⟩

lemma ex42T_def (x : Ioo (1 / 4 : ℝ) 4) :
    (ex42T x).1 = if 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 then 1 / x.1 else 1 := by
  dsimp only [ex42T]; split_ifs <;> rfl

@[simp]
lemma ex42T_val (x : Ioo (1 / 4 : ℝ) 4) :
    (ex42T x).1 = if 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 then 1 / x.1 else 1 :=
  ex42T_def x

/-- The self-map $f$ of Example 4.2 on $X = (1/4, 4)$: $f(x) = -\tfrac{5}{4}x + \tfrac{9}{4}$ for
$1/3 \le x \le 23/15$, and $f(x) = 1$ otherwise. -/
def ex42f (x : Ioo (1 / 4 : ℝ) 4) : Ioo (1 / 4 : ℝ) 4 :=
  if h : 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 then
    ⟨-(5 / 4 : ℝ) * x.1 + 9 / 4, by constructor <;> linarith [h.1, h.2]⟩
  else
    ⟨1, by norm_num⟩

lemma ex42f_def (x : Ioo (1 / 4 : ℝ) 4) :
    (ex42f x).1 = if 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 then -(5 / 4 : ℝ) * x.1 + 9 / 4 else 1 := by
  dsimp only [ex42f]; split_ifs <;> rfl

@[simp]
lemma ex42f_val (x : Ioo (1 / 4 : ℝ) 4) :
    (ex42f x).1 = if 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 then -(5 / 4 : ℝ) * x.1 + 9 / 4 else 1 :=
  ex42f_def x

private lemma ex42T_iterate_two_val (x : Ioo (1 / 4 : ℝ) 4) :
    (ex42T^[2] x).1 = if 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15 then x.1 else 1 := by
  change (ex42T (ex42T x)).1 = _
  rw [ex42T_val, ex42T_val]
  by_cases h1 : 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15
  · simp only [h1, and_self, ↓reduceIte]
    have hx_pos : (0 : ℝ) < x.1 := by linarith [h1.1]
    by_cases h2 : 15 / 23 ≤ x.1
    · have hinv : 1 / 3 ≤ 1 / x.1 ∧ 1 / x.1 ≤ 23 / 15 :=
        ⟨(le_div_iff₀ hx_pos).mpr (by linarith [h1.2]),
          (div_le_iff₀ hx_pos).mpr (by linarith [h2])⟩
      have hsub : 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15 := ⟨h2, h1.2⟩
      simp only [hinv, hsub, and_self, ↓reduceIte]
      field_simp
    · push Not at h2
      have hgt : 23 / 15 < 1 / x.1 := (lt_div_iff₀ hx_pos).mpr (by linarith [h2])
      have hnot_inv : ¬ (1 / 3 ≤ 1 / x.1 ∧ 1 / x.1 ≤ 23 / 15) := fun hc ↦ by linarith [hc.2]
      have hnot2 : ¬ 15 / 23 ≤ x.1 := not_le.mpr h2
      simp only [hnot_inv, hnot2, false_and, ↓reduceIte]
  · have hnot_sub : ¬ (15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15) := fun hc ↦ h1 ⟨by linarith [hc.1], hc.2⟩
    simp only [h1, hnot_sub, ↓reduceIte]
    norm_num

/-- Errata analysis for Example 4.2: the paper's claimed piecewise formula $T^2(x) = x$ on
$[1/3, 23/15]$ fails on $[1/3, 15/23)$ (for instance, at $x = 1/3 \in K$, $T(1/3) = 3 > 23/15$ so
$T^2(1/3) = 1 \ne 1/3$). The exact formula is $T^2(x) = x$ iff $15/23 \le x \le 23/15$, and
$T^2(x) = 1$ otherwise, with image $T^2(K) = [15/23, 23/15]$. -/
theorem errata_example_4_2_iterated_formula :
    (∀ x : Ioo (1 / 4 : ℝ) 4,
      (ex42T^[2] x).1 = if 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15 then x.1 else 1) ∧
    (∃ x ∈ ex42K, x.1 = 1 / 3 ∧ (ex42T^[2] x).1 = 1 ∧ ex42T^[2] x ≠ x) ∧
    ex42T^[2] '' ex42K = {x : Ioo (1 / 4 : ℝ) 4 | 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15} := by
  refine ⟨ex42T_iterate_two_val, ?_, ?_⟩
  · let x₀ : Ioo (1 / 4 : ℝ) 4 := ⟨1 / 3, by norm_num⟩
    refine ⟨x₀, by norm_num [ex42K, x₀], rfl, ?_, ?_⟩
    · rw [ex42T_iterate_two_val]; norm_num [x₀]
    · intro hEq
      have hval := congrArg Subtype.val hEq
      rw [ex42T_iterate_two_val] at hval
      norm_num [x₀] at hval
  · ext y
    simp only [mem_image, mem_ex42K_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [ex42T_iterate_two_val]
      split_ifs with h
      · exact h
      · norm_num
    · rintro ⟨hy1, hy2⟩
      refine ⟨y, by linarith, Subtype.ext ?_⟩
      simp only [ex42T_iterate_two_val, hy1, hy2, and_self, ↓reduceIte]

private lemma ex42_contraction {x y : Ioo (1 / 4 : ℝ) 4} :
    dist (ex42T^[2] x) (ex42T^[2] y) ≤ (4 / 5 : ℝ) * pairMax ex42T^[2] ex42f x y := by
  by_cases hx : 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15
  · have hx_mid : 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 := ⟨by linarith [hx.1], hx.2⟩
    have hTx : (ex42T^[2] x).1 = x.1 := by
      simp only [ex42T_iterate_two_val, hx, and_self, ↓reduceIte]
    have hfx : (ex42f x).1 = -(5 / 4 : ℝ) * x.1 + 9 / 4 := by
      simp only [ex42f_val, hx_mid, and_self, ↓reduceIte]
    by_cases hy : 15 / 23 ≤ y.1 ∧ y.1 ≤ 23 / 15
    · have hy_mid : 1 / 3 ≤ y.1 ∧ y.1 ≤ 23 / 15 := ⟨by linarith [hy.1], hy.2⟩
      have hTy : (ex42T^[2] y).1 = y.1 := by
        simp only [ex42T_iterate_two_val, hy, and_self, ↓reduceIte]
      have hfy : (ex42f y).1 = -(5 / 4 : ℝ) * y.1 + 9 / 4 := by
        simp only [ex42f_val, hy_mid, and_self, ↓reduceIte]
      have hdist_f :
          dist (ex42f x) (ex42f y) = (5 / 4 : ℝ) * dist (ex42T^[2] x) (ex42T^[2] y) := by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hTx, hTy, hfx, hfy]
        have hsub : -(5 / 4 : ℝ) * x.1 + 9 / 4 - (-(5 / 4 : ℝ) * y.1 + 9 / 4) =
            -(5 / 4 : ℝ) * (x.1 - y.1) := by ring
        rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      have hle : dist (ex42f x) (ex42f y) ≤ pairMax ex42T^[2] ex42f x y := by
        rw [pairMax_def]; exact dist_fg_le_hybridMax _ _ _ _ _
      linarith
    · have hTy : (ex42T^[2] y).1 = 1 := by simp only [ex42T_iterate_two_val, hy, ↓reduceIte]
      have hdist_Tf :
          dist (ex42T^[2] x) (ex42f x) = (9 / 4 : ℝ) * dist (ex42T^[2] x) (ex42T^[2] y) := by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hTx, hTy, hfx]
        have hsub : x.1 - (-(5 / 4 : ℝ) * x.1 + 9 / 4) = (9 / 4 : ℝ) * (x.1 - 1) := by ring
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
      have hle : dist (ex42T^[2] x) (ex42f x) ≤ pairMax ex42T^[2] ex42f x y := by
        rw [pairMax_def]; exact dist_Tf_le_hybridMax _ _ _ _ _
      have hnn : 0 ≤ dist (ex42T^[2] x) (ex42T^[2] y) := dist_nonneg
      linarith
  · have hTx : (ex42T^[2] x).1 = 1 := by simp only [ex42T_iterate_two_val, hx, ↓reduceIte]
    by_cases hy : 15 / 23 ≤ y.1 ∧ y.1 ≤ 23 / 15
    · have hy_mid : 1 / 3 ≤ y.1 ∧ y.1 ≤ 23 / 15 := ⟨by linarith [hy.1], hy.2⟩
      have hTy : (ex42T^[2] y).1 = y.1 := by
        simp only [ex42T_iterate_two_val, hy, and_self, ↓reduceIte]
      have hfy : (ex42f y).1 = -(5 / 4 : ℝ) * y.1 + 9 / 4 := by
        simp only [ex42f_val, hy_mid, and_self, ↓reduceIte]
      have hdist_Tf :
          dist (ex42T^[2] y) (ex42f y) = (9 / 4 : ℝ) * dist (ex42T^[2] x) (ex42T^[2] y) := by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hTx, hTy, hfy,
          abs_sub_comm 1 y.1]
        have hsub : y.1 - (-(5 / 4 : ℝ) * y.1 + 9 / 4) = (9 / 4 : ℝ) * (y.1 - 1) := by ring
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
      have hle : dist (ex42T^[2] y) (ex42f y) ≤ pairMax ex42T^[2] ex42f x y := by
        rw [pairMax_def]; exact dist_Tg_le_hybridMax _ _ _ _ _
      have hnn : 0 ≤ dist (ex42T^[2] x) (ex42T^[2] y) := dist_nonneg
      linarith
    · have hTy : (ex42T^[2] y).1 = 1 := by simp only [ex42T_iterate_two_val, hy, ↓reduceIte]
      have h0 : dist (ex42T^[2] x) (ex42T^[2] y) = 0 := by
        rw [Subtype.dist_eq, Real.dist_eq, hTx, hTy, sub_self, abs_zero]
      rw [h0]
      exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)

/-- Complete verification of Example 4.2: despite the corrected piecewise formula for $T^2$, the
actual mappings `ex42T` and `ex42f` satisfy every conclusion of Example 4.2:
* $(T, f)$ fails inequality (3.4.1) for every control function $\varphi$ (at $x = 1, y = 1/3$);
* $T^2(K) = [15/23, 23/15] \subseteq [1/3, 11/6] = f(K)$, with both images complete;
* $(T^2, f)$ is weakly compatible on $K$ and satisfies (4.1.1) with $\varphi(t) = \tfrac{4}{5}t$;
* $F(T^2) \cap F(f) = \{1\}$, $T$ and $f$ commute on $F(T^2) \cap F(f)$, and
  $F(T) \cap F(f) = \{1\}$. -/
theorem example_4_2 :
    let onePt : Ioo (1 / 4 : ℝ) 4 := ⟨1, by norm_num⟩
    ex42K.Nonempty ∧
    MapsTo ex42T ex42K ex42K ∧ MapsTo ex42f ex42K ex42K ∧
    (∀ φ : ℝ → ℝ, IsControlFunction φ →
      ¬ ∀ x ∈ ex42K, ∀ y ∈ ex42K, dist (ex42T x) (ex42T y) ≤ φ (pairMax ex42T ex42f x y)) ∧
    ex42T^[2] '' ex42K = {x : Ioo (1 / 4 : ℝ) 4 | 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15} ∧
    ex42f '' ex42K = {x : Ioo (1 / 4 : ℝ) 4 | 1 / 3 ≤ x.1 ∧ x.1 ≤ 11 / 6} ∧
    ex42T^[2] '' ex42K ⊆ ex42f '' ex42K ∧
    IsComplete (ex42T^[2] '' ex42K) ∧ IsComplete (ex42f '' ex42K) ∧
    WeaklyCompatibleOn ex42K ex42T^[2] ex42f ∧
    (∀ x ∈ ex42K, ∀ y ∈ ex42K,
      dist (ex42T^[2] x) (ex42T^[2] y) ≤ (4 / 5 : ℝ) * pairMax ex42T^[2] ex42f x y) ∧
    fixedPointsOn ex42K ex42T^[2] ∩ fixedPointsOn ex42K ex42f = {onePt} ∧
    CommuteOn (fixedPointsOn ex42K ex42T^[2] ∩ fixedPointsOn ex42K ex42f) ex42T ex42f ∧
    fixedPointsOn ex42K ex42T ∩ fixedPointsOn ex42K ex42f = {onePt} := by
  let onePt : Ioo (1 / 4 : ℝ) 4 := ⟨1, by norm_num⟩
  have honeK : onePt ∈ ex42K := by norm_num [ex42K, onePt]
  have hK : ex42K.Nonempty := ⟨onePt, honeK⟩
  have hTK : MapsTo ex42T ex42K ex42K := by
    intro x _
    rw [mem_ex42K_iff, ex42T_val]
    split_ifs with h
    · exact (div_le_iff₀ (by linarith [h.1])).mpr (by linarith [h.1])
    · norm_num
  have hfK : MapsTo ex42f ex42K ex42K := by
    intro x _
    rw [mem_ex42K_iff, ex42f_val]
    split_ifs with h
    · linarith [h.1]
    · norm_num
  have hfail : ∀ φ : ℝ → ℝ, IsControlFunction φ →
      ¬ ∀ x ∈ ex42K, ∀ y ∈ ex42K, dist (ex42T x) (ex42T y) ≤ φ (pairMax ex42T ex42f x y) := by
    intro φ hφ hle
    let y₀ : Ioo (1 / 4 : ℝ) 4 := ⟨1 / 3, by norm_num⟩
    have hstep := hle onePt honeK y₀ (by norm_num [ex42K, y₀])
    have hT1 : (ex42T onePt).1 = 1 := by rw [ex42T_val]; norm_num [onePt]
    have hf1 : (ex42f onePt).1 = 1 := by rw [ex42f_val]; norm_num [onePt]
    have hTy : (ex42T y₀).1 = 3 := by rw [ex42T_val]; norm_num [y₀]
    have hfy : (ex42f y₀).1 = 11 / 6 := by rw [ex42f_val]; norm_num [y₀]
    have hdT : dist (ex42T onePt) (ex42T y₀) = 2 := by
      rw [Subtype.dist_eq, Real.dist_eq, hT1, hTy]; norm_num
    have hpm : pairMax ex42T ex42f onePt y₀ = 17 / 12 := by
      simp only [pairMax_apply, Subtype.dist_eq, Real.dist_eq, hT1, hf1, hTy, hfy]; norm_num
    rw [hdT, hpm] at hstep
    linarith [hφ.lt_self (by norm_num : (0 : ℝ) < 17 / 12)]
  have hT2_img :
      ex42T^[2] '' ex42K = {x : Ioo (1 / 4 : ℝ) 4 | 15 / 23 ≤ x.1 ∧ x.1 ≤ 23 / 15} :=
    errata_example_4_2_iterated_formula.2.2
  have hf_img :
      ex42f '' ex42K = {x : Ioo (1 / 4 : ℝ) 4 | 1 / 3 ≤ x.1 ∧ x.1 ≤ 11 / 6} := by
    ext y
    simp only [mem_image, mem_ex42K_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [ex42f_val]
      split_ifs with h
      · constructor <;> linarith [h.1, h.2]
      · norm_num
    · rintro ⟨hy1, hy2⟩
      let x : Ioo (1 / 4 : ℝ) 4 := ⟨(9 - 4 * y.1) / 5, by constructor <;> linarith⟩
      have hx_mid : 1 / 3 ≤ x.1 ∧ x.1 ≤ 23 / 15 := by dsimp only [x]; constructor <;> linarith
      refine ⟨x, by dsimp only [x]; linarith, Subtype.ext ?_⟩
      simp only [ex42f_val, hx_mid, and_self, ↓reduceIte, x]
      ring
  have hsub : ex42T^[2] '' ex42K ⊆ ex42f '' ex42K := by
    rw [hT2_img, hf_img]
    exact fun _ ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  have hcompT2 : IsComplete (ex42T^[2] '' ex42K) := by
    rw [hT2_img]; exact isComplete_subtype_Icc fun _ ht1 ht2 ↦ ⟨by linarith, by linarith⟩
  have hcompf : IsComplete (ex42f '' ex42K) := by
    rw [hf_img]; exact isComplete_subtype_Icc fun _ ht1 ht2 ↦ ⟨by linarith, by linarith⟩
  have hT1 : ex42T onePt = onePt := Subtype.ext (by rw [ex42T_val]; norm_num [onePt])
  have hf1 : ex42f onePt = onePt := Subtype.ext (by rw [ex42f_val]; norm_num [onePt])
  have hT21 : ex42T^[2] onePt = onePt :=
    Subtype.ext (by rw [ex42T_iterate_two_val]; norm_num [onePt])
  have hwc : WeaklyCompatibleOn ex42K ex42T^[2] ex42f := by
    rw [weaklyCompatibleOn_iff]
    intro x _ hEq
    have hval := congrArg Subtype.val hEq
    rw [ex42T_iterate_two_val, ex42f_val] at hval
    have hT2_eq : ex42T^[2] x = onePt := by
      apply Subtype.ext
      rw [ex42T_iterate_two_val]
      split_ifs at hval ⊢ with h1 h2 h2
      · linarith
      · exact absurd ⟨by linarith [h1.1], h1.2⟩ h2
      · linarith
      · rfl
    rw [hT2_eq, ← hEq, hT2_eq, hT21, hf1]
  have hcontr : ∀ x ∈ ex42K, ∀ y ∈ ex42K,
      dist (ex42T^[2] x) (ex42T^[2] y) ≤ (4 / 5 : ℝ) * pairMax ex42T^[2] ex42f x y :=
    fun _ _ _ _ ↦ ex42_contraction
  have hφ : IsControlFunction (fun t : ℝ ↦ (4 / 5 : ℝ) * t) :=
    isControlFunction_const_mul (by norm_num) (by norm_num)
  obtain ⟨z₂, ⟨_, hz₂_set⟩, _⟩ :=
    theorem_4_1_iterate hK hTK hfK hsub hφ hcontr (Or.inl hcompT2) hwc
  have hone_mem2 : onePt ∈ fixedPointsOn ex42K ex42T^[2] ∩ fixedPointsOn ex42K ex42f :=
    ⟨mem_fixedPointsOn_iff.mpr ⟨honeK, hT21⟩, mem_fixedPointsOn_iff.mpr ⟨honeK, hf1⟩⟩
  have hfix2 : fixedPointsOn ex42K ex42T^[2] ∩ fixedPointsOn ex42K ex42f = {onePt} := by
    have hz₂_eq : z₂ = onePt := by
      rw [hz₂_set, mem_singleton_iff] at hone_mem2; exact hone_mem2.symm
    rwa [hz₂_eq] at hz₂_set
  have hcomm :
      CommuteOn (fixedPointsOn ex42K ex42T^[2] ∩ fixedPointsOn ex42K ex42f) ex42T ex42f := by
    rw [hfix2, commuteOn_iff]
    intro x hx
    simp [mem_singleton_iff.mp hx, hT1, hf1]
  obtain ⟨z, ⟨_, hz_set⟩, _⟩ :=
    theorem_4_1 hK hTK hfK hsub hφ hcontr (Or.inl hcompT2) hwc hcomm
  have hone_mem : onePt ∈ fixedPointsOn ex42K ex42T ∩ fixedPointsOn ex42K ex42f :=
    ⟨mem_fixedPointsOn_iff.mpr ⟨honeK, hT1⟩, mem_fixedPointsOn_iff.mpr ⟨honeK, hf1⟩⟩
  have hfix : fixedPointsOn ex42K ex42T ∩ fixedPointsOn ex42K ex42f = {onePt} := by
    have hz_eq : z = onePt := by
      rw [hz_set, mem_singleton_iff] at hone_mem; exact hone_mem.symm
    rwa [hz_eq] at hz_set
  exact ⟨hK, hTK, hfK, hfail, hT2_img, hf_img, hsub, hcompT2, hcompf, hwc, hcontr, hfix2, hcomm,
    hfix⟩

/-! ## Remark 4.3 & Example 4.4: Non-Commutativity on $F(T^m) \cap F(f)$ -/

/-- The subset $K = (1/3, 2]$ inside $X = (0, 2]$ in Example 4.4. -/
def ex44K : Set (Ioc (0 : ℝ) 2) :=
  {x | (1 / 3 : ℝ) < x.1}

lemma ex44K_def : ex44K = {x : Ioc (0 : ℝ) 2 | (1 / 3 : ℝ) < x.1} := by rfl

@[simp]
lemma mem_ex44K_iff {x : Ioc (0 : ℝ) 2} : x ∈ ex44K ↔ (1 / 3 : ℝ) < x.1 := by rfl

/-- The literal self-map $T$ of Example 4.4 on $X = (0, 2]$: $T(x) = 2$ for $x < 1$, and
$T(x) = 1/x$ for $1 \le x \le 2$. -/
def ex44T (x : Ioc (0 : ℝ) 2) : Ioc (0 : ℝ) 2 :=
  if h : x.1 < 1 then
    ⟨2, by norm_num⟩
  else
    ⟨1 / x.1, by
      have hx1 : 1 ≤ x.1 := le_of_not_gt h
      have hx_pos : (0 : ℝ) < x.1 := by linarith
      exact ⟨one_div_pos.mpr hx_pos, (div_le_iff₀ hx_pos).mpr (by linarith)⟩⟩

lemma ex44T_def (x : Ioc (0 : ℝ) 2) :
    (ex44T x).1 = if x.1 < 1 then 2 else 1 / x.1 := by
  dsimp only [ex44T]; split_ifs <;> rfl

@[simp]
lemma ex44T_val (x : Ioc (0 : ℝ) 2) :
    (ex44T x).1 = if x.1 < 1 then 2 else 1 / x.1 :=
  ex44T_def x

/-- The literal self-map $f$ of Example 4.4 on $X = (0, 2]$: $f(x) = 2$ for $x < 1$, and
$f(x) = \tfrac{3}{2}x - 1$ for $1 \le x \le 2$. -/
def ex44f (x : Ioc (0 : ℝ) 2) : Ioc (0 : ℝ) 2 :=
  if h : x.1 < 1 then
    ⟨2, by norm_num⟩
  else
    ⟨(3 / 2 : ℝ) * x.1 - 1, by
      have hx1 : 1 ≤ x.1 := le_of_not_gt h
      exact ⟨by linarith, by linarith [x.2.2]⟩⟩

lemma ex44f_def (x : Ioc (0 : ℝ) 2) :
    (ex44f x).1 = if x.1 < 1 then 2 else (3 / 2 : ℝ) * x.1 - 1 := by
  dsimp only [ex44f]; split_ifs <;> rfl

@[simp]
lemma ex44f_val (x : Ioc (0 : ℝ) 2) :
    (ex44f x).1 = if x.1 < 1 then 2 else (3 / 2 : ℝ) * x.1 - 1 :=
  ex44f_def x

/-- Refutation of the literal Example 4.4 (documented in `README.md#formalization-notes`):
* for $y = 3/2 \in K$, $T(3/2) = 2/3 < 1$ so $T^2(3/2) = 2 \ne 3/2$, refuting the paper's claimed
  formula $T^2(x) = x$ on $[1, 2]$;
* at $x = 1, y = 3/2 \in K$, $d(T^2 x, T^2 y) = 1 > 7/8 = \mathrm{pairMax}(T^2, f, x, y)$, so no
  control function $\varphi$ (in particular not $\varphi(t) = \tfrac{2}{3}t$) satisfies inequality
  (4.1.1) on $K$. -/
theorem errata_example_4_4_counterexample :
    MapsTo ex44T ex44K ex44K ∧ MapsTo ex44f ex44K ex44K ∧
    (∃ y ∈ ex44K, y.1 = 3 / 2 ∧ (ex44T^[2] y).1 = 2 ∧ ex44T^[2] y ≠ y) ∧
    (∀ φ : ℝ → ℝ, IsControlFunction φ →
      ¬ ∀ x ∈ ex44K, ∀ y ∈ ex44K,
        dist (ex44T^[2] x) (ex44T^[2] y) ≤ φ (pairMax ex44T^[2] ex44f x y)) := by
  have hTK : MapsTo ex44T ex44K ex44K := by
    intro x _
    rw [mem_ex44K_iff, ex44T_val]
    split_ifs with h
    · norm_num
    · exact (lt_div_iff₀ x.2.1).mpr (by linarith [x.2.2])
  have hfK : MapsTo ex44f ex44K ex44K := by
    intro x _
    rw [mem_ex44K_iff, ex44f_val]
    split_ifs with h
    · norm_num
    · linarith [le_of_not_gt h]
  let x₀ : Ioc (0 : ℝ) 2 := ⟨1, by norm_num⟩
  let y₀ : Ioc (0 : ℝ) 2 := ⟨3 / 2, by norm_num⟩
  have hT2x₀ : (ex44T^[2] x₀).1 = 1 := by
    change (ex44T (ex44T x₀)).1 = 1; rw [ex44T_val, ex44T_val]; norm_num [x₀]
  have hT2y₀ : (ex44T^[2] y₀).1 = 2 := by
    change (ex44T (ex44T y₀)).1 = 2; rw [ex44T_val, ex44T_val]; norm_num [y₀]
  have hfx₀ : (ex44f x₀).1 = 1 / 2 := by rw [ex44f_val]; norm_num [x₀]
  have hfy₀ : (ex44f y₀).1 = 5 / 4 := by rw [ex44f_val]; norm_num [y₀]
  refine ⟨hTK, hfK, ⟨y₀, by norm_num [ex44K, y₀], rfl, hT2y₀, ?_⟩, ?_⟩
  · intro hEq
    have hval := congrArg Subtype.val hEq
    rw [hT2y₀] at hval; norm_num [y₀] at hval
  · intro φ hφ hle
    have hstep := hle x₀ (by norm_num [ex44K, x₀]) y₀ (by norm_num [ex44K, y₀])
    have hd : dist (ex44T^[2] x₀) (ex44T^[2] y₀) = 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, hT2x₀, hT2y₀]; norm_num
    have hpm : pairMax ex44T^[2] ex44f x₀ y₀ = 7 / 8 := by
      simp only [pairMax_apply, Subtype.dist_eq, Real.dist_eq, hT2x₀, hT2y₀, hfx₀, hfy₀]; norm_num
    rw [hd, hpm] at hstep
    linarith [hφ.lt_self (by norm_num : (0 : ℝ) < 7 / 8)]

/-- Rigorous verification of Remark 4.3 via a repaired finite example on
$K = \{0, 1, 2\} \subseteq \mathbb{R}$ ($T(0) = 1$, $T(1) = T(2) = 0$, $f(x) = 2 - x$,
$\varphi(t) = \tfrac{2}{3}t$): all hypotheses of Theorem 4.1 hold for $m = 2$,
$F(T^m) \cap F(f) = \{1\}$ for all even $m \ge 1$ and $\emptyset$ for all odd $m$,
$T$ and $f$ fail to commute on $F(T^m) \cap F(f)$ for every even $m \ge 1$, and
$F(T) \cap F(f) = \emptyset$. -/
theorem remark_4_3_repaired_example_4_4 :
    ∃ (K : Set ℝ) (T f φ : ℝ → ℝ),
      K.Nonempty ∧ MapsTo T K K ∧ MapsTo f K K ∧ IsControlFunction φ ∧
      T^[2] '' K ⊆ f '' K ∧ IsComplete (T^[2] '' K) ∧ IsComplete (f '' K) ∧
      WeaklyCompatibleOn K T^[2] f ∧
      (∀ x ∈ K, ∀ y ∈ K, dist (T^[2] x) (T^[2] y) ≤ φ (pairMax T^[2] f x y)) ∧
      (∀ m : ℕ, 1 ≤ m → Even m → fixedPointsOn K T^[m] ∩ fixedPointsOn K f = {1}) ∧
      (∀ m : ℕ, Odd m → fixedPointsOn K T^[m] ∩ fixedPointsOn K f = ∅) ∧
      (∀ m : ℕ, 1 ≤ m → Even m → ¬ CommuteOn (fixedPointsOn K T^[m] ∩ fixedPointsOn K f) T f) ∧
      fixedPointsOn K T ∩ fixedPointsOn K f = ∅ := by
  classical
  let K : Set ℝ := ({0, 1, 2} : Set ℝ)
  let T : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  let f : ℝ → ℝ := fun x ↦ 2 - x
  let φ : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * t
  have hT0 : T 0 = 1 := by simp [T]
  have hT1 : T 1 = 0 := by simp [T]
  have hT2 : T 2 = 0 := by simp [T]
  have hT_iter : ∀ m : ℕ, 1 ≤ m →
      (Even m → T^[m] 0 = 0 ∧ T^[m] 1 = 1 ∧ T^[m] 2 = 1) ∧
      (Odd m → T^[m] 0 = 1 ∧ T^[m] 1 = 0 ∧ T^[m] 2 = 0) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction k with
    | zero =>
      refine ⟨fun hev ↦ by norm_num at hev, fun _ ↦ ?_⟩
      simp only [zero_add, iterate_one, hT0, hT1, hT2, and_self]
    | succ k ih =>
      have hsucc : ∀ x : ℝ, T^[k + 1 + 1] x = T (T^[k + 1] x) := fun x ↦
        Function.iterate_succ_apply' T (k + 1) x
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hodd_prev : Odd (k + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | hodd'
          · obtain ⟨s, hs⟩ := hev; omega
          · exact hodd'
        obtain ⟨h0, h1, h2⟩ := ih.2 hodd_prev
        rw [hsucc 0, hsucc 1, hsucc 2, h0, h1, h2, hT1, hT0]
        exact ⟨rfl, rfl, rfl⟩
      · have hev_prev : Even (k + 1) := by
          rcases Nat.even_or_odd (k + 1) with hev' | ⟨r, hr⟩
          · exact hev'
          · obtain ⟨s, hs⟩ := hodd; omega
        obtain ⟨h0, h1, h2⟩ := ih.1 hev_prev
        rw [hsucc 0, hsucc 1, hsucc 2, h0, h1, h2, hT0, hT1]
        exact ⟨rfl, rfl, rfl⟩
  have hT2_vals : T^[2] 0 = 0 ∧ T^[2] 1 = 1 ∧ T^[2] 2 = 1 :=
    (hT_iter 2 (by norm_num)).1 ⟨1, rfl⟩
  have hK_fin : K.Finite := by simp [K]
  have hfix_even : ∀ m : ℕ, 1 ≤ m → Even m → fixedPointsOn K T^[m] ∩ fixedPointsOn K f = {1} := by
    intro m hm hev
    have hvals := (hT_iter m hm).1 hev
    ext x
    simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, ⟨_, hfx⟩⟩ ↦ by dsimp only [f] at hfx; linarith, ?_⟩
    rintro rfl
    exact ⟨⟨by simp [K], hvals.2.1⟩, ⟨by simp [K], by norm_num [f]⟩⟩
  have hfix_odd : ∀ m : ℕ, Odd m → fixedPointsOn K T^[m] ∩ fixedPointsOn K f = ∅ := by
    intro m hodd
    have hvals := (hT_iter m (by obtain ⟨k, rfl⟩ := hodd; omega)).2 hodd
    ext x
    simp only [mem_inter_iff, mem_fixedPointsOn_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hTmx⟩, ⟨_, hfx⟩⟩
    have hx1 : x = 1 := by dsimp only [f] at hfx; linarith
    subst hx1
    rw [hvals.2.1] at hTmx
    norm_num at hTmx
  refine ⟨K, T, f, φ, ⟨0, by simp [K]⟩, ?_, ?_,
    isControlFunction_const_mul (by norm_num) (by norm_num), ?_,
    (hK_fin.image _).isCompact.isComplete, (hK_fin.image _).isCompact.isComplete, ?_, ?_,
    hfix_even, hfix_odd, ?_, by simpa only [iterate_one] using hfix_odd 1 odd_one⟩
  · intro x hx
    simp only [K, mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp [hT0, hT1, hT2]
  · intro x hx
    simp only [K, mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> norm_num [f]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [K, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨2, by simp [K], by simp [f, hT2_vals.1]⟩
    · exact ⟨1, by simp [K], by norm_num [f, hT2_vals.2.1]⟩
    · exact ⟨1, by simp [K], by norm_num [f, hT2_vals.2.2]⟩
  · rw [weaklyCompatibleOn_iff]
    intro x hx hEq
    simp only [K, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hT2_vals.1] at hEq; norm_num [f] at hEq
    · have hf1 : f 1 = 1 := by norm_num [f]
      rw [hf1, hT2_vals.2.1, hf1]
    · rw [hT2_vals.2.2] at hEq; norm_num [f] at hEq
  · intro x hx y hy
    simp only [K, mem_insert_iff, mem_singleton_iff] at hx hy
    have h0f : dist (T^[2] 0) (f 0) = 2 := by rw [hT2_vals.1, Real.dist_eq]; norm_num [f]
    have hle_of_left : ∀ u : ℝ, dist (T^[2] 0) (T^[2] u) ≤ 1 →
        dist (T^[2] 0) (T^[2] u) ≤ φ (pairMax T^[2] f 0 u) := fun u hd ↦ by
      have hle : dist (T^[2] 0) (f 0) ≤ pairMax T^[2] f 0 u := by
        rw [pairMax_def]; exact dist_Tf_le_hybridMax _ _ _ _ _
      dsimp only [φ]; linarith
    have hle_of_right : ∀ u : ℝ, dist (T^[2] u) (T^[2] 0) ≤ 1 →
        dist (T^[2] u) (T^[2] 0) ≤ φ (pairMax T^[2] f u 0) := fun u hd ↦ by
      have hle : dist (T^[2] 0) (f 0) ≤ pairMax T^[2] f u 0 := by
        rw [pairMax_def]; exact dist_Tg_le_hybridMax _ _ _ _ _
      dsimp only [φ]; linarith
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp only [dist_self, φ]; exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
    · exact hle_of_left 1 (by rw [hT2_vals.1, hT2_vals.2.1, Real.dist_eq]; norm_num)
    · exact hle_of_left 2 (by rw [hT2_vals.1, hT2_vals.2.2, Real.dist_eq]; norm_num)
    · exact hle_of_right 1 (by rw [hT2_vals.2.1, hT2_vals.1, Real.dist_eq]; norm_num)
    · simp only [dist_self, φ]; exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
    · rw [hT2_vals.2.1, hT2_vals.2.2, dist_self]
      exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
    · exact hle_of_right 2 (by rw [hT2_vals.2.2, hT2_vals.1, Real.dist_eq]; norm_num)
    · rw [hT2_vals.2.2, hT2_vals.2.1, dist_self]
      exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
    · simp only [dist_self, φ]; exact mul_nonneg (by norm_num) (pairMax_nonneg _ _ _ _)
  · intro m hm hev hcomm
    rw [hfix_even m hm hev, commuteOn_iff] at hcomm
    have hc := hcomm 1 (mem_singleton 1)
    have hf1 : f 1 = 1 := by norm_num [f]
    rw [hf1, hT1] at hc
    norm_num [f] at hc

/-! ## Theorem 4.5 & Remark 4.6: Sequences of Self-Maps -/

/-- Theorem 4.5: let $\{T_n\}_{n \in \mathbb{N}}$ (0-indexed, with $T_0$ corresponding to $T_1$)
and $f$ be self-maps of a nonempty subset $K$ of a metric space $(X, d)$ satisfying
$T_0(K) \subseteq f(K)$, inequality (4.5.2) with a control function $\varphi$, completeness of
either $T_0(K)$ or $f(K)$, and weak compatibility of $(T_0, f)$ on $K$. Then $\{T_n\}$ and $f$
have a unique common fixed point in $K$. -/
theorem theorem_4_5 [MetricSpace X] {K : Set X} {T : ℕ → X → X} {f : X → X} {φ : ℝ → ℝ}
    (hK : K.Nonempty) (hTK : ∀ n, MapsTo (T n) K K) (hfK : MapsTo f K K)
    (hsub : T 0 '' K ⊆ f '' K) (hφ : IsControlFunction φ)
    (hcontr : ∀ j : ℕ, ∀ x ∈ K, ∀ y ∈ K,
      dist (T 0 x) (T j y) ≤ φ (seqPairMax (T 0) (T j) f x y))
    (hcomp : IsComplete (T 0 '' K) ∨ IsComplete (f '' K))
    (hwc : WeaklyCompatibleOn K (T 0) f) :
    ∃! z : X, z ∈ K ∧ f z = z ∧ ∀ n : ℕ, T n z = z := by
  have hcontr0 : ∀ x ∈ K, ∀ y ∈ K, dist (T 0 x) (T 0 y) ≤ φ (pairMax (T 0) f x y) := by
    intro x hx y hy
    simpa only [seqPairMax_self] using hcontr 0 x hx y hy
  obtain ⟨z, ⟨hzK, hset0⟩, _⟩ :=
    unique_commonFixedPt_of_pairMax_control_image_subset hK (hTK 0) hfK hsub hφ hcontr0 hcomp hwc
  have hz_mem : z ∈ fixedPointsOn K (T 0) ∩ fixedPointsOn K f := by
    rw [hset0]; exact mem_singleton z
  have hT0z : T 0 z = z := (mem_fixedPointsOn_iff.mp hz_mem.1).2
  have hfz : f z = z := (mem_fixedPointsOn_iff.mp hz_mem.2).2
  have hTnz : ∀ n : ℕ, T n z = z := by
    intro n
    have hstep := hcontr n z hzK z hzK
    rw [seqPairMax_apply, hT0z, hfz, dist_self, zero_add, dist_comm (T n z) z] at hstep
    have hhalf : dist z (T n z) / 2 ≤ dist z (T n z) := half_le_self dist_nonneg
    have hmax : max (0 : ℝ) (max 0 (max (dist z (T n z)) (dist z (T n z) / 2))) =
        dist z (T n z) := by
      rw [max_eq_left hhalf, max_eq_right dist_nonneg, max_eq_right dist_nonneg]
    rw [hmax] at hstep
    exact (dist_eq_zero.mp (hφ.eq_zero_of_le dist_nonneg hstep)).symm
  refine ⟨z, ⟨hzK, hfz, hTnz⟩, ?_⟩
  rintro w ⟨hwK, hfw, hTnw⟩
  have hw_mem : w ∈ fixedPointsOn K (T 0) ∩ fixedPointsOn K f :=
    ⟨mem_fixedPointsOn_iff.mpr ⟨hwK, hTnw 0⟩, mem_fixedPointsOn_iff.mpr ⟨hwK, hfw⟩⟩
  rwa [hset0, mem_singleton_iff] at hw_mem

/-- Remark 4.6 (Part 1): Som's five-coefficient inequality (1.6.1) on $K$ with
$a_1, \dots, a_5 \ge 0$ and $r = a_1 + a_2 + a_3 + a_4 + a_5 < 1$ implies inequality (4.5.2)
with the linear control function $\varphi(t) = r t$. -/
theorem remark_4_6 [PseudoMetricSpace X] {K : Set X} {T : ℕ → X → X} {f : X → X}
    {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅)
    (hsum : a₁ + a₂ + a₃ + a₄ + a₅ < 1)
    (hcontr : ∀ (i j : ℕ), ∀ x ∈ K, ∀ y ∈ K,
      dist (T i x) (T j y) ≤
        a₁ * dist (T i x) (f x) + a₂ * dist (T j y) (f y) +
          a₃ * dist (T i x) (f y) + a₄ * dist (T j y) (f x) + a₅ * dist (f x) (f y)) :
    IsControlFunction (fun t : ℝ ↦ (a₁ + a₂ + a₃ + a₄ + a₅) * t) ∧
      ∀ j : ℕ, ∀ x ∈ K, ∀ y ∈ K,
        dist (T 0 x) (T j y) ≤ (a₁ + a₂ + a₃ + a₄ + a₅) * seqPairMax (T 0) (T j) f x y := by
  refine ⟨isControlFunction_const_mul (by linarith) hsum, fun j x hx y hy ↦ ?_⟩
  have hxy := hcontr 0 j x hx y hy
  have hyx := hcontr j 0 y hy x hx
  rw [dist_comm (T j y) (T 0 x), dist_comm (f y) (f x)] at hyx
  let M := seqPairMax (T 0) (T j) f x y
  have h1 : dist (f x) (f y) ≤ M := by
    dsimp only [M]; rw [seqPairMax_apply]; exact le_max_left _ _
  have h2 : dist (T 0 x) (f x) ≤ M := by
    dsimp only [M]; rw [seqPairMax_apply]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : dist (T j y) (f y) ≤ M := by
    dsimp only [M]; rw [seqPairMax_apply]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h4 : (dist (T 0 x) (f y) + dist (T j y) (f x)) / 2 ≤ M := by
    dsimp only [M]; rw [seqPairMax_apply]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm1 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (a₁ + a₂) / 2)
  have hm2 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (a₁ + a₂) / 2)
  have hm3 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ a₃ + a₄)
  have hm4 := mul_le_mul_of_nonneg_left h1 ha₅
  linarith

/-- Remark 4.6 (Part 2): combining `remark_4_6` with `theorem_4_5` yields a unique common fixed
point for $\{T_n\}$ and $f$ under Som's five-term contraction (1.6.1) assuming only
$T_0(K) \subseteq f(K)$, completeness of $T_0(K)$ or $f(K)$, and weak compatibility of $(T_0, f)$,
without requiring $T_n(K) \subseteq f(K)$ for $n > 0$ or continuity of $f$. -/
theorem remark_4_6_som_from_theorem_4_5 [MetricSpace X] {K : Set X} {T : ℕ → X → X} {f : X → X}
    {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hK : K.Nonempty) (hTK : ∀ n, MapsTo (T n) K K) (hfK : MapsTo f K K)
    (hsub : T 0 '' K ⊆ f '' K)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅)
    (hsum : a₁ + a₂ + a₃ + a₄ + a₅ < 1)
    (hcontr : ∀ (i j : ℕ), ∀ x ∈ K, ∀ y ∈ K,
      dist (T i x) (T j y) ≤
        a₁ * dist (T i x) (f x) + a₂ * dist (T j y) (f y) +
          a₃ * dist (T i x) (f y) + a₄ * dist (T j y) (f x) + a₅ * dist (f x) (f y))
    (hcomp : IsComplete (T 0 '' K) ∨ IsComplete (f '' K))
    (hwc : WeaklyCompatibleOn K (T 0) f) :
    ∃! z : X, z ∈ K ∧ f z = z ∧ ∀ n : ℕ, T n z = z := by
  obtain ⟨hφ, h452⟩ := remark_4_6 ha₁ ha₂ ha₃ ha₄ ha₅ hsum hcontr
  exact theorem_4_5 hK hTK hfK hsub hφ h452 hcomp hwc

/-! ## Example 4.7: Non-Compatible, Non-Reciprocally-Continuous Sequence of Self-Maps -/

/-- The subset $K = (1/3, 1]$ inside $X = (0, 1]$ in Example 4.7. -/
def ex47K : Set (Ioc (0 : ℝ) 1) :=
  {x | (1 / 3 : ℝ) < x.1}

lemma ex47K_def : ex47K = {x : Ioc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1} := by rfl

@[simp]
lemma mem_ex47K_iff {x : Ioc (0 : ℝ) 1} : x ∈ ex47K ↔ (1 / 3 : ℝ) < x.1 := by rfl

/-- The sequence of self-maps $\{T_{n+1}\}_{n \in \mathbb{N}}$ of Example 4.7 on $X = (0, 1]$:
$T_{n+1}(x) = 1 - x/2$ for $2/3 \le x < 1$, and $T_{n+1}(x) = 1/3 + 1/(6(n+1))$ for
$x < 2/3$ or $x = 1$. -/
def ex47T (n : ℕ) (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  if h : 2 / 3 ≤ x.1 ∧ x.1 < 1 then
    ⟨1 - x.1 / 2, by constructor <;> linarith [h.1, h.2]⟩
  else
    ⟨1 / 3 + 1 / (6 * ((n : ℝ) + 1)), by
      have hpos : (0 : ℝ) < 1 / (6 * ((n : ℝ) + 1)) := by positivity
      have hle : 1 / (6 * ((n : ℝ) + 1)) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith⟩⟩

lemma ex47T_def (n : ℕ) (x : Ioc (0 : ℝ) 1) :
    (ex47T n x).1 =
      if 2 / 3 ≤ x.1 ∧ x.1 < 1 then 1 - x.1 / 2 else 1 / 3 + 1 / (6 * ((n : ℝ) + 1)) := by
  dsimp only [ex47T]; split_ifs <;> rfl

@[simp]
lemma ex47T_val (n : ℕ) (x : Ioc (0 : ℝ) 1) :
    (ex47T n x).1 =
      if 2 / 3 ≤ x.1 ∧ x.1 < 1 then 1 - x.1 / 2 else 1 / 3 + 1 / (6 * ((n : ℝ) + 1)) :=
  ex47T_def n x

/-- The self-map $f$ of Example 4.7 on $X = (0, 1]$: $f(x) = 4/3 - x$ for $2/3 \le x < 1$, and
$f(x) = 1$ for $x < 2/3$ or $x = 1$. -/
def ex47f (x : Ioc (0 : ℝ) 1) : Ioc (0 : ℝ) 1 :=
  if h : 2 / 3 ≤ x.1 ∧ x.1 < 1 then
    ⟨4 / 3 - x.1, by constructor <;> linarith [h.1, h.2]⟩
  else
    ⟨1, by norm_num⟩

lemma ex47f_def (x : Ioc (0 : ℝ) 1) :
    (ex47f x).1 = if 2 / 3 ≤ x.1 ∧ x.1 < 1 then 4 / 3 - x.1 else 1 := by
  dsimp only [ex47f]; split_ifs <;> rfl

@[simp]
lemma ex47f_val (x : Ioc (0 : ℝ) 1) :
    (ex47f x).1 = if 2 / 3 ≤ x.1 ∧ x.1 < 1 then 4 / 3 - x.1 else 1 :=
  ex47f_def x

private lemma ex47_contraction (j : ℕ) {x y : Ioc (0 : ℝ) 1} :
    dist (ex47T 0 x) (ex47T j y) ≤ (1 / 2 : ℝ) * seqPairMax (ex47T 0) (ex47T j) ex47f x y := by
  have hc_pos : (0 : ℝ) < 1 / (6 * ((j : ℝ) + 1)) := by positivity
  have hc_le : 1 / (6 * ((j : ℝ) + 1)) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  by_cases hx : 2 / 3 ≤ x.1 ∧ x.1 < 1
  · have hT0x : (ex47T 0 x).1 = 1 - x.1 / 2 := by
      simp only [ex47T_val, hx, and_self, ↓reduceIte]
    have hfx : (ex47f x).1 = 4 / 3 - x.1 := by
      simp only [ex47f_val, hx, and_self, ↓reduceIte]
    by_cases hy : 2 / 3 ≤ y.1 ∧ y.1 < 1
    · have hTjy : (ex47T j y).1 = 1 - y.1 / 2 := by
        simp only [ex47T_val, hy, and_self, ↓reduceIte]
      have hfy : (ex47f y).1 = 4 / 3 - y.1 := by
        simp only [ex47f_val, hy, and_self, ↓reduceIte]
      have hd_eq : dist (ex47T 0 x) (ex47T j y) = (1 / 2 : ℝ) * dist (ex47f x) (ex47f y) := by
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hT0x, hTjy, hfx, hfy]
        have h1 : 1 - x.1 / 2 - (1 - y.1 / 2) = (1 / 2 : ℝ) * (y.1 - x.1) := by ring
        have h2 : 4 / 3 - x.1 - (4 / 3 - y.1) = y.1 - x.1 := by ring
        rw [h1, h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hle : dist (ex47f x) (ex47f y) ≤ seqPairMax (ex47T 0) (ex47T j) ex47f x y := by
        rw [seqPairMax_apply]; exact le_max_left _ _
      linarith
    · have hTjy : (ex47T j y).1 = 1 / 3 + 1 / (6 * ((j : ℝ) + 1)) := by
        simp only [ex47T_val, hy, ↓reduceIte]
      have hfy : (ex47f y).1 = 1 := by simp only [ex47f_val, hy, ↓reduceIte]
      have hd_lhs : dist (ex47T 0 x) (ex47T j y) =
          2 / 3 - x.1 / 2 - 1 / (6 * ((j : ℝ) + 1)) := by
        rw [Subtype.dist_eq, Real.dist_eq, hT0x, hTjy, abs_of_nonneg (by linarith [hx.2])]; ring
      have hd_Tjf : dist (ex47T j y) (ex47f y) = 2 / 3 - 1 / (6 * ((j : ℝ) + 1)) := by
        rw [Subtype.dist_eq, Real.dist_eq, hTjy, hfy, abs_sub_comm, abs_of_nonneg (by linarith)]
        ring
      have hle : dist (ex47T j y) (ex47f y) ≤ seqPairMax (ex47T 0) (ex47T j) ex47f x y := by
        rw [seqPairMax_apply]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith [hx.1]
  · have hT0x : (ex47T 0 x).1 = 1 / 2 := by simp only [ex47T_val, hx, ↓reduceIte]; norm_num
    have hfx : (ex47f x).1 = 1 := by simp only [ex47f_val, hx, ↓reduceIte]
    have hd_T0f : dist (ex47T 0 x) (ex47f x) = 1 / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq, hT0x, hfx]; norm_num
    have hle : dist (ex47T 0 x) (ex47f x) ≤ seqPairMax (ex47T 0) (ex47T j) ex47f x y := by
      rw [seqPairMax_apply]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    by_cases hy : 2 / 3 ≤ y.1 ∧ y.1 < 1
    · have hTjy : (ex47T j y).1 = 1 - y.1 / 2 := by
        simp only [ex47T_val, hy, and_self, ↓reduceIte]
      have hd_lhs : dist (ex47T 0 x) (ex47T j y) = 1 / 2 - y.1 / 2 := by
        rw [Subtype.dist_eq, Real.dist_eq, hT0x, hTjy, abs_sub_comm,
          abs_of_nonneg (by linarith [hy.2])]; ring
      linarith [hy.1]
    · have hTjy : (ex47T j y).1 = 1 / 3 + 1 / (6 * ((j : ℝ) + 1)) := by
        simp only [ex47T_val, hy, ↓reduceIte]
      have hd_lhs : dist (ex47T 0 x) (ex47T j y) = 1 / 6 - 1 / (6 * ((j : ℝ) + 1)) := by
        rw [Subtype.dist_eq, Real.dist_eq, hT0x, hTjy, abs_of_nonneg (by linarith)]; ring
      linarith

/-- Complete verification of Example 4.7: on $K = (1/3, 1] \subseteq (0, 1]$, the sequence
$\{T_{n+1}\}$ and $f$ satisfy all hypotheses of Theorem 4.5 with $\varphi(t) = \tfrac{1}{2}t$
and unique common fixed point $2/3 \in K$, while $(T_{j+1}, f)$ is neither compatible nor
reciprocally continuous on $K$ for every $j \in \mathbb{N}$ (witnessed by
$x_n = 2/3 + 1/(n + 4)$). -/
theorem example_4_7 :
    let twoThirds : Ioc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩
    ex47K.Nonempty ∧
    (∀ n : ℕ, MapsTo (ex47T n) ex47K ex47K) ∧ MapsTo ex47f ex47K ex47K ∧
    ex47T 0 '' ex47K = {x : Ioc (0 : ℝ) 1 | 1 / 2 ≤ x.1 ∧ x.1 ≤ 2 / 3} ∧
    ex47T 0 '' ex47K ⊆ ex47f '' ex47K ∧
    IsComplete (ex47T 0 '' ex47K) ∧
    (∀ n : ℕ, WeaklyCompatibleOn ex47K (ex47T n) ex47f) ∧
    (∀ j : ℕ, ∀ x ∈ ex47K, ∀ y ∈ ex47K,
      dist (ex47T 0 x) (ex47T j y) ≤ (1 / 2 : ℝ) * seqPairMax (ex47T 0) (ex47T j) ex47f x y) ∧
    (twoThirds ∈ ex47K ∧ ex47f twoThirds = twoThirds ∧
      (∀ n : ℕ, ex47T n twoThirds = twoThirds) ∧
      ∀ w ∈ ex47K, ex47f w = w → (∀ n : ℕ, ex47T n w = w) → w = twoThirds) ∧
    (∀ j : ℕ, ¬ CompatibleOn ex47K (ex47T j) ex47f ∧
      ¬ ReciprocalContinuousOn ex47K (ex47T j) ex47f) := by
  let twoThirds : Ioc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩
  have h23K : twoThirds ∈ ex47K := by norm_num [ex47K, twoThirds]
  have hK : ex47K.Nonempty := ⟨twoThirds, h23K⟩
  have hTK : ∀ n : ℕ, MapsTo (ex47T n) ex47K ex47K := by
    intro n x _
    rw [mem_ex47K_iff, ex47T_val]
    split_ifs with h
    · linarith [h.2]
    · have hpos : (0 : ℝ) < 1 / (6 * ((n : ℝ) + 1)) := by positivity
      linarith
  have hfK : MapsTo ex47f ex47K ex47K := by
    intro x _
    rw [mem_ex47K_iff, ex47f_val]
    split_ifs with h
    · linarith [h.2]
    · norm_num
  have hT0_img : ex47T 0 '' ex47K = {x : Ioc (0 : ℝ) 1 | 1 / 2 ≤ x.1 ∧ x.1 ≤ 2 / 3} := by
    ext y
    simp only [mem_image, mem_ex47K_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [ex47T_val]
      split_ifs with h
      · exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · norm_num
    · rintro ⟨hy1, hy2⟩
      rcases eq_or_lt_of_le hy1 with hEq | hlt
      · let x : Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
        refine ⟨x, by norm_num [x], Subtype.ext ?_⟩
        rw [ex47T_val]; norm_num [x, ← hEq]
      · let x : Ioc (0 : ℝ) 1 := ⟨2 * (1 - y.1), by constructor <;> linarith⟩
        have hx_mid : 2 / 3 ≤ x.1 ∧ x.1 < 1 := by dsimp only [x]; constructor <;> linarith
        refine ⟨x, by dsimp only [x]; linarith, Subtype.ext ?_⟩
        simp only [ex47T_val, hx_mid, and_self, ↓reduceIte, x]
        ring
  have hsub : ex47T 0 '' ex47K ⊆ ex47f '' ex47K := by
    rw [hT0_img]
    intro y ⟨hy1, hy2⟩
    let x : Ioc (0 : ℝ) 1 := ⟨4 / 3 - y.1, by constructor <;> linarith⟩
    have hx_mid : 2 / 3 ≤ x.1 ∧ x.1 < 1 := by dsimp only [x]; constructor <;> linarith
    refine ⟨x, by rw [mem_ex47K_iff]; dsimp only [x]; linarith, Subtype.ext ?_⟩
    simp only [ex47f_val, hx_mid, and_self, ↓reduceIte, x]
    ring
  have hcompT0 : IsComplete (ex47T 0 '' ex47K) := by
    rw [hT0_img]; exact isComplete_subtype_Icc fun _ ht1 ht2 ↦ ⟨by linarith, by linarith⟩
  have hT23 : ∀ n : ℕ, ex47T n twoThirds = twoThirds := fun n ↦
    Subtype.ext (by rw [ex47T_val]; norm_num [twoThirds])
  have hf23 : ex47f twoThirds = twoThirds :=
    Subtype.ext (by rw [ex47f_val]; norm_num [twoThirds])
  have hwc : ∀ n : ℕ, WeaklyCompatibleOn ex47K (ex47T n) ex47f := by
    intro n
    rw [weaklyCompatibleOn_iff]
    intro x _ hEq
    have hval := congrArg Subtype.val hEq
    rw [ex47T_val, ex47f_val] at hval
    by_cases h : 2 / 3 ≤ x.1 ∧ x.1 < 1
    · simp only [h, and_self, ↓reduceIte] at hval
      have hx_eq : x = twoThirds := Subtype.ext (by dsimp only [twoThirds]; linarith)
      rw [hx_eq, hT23 n, hf23, hT23 n]
    · simp only [h, ↓reduceIte] at hval
      have hle : 1 / (6 * ((n : ℝ) + 1)) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  have hcontr : ∀ j : ℕ, ∀ x ∈ ex47K, ∀ y ∈ ex47K,
      dist (ex47T 0 x) (ex47T j y) ≤ (1 / 2 : ℝ) * seqPairMax (ex47T 0) (ex47T j) ex47f x y :=
    fun j _ _ _ _ ↦ ex47_contraction j
  have hφ : IsControlFunction (fun t : ℝ ↦ (1 / 2 : ℝ) * t) :=
    isControlFunction_const_mul (by norm_num) (by norm_num)
  obtain ⟨z, _, hz_uniq⟩ :=
    theorem_4_5 hK hTK hfK hsub hφ hcontr (Or.inl hcompT0) (hwc 0)
  have hz_eq : z = twoThirds := (hz_uniq twoThirds ⟨h23K, hf23, hT23⟩).symm
  have huniq : ∀ w ∈ ex47K, ex47f w = w → (∀ n : ℕ, ex47T n w = w) → w = twoThirds :=
    fun w hwK hfw hTnw ↦ (hz_uniq w ⟨hwK, hfw, hTnw⟩).trans hz_eq
  have hnot_cr : ∀ j : ℕ,
      ¬ CompatibleOn ex47K (ex47T j) ex47f ∧ ¬ ReciprocalContinuousOn ex47K (ex47T j) ex47f := by
    intro j
    let x : ℕ → Ioc (0 : ℝ) 1 := fun n ↦
      ⟨2 / 3 + 1 / ((n : ℝ) + 4), by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨by linarith, by linarith⟩⟩
    have hx_mem : ∀ n, x n ∈ ex47K := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      rw [mem_ex47K_iff]; dsimp only [x]; linarith
    have hx_mid : ∀ n, 2 / 3 ≤ (x n).1 ∧ (x n).1 < 1 := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
    have hfx_val : ∀ n, (ex47f (x n)).1 = 2 / 3 - 1 / ((n : ℝ) + 4) := fun n ↦ by
      simp only [ex47f_val, hx_mid n, and_self, ↓reduceIte, x]; ring
    have hTx_val : ∀ n, (ex47T j (x n)).1 = 2 / 3 - 1 / (2 * ((n : ℝ) + 4)) := fun n ↦ by
      simp only [ex47T_val, hx_mid n, and_self, ↓reduceIte, x]
      have hne : (n : ℝ) + 4 ≠ 0 := by positivity
      field_simp; ring
    have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 3 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)
      refine h.congr fun n ↦ ?_
      push_cast; ring_nf
    have hfx_tend : Tendsto (fun n ↦ ex47f (x n)) atTop (𝓝 twoThirds) := by
      rw [tendsto_subtype_rng]
      have h := (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub hinv_tend
      simpa only [sub_zero, ← hfx_val] using h
    have hTx_tend : Tendsto (fun n ↦ ex47T j (x n)) atTop (𝓝 twoThirds) := by
      rw [tendsto_subtype_rng]
      have hhalf : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 4))) atTop (𝓝 0) := by
        have h := hinv_tend.div_const 2
        rw [zero_div] at h
        exact h.congr fun n ↦ by rw [div_div, mul_comm ((n : ℝ) + 4) 2]
      have h := (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub hhalf
      simpa only [sub_zero, ← hTx_val] using h
    have hTfx_val :
        ∀ n, (ex47T j (ex47f (x n))).1 = 1 / 3 + 1 / (6 * ((j : ℝ) + 1)) := fun n ↦ by
      have hlt : (ex47f (x n)).1 < 2 / 3 := by
        rw [hfx_val]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
        linarith
      have hnot : ¬ (2 / 3 ≤ (ex47f (x n)).1 ∧ (ex47f (x n)).1 < 1) :=
        fun hc ↦ not_le.mpr hlt hc.1
      simp only [ex47T_val, hnot, ↓reduceIte]
    have hfTx_val : ∀ n, (ex47f (ex47T j (x n))).1 = 1 := fun n ↦ by
      have hlt : (ex47T j (x n)).1 < 2 / 3 := by
        rw [hTx_val]
        have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 4)) := by positivity
        linarith
      have hnot : ¬ (2 / 3 ≤ (ex47T j (x n)).1 ∧ (ex47T j (x n)).1 < 1) :=
        fun hc ↦ not_le.mpr hlt hc.1
      simp only [ex47f_val, hnot, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro hcompat
      have hlim := compatibleOn_iff.mp hcompat x twoThirds hx_mem h23K hTx_tend hfx_tend
      have hle : 1 / (6 * ((j : ℝ) + 1)) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have hconst : (fun n : ℕ ↦ dist (ex47T j (ex47f (x n))) (ex47f (ex47T j (x n)))) =
          fun _ ↦ 2 / 3 - 1 / (6 * ((j : ℝ) + 1)) := by
        funext n
        rw [Subtype.dist_eq, Real.dist_eq, hTfx_val n, hfTx_val n, abs_sub_comm,
          abs_of_nonneg (by linarith)]
        ring
      rw [hconst] at hlim
      have h0 := tendsto_nhds_unique tendsto_const_nhds hlim
      linarith
    · intro hrecip
      have hlim :=
        (reciprocalContinuousOn_iff.mp hrecip x twoThirds hx_mem h23K hTx_tend hfx_tend).2
      have hval_lim : Tendsto (fun n ↦ (ex47f (ex47T j (x n))).1) atTop (𝓝 (ex47f twoThirds).1) :=
        tendsto_subtype_rng.mp hlim
      simp only [hfTx_val, hf23] at hval_lim
      have hEq : (1 : ℝ) = 2 / 3 := tendsto_nhds_unique tendsto_const_nhds hval_lim
      norm_num at hEq
  exact ⟨hK, hTK, hfK, hT0_img, hsub, hcompT0, hwc, hcontr, ⟨h23K, hf23, hT23, huniq⟩, hnot_cr⟩

end Papers.arxiv_2507_00035
