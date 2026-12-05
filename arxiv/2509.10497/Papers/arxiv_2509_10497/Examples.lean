module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Hasanuzzaman, Abhishikta Das, Sumit Som,
   "Relation-Theoretic Banach Contraction Principle in Topological Spaces with an Application",
   arXiv:2509.10497 (v1), https://arxiv.org/abs/2509.10497, DOI:
   https://doi.org/10.1007/s40995-026-02013-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10497.FixedPoint

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Illustrative Examples and Joint-Hypothesis Witnesses

Formalizes the two illustrative examples on $\Omega = \mathbb{R}^2$ supporting the main
relation-theoretic contraction theorems together with unconditional joint-hypothesis witnesses on
$\mathbb{R}$:

1. **First illustrative example (`ex34G`, `ex34S`, `ex34R`)**: on $\Omega = \mathbb{R} \times
   \mathbb{R}$, $g((a_1, v_1), (a_2, v_2)) = v_1 - v_2$ is continuous and satisfies global symmetry
   (g2), triangle inequality (g3), and relation-restricted (g1)–(g3), fails global point-separation
   (g1) on $\mathbb{R}^2$ while satisfying (g1) on
   $\mathcal{R} = \{((a_1, u_1), (a_2, u_2)) \mid a_1 = a_2\}$, and the map
   $S(u, a) = (u, a / 4)$ satisfies the global topologically Banach contraction condition with
   $\alpha = 1 / 2$, $S$-closedness, $g$-$\mathcal{R}$-completeness, nonemptiness of
   $\Omega(S; \mathcal{R})$, $g$-$\mathcal{R}$-continuity, and the $\mathcal{R}$-contraction
   bound with $\alpha = 1 / 2$, admitting $(0, 0)$ (and every $(u, 0)$) as fixed points and
   geometric Picard convergence $S^n(0, 1) = (0, 4^{-n}) \to (0, 0)$.
2. **Second illustrative example (`ex35G`, `ex35S`, `ex35R`)**: on $\Omega = \mathbb{R} \times
   \mathbb{R}$, $g((u_1, a_1), (u_2, a_2)) = |u_1 - u_2| + |a_1 - a_2|$ satisfies the global
   $g$-metric conditions (g1)–(g3), while $S(u, a) = (u^2 / 4, a / 4)$ fails the global
   topological Banach contraction condition for every $\alpha \in (0, 1)$ yet satisfies all
   hypotheses of `rel_relContraction_main` with $\mathcal{R} = \{((u_1, a_1), (u_2, a_2)) \mid
   u_1 = u_2\}$ and $\alpha = 1 / 2$. Its Picard iterates from $(0, 1)$ converge to the fixed
   point $(0, 0)$ (which is unique on the slice $\{0\} \times \mathbb{R}$, while $(4, 0)$ is a
   second fixed point on $\mathbb{R}^2$).
3. **Joint-hypothesis witnesses (`som_banach_witness_real`,
   `rel_relContraction_gSelfClosed_witness_real`)**: unconditional non-degenerate instantiations
   on $\Omega = \mathbb{R}$ for the nontrivial affine contraction $S(x) = (x + 1) / 2$ (unique
   fixed point $1 \neq 0$), witnessing both `som_topological_banach_fixedPoint` /
   `corollary_universal_rel_fixedPoint` and the `IsGSelfClosed` branch of
   `rel_relContraction_main` for $\mathcal{R} = (\le)$.

## Main declarations

- `Papers.arxiv_2509_10497.ex34G`, `Papers.arxiv_2509_10497.ex34S`,
  `Papers.arxiv_2509_10497.ex34R`: definitions and verified properties for the first example,
  including `ex34G_isRelRestrictedGCond`, `ex34S_isTopBanachContraction`,
  `ex34S_exists_fixedPoint_via_relSep`, and `ex34S_iterate_tendsto_zero`.
- `Papers.arxiv_2509_10497.ex35G`, `Papers.arxiv_2509_10497.ex35S`,
  `Papers.arxiv_2509_10497.ex35R`: definitions and verified properties for the second example,
  including `not_ex35S_isTopBanachContraction`, `ex35S_exists_fixedPoint_via_main`,
  `ex35S_iterate_tendsto_zero`, `ex35S_two_fixedPoints`, and `ex35S_unique_on_zero_slice`.
- `Papers.arxiv_2509_10497.som_banach_witness_real`,
  `Papers.arxiv_2509_10497.rel_relContraction_gSelfClosed_witness_real`: unconditional
  joint-hypothesis witnesses on $\mathbb{R}$.

## Source correspondence

- `Manuscript_RTTBCP.tex` (`arXiv:2509.10497v1`):
  - Section 3, Example 3.4: `ex34G`, `ex34S`, `ex34R`, `continuous_ex34G`, `ex34G_symm`,
    `ex34G_triangle`, `not_ex34G_eq_zero_imp_eq`, `ex34G_eq_zero_imp_eq_of_rel`,
    `ex34G_isRelRestrictedGCond`, `ex34S_global_contraction`, `ex34S_isTopBanachContraction`,
    `ex34R_isMapClosed`, `ex34_isGRelComplete`, `ex34_relSelfSet_nonempty`,
    `ex34S_isGRelContinuous`, `ex34S_isTopRelContraction`, `ex34S_exists_fixedPoint_via_relSep`,
    `ex34S_iterate_tendsto_zero`, `ex34S_fixedPoint_zero`, `ex34S_fixedPoint_iff`.
  - Section 3, Example 3.5: `ex35G`, `ex35S`, `ex35R`, `continuous_ex35G`,
    `ex35G_isGMetricCond`, `not_ex35S_isTopBanachContraction`, `ex35R_isMapClosed`,
    `ex35_isGRelComplete`, `ex35_relSelfSet_nonempty`, `ex35S_isGRelContinuous`,
    `ex35S_isTopRelContraction`, `ex35S_exists_fixedPoint_via_main`,
    `ex35S_iterate_tendsto_zero`, `ex35S_two_fixedPoints`, `ex35S_unique_on_zero_slice`.

## Formalization notes

- Example 3.5: on $\Omega = \mathbb{R}^2$, $S(u, a) = (u^2 / 4, a / 4)$ has two fixed points
  $(0, 0)$ and $(4, 0)$ (`ex35S_two_fixedPoints`), whereas uniqueness holds on the invariant
  slice $\{0\} \times \mathbb{R}$ (`ex35S_unique_on_zero_slice`).
  See `Papers/arxiv_2509_10497/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2509_10497

open Filter Topology

section Example34

/-- Continuity indicator $g((a_1, v_1), (a_2, v_2)) = v_1 - v_2$ on $\mathbb{R}^2 \times
\mathbb{R}^2$. -/
def ex34G (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  p.1.2 - p.2.2

/-- Definitional unfolding of `ex34G`. -/
lemma ex34G_def (p : (ℝ × ℝ) × (ℝ × ℝ)) : ex34G p = p.1.2 - p.2.2 := rfl

/-- Evaluation of `ex34G` on pairs. -/
@[simp, grind =]
theorem ex34G_apply (a₁ v₁ a₂ v₂ : ℝ) : ex34G ((a₁, v₁), (a₂, v₂)) = v₁ - v₂ := rfl

/-- Self-map $S(u, a) = (u, a / 4)$ on $\mathbb{R}^2$. -/
noncomputable def ex34S (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 / 4)

/-- Definitional unfolding of `ex34S`. -/
lemma ex34S_def (p : ℝ × ℝ) : ex34S p = (p.1, p.2 / 4) := rfl

/-- Evaluation of `ex34S` on pairs. -/
@[simp, grind =]
theorem ex34S_apply (u a : ℝ) : ex34S (u, a) = (u, a / 4) := rfl

/-- Fiberwise equality relation $((a_1, u_1), (a_2, u_2)) \in \mathcal{R} \iff a_1 = a_2$ on
$\mathbb{R}^2$. -/
def ex34R (p q : ℝ × ℝ) : Prop :=
  p.1 = q.1

/-- Definitional unfolding of `ex34R`. -/
lemma ex34R_def (p q : ℝ × ℝ) : ex34R p q = (p.1 = q.1) := rfl

/-- Unfolding equivalence for `ex34R`. -/
@[simp, grind =]
theorem ex34R_iff (p q : ℝ × ℝ) : ex34R p q ↔ p.1 = q.1 := Iff.rfl

/-- `ex34G` is continuous on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem continuous_ex34G : Continuous ex34G :=
  (continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)

/-- `ex34G` satisfies global symmetry $|g(a, u)| = |g(u, a)|$. -/
theorem ex34G_symm (a u : ℝ × ℝ) : |ex34G (a, u)| = |ex34G (u, a)| := by
  simp only [ex34G_def, abs_sub_comm]

/-- `ex34G` satisfies the global triangle inequality $|g(a, u)| \le |g(a, w)| + |g(w, u)|$. -/
theorem ex34G_triangle (a u w : ℝ × ℝ) : |ex34G (a, u)| ≤ |ex34G (a, w)| + |ex34G (w, u)| := by
  simp only [ex34G_def]
  exact abs_sub_le a.2 w.2 u.2

/-- `ex34G` fails the global point-separation condition (g1) on $\mathbb{R}^2$. -/
theorem not_ex34G_eq_zero_imp_eq : ¬ ∀ a u : ℝ × ℝ, ex34G (a, u) = 0 → a = u := by
  intro h
  have heq := h (0, 0) (1, 0) (by simp)
  exact zero_ne_one (congrArg Prod.fst heq)

/-- `ex34G` satisfies point-separation $g(a, u) = 0 \implies a = u$ on $\mathcal{R}$-related
pairs. -/
theorem ex34G_eq_zero_imp_eq_of_rel {a u : ℝ × ℝ} (hr : ex34R a u) (hg : ex34G (a, u) = 0) :
    a = u := by
  ext
  · exact hr
  · exact sub_eq_zero.mp hg

/-- `ex34S` satisfies the contraction inequality with $\alpha = 1 / 2$ everywhere on
$\mathbb{R}^2$. -/
theorem ex34S_global_contraction (u₁ u₂ : ℝ × ℝ) :
    |ex34G (ex34S u₁, ex34S u₂)| ≤ (1 / 2 : ℝ) * |ex34G (u₁, u₂)| := by
  simp only [ex34G_def, ex34S_def]
  have h1 : |u₁.2 / 4 - u₂.2 / 4| = (1 / 4 : ℝ) * |u₁.2 - u₂.2| := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [h1]
  have hnn : 0 ≤ |u₁.2 - u₂.2| := abs_nonneg _
  linarith

/-- `ex34R` is `ex34S`-closed. -/
theorem ex34R_isMapClosed : IsMapClosed ex34S ex34R :=
  fun _ _ h ↦ h

/-- $\mathbb{R}^2$ is `ex34G`-`ex34R`-complete. -/
theorem ex34_isGRelComplete : IsGRelComplete ex34R ex34G := by
  intro μ hpres hcauchy
  have hfst : ∀ n : ℕ, (μ n).1 = (μ 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (hpres n).symm.trans ih
  have hsnd_cauchy : CauchySeq (fun n ↦ (μ n).2) := by
    rw [Metric.cauchySeq_iff]
    rw [isGCauchy_iff_forall_lt] at hcauchy
    intro ε hε
    rcases hcauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [Real.dist_eq, ex34G_def] using hN n m hn hm
  rcases cauchySeq_tendsto_of_complete hsnd_cauchy with ⟨vStar, hvStar⟩
  refine ⟨((μ 0).1, vStar), ?_⟩
  rw [isGConvergent_iff]
  have hlim : Tendsto (fun n ↦ |(μ n).2 - vStar|) atTop (nhds 0) := by
    simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hvStar
  simpa only [ex34G_def] using hlim

/-- $(0, 1)$ belongs to $\Omega(S; \mathcal{R})$ in the first example. -/
theorem ex34_relSelfSet_nonempty : (0, 1) ∈ relSelfSet ex34S ex34R :=
  rfl

/-- `ex34S` is `ex34G`-`ex34R`-continuous on $\mathbb{R}^2$. -/
theorem ex34S_isGRelContinuous : IsGRelContinuous ex34R ex34G ex34S := by
  intro r μ _ hμ
  rw [isGConvergent_iff] at hμ ⊢
  have hdom : Tendsto (fun n ↦ (1 / 2 : ℝ) * |ex34G (μ n, r)|) atTop (nhds 0) := by
    simpa only [mul_zero] using hμ.const_mul (1 / 2 : ℝ)
  exact squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ ex34S_global_contraction (μ n) r) hdom

/-- `ex34S` is a topologically `ex34R`-preserving contraction with respect to `ex34G`. -/
theorem ex34S_isTopRelContraction : IsTopRelContraction ex34R ex34G ex34S :=
  ⟨1 / 2, by norm_num, by norm_num, fun μ₁ μ₂ _ ↦ ex34S_global_contraction μ₁ μ₂⟩

/-- `ex34G` satisfies the relation-restricted $g$-metric conditions (g1)–(g3) on `ex34R`. -/
theorem ex34G_isRelRestrictedGCond : IsRelRestrictedGCond ex34R ex34G :=
  ⟨fun _ _ _ hru _ hg ↦ ex34G_eq_zero_imp_eq_of_rel hru hg,
    fun r u _ _ _ ↦ ex34G_symm r u,
    fun r u t _ _ ↦ ex34G_triangle r u t⟩

/-- `ex34S` satisfies the global topologically Banach contraction condition with respect to
`ex34G` for $\alpha = 1 / 2$. -/
theorem ex34S_isTopBanachContraction : IsTopBanachContraction ex34G ex34S :=
  ⟨1 / 2, by norm_num, by norm_num, ex34S_global_contraction⟩

/-- Application of `rel_relContraction_of_relSep` to `ex34S`: starting from $(0, 1)$, the
Picard sequence $\{S^n(0, 1)\}$ $g$-converges to a fixed point of `ex34S`. -/
theorem ex34S_exists_fixedPoint_via_relSep :
    ∃ rStar ∈ fixedPointSet ex34S, IsGConvergent ex34G (fun n ↦ ex34S^[n] (0, 1)) rStar :=
  (rel_relContraction_of_relSep (S := ex34S) ex34G_symm ex34G_triangle
    (fun _ _ hru hg ↦ ex34G_eq_zero_imp_eq_of_rel hru hg) (fun _ ↦ rfl) ex34_isGRelComplete
    ex34R_isMapClosed ex34S_isGRelContinuous ex34S_isTopRelContraction).2 (0, 1)

/-- Explicit evaluation of the Picard iterates $S^n(0, 1) = (0, 4^{-n})$ and $g$-convergence to
$(0, 0)$. -/
theorem ex34S_iterate_tendsto_zero :
    IsGConvergent ex34G (fun n ↦ ex34S^[n] (0, 1)) (0, 0) := by
  have hiter : ∀ n : ℕ, ex34S^[n] (0, 1) = (0, (1 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ex34S_apply]
      ext <;> simp [pow_succ, div_eq_mul_inv]
  rw [isGConvergent_iff]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine hpow.congr fun n ↦ ?_
  rw [hiter n, ex34G_apply]
  simp only [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n)]

/-- Characterization of fixed points of `ex34S`: $(u, a)$ is fixed iff $a = 0$. -/
theorem ex34S_fixedPoint_iff (p : ℝ × ℝ) : p ∈ fixedPointSet ex34S ↔ p.2 = 0 := by
  rw [mem_fixedPointSet, ex34S_def, Prod.ext_iff]
  simp only [true_and]
  constructor
  · intro h; linarith
  · intro h; simp [h]

/-- $(0, 0)$ is a fixed point of `ex34S`. -/
theorem ex34S_fixedPoint_zero : (0, 0) ∈ fixedPointSet ex34S :=
  (ex34S_fixedPoint_iff (0, 0)).mpr rfl

end Example34

section Example35

/-- $\ell^1$ metric function $g((u_1, a_1), (u_2, a_2)) = |u_1 - u_2| + |a_1 - a_2|$ on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
def ex35G (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  |p.1.1 - p.2.1| + |p.1.2 - p.2.2|

/-- Definitional unfolding of `ex35G`. -/
lemma ex35G_def (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ex35G p = |p.1.1 - p.2.1| + |p.1.2 - p.2.2| := rfl

/-- Evaluation of `ex35G` on pairs. -/
@[simp, grind =]
theorem ex35G_apply (u₁ a₁ u₂ a₂ : ℝ) :
    ex35G ((u₁, a₁), (u₂, a₂)) = |u₁ - u₂| + |a₁ - a₂| := rfl

/-- Self-map $S(u, a) = (u^2 / 4, a / 4)$ on $\mathbb{R}^2$. -/
noncomputable def ex35S (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 / 4, p.2 / 4)

/-- Definitional unfolding of `ex35S`. -/
lemma ex35S_def (p : ℝ × ℝ) : ex35S p = (p.1 ^ 2 / 4, p.2 / 4) := rfl

/-- Evaluation of `ex35S` on pairs. -/
@[simp, grind =]
theorem ex35S_apply (u a : ℝ) : ex35S (u, a) = (u ^ 2 / 4, a / 4) := rfl

/-- First-coordinate equality relation $((u_1, a_1), (u_2, a_2)) \in \mathcal{R} \iff u_1 = u_2$
on $\mathbb{R}^2$. -/
def ex35R (p q : ℝ × ℝ) : Prop :=
  p.1 = q.1

/-- Definitional unfolding of `ex35R`. -/
lemma ex35R_def (p q : ℝ × ℝ) : ex35R p q = (p.1 = q.1) := rfl

/-- Unfolding equivalence for `ex35R`. -/
@[simp, grind =]
theorem ex35R_iff (p q : ℝ × ℝ) : ex35R p q ↔ p.1 = q.1 := Iff.rfl

private lemma ex35G_nonneg (p : (ℝ × ℝ) × (ℝ × ℝ)) : 0 ≤ ex35G p :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- `ex35G` is continuous on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem continuous_ex35G : Continuous ex35G :=
  (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub
    (continuous_fst.comp continuous_snd))).add
    (continuous_abs.comp ((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd)))

/-- `ex35G` satisfies the global $g$-metric conditions (g1)–(g3) on $\mathbb{R}^2$. -/
theorem ex35G_isGMetricCond : IsGMetricCond ex35G := by
  refine ⟨fun r u h ↦ ?_, fun r u ↦ ?_, fun r u t ↦ ?_⟩
  · rw [ex35G_def] at h
    have h1 : |r.1 - u.1| = 0 :=
      le_antisymm (by linarith [abs_nonneg (r.2 - u.2)]) (abs_nonneg _)
    have h2 : |r.2 - u.2| = 0 :=
      le_antisymm (by linarith [abs_nonneg (r.1 - u.1)]) (abs_nonneg _)
    ext
    · exact sub_eq_zero.mp (abs_eq_zero.mp h1)
    · exact sub_eq_zero.mp (abs_eq_zero.mp h2)
  · rw [abs_of_nonneg (ex35G_nonneg _), abs_of_nonneg (ex35G_nonneg _), ex35G_def, ex35G_def]
    simp only [abs_sub_comm]
  · rw [abs_of_nonneg (ex35G_nonneg _), abs_of_nonneg (ex35G_nonneg _),
      abs_of_nonneg (ex35G_nonneg _), ex35G_def, ex35G_def, ex35G_def]
    simp only
    linarith [abs_sub_le r.1 t.1 u.1, abs_sub_le r.2 t.2 u.2]

/-- `ex35S` fails the global topological Banach contraction condition on $\mathbb{R}^2$ for
every contraction constant $\alpha \in (0, 1)$. -/
theorem not_ex35S_isTopBanachContraction : ¬ IsTopBanachContraction ex35G ex35S := by
  rintro ⟨α, hα0, _, hcontr⟩
  let x : ℝ := 4 * α + 1
  have hx : 0 < x := by linarith
  have hineq := hcontr (x, 0) (0, 0)
  have hlhs : |ex35G (ex35S (x, 0), ex35S (0, 0))| = x ^ 2 / 4 := by
    simp only [ex35S_apply, ex35G_apply, sub_zero, zero_pow two_ne_zero, zero_div, abs_zero,
      add_zero]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have hrhs : α * |ex35G ((x, 0), (0, 0))| = α * x := by
    simp only [ex35G_apply, sub_zero, abs_zero, add_zero, abs_of_pos hx]
  rw [hlhs, hrhs] at hineq
  have h1 : x ^ 2 ≤ 4 * α * x := by linarith
  have h2 : x * x ≤ (4 * α) * x := by simpa [sq, mul_assoc] using h1
  have h3 : x ≤ 4 * α := le_of_mul_le_mul_right h2 hx
  linarith

/-- `ex35R` is `ex35S`-closed. -/
theorem ex35R_isMapClosed : IsMapClosed ex35S ex35R := by
  intro r u h
  simp only [ex35R_iff, ex35S_def] at h ⊢
  rw [h]

/-- $\mathbb{R}^2$ is `ex35G`-`ex35R`-complete. -/
theorem ex35_isGRelComplete : IsGRelComplete ex35R ex35G := by
  intro μ hpres hcauchy
  have hfst : ∀ n : ℕ, (μ n).1 = (μ 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (hpres n).symm.trans ih
  have hsnd_cauchy : CauchySeq (fun n ↦ (μ n).2) := by
    rw [Metric.cauchySeq_iff]
    rw [isGCauchy_iff_forall_lt] at hcauchy
    intro ε hε
    rcases hcauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN n m hn hm
    simp only [ex35G_def, hfst n, hfst m, sub_self, abs_zero, zero_add, abs_abs] at hmn
    simpa only [Real.dist_eq] using hmn
  rcases cauchySeq_tendsto_of_complete hsnd_cauchy with ⟨vStar, hvStar⟩
  refine ⟨((μ 0).1, vStar), ?_⟩
  rw [isGConvergent_iff]
  have hlim : Tendsto (fun n ↦ |(μ n).2 - vStar|) atTop (nhds 0) := by
    simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hvStar
  refine hlim.congr fun n ↦ ?_
  simp only [ex35G_def, hfst n, sub_self, abs_zero, zero_add, abs_abs]

/-- $(0, 1)$ belongs to $\Omega(S; \mathcal{R})$ in the second example. -/
theorem ex35_relSelfSet_nonempty : (0, 1) ∈ relSelfSet ex35S ex35R := by
  rw [mem_relSelfSet, ex35R_iff, ex35S_apply]
  norm_num

/-- `ex35S` is `ex35G`-`ex35R`-continuous on $\mathbb{R}^2$. -/
theorem ex35S_isGRelContinuous : IsGRelContinuous ex35R ex35G ex35S := by
  intro r μ hpres hμ
  rw [isGConvergent_iff] at hμ ⊢
  have hfst : ∀ n : ℕ, (μ n).1 = (μ 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (hpres n).symm.trans ih
  have hfst_r : (μ 0).1 = r.1 := by
    have hconst : Tendsto (fun _ : ℕ ↦ |(μ 0).1 - r.1|) atTop (nhds 0) := by
      have hle : ∀ n : ℕ, |(μ 0).1 - r.1| ≤ |ex35G (μ n, r)| := by
        intro n
        rw [abs_of_nonneg (ex35G_nonneg _), ex35G_def, hfst n]
        linarith [abs_nonneg ((μ n).2 - r.2)]
      exact squeeze_zero (fun _ ↦ abs_nonneg _) hle hμ
    have heq : |(μ 0).1 - r.1| = 0 :=
      le_antisymm
        (le_of_tendsto_of_tendsto tendsto_const_nhds hconst (Eventually.of_forall fun _ ↦ le_rfl))
        (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp heq)
  have hdom : Tendsto (fun n ↦ (1 / 2 : ℝ) * |ex35G (μ n, r)|) atTop (nhds 0) := by
    simpa only [mul_zero] using hμ.const_mul (1 / 2 : ℝ)
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hdom
  have h1 : (μ n).1 = r.1 := (hfst n).trans hfst_r
  simp only [ex35G_def, ex35S_def, h1, sub_self, abs_zero, zero_add,
    abs_of_nonneg (abs_nonneg _)]
  have hdiv : |(μ n).2 / 4 - r.2 / 4| = (1 / 4 : ℝ) * |(μ n).2 - r.2| := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hdiv]
  linarith [abs_nonneg ((μ n).2 - r.2)]

/-- `ex35S` is a topologically `ex35R`-preserving contraction with respect to `ex35G` for
$\alpha = 1 / 2$. -/
theorem ex35S_isTopRelContraction : IsTopRelContraction ex35R ex35G ex35S := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun μ₁ μ₂ hrel ↦ ?_⟩
  rw [ex35R_iff] at hrel
  simp only [ex35G_def, ex35S_def, hrel, sub_self, abs_zero, zero_add,
    abs_of_nonneg (abs_nonneg _)]
  have hdiv : |μ₁.2 / 4 - μ₂.2 / 4| = (1 / 4 : ℝ) * |μ₁.2 - μ₂.2| := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hdiv]
  linarith [abs_nonneg (μ₁.2 - μ₂.2)]

/-- Application of `rel_relContraction_main` to `ex35S`: starting from $(0, 1)$, the Picard
sequence $\{S^n(0, 1)\}$ converges to a fixed point of `ex35S`. -/
theorem ex35S_exists_fixedPoint_via_main :
    ∃ rStar ∈ fixedPointSet ex35S, IsGConvergent ex35G (fun n ↦ ex35S^[n] (0, 1)) rStar := by
  obtain ⟨_, hpicard⟩ := rel_relContraction_main ex35G_isGMetricCond ex35_isGRelComplete
    ex35R_isMapClosed ⟨(0, 1), ex35_relSelfSet_nonempty⟩ (Or.inl ex35S_isGRelContinuous)
    ex35S_isTopRelContraction
  exact hpicard (0, 1) ex35_relSelfSet_nonempty

/-- Explicit evaluation of the Picard iterates $S^n(0, 1) = (0, 4^{-n})$ and convergence to
$(0, 0)$. -/
theorem ex35S_iterate_tendsto_zero :
    IsGConvergent ex35G (fun n ↦ ex35S^[n] (0, 1)) (0, 0) := by
  have hiter : ∀ n : ℕ, ex35S^[n] (0, 1) = (0, (1 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, ex35S_apply]
      ext <;> simp [pow_succ, div_eq_mul_inv]
  rw [isGConvergent_iff]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine hpow.congr fun n ↦ ?_
  rw [hiter n, ex35G_apply]
  simp only [sub_zero, abs_zero, zero_add,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n)]

/-- On $\mathbb{R}^2$, `ex35S` has two distinct fixed points $(0, 0)$ and $(4, 0)$. -/
theorem ex35S_two_fixedPoints :
    (0, 0) ∈ fixedPointSet ex35S ∧ (4, 0) ∈ fixedPointSet ex35S ∧ (0 : ℝ × ℝ) ≠ (4, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_fixedPointSet, ex35S_apply]; ext <;> norm_num
  · rw [mem_fixedPointSet, ex35S_apply]; ext <;> norm_num
  · intro h; exact (by norm_num : (0 : ℝ) ≠ 4) (congrArg Prod.fst h)

/-- On the invariant slice $\{0\} \times \mathbb{R}$, `ex35S` admits a unique fixed point
$(0, 0)$. -/
theorem ex35S_unique_on_zero_slice :
    ∃! p : {q : ℝ × ℝ // q.1 = 0}, ex35S p.1 = p.1 := by
  refine ⟨⟨(0, 0), rfl⟩, by ext <;> simp [ex35S_apply], ?_⟩
  rintro ⟨⟨u, a⟩, hu⟩ hfix
  simp only [Subtype.mk.injEq] at hu ⊢
  subst hu
  rw [ex35S_apply, Prod.ext_iff] at hfix
  ext
  · rfl
  · simp only at hfix
    linarith

end Example35

section JointHypothesisWitnesses

private lemma affineContraction_isTopRelContraction (R : ℝ → ℝ → Prop) :
    IsTopRelContraction R (fun p : ℝ × ℝ ↦ dist p.1 p.2) (fun x : ℝ ↦ (x + 1) / 2) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun x y _ ↦ ?_⟩
  simp only [Real.dist_eq, abs_abs]
  have hsub : (x + 1) / 2 - (y + 1) / 2 = (x - y) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness on $\mathbb{R}$ for
`som_topological_banach_fixedPoint` and `corollary_universal_rel_fixedPoint` using the affine
contraction $S(x) = (x + 1) / 2$ (with unique fixed point $1 \ne 0$). -/
theorem som_banach_witness_real :
    (∃! rStar : ℝ, rStar ∈ fixedPointSet (fun x : ℝ ↦ (x + 1) / 2)) ∧
      (1 : ℝ) ∈ fixedPointSet (fun x : ℝ ↦ (x + 1) / 2) ∧
      ∀ x₀ : ℝ, Tendsto (fun n ↦ (fun x : ℝ ↦ (x + 1) / 2)^[n] x₀) atTop (nhds 1) := by
  let S : ℝ → ℝ := fun x ↦ (x + 1) / 2
  let g : ℝ × ℝ → ℝ := fun p ↦ dist p.1 p.2
  let R : ℝ → ℝ → Prop := fun _ _ ↦ True
  have hg : IsGMetricCond g := isGMetricCond_dist
  have hcomp : IsGComplete g := isGComplete_dist_iff.mpr inferInstance
  have hcontrR : IsTopRelContraction R g S := affineContraction_isTopRelContraction R
  have hcontr : IsTopBanachContraction g S :=
    (isTopBanachContraction_iff_univ g S).mpr hcontrR
  obtain ⟨huniq, _⟩ := som_topological_banach_fixedPoint hg hcomp hcontr
  obtain ⟨_, hpicard⟩ :=
    corollary_universal_rel_fixedPoint (fun _ _ ↦ trivial) hg hcomp hcontrR
  have h1 : (1 : ℝ) ∈ fixedPointSet S := by
    rw [mem_fixedPointSet]
    norm_num [S]
  refine ⟨huniq, h1, fun x₀ ↦ ?_⟩
  obtain ⟨rStar, hrStar, hconv⟩ := hpicard x₀
  have heq : rStar = 1 := huniq.unique hrStar h1
  rw [heq] at hconv
  exact (isGConvergent_dist_iff _ _).mp hconv

/-- Unconditional non-degenerate joint-hypothesis witness on $\mathbb{R}$ for the
`IsGSelfClosed` branch of `rel_relContraction_main` with $\mathcal{R} = (\le)$, $g = d$,
$S(x) = (x + 1) / 2$, and starting point $0 \in \Omega(S; \le)$. -/
theorem rel_relContraction_gSelfClosed_witness_real :
    (fixedPointSet (fun x : ℝ ↦ (x + 1) / 2)).Nonempty ∧
      ∃ rStar ∈ fixedPointSet (fun x : ℝ ↦ (x + 1) / 2),
        Tendsto (fun n ↦ (fun x : ℝ ↦ (x + 1) / 2)^[n] 0) atTop (nhds rStar) := by
  let S : ℝ → ℝ := fun x ↦ (x + 1) / 2
  let g : ℝ × ℝ → ℝ := fun p ↦ dist p.1 p.2
  have hg : IsGMetricCond g := isGMetricCond_dist
  have hcomp : IsGRelComplete (· ≤ ·) g :=
    (isGComplete_dist_iff.mpr inferInstance).isGRelComplete (· ≤ ·)
  have hclosed : IsMapClosed S (· ≤ ·) := by
    intro x y hxy
    dsimp only [S]
    linarith
  have h0 : (0 : ℝ) ∈ relSelfSet S (· ≤ ·) := by
    rw [mem_relSelfSet]
    norm_num [S]
  have hself : IsGSelfClosed (· ≤ ·) g := by
    intro μ r hpres hconv
    refine ⟨id, strictMono_id, fun l ↦ ?_⟩
    have hmono : Monotone μ := monotone_nat_of_le_succ hpres
    have htend : Tendsto μ atTop (nhds r) := (isGConvergent_dist_iff μ r).mp hconv
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨l, fun k hk ↦ hmono hk⟩)
  have hcontr : IsTopRelContraction (· ≤ ·) g S :=
    affineContraction_isTopRelContraction (· ≤ ·)
  obtain ⟨hne, hpicard⟩ :=
    rel_relContraction_main hg hcomp hclosed ⟨0, h0⟩ (Or.inr hself) hcontr
  obtain ⟨rStar, hrStar, hconv⟩ := hpicard 0 h0
  exact ⟨hne, rStar, hrStar, (isGConvergent_dist_iff _ _).mp hconv⟩

end JointHypothesisWitnesses

end Papers.arxiv_2509_10497
