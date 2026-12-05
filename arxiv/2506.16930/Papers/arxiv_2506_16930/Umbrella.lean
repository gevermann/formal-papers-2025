module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ariel Elperin and Aryeh Kontorovich,
"Bounded variation separates weak and strong average Lipschitz", arXiv:2506.16930 (v1),
https://arxiv.org/abs/2506.16930v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2506_16930/README.md.
-/

public import Papers.arxiv_2506_16930.Defs
public import Papers.arxiv_2506_16930.CoveringAndContainment
public import Papers.arxiv_2506_16930.Separation
public import Papers.arxiv_2506_16930.FatShatteringBounds

/-!
# Bounded Variation Separates Weak and Strong Average Lipschitz

Complete formalization under standard Lean axioms of Ariel Elperin and Aryeh Kontorovich,
*"Bounded variation separates weak and strong average Lipschitz"* (`arXiv:2506.16930v1`).

## Main declarations

* `Papers.arxiv_2506_16930.theorem_main`: strict class hierarchy
  $\overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \mathrm{BV} \subsetneq
  \overline{\mathrm{Lip}}^{\mathsf{w}}$ on $[0, 1]$.
* `Papers.arxiv_2506_16930.theorem_containment`: quantitative
  seminorm/variation inequalities $\frac{1}{2} \|f\|_{\mathrm{W}} \le V(f) \le \|f\|_{\mathrm{S}}$
  for every $f : [0, 1] \to \mathbb{R}$, with tightness witnesses
  `half_weakAvgSmoothness_stepHalf_eq_variation` and
  `variation_coe_eq_strongAvgSmoothness_coe`.
* `Papers.arxiv_2506_16930.theorem_averages_fat` and
  `Papers.arxiv_2506_16930.theorem_averages_fat_sup`:
  $\mathrm{fat}_\gamma(F_{\mathrm{W}}) = \infty$ for $0 < \gamma \le L / 6$ (witnessed on the
  infinite dyadic set $\{2^{-n} : n \ge 1\}$) and
  $\mathrm{fat}_\gamma(F_{\mathrm{S}}) = 1 + \lfloor L / (2\gamma) \rfloor$ for $L > 0, \gamma > 0$.
* `Papers.arxiv_2506_16930.exists_pairwiseDisjoint_subfamily_measure_ge`,
  `weakAvgSmoothness_le_two_mul_variation_of_monotone_rightContinuous_reduction`,
  `tightness_witnesses`, and
  `Papers.arxiv_2506_16930.lemma_strict`.

## Source correspondence

Formalizes all sections, definitions, preliminary identities, lemmas, theorems, and remarks of
`Ariel-aa.tex` (`arXiv:2506.16930v1`):

* Section 1 (`\label{eq:lamdef}`–`\label{eq:gamma-shatter}`): `Papers.arxiv_2506_16930.Defs`.
* Lemma 1, Lemma 2, and Theorem 1.2: `Papers.arxiv_2506_16930.CoveringAndContainment`.
* Lemma 3, Remark ($x \sin(1/x)$), and Theorem 1.1 separation witnesses:
  `Papers.arxiv_2506_16930.Separation`.
* Theorem 1.3: `Papers.arxiv_2506_16930.FatShatteringBounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal unitInterval

namespace Papers.arxiv_2506_16930

/-- Inclusion $\overline{\mathrm{Lip}}^{\mathsf{s}} \subseteq \mathrm{BV}$ on $[0, 1]$,
following from $V(f) \le \|f\|_{\mathrm{S}}$. -/
theorem strongAvgLipschitzClass_subset_boundedVariationClass :
    strongAvgLipschitzClass ⊆ boundedVariationClass :=
  fun f hf ↦ (variation_le_strongAvgSmoothness f).trans_lt hf

/-- Inclusion $\mathrm{BV} \subseteq \overline{\mathrm{Lip}}^{\mathsf{w}}$ on $[0, 1]$,
following from $\|f\|_{\mathrm{W}} \le 2 V(f)$. -/
theorem boundedVariationClass_subset_weakAvgLipschitzClass :
    boundedVariationClass ⊆ weakAvgLipschitzClass :=
  fun f hf ↦ (weakAvgSmoothness_le_two_mul_variation f).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hf)

/-- Strict containment $\overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \mathrm{BV}$ on $[0, 1]$,
witnessed by the indicator step function $f(x) = \mathbf{1}_{[x > 1/2]}$. -/
theorem strongAvgLipschitzClass_ssubset_boundedVariationClass :
    strongAvgLipschitzClass ⊂ boundedVariationClass :=
  ssubset_of_subset_of_ne strongAvgLipschitzClass_subset_boundedVariationClass
    strongAvgLipschitzClass_ne_boundedVariationClass

/-- Strict containment $\mathrm{BV} \subsetneq \overline{\mathrm{Lip}}^{\mathsf{w}}$ on $[0, 1]$,
witnessed by the piecewise-linear alternating-harmonic function. -/
theorem boundedVariationClass_ssubset_weakAvgLipschitzClass :
    boundedVariationClass ⊂ weakAvgLipschitzClass :=
  ssubset_of_subset_of_ne boundedVariationClass_subset_weakAvgLipschitzClass
    boundedVariationClass_ne_weakAvgLipschitzClass

/-- Strict containment
$\overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \overline{\mathrm{Lip}}^{\mathsf{w}}$ on
$[0, 1]$, completing the strict hierarchy
$\mathrm{Lip} \subsetneq \overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \mathrm{BV} \subsetneq
\overline{\mathrm{Lip}}^{\mathsf{w}}$. -/
theorem strongAvgLipschitzClass_ssubset_weakAvgLipschitzClass :
    strongAvgLipschitzClass ⊂ weakAvgLipschitzClass :=
  strongAvgLipschitzClass_ssubset_boundedVariationClass.trans
    boundedVariationClass_ssubset_weakAvgLipschitzClass

/-- **Theorem 1.1**: on $[0, 1]$, the strong average smoothness class is
strictly contained in the bounded variation class, which is strictly contained in the weak average
smoothness class:
$\overline{\mathrm{Lip}}^{\mathsf{s}} \subsetneq \mathrm{BV} \subsetneq
\overline{\mathrm{Lip}}^{\mathsf{w}}$. -/
theorem theorem_main :
    strongAvgLipschitzClass ⊂ boundedVariationClass ∧
      boundedVariationClass ⊂ weakAvgLipschitzClass :=
  ⟨strongAvgLipschitzClass_ssubset_boundedVariationClass,
    boundedVariationClass_ssubset_weakAvgLipschitzClass⟩

/-- Non-trivial tightness witnesses for both inequalities in Theorem 1.2
(`\label{thm:containment}` & `\label{right_continuity}`): `stepHalf` achieves
$\frac{1}{2} \|f\|_{\mathrm{W}} = V(f) = 1$ and $x \mapsto x$ achieves
$V(f) = \|f\|_{\mathrm{S}} = 1$. -/
theorem tightness_witnesses :
    (1 / 2 : ℝ≥0∞) * weakAvgSmoothness stepHalf = variation stepHalf ∧
      variation stepHalf = 1 ∧
      variation (fun x : I ↦ (x : ℝ)) = strongAvgSmoothness (fun x : I ↦ (x : ℝ)) ∧
      variation (fun x : I ↦ (x : ℝ)) = 1 :=
  ⟨half_weakAvgSmoothness_stepHalf_eq_variation, variation_stepHalf,
    variation_coe_eq_strongAvgSmoothness_coe, variation_coe⟩

/-- **Theorem 1.3(2)**: for $L > 0$ and $\gamma > 0$, the strong
average smoothness ball
$F_{\mathrm{S}} = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{S}} \le L\}$
has witness $\gamma$-fat-shattering dimension
$\mathrm{fat}_\gamma(F_{\mathrm{S}}) = 1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem fatShatteringDim_strongAvgSmoothnessBall_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.fatShatteringDim γ (strongAvgSmoothnessBall L) =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) :=
  fatShatteringDim_strongAvgSmoothnessBall_eq_of_le variation_le_strongAvgSmoothness hL hγ

/-- **Theorem 1.3(2) (supremum variant)**: for $L > 0$ and
$\gamma > 0$, the strong average smoothness ball $F_{\mathrm{S}}$ has supremum
$\gamma$-fat-shattering dimension
$\overline{\mathrm{fat}}_\gamma(F_{\mathrm{S}}) = 1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem supFatShatteringDim_strongAvgSmoothnessBall_eq {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    ProbabilityTheory.supFatShatteringDim γ (strongAvgSmoothnessBall L) =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) :=
  supFatShatteringDim_strongAvgSmoothnessBall_eq_of_le variation_le_strongAvgSmoothness hL hγ

/-- **Theorem 1.3**: for $L > 0$,
$F_{\mathrm{W}} = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{W}} \le L\}$, and
$F_{\mathrm{S}} = \{f : [0, 1] \to \mathbb{R} \mid \|f\|_{\mathrm{S}} \le L\}$:
1. $\mathrm{fat}_\gamma(F_{\mathrm{W}}) = \infty$ whenever $0 < \gamma \le L / 6$;
2. $\mathrm{fat}_\gamma(F_{\mathrm{S}}) = 1 + \lfloor L / (2\gamma) \rfloor$ for $\gamma > 0$. -/
theorem theorem_averages_fat :
    (∀ {L γ : ℝ}, 0 < γ → γ ≤ L / 6 →
      ProbabilityTheory.fatShatteringDim γ (weakAvgSmoothnessBall L) = ⊤) ∧
    (∀ {L γ : ℝ}, 0 < L → 0 < γ →
      ProbabilityTheory.fatShatteringDim γ (strongAvgSmoothnessBall L) =
        ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞)) :=
  ⟨fun hγ_pos hγ_le ↦ fatShatteringDim_weakAvgSmoothnessBall_eq_top hγ_pos hγ_le,
    fun hL hγ ↦ fatShatteringDim_strongAvgSmoothnessBall_eq hL hγ⟩

/-- **Theorem 1.3 (supremum fat-shattering variant)**:
for $L > 0$, $\overline{\mathrm{fat}}_\gamma(F_{\mathrm{W}}) = \infty$ whenever
$0 < \gamma \le L / 6$, and
$\overline{\mathrm{fat}}_\gamma(F_{\mathrm{S}}) = 1 + \lfloor L / (2\gamma) \rfloor$ for
$\gamma > 0$. -/
theorem theorem_averages_fat_sup :
    (∀ {L γ : ℝ}, 0 < γ → γ ≤ L / 6 →
      ProbabilityTheory.supFatShatteringDim γ (weakAvgSmoothnessBall L) = ⊤) ∧
    (∀ {L γ : ℝ}, 0 < L → 0 < γ →
      ProbabilityTheory.supFatShatteringDim γ (strongAvgSmoothnessBall L) =
        ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞)) :=
  ⟨fun hγ_pos hγ_le ↦ supFatShatteringDim_weakAvgSmoothnessBall_eq_top hγ_pos hγ_le,
    fun hL hγ ↦ supFatShatteringDim_strongAvgSmoothnessBall_eq hL hγ⟩

end Papers.arxiv_2506_16930
