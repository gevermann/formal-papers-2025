module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Suhail, Tauheed, Akhlad Iqbal, "On the
   Characterization of gH-partial derivatives and gH-Product for Interval-Valued Functions",
   arXiv:2509.07565, https://arxiv.org/abs/2509.07565v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Dominance
public import PaperLib.Analysis.IntervalCalculus.Topology

/-!
# Interval Arithmetic, Hausdorff Metric, and Generalized Hukuhara Difference

This module formalizes the interval arithmetic preliminaries of Section 2 of Suhail, Tauheed, and
Iqbal (`arXiv:2509.07565`), recalling the canonical `NonemptyInterval ℝ` operations, generalized
Hukuhara difference, and Hausdorff metric from `PaperLib.Analysis.IntervalCalculus.Dominance`
and `PaperLib.Analysis.IntervalCalculus.Topology`.

## Main declarations

* `Papers.arxiv_2509_07565.smulInterval`: Real scalar multiplication $p \cdot \mathcal{K}$ on
  `NonemptyInterval ℝ` (`NonemptyInterval.smulReal`).
* `Papers.arxiv_2509_07565.ghSub`: Generalized Hukuhara difference
  $\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2$ (`NonemptyInterval.ghSub`).
* `Papers.arxiv_2509_07565.ghSub_spec`: Equivalence between
  $\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2 = \mathcal{K}_3$ and
  $\mathcal{K}_1 = \mathcal{K}_2 + \mathcal{K}_3 \lor
   \mathcal{K}_2 = \mathcal{K}_1 - \mathcal{K}_3$.
* `Papers.arxiv_2509_07565.smulInterval_ghSub`: Distributivity of real scalar multiplication
  over the generalized Hukuhara difference (Proposition 2.1).
* `Papers.arxiv_2509_07565.hausdorffDist`: Hausdorff distance $d_H(\mathcal{K}_1, \mathcal{K}_2)$
  (`NonemptyInterval.ghDist`), with endpoint formula `hausdorffDist_eq_max` and endpoint-convergence
  equivalence `tendsto_nonemptyInterval_iff`.

## Source correspondence

* Section 2, preliminaries on $\mathcal{I}(\mathbb{R})$, addition, negation, subtraction, and
  scalar multiplication (`Gradient.tex`, lines 109–145).
* Section 2, Hausdorff distance $d_H$ (`Gradient.tex`, lines 152–156).
* Section 2, standard subtraction counterexample and generalized Hukuhara difference $\ominus_{gH}$
  (`Gradient.tex`, lines 158–197).
* Proposition 2.1 (`\label{prop2.1}`, `Gradient.tex`, lines 224–231).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2509_07565

open Filter Topology
open scoped NonemptyInterval

/-! ### Scalar multiplication on nonempty real intervals -/

/-- Real scalar multiplication on closed bounded real intervals (`Gradient.tex`, lines 135–143):
$p \cdot [k^L, k^U] = [p k^L, p k^U]$ for $p \ge 0$ and $[p k^U, p k^L]$ for $p < 0$,
recalled from `NonemptyInterval.smulReal`. -/
abbrev smulInterval (p : ℝ) (K : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  NonemptyInterval.smulReal p K

theorem fst_smulInterval_of_nonneg {p : ℝ} (hp : 0 ≤ p) (K : NonemptyInterval ℝ) :
    (smulInterval p K).fst = p * K.fst :=
  NonemptyInterval.fst_smulReal_of_nonneg hp K

theorem snd_smulInterval_of_nonneg {p : ℝ} (hp : 0 ≤ p) (K : NonemptyInterval ℝ) :
    (smulInterval p K).snd = p * K.snd :=
  NonemptyInterval.snd_smulReal_of_nonneg hp K

theorem fst_smulInterval_of_neg {p : ℝ} (hp : p < 0) (K : NonemptyInterval ℝ) :
    (smulInterval p K).fst = p * K.snd :=
  NonemptyInterval.fst_smulReal_of_nonpos hp.le K

theorem snd_smulInterval_of_neg {p : ℝ} (hp : p < 0) (K : NonemptyInterval ℝ) :
    (smulInterval p K).snd = p * K.fst :=
  NonemptyInterval.snd_smulReal_of_nonpos hp.le K

/-! ### Generalized Hukuhara difference and Proposition 2.1 -/

/-- Standard interval subtraction limitation (`Gradient.tex`, lines 158–162):
for $\mathcal{K} = [0, 1]$, $\mathcal{K} - \mathcal{K} = [-1, 1] \ne [0, 0]$. -/
theorem standard_sub_self_ne_zero :
    let K : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
    K - K = ⟨(-1, 1), by norm_num⟩ ∧ K - K ≠ 0 := by
  dsimp only
  refine ⟨by ext <;> norm_num, fun h => ?_⟩
  have hfst := congrArg (fun I : NonemptyInterval ℝ => I.fst) h
  norm_num at hfst

/-- The generalized Hukuhara difference $\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2$ of two closed
bounded nonempty real intervals (`Gradient.tex`, lines 170–194), recalled from
`NonemptyInterval.ghSub`. -/
abbrev ghSub (K₁ K₂ : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  NonemptyInterval.ghSub K₁ K₂

/-- Characterization of the generalized Hukuhara difference (Stefanini & Bede 2009; `Gradient.tex`,
lines 172–178): $\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2 = \mathcal{K}_3$ holds if and only if
either (i) $\mathcal{K}_1 = \mathcal{K}_2 + \mathcal{K}_3$, or
(ii) $\mathcal{K}_2 = \mathcal{K}_1 - \mathcal{K}_3$. -/
theorem ghSub_spec (K₁ K₂ K₃ : NonemptyInterval ℝ) :
    ghSub K₁ K₂ = K₃ ↔ K₁ = K₂ + K₃ ∨ K₂ = K₁ - K₃ := by
  simpa [eq_comm] using NonemptyInterval.ghSub_eq_iff_add_or_sub K₁ K₂ K₃

/-- Self-difference property (`Gradient.tex`, lines 185–189):
$\mathcal{K}_1 \ominus_{gH} \mathcal{K}_1 = [0, 0]$. -/
theorem ghSub_self_eq_zero (K : NonemptyInterval ℝ) : ghSub K K = 0 :=
  NonemptyInterval.ghSub_self K

/-- Endpoint formula for the generalized Hukuhara difference (`Gradient.tex`, lines 190–194):
$\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2 =
[\min\{k_1^L - k_2^L, k_1^U - k_2^U\}, \max\{k_1^L - k_2^L, k_1^U - k_2^U\}]$. -/
theorem ghSub_eq_min_max (K₁ K₂ : NonemptyInterval ℝ) :
    ghSub K₁ K₂ =
      ⟨(min (K₁.fst - K₂.fst) (K₁.snd - K₂.snd), max (K₁.fst - K₂.fst) (K₁.snd - K₂.snd)),
       min_le_max⟩ :=
  NonemptyInterval.ghSub_def K₁ K₂

/-- **Proposition 2.1** (`\label{prop2.1}`, Stefanini & Bede 2009; `Gradient.tex`, lines 224–231):
Real scalar multiplication distributes over the generalized Hukuhara difference:
$\nu \cdot (\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2) =
\nu \cdot \mathcal{K}_1 \ominus_{gH} \nu \cdot \mathcal{K}_2$. -/
theorem smulInterval_ghSub (ν : ℝ) (K₁ K₂ : NonemptyInterval ℝ) :
    smulInterval ν (ghSub K₁ K₂) = ghSub (smulInterval ν K₁) (smulInterval ν K₂) :=
  NonemptyInterval.smulReal_ghSub ν K₁ K₂

/-! ### Hausdorff distance and interval convergence -/

/-- The Hausdorff distance between two closed bounded nonempty real intervals (`Gradient.tex`,
lines 152–156), recalled from `NonemptyInterval.ghDist`. -/
abbrev hausdorffDist (K₁ K₂ : NonemptyInterval ℝ) : ℝ :=
  NonemptyInterval.ghDist K₁ K₂

/-- Endpoint formula for the Hausdorff distance (`Gradient.tex`, line 155):
$d_H(\mathcal{K}_1, \mathcal{K}_2) = \max\{|k_1^L - k_2^L|, |k_1^U - k_2^U|\}$. -/
theorem hausdorffDist_eq_max (K₁ K₂ : NonemptyInterval ℝ) :
    hausdorffDist K₁ K₂ = max |K₁.fst - K₂.fst| |K₁.snd - K₂.snd| :=
  NonemptyInterval.ghDist_eq_max K₁ K₂

/-- Convergence in the canonical Hausdorff metric on `NonemptyInterval ℝ` is equivalent to
convergence of both lower and upper endpoint functions in `ℝ`. -/
theorem tendsto_nonemptyInterval_iff {α : Type*} {F : α → NonemptyInterval ℝ} {l : Filter α}
    {L : NonemptyInterval ℝ} :
    Tendsto F l (𝓝 L) ↔
      Tendsto (fun a => (F a).fst) l (𝓝 L.fst) ∧
        Tendsto (fun a => (F a).snd) l (𝓝 L.snd) :=
  NonemptyInterval.tendsto_iff_tendsto_endpoints

end Papers.arxiv_2509_07565
