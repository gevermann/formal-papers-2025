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

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2509_07565.IntervalArithmetic

/-!
# Generalized Hukuhara Product of a Vector with an $n$-Tuple of Intervals

This module formalizes Section 3.2 of Suhail, Tauheed, and Iqbal (`arXiv:2509.07565`), defining
the generalized Hukuhara product $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ of a vector
$\nu \in \mathbb{R}^n$ with an $n$-tuple of closed bounded real intervals
$\tilde{\mathcal{K}} \in \mathcal{I}(\mathbb{R})^n$ on the canonical operations
`NonemptyInterval.ghSub`, `NonemptyInterval.smulReal`, and `NonemptyInterval.piDotInterval`,
proving its endpoint representation, $n = 2$ and sign-definite specializations, Remark 3.1,
Proposition 3.2(i)–(iv), and all accompanying illustrative examples.

## Main declarations

* `Papers.arxiv_2509_07565.ghProd`: The generalized Hukuhara product
  $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$.
* `Papers.arxiv_2509_07565.ghProd_eq_min_max`: Closed-form endpoint expression
  $[\min\{\nu \cdot k^L, \nu \cdot k^U\}, \max\{\nu \cdot k^L, \nu \cdot k^U\}]$.
* `Papers.arxiv_2509_07565.ghProd_of_dotProduct_le` and
  `Papers.arxiv_2509_07565.ghProd_of_dotProduct_ge`: Cases 1 and 2 of the endpoint formula.
* `Papers.arxiv_2509_07565.ghProd_fin2_one_neg_one` and
  `Papers.arxiv_2509_07565.piDotInterval_fin2_one_neg_one`: Equivalence for $n = 2$ with the
  gH-difference and Minkowski difference, respectively.
* `Papers.arxiv_2509_07565.ghProd_of_nonneg`,
  `Papers.arxiv_2509_07565.ghProd_of_nonneg_eq_ghSub_zero`,
  `Papers.arxiv_2509_07565.ghProd_of_nonpos`, and
  `Papers.arxiv_2509_07565.ghProd_of_nonpos_eq_zero_ghSub`: Notes 1 and 2 for componentwise
  nonnegative and nonpositive vectors $\nu$.
* `Papers.arxiv_2509_07565.ghProd_pure`: Reduction to the standard dot product on degenerate
  intervals (Remark 3.1).
* `Papers.arxiv_2509_07565.ghProd_neg`: Odd homogeneity
  $\langle -\nu, \tilde{\mathcal{K}} \rangle_{gH} = -\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$
  (Proposition 3.2(i)).
* `Papers.arxiv_2509_07565.ghProd_smul`: Real scalar homogeneity
  $\langle \lambda \nu, \tilde{\mathcal{K}} \rangle_{gH} =
  \lambda \cdot \langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ (Proposition 3.2(ii)).
* `Papers.arxiv_2509_07565.ghProd_not_additive` and
  `Papers.arxiv_2509_07565.ghProd_add_of_same_order`: Failure of general additivity in the first
  argument and exact criterion for additivity (Proposition 3.2(iii)).
* `Papers.arxiv_2509_07565.ghProd_eq_zero_iff`: Orthogonality characterization of vanishing
  gH-product $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = 0$ (Proposition 3.2(iv)).

## Source correspondence

* Section 3.2, definition of $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$, Cases 1–2,
  $n = 2$ remark, and Notes 1–2 (`Gradient.tex`, lines 881–939).
* Remark 3.1 (`Gradient.tex`, lines 942–944).
* Proposition 3.2 (`\label{Prop 3.2.1}`, `Gradient.tex`, lines 945–1122).
* Section 3.2 illustrative examples (`Gradient.tex`, lines 871–877, 1034–1055, 1127–1169).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2509_07565

open Finset
open scoped NonemptyInterval

/-! ### Definition and endpoint formula for the gH-product -/

/-- The generalized Hukuhara product $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ of a vector
$\nu \in \mathbb{R}^n$ with an $n$-tuple of closed bounded intervals
$\tilde{\mathcal{K}} \in \mathcal{I}(\mathbb{R})^n$, defined via the index partition
$j^+ = \{i : \nu_i \ge 0\}$ and $j^- = \{i : \nu_i < 0\}$ by
$\sum_{i \in j^+} \nu_i \mathcal{K}_i \ominus_{gH} \sum_{k \in j^-} |\nu_k| \mathcal{K}_k$. -/
noncomputable def ghProd {n : ℕ} (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  NonemptyInterval.ghSub
    (∑ i ∈ univ.filter (fun i => 0 ≤ ν i), (K i).smulReal (ν i))
    (∑ k ∈ univ.filter (fun i => ν i < 0), (K k).smulReal |ν k|)

private lemma fst_sum_nonemptyInterval {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma snd_sum_nonemptyInterval {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_pos_sub_sum_neg_eq_dotProduct {n : ℕ} (ν x : Fin n → ℝ) :
    (∑ i ∈ univ.filter (fun i => 0 ≤ ν i), ν i * x i) -
      (∑ k ∈ univ.filter (fun i => ν i < 0), |ν k| * x k) =
      dotProduct ν x := by
  have hneg :
      (∑ k ∈ univ.filter (fun i => ν i < 0), |ν k| * x k) =
        -(∑ k ∈ univ.filter (fun i => ν i < 0), ν k * x k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : ν k < 0 := (Finset.mem_filter.mp hk).2
    rw [abs_of_neg hk', neg_mul]
  rw [hneg, sub_neg_eq_add]
  have hpart := Finset.sum_filter_add_sum_filter_not (s := univ)
    (p := fun i => 0 ≤ ν i) (f := fun i => ν i * x i)
  have hnot : univ.filter (fun i => ¬0 ≤ ν i) = univ.filter (fun i => ν i < 0) := by
    ext i
    simp [not_le]
  rw [hnot] at hpart
  simpa [dotProduct] using hpart

/-- **Endpoint formula for the gH-product** (`Gradient.tex`, lines 890–893):
$\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} =
[\min\{\nu \cdot k^L, \nu \cdot k^U\}, \max\{\nu \cdot k^L, \nu \cdot k^U\}]$. -/
theorem ghProd_eq_min_max {n : ℕ} (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    ghProd ν K =
      ⟨(min (dotProduct ν (fun i => (K i).fst)) (dotProduct ν (fun i => (K i).snd)),
        max (dotProduct ν (fun i => (K i).fst)) (dotProduct ν (fun i => (K i).snd))),
       min_le_max⟩ := by
  have hposL :
      (∑ i ∈ univ.filter (fun i => 0 ≤ ν i), (K i).smulReal (ν i)).fst =
        ∑ i ∈ univ.filter (fun i => 0 ≤ ν i), ν i * (K i).fst := by
    rw [fst_sum_nonemptyInterval]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact NonemptyInterval.fst_smulReal_of_nonneg (Finset.mem_filter.mp hi).2 (K i)
  have hposU :
      (∑ i ∈ univ.filter (fun i => 0 ≤ ν i), (K i).smulReal (ν i)).snd =
        ∑ i ∈ univ.filter (fun i => 0 ≤ ν i), ν i * (K i).snd := by
    rw [snd_sum_nonemptyInterval]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact NonemptyInterval.snd_smulReal_of_nonneg (Finset.mem_filter.mp hi).2 (K i)
  have hnegL :
      (∑ k ∈ univ.filter (fun i => ν i < 0), (K k).smulReal |ν k|).fst =
        ∑ k ∈ univ.filter (fun i => ν i < 0), |ν k| * (K k).fst := by
    rw [fst_sum_nonemptyInterval]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact NonemptyInterval.fst_smulReal_of_nonneg (abs_nonneg _) (K k)
  have hnegU :
      (∑ k ∈ univ.filter (fun i => ν i < 0), (K k).smulReal |ν k|).snd =
        ∑ k ∈ univ.filter (fun i => ν i < 0), |ν k| * (K k).snd := by
    rw [snd_sum_nonemptyInterval]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact NonemptyInterval.snd_smulReal_of_nonneg (abs_nonneg _) (K k)
  ext
  · dsimp only [ghProd]
    rw [NonemptyInterval.fst_ghSub, hposL, hposU, hnegL, hnegU,
      sum_pos_sub_sum_neg_eq_dotProduct ν (fun i => (K i).fst),
      sum_pos_sub_sum_neg_eq_dotProduct ν (fun i => (K i).snd)]
  · dsimp only [ghProd]
    rw [NonemptyInterval.snd_ghSub, hposL, hposU, hnegL, hnegU,
      sum_pos_sub_sum_neg_eq_dotProduct ν (fun i => (K i).fst),
      sum_pos_sub_sum_neg_eq_dotProduct ν (fun i => (K i).snd)]

@[simp]
theorem fst_ghProd {n : ℕ} (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    (ghProd ν K).fst =
      min (dotProduct ν (fun i => (K i).fst)) (dotProduct ν (fun i => (K i).snd)) := by
  rw [ghProd_eq_min_max]

@[simp]
theorem snd_ghProd {n : ℕ} (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    (ghProd ν K).snd =
      max (dotProduct ν (fun i => (K i).fst)) (dotProduct ν (fun i => (K i).snd)) := by
  rw [ghProd_eq_min_max]

/-- **Case 1** (`Gradient.tex`, lines 897–914): When $\nu \cdot k^L \le \nu \cdot k^U$,
$\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = [\nu \cdot k^L, \nu \cdot k^U]$. -/
theorem ghProd_of_dotProduct_le {n : ℕ} {ν : Fin n → ℝ} {K : Fin n → NonemptyInterval ℝ}
    (h : dotProduct ν (fun i => (K i).fst) ≤ dotProduct ν (fun i => (K i).snd)) :
    ghProd ν K =
      ⟨(dotProduct ν (fun i => (K i).fst), dotProduct ν (fun i => (K i).snd)), h⟩ := by
  ext
  · rw [fst_ghProd, min_eq_left h]
  · rw [snd_ghProd, max_eq_right h]

/-- **Case 2** (`Gradient.tex`, lines 916–920): When $\nu \cdot k^U \le \nu \cdot k^L$,
$\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = [\nu \cdot k^U, \nu \cdot k^L]$. -/
theorem ghProd_of_dotProduct_ge {n : ℕ} {ν : Fin n → ℝ} {K : Fin n → NonemptyInterval ℝ}
    (h : dotProduct ν (fun i => (K i).snd) ≤ dotProduct ν (fun i => (K i).fst)) :
    ghProd ν K =
      ⟨(dotProduct ν (fun i => (K i).snd), dotProduct ν (fun i => (K i).fst)), h⟩ := by
  ext
  · rw [fst_ghProd, min_eq_right h]
  · rw [snd_ghProd, max_eq_left h]

/-! ### Two-dimensional equivalence, sign-definite notes, and Remark 3.1 -/

private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- **Remark on $n = 2$ equivalence** (`Gradient.tex`, line 923): For $n = 2$ with $\nu_0 \ge 0$ and
$\nu_1 \le 0$, $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} =
(\nu_0 \mathcal{K}_0) \ominus_{gH} (|\nu_1| \mathcal{K}_1)$. -/
theorem ghProd_fin2_of_nonneg_of_nonpos (ν : Fin 2 → ℝ) (h₀ : 0 ≤ ν 0) (h₁ : ν 1 ≤ 0)
    (K : Fin 2 → NonemptyInterval ℝ) :
    ghProd ν K = ((K 0).smulReal (ν 0)).ghSub ((K 1).smulReal |ν 1|) := by
  have hL :
      dotProduct ν (fun i => (K i).fst) =
        ((K 0).smulReal (ν 0)).fst - ((K 1).smulReal |ν 1|).fst := by
    rw [dotProduct_fin2, NonemptyInterval.fst_smulReal_of_nonneg h₀,
      NonemptyInterval.fst_smulReal_of_nonneg (abs_nonneg _), abs_of_nonpos h₁]
    ring
  have hU :
      dotProduct ν (fun i => (K i).snd) =
        ((K 0).smulReal (ν 0)).snd - ((K 1).smulReal |ν 1|).snd := by
    rw [dotProduct_fin2, NonemptyInterval.snd_smulReal_of_nonneg h₀,
      NonemptyInterval.snd_smulReal_of_nonneg (abs_nonneg _), abs_of_nonpos h₁]
    ring
  ext
  · rw [fst_ghProd, NonemptyInterval.fst_ghSub, hL, hU]
  · rw [snd_ghProd, NonemptyInterval.snd_ghSub, hL, hU]

/-- **Remark on $n = 2$ equivalence, gH-product vs. gH-difference** (`Gradient.tex`, line 923):
For $\nu = (1, -1)$ and $\tilde{\mathcal{K}} = (\mathcal{K}_1, \mathcal{K}_2)$,
$\langle (1, -1), (\mathcal{K}_1, \mathcal{K}_2) \rangle_{gH} =
\mathcal{K}_1 \ominus_{gH} \mathcal{K}_2$. -/
theorem ghProd_fin2_one_neg_one (K₁ K₂ : NonemptyInterval ℝ) :
    ghProd ![1, -1] ![K₁, K₂] = K₁.ghSub K₂ := by
  simpa using ghProd_fin2_of_nonneg_of_nonpos ![1, -1] (by norm_num) (by norm_num) ![K₁, K₂]

/-- **Remark on $n = 2$ equivalence, Ghosh dot product vs. Minkowski difference** (`Gradient.tex`,
lines 878 and 923): For $\nu = (1, -1)$ and $\tilde{\mathcal{K}} = (\mathcal{K}_1, \mathcal{K}_2)$,
Ghosh's interval dot pairing $\sum_{i=1}^2 \nu_i \mathcal{K}_i$ equals the Minkowski difference
$\mathcal{K}_1 - \mathcal{K}_2$. -/
theorem piDotInterval_fin2_one_neg_one (K₁ K₂ : NonemptyInterval ℝ) :
    NonemptyInterval.piDotInterval ![1, -1] ![K₁, K₂] = K₁ - K₂ := by
  simp [NonemptyInterval.piDotInterval_def, Fin.sum_univ_two, sub_eq_add_neg]

/-- **Note 1** (`Gradient.tex`, lines 926–931): When all components of $\nu$ are nonnegative,
$\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = \sum_{i=1}^n \nu_i \mathcal{K}_i$. -/
theorem ghProd_of_nonneg {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (K : Fin n → NonemptyInterval ℝ) :
    ghProd ν K = NonemptyInterval.piDotInterval ν K := by
  have hfilter_pos : univ.filter (fun i => 0 ≤ ν i) = univ :=
    Finset.filter_true_of_mem fun i _ => hν i
  have hfilter_neg : univ.filter (fun i => ν i < 0) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_lt.mpr (hν i)
  dsimp only [ghProd]
  rw [hfilter_pos, hfilter_neg, Finset.sum_empty, NonemptyInterval.ghSub_zero,
    NonemptyInterval.piDotInterval_def]

/-- **Note 1, gH-difference with zero** (`Gradient.tex`, line 929): When all components of $\nu$
are nonnegative, $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} =
\left(\sum_{i=1}^n \nu_i \mathcal{K}_i\right) \ominus_{gH} [0, 0]$. -/
theorem ghProd_of_nonneg_eq_ghSub_zero {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (K : Fin n → NonemptyInterval ℝ) :
    ghProd ν K = (NonemptyInterval.piDotInterval ν K).ghSub 0 := by
  rw [ghProd_of_nonneg hν, NonemptyInterval.ghSub_zero]

/-- **Note 2, gH-difference from zero** (`Gradient.tex`, line 935): When all components of $\nu$
are nonpositive, $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} =
[0, 0] \ominus_{gH} \sum_{i=1}^n |\nu_i| \mathcal{K}_i$. -/
theorem ghProd_of_nonpos_eq_zero_ghSub {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, ν i ≤ 0)
    (K : Fin n → NonemptyInterval ℝ) :
    ghProd ν K = (0 : NonemptyInterval ℝ).ghSub (∑ i : Fin n, (K i).smulReal |ν i|) := by
  have hpos :
      ∑ i ∈ univ.filter (fun i => 0 ≤ ν i), (K i).smulReal (ν i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi0 : ν i = 0 := le_antisymm (hν i) (Finset.mem_filter.mp hi).2
    simp [hi0]
  have hneg :
      ∑ k ∈ univ.filter (fun i => ν i < 0), (K k).smulReal |ν k| =
        ∑ i : Fin n, (K i).smulReal |ν i| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hi0 : ν i = 0 := le_antisymm (hν i)
      (not_lt.mp fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩))
    simp [hi0]
  dsimp only [ghProd]
  rw [hpos, hneg]

/-- **Note 2** (`Gradient.tex`, lines 932–937): When all components of $\nu$ are nonpositive,
$\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = \sum_{i=1}^n \nu_i \mathcal{K}_i$. -/
theorem ghProd_of_nonpos {n : ℕ} {ν : Fin n → ℝ} (hν : ∀ i, ν i ≤ 0)
    (K : Fin n → NonemptyInterval ℝ) :
    ghProd ν K = NonemptyInterval.piDotInterval ν K := by
  have habs : ∀ i, |ν i| = (-ν) i := fun i => abs_of_nonpos (hν i)
  rw [ghProd_of_nonpos_eq_zero_ghSub hν, NonemptyInterval.zero_ghSub]
  simp_rw [habs]
  rw [← NonemptyInterval.piDotInterval_def (-ν) K, NonemptyInterval.piDotInterval_neg_left,
    neg_neg]

/-- **Remark 3.1** (`Gradient.tex`, lines 942–944): If every component interval
$\mathcal{K}_i = [k_i, k_i]$ is degenerate, then $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$
coincides with the degenerate interval $[\nu \cdot k, \nu \cdot k]$. -/
theorem ghProd_pure {n : ℕ} (ν k : Fin n → ℝ) :
    ghProd ν (fun i => NonemptyInterval.pure (k i)) =
      NonemptyInterval.pure (dotProduct ν k) := by
  ext <;> simp

/-! ### Proposition 3.2: Algebraic properties of the gH-product -/

/-- **Proposition 3.2(i)** (`\label{Prop 3.2.1}`, `Gradient.tex`, line 948):
$\langle -\nu, \tilde{\mathcal{K}} \rangle_{gH} =
-\langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$. -/
theorem ghProd_neg {n : ℕ} (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    ghProd (-ν) K = -ghProd ν K := by
  have hdotL :
      dotProduct (-ν) (fun i => (K i).fst) = -dotProduct ν (fun i => (K i).fst) := by
    simp [dotProduct, neg_mul, Finset.sum_neg_distrib]
  have hdotU :
      dotProduct (-ν) (fun i => (K i).snd) = -dotProduct ν (fun i => (K i).snd) := by
    simp [dotProduct, neg_mul, Finset.sum_neg_distrib]
  ext
  · rw [fst_ghProd, NonemptyInterval.fst_neg, snd_ghProd, hdotL, hdotU, min_neg_neg]
  · rw [snd_ghProd, NonemptyInterval.snd_neg, fst_ghProd, hdotL, hdotU, max_neg_neg]

/-- **Proposition 3.2(ii)** (`\label{Prop 3.2.1}`, `Gradient.tex`, line 949):
$\langle \tilde{\lambda} \nu, \tilde{\mathcal{K}} \rangle_{gH} =
\tilde{\lambda} \cdot \langle \nu, \tilde{\mathcal{K}} \rangle_{gH}$ for all
$\tilde{\lambda} \in \mathbb{R}$. -/
theorem ghProd_smul {n : ℕ} (c : ℝ) (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    ghProd (c • ν) K = (ghProd ν K).smulReal c := by
  have hdotL :
      dotProduct (c • ν) (fun i => (K i).fst) = c * dotProduct ν (fun i => (K i).fst) := by
    simp [dotProduct, mul_assoc, Finset.mul_sum]
  have hdotU :
      dotProduct (c • ν) (fun i => (K i).snd) = c * dotProduct ν (fun i => (K i).snd) := by
    simp [dotProduct, mul_assoc, Finset.mul_sum]
  rcases le_total (dotProduct ν (fun i => (K i).fst))
      (dotProduct ν (fun i => (K i).snd)) with h | h
  · ext <;> simp [hdotL, hdotU, h]
  · ext <;> simp [hdotL, hdotU, h, min_comm, max_comm]

/-- **Proposition 3.2(iii), sufficient condition for additivity** (`Gradient.tex`,
lines 1089–1112): Additivity $\langle \nu + \omega, \tilde{\mathcal{K}} \rangle_{gH} =
\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} + \langle \omega, \tilde{\mathcal{K}} \rangle_{gH}$
holds whenever $(\nu \cdot k^L \le \nu \cdot k^U \land \omega \cdot k^L \le \omega \cdot k^U)$
or $(\nu \cdot k^U \le \nu \cdot k^L \land \omega \cdot k^U \le \omega \cdot k^L)$. -/
theorem ghProd_add_of_same_order {n : ℕ} {ν ω : Fin n → ℝ}
    {K : Fin n → NonemptyInterval ℝ}
    (h :
      (dotProduct ν (fun i => (K i).fst) ≤ dotProduct ν (fun i => (K i).snd) ∧
        dotProduct ω (fun i => (K i).fst) ≤ dotProduct ω (fun i => (K i).snd)) ∨
      (dotProduct ν (fun i => (K i).snd) ≤ dotProduct ν (fun i => (K i).fst) ∧
        dotProduct ω (fun i => (K i).snd) ≤ dotProduct ω (fun i => (K i).fst))) :
    ghProd (ν + ω) K = ghProd ν K + ghProd ω K := by
  have hdotL :
      dotProduct (ν + ω) (fun i => (K i).fst) =
        dotProduct ν (fun i => (K i).fst) + dotProduct ω (fun i => (K i).fst) := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  have hdotU :
      dotProduct (ν + ω) (fun i => (K i).snd) =
        dotProduct ν (fun i => (K i).snd) + dotProduct ω (fun i => (K i).snd) := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  rcases h with ⟨hν, hω⟩ | ⟨hν, hω⟩
  · have hsum : dotProduct (ν + ω) (fun i => (K i).fst) ≤
        dotProduct (ν + ω) (fun i => (K i).snd) := by
      rw [hdotL, hdotU]
      exact add_le_add hν hω
    ext
    · rw [fst_ghProd, min_eq_left hsum, NonemptyInterval.fst_add,
        fst_ghProd, fst_ghProd, min_eq_left hν, min_eq_left hω, hdotL]
    · rw [snd_ghProd, max_eq_right hsum, NonemptyInterval.snd_add,
        snd_ghProd, snd_ghProd, max_eq_right hν, max_eq_right hω, hdotU]
  · have hsum : dotProduct (ν + ω) (fun i => (K i).snd) ≤
        dotProduct (ν + ω) (fun i => (K i).fst) := by
      rw [hdotL, hdotU]
      exact add_le_add hν hω
    ext
    · rw [fst_ghProd, min_eq_right hsum, NonemptyInterval.fst_add,
        fst_ghProd, fst_ghProd, min_eq_right hν, min_eq_right hω, hdotU]
    · rw [snd_ghProd, max_eq_left hsum, NonemptyInterval.snd_add,
        snd_ghProd, snd_ghProd, max_eq_left hν, max_eq_left hω, hdotL]

/-- **Proposition 3.2(iv)** (`\label{Prop 3.2.1}`, `Gradient.tex`, line 951):
$\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = 0$ if and only if
$\nu \perp k^L$ and $\nu \perp k^U$. The equivalence holds unconditionally for all
$\nu \in \mathbb{R}^n$, and in particular for $\nu \ne 0$ as stated in Proposition 3.2(iv). -/
theorem ghProd_eq_zero_iff {n : ℕ} (ν : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ) :
    ghProd ν K = 0 ↔
      dotProduct ν (fun i => (K i).fst) = 0 ∧
        dotProduct ν (fun i => (K i).snd) = 0 := by
  rw [NonemptyInterval.ext_iff, Prod.ext_iff, fst_ghProd, snd_ghProd,
    NonemptyInterval.fst_zero, NonemptyInterval.snd_zero]
  constructor
  · rintro ⟨hmin, hmax⟩
    rcases le_total (dotProduct ν (fun i => (K i).fst))
        (dotProduct ν (fun i => (K i).snd)) with h | h
    · rw [min_eq_left h] at hmin
      rw [max_eq_right h] at hmax
      exact ⟨hmin, hmax⟩
    · rw [min_eq_right h] at hmin
      rw [max_eq_left h] at hmax
      exact ⟨hmax, hmin⟩
  · rintro ⟨hL, hU⟩
    simp [hL, hU]

/-! ### Section 3.2 Illustrative Examples -/

private lemma ghProd_fin2_eval (ν : Fin 2 → ℝ) (K : Fin 2 → NonemptyInterval ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (ha : min (ν 0 * (K 0).fst + ν 1 * (K 1).fst) (ν 0 * (K 0).snd + ν 1 * (K 1).snd) = a)
    (hb : max (ν 0 * (K 0).fst + ν 1 * (K 1).fst) (ν 0 * (K 0).snd + ν 1 * (K 1).snd) = b) :
    ghProd ν K = ⟨(a, b), hab⟩ := by
  ext
  · rw [fst_ghProd, dotProduct_fin2, dotProduct_fin2, ha]
  · rw [snd_ghProd, dotProduct_fin2, dotProduct_fin2, hb]

/-- Counterexample in Section 3.2 (`Gradient.tex`, lines 871–877): for $\nu = (1, -1)$ and
$\tilde{\mathcal{K}} = ([1, 2], [1, 2])$, Ghosh's linear combination $\sum_i \nu_i \mathcal{K}_i$
yields $[-1, 1] \ne [0, 0]$, whereas $\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} = [0, 0]$. -/
theorem ghProd_self_pair_example :
    let ν : Fin 2 → ℝ := ![1, -1]
    let K : Fin 2 → NonemptyInterval ℝ := ![⟨(1, 2), by norm_num⟩, ⟨(1, 2), by norm_num⟩]
    ghProd ν K = 0 ∧
      NonemptyInterval.piDotInterval ν K = ⟨(-1, 1), by norm_num⟩ ∧
      NonemptyInterval.piDotInterval ν K ≠ 0 := by
  dsimp only
  have hpi :
      NonemptyInterval.piDotInterval (![1, -1] : Fin 2 → ℝ)
          ![⟨(1, 2), by norm_num⟩, ⟨(1, 2), by norm_num⟩] =
        ⟨(-1, 1), by norm_num⟩ := by
    rw [piDotInterval_fin2_one_neg_one]
    ext <;> simp <;> norm_num
  refine ⟨?_, hpi, ?_⟩
  · rw [ghProd_fin2_one_neg_one, NonemptyInterval.ghSub_self]
  · rw [hpi]
    intro h
    have hfst := congrArg (fun I : NonemptyInterval ℝ => I.fst) h
    norm_num at hfst

/-- Example witnessing **Proposition 3.2(iii)** (`Gradient.tex`, lines 1034–1055):
for $\nu = (1, -1)$, $\omega = (-5, 4)$, $\mathcal{K}_1 = [1, 2]$, and $\mathcal{K}_2 = [3, 6]$,
$\langle \nu + \omega, \tilde{\mathcal{K}} \rangle_{gH} = [5, 10] \ne [3, 12] =
\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} +
\langle \omega, \tilde{\mathcal{K}} \rangle_{gH}$. -/
theorem ghProd_nonadditive_example :
    let ν : Fin 2 → ℝ := ![1, -1]
    let ω : Fin 2 → ℝ := ![-5, 4]
    let K : Fin 2 → NonemptyInterval ℝ := ![⟨(1, 2), by norm_num⟩, ⟨(3, 6), by norm_num⟩]
    ghProd (ν + ω) K = ⟨(5, 10), by norm_num⟩ ∧
      ghProd ν K = ⟨(-4, -2), by norm_num⟩ ∧
      ghProd ω K = ⟨(7, 14), by norm_num⟩ ∧
      ghProd (ν + ω) K ≠ ghProd ν K + ghProd ω K := by
  dsimp only
  have h1 : ghProd (![1, -1] + ![-5, 4])
      (![⟨(1, 2), by norm_num⟩, ⟨(3, 6), by norm_num⟩] : Fin 2 → NonemptyInterval ℝ) =
      ⟨(5, 10), by norm_num⟩ :=
    ghProd_fin2_eval _ _ (by norm_num) (by simp; norm_num) (by simp; norm_num)
  have h2 : ghProd ![1, -1]
      (![⟨(1, 2), by norm_num⟩, ⟨(3, 6), by norm_num⟩] : Fin 2 → NonemptyInterval ℝ) =
      ⟨(-4, -2), by norm_num⟩ :=
    ghProd_fin2_eval _ _ (by norm_num) (by simp; norm_num) (by simp; norm_num)
  have h3 : ghProd ![-5, 4]
      (![⟨(1, 2), by norm_num⟩, ⟨(3, 6), by norm_num⟩] : Fin 2 → NonemptyInterval ℝ) =
      ⟨(7, 14), by norm_num⟩ :=
    ghProd_fin2_eval _ _ (by norm_num) (by simp; norm_num) (by simp; norm_num)
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3]
  intro heq
  have hfst := congrArg (fun I : NonemptyInterval ℝ => I.fst) heq
  norm_num at hfst

/-- **Proposition 3.2(iii)** (`Gradient.tex`, line 950): In general, the gH-product is not
additive in its first argument. -/
theorem ghProd_not_additive :
    ∃ (n : ℕ) (ν ω : Fin n → ℝ) (K : Fin n → NonemptyInterval ℝ),
      ghProd (ν + ω) K ≠ ghProd ν K + ghProd ω K :=
  ⟨2, ![1, -1], ![-5, 4], ![⟨(1, 2), by norm_num⟩, ⟨(3, 6), by norm_num⟩],
    ghProd_nonadditive_example.2.2.2⟩

/-- Example illustrating additivity under the ordering hypothesis of **Proposition 3.2(iii)**
(`Gradient.tex`, lines 1127–1152): for $\nu = (1, -1)$, $\omega = (-5, 4)$,
$\mathcal{K}_1 = [1, 2]$, and $\mathcal{K}_2 = [3, 4]$,
$\langle \nu + \omega, \tilde{\mathcal{K}} \rangle_{gH} = [4, 5] =
\langle \nu, \tilde{\mathcal{K}} \rangle_{gH} +
\langle \omega, \tilde{\mathcal{K}} \rangle_{gH}$. -/
theorem ghProd_additive_example :
    let ν : Fin 2 → ℝ := ![1, -1]
    let ω : Fin 2 → ℝ := ![-5, 4]
    let K : Fin 2 → NonemptyInterval ℝ := ![⟨(1, 2), by norm_num⟩, ⟨(3, 4), by norm_num⟩]
    ghProd (ν + ω) K = ⟨(4, 5), by norm_num⟩ ∧
      ghProd ν K = ⟨(-2, -2), by norm_num⟩ ∧
      ghProd ω K = ⟨(6, 7), by norm_num⟩ ∧
      ghProd (ν + ω) K = ghProd ν K + ghProd ω K := by
  dsimp only
  have h1 : ghProd (![1, -1] + ![-5, 4])
      (![⟨(1, 2), by norm_num⟩, ⟨(3, 4), by norm_num⟩] : Fin 2 → NonemptyInterval ℝ) =
      ⟨(4, 5), by norm_num⟩ :=
    ghProd_fin2_eval _ _ (by norm_num) (by simp; norm_num) (by simp; norm_num)
  have h2 : ghProd ![1, -1]
      (![⟨(1, 2), by norm_num⟩, ⟨(3, 4), by norm_num⟩] : Fin 2 → NonemptyInterval ℝ) =
      ⟨(-2, -2), by norm_num⟩ :=
    ghProd_fin2_eval _ _ (by norm_num) (by simp; norm_num) (by simp; norm_num)
  have h3 : ghProd ![-5, 4]
      (![⟨(1, 2), by norm_num⟩, ⟨(3, 4), by norm_num⟩] : Fin 2 → NonemptyInterval ℝ) =
      ⟨(6, 7), by norm_num⟩ :=
    ghProd_fin2_eval _ _ (by norm_num) (by simp; norm_num) (by simp; norm_num)
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3]
  ext <;> simp <;> norm_num

/-- Example illustrating **Proposition 3.2(iv)** (`Gradient.tex`, lines 1154–1169):
for $v = (1, -2) \ne 0$, $\mathcal{K}_1 = [3, 5]$, and $\mathcal{K}_2 = [3/2, 5/2]$,
$v \cdot k^L = 0$, $v \cdot k^U = 0$,
$\langle v, \tilde{\mathcal{K}} \rangle_{gH} = \mathcal{K}_1 \ominus_{gH} 2 \mathcal{K}_2 =
  [0, 0]$. -/
theorem ghProd_orthogonal_example :
    let v : Fin 2 → ℝ := ![1, -2]
    let K : Fin 2 → NonemptyInterval ℝ :=
      ![⟨(3, 5), by norm_num⟩, ⟨(3 / 2, 5 / 2), by norm_num⟩]
    v ≠ 0 ∧
      dotProduct v (fun i => (K i).fst) = 0 ∧
      dotProduct v (fun i => (K i).snd) = 0 ∧
      ghProd v K = (K 0).ghSub ((K 1).smulReal 2) ∧
      ghProd v K = 0 := by
  dsimp only
  have hne : (![1, -2] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hvL :
      dotProduct (![1, -2] : Fin 2 → ℝ)
          (fun i => (![⟨(3, 5), by norm_num⟩, ⟨(3 / 2, 5 / 2), by norm_num⟩] :
            Fin 2 → NonemptyInterval ℝ) i |>.fst) = 0 := by
    rw [dotProduct_fin2]
    simp
    norm_num
  have hvU :
      dotProduct (![1, -2] : Fin 2 → ℝ)
          (fun i => (![⟨(3, 5), by norm_num⟩, ⟨(3 / 2, 5 / 2), by norm_num⟩] :
            Fin 2 → NonemptyInterval ℝ) i |>.snd) = 0 := by
    rw [dotProduct_fin2]
    simp
    norm_num
  have hgh :
      ghProd (![1, -2] : Fin 2 → ℝ)
          (![⟨(3, 5), by norm_num⟩, ⟨(3 / 2, 5 / 2), by norm_num⟩] :
            Fin 2 → NonemptyInterval ℝ) =
        (⟨(3, 5), by norm_num⟩ : NonemptyInterval ℝ).ghSub
          ((⟨(3 / 2, 5 / 2), by norm_num⟩ : NonemptyInterval ℝ).smulReal 2) := by
    simpa using ghProd_fin2_of_nonneg_of_nonpos ![1, -2] (by norm_num) (by norm_num)
      ![⟨(3, 5), by norm_num⟩, ⟨(3 / 2, 5 / 2), by norm_num⟩]
  exact ⟨hne, hvL, hvU, hgh, (ghProd_eq_zero_iff _ _).mpr ⟨hvL, hvU⟩⟩

end Papers.arxiv_2509_07565
