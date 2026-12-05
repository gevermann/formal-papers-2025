module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Convex
public import Papers.arxiv_2511_03847.Defs

/-!
# Continued Fractions, Value Sets, and the Parabola Theorem

Section 3 (*Continued Fractions and the Parabola Theorem*) of David Altizio, *Zeros of Stern
polynomials in the complex plane* (`arXiv:2511.03847v1`).

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.contFracHead`, `Papers.arxiv_2511_03847.contFracStep`,
  `Papers.arxiv_2511_03847.contFracTransform`, `Papers.arxiv_2511_03847.contFracStepExt`,
  `Papers.arxiv_2511_03847.contFracTransform_zero_eq_finGenContFrac`: fractional linear maps
  $s_0(w) = b_0 + w$, $s_j(w) = a_j / (b_j + w)$, finite compositions
  $S_n = s_0 \circ \cdots \circ s_n$, and the extended-plane step map on $\hat{\mathbb{C}}$.
* `Papers.arxiv_2511_03847.IsExtValueSet`, `Papers.arxiv_2511_03847.IsValueSet`,
  `Papers.arxiv_2511_03847.isValueSet_iff_neg_one_notMem_and_isExtValueSet`: value sets for
  $\mathbf{K}(a_n \mid 1)$ in $\hat{\mathbb{C}}$ and $\mathbb{C}$.
* `Papers.arxiv_2511_03847.extElementSet`, `Papers.arxiv_2511_03847.elementSet`,
  `Papers.arxiv_2511_03847.elementSet_eq_empty_of_neg_one_mem`,
  `Papers.arxiv_2511_03847.neg_one_notMem_of_mem_elementSet`,
  `Papers.arxiv_2511_03847.extElementSet_image_eq_elementSet`,
  `Papers.arxiv_2511_03847.finGenContFrac_zero_mem_of_mem_elementSet`,
  `Papers.arxiv_2511_03847.one_add_finGenContFrac_zero_ne_zero_of_mem_elementSet`: element sets
  in $\hat{\mathbb{C}}$ and $\mathbb{C}$ and containment of finite continued fractions.
* `Papers.arxiv_2511_03847.normContFracPairs`,
  `Papers.arxiv_2511_03847.finGenContFrac_eq_mul_normContFracPairs`,
  `Papers.arxiv_2511_03847.sternRatioList`, `Papers.arxiv_2511_03847.ratFunc_sternPoly_example`,
  `Papers.arxiv_2511_03847.eval_sternPoly_example_complex`: equivalence transformation
  $\mathbf{K}(a_n \mid b_n) \mapsto \mathbf{K}(c_n \mid 1)$ and the explicit
  `[[2, 3, 5]] / [[3, 5]]` example.
* `Papers.arxiv_2511_03847.parabolaValueSet_eq_halfPlane`,
  `Papers.arxiv_2511_03847.ofReal_mem_parabolaValueSet`,
  `Papers.arxiv_2511_03847.zero_mem_parabolaValueSet`,
  `Papers.arxiv_2511_03847.neg_one_notMem_parabolaValueSet`,
  `Papers.arxiv_2511_03847.convex_parabolaValueSet`,
  `Papers.arxiv_2511_03847.zero_mem_parabolaElementSet`,
  `Papers.arxiv_2511_03847.neg_one_fourth_mem_parabolaElementSet`,
  `Papers.arxiv_2511_03847.convex_parabolaElementSet`,
  `Papers.arxiv_2511_03847.parabolaElementSet_eq_elementSet`,
  `Papers.arxiv_2511_03847.parabolaElementSet_eq_extElementSet`: the Parabola Theorem
  ($|\alpha| < \pi/2$).
* `Papers.arxiv_2511_03847.cos_pi_div_twelve_sq`,
  `Papers.arxiv_2511_03847.mem_sternParabola_iff_re`,
  `Papers.arxiv_2511_03847.mem_sternParabola_iff_norm_le`,
  `Papers.arxiv_2511_03847.mem_sternParabola_iff_re_im`,
  `Papers.arxiv_2511_03847.convex_sternParabola`,
  `Papers.arxiv_2511_03847.sternParabola_eq_elementSet`: explicit description of $E = E_{\pi/12}$.
* `Papers.arxiv_2511_03847.sternRatio_zero_mem_sternParabola_and_eval_two_eq_zero`,
  `Papers.arxiv_2511_03847.not_mem_oddRootSet_of_sternRatio_mem_parabolaElementSet`,
  `Papers.arxiv_2511_03847.not_mem_oddRootSet_of_sternRatio_mem_sternParabola`,
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola`,
  `Papers.arxiv_2511_03847.sternRatioExt`,
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatioExt_mem_sternParabola`: the
  $z = 0$ counterexample and repaired nonvanishing criteria.

## Source correspondence

* `\label{eqn:geom-cont}`, `\label{defn:element-set}`:
  `Papers.arxiv_2511_03847.contFracHead`, `Papers.arxiv_2511_03847.contFracStep`,
  `Papers.arxiv_2511_03847.contFracTransform`, `Papers.arxiv_2511_03847.contFracStepExt`,
  `Papers.arxiv_2511_03847.IsExtValueSet`, `Papers.arxiv_2511_03847.IsValueSet`,
  `Papers.arxiv_2511_03847.isValueSet_iff_neg_one_notMem_and_isExtValueSet`,
  `Papers.arxiv_2511_03847.extElementSet`, `Papers.arxiv_2511_03847.elementSet`,
  `Papers.arxiv_2511_03847.extElementSet_image_eq_elementSet`,
  `Papers.arxiv_2511_03847.finGenContFrac_zero_mem_of_mem_elementSet`,
  `Papers.arxiv_2511_03847.one_add_finGenContFrac_zero_ne_zero_of_mem_elementSet`.
* `\label{thm:parabola}`: `Papers.arxiv_2511_03847.parabolaValueSet_eq_halfPlane` through
  `Papers.arxiv_2511_03847.parabolaElementSet_eq_extElementSet`.
* `\label{eqn:cfrac-example}`: `Papers.arxiv_2511_03847.normContFracPairs`,
  `Papers.arxiv_2511_03847.finGenContFrac_eq_mul_normContFracPairs`,
  `Papers.arxiv_2511_03847.ratFunc_sternPoly_example`,
  `Papers.arxiv_2511_03847.eval_sternPoly_example_complex`.
* `\label{thm:criterion-nonzero}`: `Papers.arxiv_2511_03847.cos_pi_div_twelve_sq`,
  `Papers.arxiv_2511_03847.mem_sternParabola_iff_re`,
  `Papers.arxiv_2511_03847.mem_sternParabola_iff_norm_le`,
  `Papers.arxiv_2511_03847.mem_sternParabola_iff_re_im`,
  `Papers.arxiv_2511_03847.convex_sternParabola`,
  `Papers.arxiv_2511_03847.sternParabola_eq_elementSet`,
  `Papers.arxiv_2511_03847.sternRatio_zero_mem_sternParabola_and_eval_two_eq_zero`,
  `Papers.arxiv_2511_03847.not_mem_oddRootSet_of_sternRatio_mem_parabolaElementSet`,
  `Papers.arxiv_2511_03847.not_mem_oddRootSet_of_sternRatio_mem_sternParabola`,
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola`,
  `Papers.arxiv_2511_03847.sternRatioExt`,
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatioExt_mem_sternParabola`.

## Formalization notes

* Section 3 (`\label{thm:criterion-nonzero}`, `arXiv:2511.03847v1`, lines 356–365): the literal
  statement claims that if $z_{a,b} \in E$ for all $a, b \ge 1$ then $z$ is not a root of any
  Stern polynomial. At $z = 0$, every $(0)_a = 1 \neq 0$ and $0_{a,b} = 0 \in E$, yet $S_2(0) = 0$
  (`Papers.arxiv_2511_03847.sternRatio_zero_mem_sternParabola_and_eval_two_eq_zero`). The
  continued-fraction argument shows $z \notin \mathcal{S}$ whenever $(z)_a \neq 0$ for all
  $a \ge 1$ and $z_{a,b} \in E$ for all $a, b \ge 1$
  (`Papers.arxiv_2511_03847.not_mem_oddRootSet_of_sternRatio_mem_sternParabola`), and
  $S_n(z) \neq 0$ for every $n \neq 0$ under the additional condition $z \neq 0$
  (`Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola`, or via
  `Papers.arxiv_2511_03847.sternRatioExt` in
  `Papers.arxiv_2511_03847.eval_sternPoly_ne_zero_of_sternRatioExt_mem_sternParabola`).
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

open Polynomial

/-! ### 1. Fractional linear transformations, value sets, and element sets -/

section ContinuedFractionSets

/-- Head fractional linear map $s_0(w) = b_0 + w$ on $\mathbb{C}$. -/
noncomputable def contFracHead (b₀ w : ℂ) : ℂ := b₀ + w
theorem contFracHead_def (b₀ w : ℂ) : contFracHead b₀ w = b₀ + w := rfl
@[simp, grind =] theorem contFracHead_apply (b₀ w : ℂ) : contFracHead b₀ w = b₀ + w := rfl

/-- Step fractional linear map $s_j(w) = a / (b + w)$ on $\mathbb{C}$. -/
noncomputable def contFracStep (a b w : ℂ) : ℂ := a / (b + w)
theorem contFracStep_def (a b w : ℂ) : contFracStep a b w = a / (b + w) := rfl
@[simp, grind =] theorem contFracStep_apply (a b w : ℂ) : contFracStep a b w = a / (b + w) := rfl

/-- Composite fractional linear transformation $S_n = s_0 \circ s_1 \circ \cdots \circ s_n$
for a continued fraction with head $b_0$ and partial pairs `pairs`. -/
noncomputable def contFracTransform (b₀ : ℂ) : List (ℂ × ℂ) → ℂ → ℂ
  | [] => contFracHead b₀
  | (a, b) :: rest => fun w ↦ contFracHead b₀ (a / contFracTransform b rest w)
theorem contFracTransform_def (b₀ : ℂ) (pairs : List (ℂ × ℂ)) (w : ℂ) :
    contFracTransform b₀ pairs w = match pairs with
      | [] => contFracHead b₀ w
      | (a, b) :: rest => contFracHead b₀ (a / contFracTransform b rest w) := by
  cases pairs <;> rfl
@[simp, grind =] theorem contFracTransform_nil (b₀ w : ℂ) :
    contFracTransform b₀ [] w = b₀ + w := rfl
@[simp, grind =] theorem contFracTransform_cons (b₀ a b : ℂ) (rest : List (ℂ × ℂ)) (w : ℂ) :
    contFracTransform b₀ ((a, b) :: rest) w = b₀ + a / contFracTransform b rest w := rfl

/-- Appending a final partial fraction $(a, b)$ composes $S_n$ on the right with $s_{n+1}$. -/
theorem contFracTransform_append_singleton (b₀ a b : ℂ) (pairs : List (ℂ × ℂ)) (w : ℂ) :
    contFracTransform b₀ (pairs ++ [(a, b)]) w =
      contFracTransform b₀ pairs (contFracStep a b w) := by
  induction pairs generalizing b₀ with
  | nil => simp
  | cons p rest ih => rcases p with ⟨a₁, b₁⟩; simp [ih b₁]

/-- Evaluating the composite transformation $S_n$ at $0$ recovers `finGenContFrac b₀ pairs`. -/
theorem contFracTransform_zero_eq_finGenContFrac (b₀ : ℂ) (pairs : List (ℂ × ℂ)) :
    contFracTransform b₀ pairs 0 = finGenContFrac b₀ pairs := by
  induction pairs generalizing b₀ with
  | nil => simp [finGenContFrac_nil]
  | cons p rest ih => rcases p with ⟨a, b⟩; rw [contFracTransform_cons, finGenContFrac_cons, ih b]

/-- Extended-plane step map $w \mapsto a / (b + w)$ on $\hat{\mathbb{C}} =
\mathrm{OnePoint}\,\mathbb{C}$, sending $\infty \mapsto 0$ and $-b \mapsto \infty$. -/
noncomputable def contFracStepExt (a b : ℂ) (p : OnePoint ℂ) : OnePoint ℂ :=
  p.elim ((0 : ℂ) : OnePoint ℂ)
    (fun w ↦ if b + w = 0 then OnePoint.infty else ((a / (b + w) : ℂ) : OnePoint ℂ))
theorem contFracStepExt_def (a b : ℂ) (p : OnePoint ℂ) :
    contFracStepExt a b p = p.elim ((0 : ℂ) : OnePoint ℂ)
      (fun w ↦ if b + w = 0 then OnePoint.infty else ((a / (b + w) : ℂ) : OnePoint ℂ)) := rfl
@[simp, grind =] theorem contFracStepExt_infty (a b : ℂ) :
    contFracStepExt a b OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl
@[simp, grind =] theorem contFracStepExt_coe (a b w : ℂ) :
    contFracStepExt a b (w : OnePoint ℂ) =
      if b + w = 0 then OnePoint.infty else ((a / (b + w) : ℂ) : OnePoint ℂ) := rfl
/-- At the pole $b + w = 0$, the extended step map evaluates to $\infty$. -/
theorem contFracStepExt_coe_of_add_eq_zero {a b w : ℂ} (h : b + w = 0) :
    contFracStepExt a b (w : OnePoint ℂ) = OnePoint.infty := by simp [h]
/-- Away from the pole $b + w = 0$, the extended step map agrees with `contFracStep`. -/
theorem contFracStepExt_coe_of_add_ne_zero {a b w : ℂ} (h : b + w ≠ 0) :
    contFracStepExt a b (w : OnePoint ℂ) = ((contFracStep a b w : ℂ) : OnePoint ℂ) := by simp [h]

/-- A subset $V \subseteq \hat{\mathbb{C}}$ is an extended value set for $\mathbf{K}(a_n \mid 1)$
if $s_n(V) \subseteq V$ for every $n \ge 1$. -/
def IsExtValueSet (a : ℕ → ℂ) (V : Set (OnePoint ℂ)) : Prop :=
  ∀ n ≥ 1, ∀ p ∈ V, contFracStepExt (a n) 1 p ∈ V
theorem isExtValueSet_def (a : ℕ → ℂ) (V : Set (OnePoint ℂ)) :
    IsExtValueSet a V = ∀ n ≥ 1, ∀ p ∈ V, contFracStepExt (a n) 1 p ∈ V := rfl
@[simp, grind =] theorem isExtValueSet_iff (a : ℕ → ℂ) (V : Set (OnePoint ℂ)) :
    IsExtValueSet a V ↔ ∀ n ≥ 1, ∀ p ∈ V, contFracStepExt (a n) 1 p ∈ V := Iff.rfl

/-- A subset $V \subseteq \mathbb{C}$ is a complex value set for $\mathbf{K}(a_n \mid 1)$ if
$-1 \notin V$ and $a_n / (1 + w) \in V$ for all $n \ge 1$ and $w \in V$. -/
def IsValueSet (a : ℕ → ℂ) (V : Set ℂ) : Prop :=
  (-1 : ℂ) ∉ V ∧ ∀ n ≥ 1, ∀ w ∈ V, a n / (1 + w) ∈ V
theorem isValueSet_def (a : ℕ → ℂ) (V : Set ℂ) :
    IsValueSet a V = ((-1 : ℂ) ∉ V ∧ ∀ n ≥ 1, ∀ w ∈ V, a n / (1 + w) ∈ V) := rfl
@[simp, grind =] theorem isValueSet_iff (a : ℕ → ℂ) (V : Set ℂ) :
    IsValueSet a V ↔ (-1 : ℂ) ∉ V ∧ ∀ n ≥ 1, ∀ w ∈ V, a n / (1 + w) ∈ V := Iff.rfl

private lemma add_one_ne_zero_of_neg_one_notMem {V : Set ℂ} (hneg : (-1 : ℂ) ∉ V)
    {w : ℂ} (hw : w ∈ V) : (1 : ℂ) + w ≠ 0 := fun h0 ↦ hneg (by
  have : w = -1 := by linear_combination h0
  exact this ▸ hw)

/-- Bridge between complex value sets $V \subseteq \mathbb{C}$ and extended value sets
$\hat{V} \subseteq \hat{\mathbb{C}}$ when $-1 \notin V$. -/
theorem isValueSet_iff_neg_one_notMem_and_isExtValueSet (a : ℕ → ℂ) (V : Set ℂ) :
    IsValueSet a V ↔
      (-1 : ℂ) ∉ V ∧ IsExtValueSet a ((OnePoint.some : ℂ → OnePoint ℂ) '' V) := by
  constructor
  · rintro ⟨hneg, hstep⟩
    refine ⟨hneg, fun n hn p hp ↦ ?_⟩
    rcases hp with ⟨w, hw, rfl⟩
    rw [contFracStepExt_coe_of_add_ne_zero (add_one_ne_zero_of_neg_one_notMem hneg hw),
      contFracStep_apply]
    exact ⟨a n / (1 + w), hstep n hn w hw, rfl⟩
  · rintro ⟨hneg, hext⟩
    refine ⟨hneg, fun n hn w hw ↦ ?_⟩
    have hmem := hext n hn (w : OnePoint ℂ) ⟨w, hw, rfl⟩
    rw [contFracStepExt_coe_of_add_ne_zero (add_one_ne_zero_of_neg_one_notMem hneg hw),
      contFracStep_apply] at hmem
    rcases hmem with ⟨u, hu, hu_eq⟩
    exact (OnePoint.coe_injective hu_eq) ▸ hu

/-- Extended element set $\{a \in \mathbb{C} : \forall p \in V,\, a / (1 + p) \in V\}$
associated to $V \subseteq \hat{\mathbb{C}}$. -/
def extElementSet (V : Set (OnePoint ℂ)) : Set ℂ :=
  {a : ℂ | ∀ p ∈ V, contFracStepExt a 1 p ∈ V}
theorem extElementSet_def (V : Set (OnePoint ℂ)) :
    extElementSet V = {a : ℂ | ∀ p ∈ V, contFracStepExt a 1 p ∈ V} := rfl
@[simp, grind =] theorem mem_extElementSet_iff {V : Set (OnePoint ℂ)} {a : ℂ} :
    a ∈ extElementSet V ↔ ∀ p ∈ V, contFracStepExt a 1 p ∈ V := Iff.rfl

/-- Element set $\{a \in \mathbb{C} : \forall w \in V,\, 1 + w \neq 0 \wedge a / (1 + w) \in V\}$
associated to $V \subseteq \mathbb{C}$ (excluding $-1 \in V$, where $a / (1 + w) = \infty$ in
$\hat{\mathbb{C}}$). -/
def elementSet (V : Set ℂ) : Set ℂ :=
  {a : ℂ | ∀ w ∈ V, 1 + w ≠ 0 ∧ a / (1 + w) ∈ V}
theorem elementSet_def (V : Set ℂ) :
    elementSet V = {a : ℂ | ∀ w ∈ V, 1 + w ≠ 0 ∧ a / (1 + w) ∈ V} := rfl
@[simp, grind =] theorem mem_elementSet_iff {V : Set ℂ} {a : ℂ} :
    a ∈ elementSet V ↔ ∀ w ∈ V, 1 + w ≠ 0 ∧ a / (1 + w) ∈ V := Iff.rfl

/-- If $-1 \in V$, then no complex number lies in `elementSet V` because $1 + (-1) = 0$. -/
theorem elementSet_eq_empty_of_neg_one_mem {V : Set ℂ} (hneg : (-1 : ℂ) ∈ V) :
    elementSet V = ∅ := by
  ext a
  simp only [mem_elementSet_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨-1, hneg, fun h ↦ h.1 (by norm_num)⟩

/-- Any set $V \subseteq \mathbb{C}$ with a nonempty `elementSet V` necessarily avoids $-1$. -/
theorem neg_one_notMem_of_mem_elementSet {V : Set ℂ} {a : ℂ} (ha : a ∈ elementSet V) :
    (-1 : ℂ) ∉ V := fun hneg ↦ by
  have hmem : a ∈ (∅ : Set ℂ) := elementSet_eq_empty_of_neg_one_mem hneg ▸ ha
  exact hmem

/-- For every subset $V \subseteq \mathbb{C}$, the extended element set of its embedded image in
$\hat{\mathbb{C}}$ coincides with `elementSet V`. -/
theorem extElementSet_image_eq_elementSet (V : Set ℂ) :
    extElementSet ((OnePoint.some : ℂ → OnePoint ℂ) '' V) = elementSet V := by
  ext a
  simp only [mem_extElementSet_iff, mem_elementSet_iff, Set.mem_image]
  constructor
  · intro h w hw
    have hm := h (w : OnePoint ℂ) ⟨w, hw, rfl⟩
    by_cases hne : (1 : ℂ) + w = 0
    · rw [contFracStepExt_coe_of_add_eq_zero hne] at hm
      exact False.elim (OnePoint.infty_notMem_image_coe hm)
    · rw [contFracStepExt_coe_of_add_ne_zero hne, contFracStep_apply] at hm
      rcases hm with ⟨u, hu, hueq⟩
      exact ⟨hne, (OnePoint.coe_injective hueq) ▸ hu⟩
  · rintro h p ⟨w, hw, rfl⟩
    rcases h w hw with ⟨hne, hmem⟩
    rw [contFracStepExt_coe_of_add_ne_zero hne, contFracStep_apply]
    exact ⟨a / (1 + w), hmem, rfl⟩

private example :
    (-1 : ℂ) ∉ elementSet ({-1, 0} : Set ℂ) ∧
      extElementSet ((OnePoint.some : ℂ → OnePoint ℂ) '' ({-1, 0} : Set ℂ)) = ∅ ∧
      ¬ (∀ a ∈ ([-1, -1] : List ℂ), a ∈ elementSet ({-1, 0} : Set ℂ)) := by
  have hmem : (-1 : ℂ) ∈ ({-1, 0} : Set ℂ) := by simp
  have hempty : elementSet ({-1, 0} : Set ℂ) = ∅ := elementSet_eq_empty_of_neg_one_mem hmem
  refine ⟨?_, ?_, ?_⟩
  · rw [hempty]; simp
  · rw [extElementSet_image_eq_elementSet, hempty]
  · intro hall
    have ha := hall (-1) (by simp)
    rw [hempty] at ha
    exact ha

/-- Shifting the head term of a finite generalized continued fraction pulls out additively. -/
theorem finGenContFrac_add_eq {K : Type*} [Field K] (b₀ c : K) (pairs : List (K × K)) :
    finGenContFrac (b₀ + c) pairs = b₀ + finGenContFrac c pairs := by
  cases pairs with
  | nil => simp [finGenContFrac_nil]
  | cons p rest =>
    rcases p with ⟨a, b⟩
    simp [finGenContFrac_cons, add_assoc]

/-- Relation between `finGenContFrac 1 pairs` and `finGenContFrac 0 pairs`. -/
theorem finGenContFrac_one_eq_one_add_zero {K : Type*} [Field K] (pairs : List (K × K)) :
    finGenContFrac (1 : K) pairs = 1 + finGenContFrac (0 : K) pairs := by
  simpa using finGenContFrac_add_eq (1 : K) 0 pairs

/-- Every finite continued fraction $\mathbf{K}(a_j \mid 1)$ with $0 \in V$ and
$a_j \in \mathrm{elementSet}(V)$ evaluates inside $V$ (note that whenever `as` is nonempty,
$a_j \in \mathrm{elementSet}(V)$ guarantees $-1 \notin V$ and $1 + w \neq 0$ at every step). -/
theorem finGenContFrac_zero_mem_of_mem_elementSet {V : Set ℂ} (h0 : (0 : ℂ) ∈ V)
    {as : List ℂ} (has : ∀ a ∈ as, a ∈ elementSet V) :
    finGenContFrac (0 : ℂ) (as.map (·, (1 : ℂ))) ∈ V := by
  induction as with
  | nil => simpa [finGenContFrac_nil] using h0
  | cons a rest ih =>
    have ha : a ∈ elementSet V := has a List.mem_cons_self
    have hrest : finGenContFrac (0 : ℂ) (rest.map (·, (1 : ℂ))) ∈ V :=
      ih fun x hx ↦ has x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, finGenContFrac_cons, zero_add, finGenContFrac_one_eq_one_add_zero]
    exact ((mem_elementSet_iff.mp ha) _ hrest).2

/-- When $0 \in V$ and $-1 \notin V$, every finite continued fraction $\mathbf{K}(a_j \mid 1)$
with $a_j \in \mathrm{elementSet}(V)$ satisfies $1 + \mathbf{K}(a_j \mid 1) \neq 0$. -/
theorem one_add_finGenContFrac_zero_ne_zero_of_mem_elementSet {V : Set ℂ}
    (h0 : (0 : ℂ) ∈ V) (hneg : (-1 : ℂ) ∉ V)
    {as : List ℂ} (has : ∀ a ∈ as, a ∈ elementSet V) :
    1 + finGenContFrac (0 : ℂ) (as.map (·, (1 : ℂ))) ≠ 0 := by
  intro hsum
  have hmem := finGenContFrac_zero_mem_of_mem_elementSet h0 has
  have heq : finGenContFrac (0 : ℂ) (as.map (·, (1 : ℂ))) = -1 := by linear_combination hsum
  exact hneg (heq ▸ hmem)

/-- Equivalence normalization transforming partial pairs $(a_j, b_j)$ starting from head $b_0$
into unit-denominator pairs $(a_j / (b_{j-1} b_j), 1)$. -/
def normContFracPairs {K : Type*} [Field K] (b₀ : K) : List (K × K) → List (K × K)
  | [] => []
  | (a, b) :: rest => (a / (b₀ * b), 1) :: normContFracPairs b rest
theorem normContFracPairs_def {K : Type*} [Field K] (b₀ : K) (pairs : List (K × K)) :
    normContFracPairs b₀ pairs = match pairs with
      | [] => [] | (a, b) :: rest => (a / (b₀ * b), 1) :: normContFracPairs b rest := by
  cases pairs <;> rfl
@[simp, grind =] theorem normContFracPairs_nil {K : Type*} [Field K] (b₀ : K) :
    normContFracPairs b₀ [] = [] := rfl
@[simp, grind =] theorem normContFracPairs_cons {K : Type*} [Field K] (b₀ a b : K)
    (rest : List (K × K)) :
    normContFracPairs b₀ ((a, b) :: rest) = (a / (b₀ * b), 1) :: normContFracPairs b rest := rfl

/-- Equivalence transformation for finite generalized continued fractions: whenever $b_0 \neq 0$
and every $b_j \neq 0$, $b_0 + \mathbf{K}(a_n \mid b_n) = b_0 (1 + \mathbf{K}(c_n \mid 1))$ with
$c_j = a_j / (b_{j-1} b_j)$. -/
theorem finGenContFrac_eq_mul_normContFracPairs {K : Type*} [Field K]
    {b₀ : K} (hb₀ : b₀ ≠ 0) {pairs : List (K × K)} (hb : ∀ p ∈ pairs, p.2 ≠ 0) :
    finGenContFrac b₀ pairs = b₀ * finGenContFrac 1 (normContFracPairs b₀ pairs) := by
  induction pairs generalizing b₀ with
  | nil => simp [finGenContFrac_nil]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hbp : b ≠ 0 := hb (a, b) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2 ≠ 0 := fun q hq ↦ hb q (List.mem_cons_of_mem _ hq)
    rw [finGenContFrac_cons, normContFracPairs_cons, finGenContFrac_cons, ih hbp hrest, mul_add,
      mul_one]
    by_cases hR : finGenContFrac 1 (normContFracPairs b rest) = 0
    · simp [hR]
    · field_simp [hb₀, hbp, hR]

/-- List of Stern ratios $z_{a_1, a_2}, z_{a_2, a_3}, \dots$ extracted from an index sequence. -/
noncomputable def sternRatioList (z : ℂ) : ℕ → List ℕ → List ℂ
  | _, [] => []
  | a, b :: bs => sternRatio z a b :: sternRatioList z b bs
theorem sternRatioList_def (z : ℂ) (a : ℕ) (bs : List ℕ) :
    sternRatioList z a bs = match bs with
      | [] => [] | b :: rest => sternRatio z a b :: sternRatioList z b rest := by
  cases bs <;> rfl
@[simp, grind =] theorem sternRatioList_nil (z : ℂ) (a : ℕ) : sternRatioList z a [] = [] := rfl
@[simp, grind =] theorem sternRatioList_cons (z : ℂ) (a b : ℕ) (bs : List ℕ) :
    sternRatioList z a (b :: bs) = sternRatio z a b :: sternRatioList z b bs := rfl

/-- Normalizing `sternContFracPairs z a bs` produces `(sternRatioList z a bs).map (·, 1)`. -/
theorem normContFracPairs_sternContFracPairs (z : ℂ) (a : ℕ) (bs : List ℕ) :
    normContFracPairs (sternGeom ℂ z a) (sternContFracPairs z a bs) =
      (sternRatioList z a bs).map (·, (1 : ℂ)) := by
  induction bs generalizing a with
  | nil => simp [sternContFracPairs_nil]
  | cons b rest ih =>
    rw [sternContFracPairs_cons, normContFracPairs_cons, sternRatioList_cons, List.map_cons,
      ← sternRatio_apply, ih b]

/-- Every entry of `sternRatioList z a bs` lies in `sternRatioSet z` when `1 ≤ a` and every entry
of `bs` is at least `1`. -/
theorem mem_sternRatioSet_of_mem_sternRatioList {z : ℂ} {a : ℕ} (ha : 1 ≤ a) {bs : List ℕ}
    (hbs : ∀ m ∈ bs, 1 ≤ m) {r : ℂ} (hr : r ∈ sternRatioList z a bs) : r ∈ sternRatioSet z := by
  induction bs generalizing a with
  | nil => simp at hr
  | cons b rest ih =>
    have hb : 1 ≤ b := hbs b List.mem_cons_self
    rw [sternRatioList_cons, List.mem_cons] at hr
    rcases hr with rfl | htail
    · exact mem_sternRatioSet_iff.mpr ⟨a, ha, b, hb, rfl⟩
    · exact ih hb (fun m hm ↦ hbs m (List.mem_cons_of_mem b hm)) htail

private lemma sternGeom_ratFunc_X_eq (K : Type*) [Field K] (m : ℕ) :
    sternGeom (RatFunc K) (algebraMap (Polynomial K) (RatFunc K) X) m =
      algebraMap (Polynomial K) (RatFunc K) (sternGeomPoly K m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sternGeom_succ, sternGeomPoly_succ, map_add, map_pow, ih]

private lemma coeff_zero_sternGeomPoly (K : Type*) [Semiring K] :
    ∀ k : ℕ, (sternGeomPoly K (k + 1)).coeff 0 = 1
  | 0 => by simp
  | k + 1 => by
    rw [sternGeomPoly_succ, coeff_add, coeff_X_pow]
    simp [coeff_zero_sternGeomPoly K k]

private lemma sternGeom_ratFunc_X_ne_zero {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    sternGeom (RatFunc K) (algebraMap (Polynomial K) (RatFunc K) X) m ≠ 0 := by
  rw [sternGeom_ratFunc_X_eq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hpoly : sternGeomPoly K (k + 1) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
    rw [coeff_zero_sternGeomPoly, coeff_zero] at hc
    exact one_ne_zero hc
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hpoly

/-- Function-field example for $[[2, 3, 5]] / [[3, 5]]$ in `RatFunc K`: the Reznick–Schinzel
continued fraction and its normalized unit-denominator form. -/
theorem ratFunc_sternPoly_example (K : Type*) [Field K] :
    let T := algebraMap (Polynomial K) (RatFunc K) X
    algebraMap (Polynomial K) (RatFunc K) (sternPoly K (sternBracket [2, 3, 5])) /
        algebraMap (Polynomial K) (RatFunc K) (sternPoly K (sternBracket [3, 5])) =
      finGenContFrac (sternGeom (RatFunc K) T 2)
        [(T ^ 2, sternGeom (RatFunc K) T 3), (T ^ 3, sternGeom (RatFunc K) T 5)] ∧
    finGenContFrac (sternGeom (RatFunc K) T 2)
        [(T ^ 2, sternGeom (RatFunc K) T 3), (T ^ 3, sternGeom (RatFunc K) T 5)] =
      sternGeom (RatFunc K) T 2 * finGenContFrac 1
        [(T ^ 2 / (sternGeom (RatFunc K) T 2 * sternGeom (RatFunc K) T 3), 1),
         (T ^ 3 / (sternGeom (RatFunc K) T 3 * sternGeom (RatFunc K) T 5), 1)] := by
  intro T
  have hcf := ratFunc_sternPoly_sternBracket_div_eq_finGenContFrac (K := K) (a₁ := 2) (a₂ := 3)
    (as := [5]) (by omega) (by omega) (by simp)
  rw [sternContFracPairs_cons, sternContFracPairs_cons, sternContFracPairs_nil] at hcf
  refine ⟨hcf, ?_⟩
  have h2 : sternGeom (RatFunc K) T 2 ≠ 0 := sternGeom_ratFunc_X_ne_zero (by omega)
  have h3 : sternGeom (RatFunc K) T 3 ≠ 0 := sternGeom_ratFunc_X_ne_zero (by omega)
  have h5 : sternGeom (RatFunc K) T 5 ≠ 0 := sternGeom_ratFunc_X_ne_zero (by omega)
  have heq := finGenContFrac_eq_mul_normContFracPairs h2
    (pairs := [(T ^ 2, sternGeom (RatFunc K) T 3), (T ^ 3, sternGeom (RatFunc K) T 5)]) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption)
  simpa [normContFracPairs_cons, normContFracPairs_nil] using heq

/-- Pointwise complex example for $[[2, 3, 5]] / [[3, 5]]$ when the relevant geometric sums and
$S_{[[3, 5]]}(z)$ are nonzero. -/
theorem eval_sternPoly_example_complex {z : ℂ} (hz2 : sternGeom ℂ z 2 ≠ 0)
    (hz3 : sternGeom ℂ z 3 ≠ 0) (hz5 : sternGeom ℂ z 5 ≠ 0)
    (hden : eval z (sternPoly ℂ (sternBracket [3, 5])) ≠ 0) :
    eval z (sternPoly ℂ (sternBracket [2, 3, 5])) /
        eval z (sternPoly ℂ (sternBracket [3, 5])) =
      finGenContFrac (sternGeom ℂ z 2)
        [(z ^ 2, sternGeom ℂ z 3), (z ^ 3, sternGeom ℂ z 5)] ∧
    finGenContFrac (sternGeom ℂ z 2)
        [(z ^ 2, sternGeom ℂ z 3), (z ^ 3, sternGeom ℂ z 5)] =
      sternGeom ℂ z 2 * finGenContFrac 1
        [(sternRatio z 2 3, 1), (sternRatio z 3 5, 1)] := by
  have hdrop : ∀ k ≤ ([5] : List ℕ).length,
      eval z (sternPoly ℂ (sternBracket ([3, 5].drop k))) ≠ 0 := by
    intro k hk
    rcases k with _ | _ | k
    · simpa using hden
    · rw [List.drop_succ_cons, List.drop_zero, sternBracket_singleton,
        eval_sternPoly_two_pow_sub_one]
      exact hz5
    · simp at hk
  have hcf := eval_sternPoly_sternBracket_div_eq_finGenContFrac z (a₁ := 2) (a₂ := 3) (as := [5])
    (by omega) (by omega) (by simp) hdrop
  rw [sternContFracPairs_cons, sternContFracPairs_cons, sternContFracPairs_nil] at hcf
  refine ⟨hcf, ?_⟩
  have heq := finGenContFrac_eq_mul_normContFracPairs hz2 (pairs := [(z ^ 2, sternGeom ℂ z 3),
    (z ^ 3, sternGeom ℂ z 5)]) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption)
  simpa [normContFracPairs_cons, normContFracPairs_nil, sternRatio_apply] using heq

end ContinuedFractionSets

/-! ### 2. The Parabola Theorem -/

section ParabolaTheorem

private lemma exp_neg_real_mul_I_re (α : ℝ) :
    (Complex.exp (-(α : ℂ) * Complex.I)).re = Real.cos α := by
  rw [show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_neg_two_real_mul_I_re (α : ℝ) :
    (Complex.exp (-(2 * α : ℂ) * Complex.I)).re = Real.cos (2 * α) := by
  rw [show -(2 * (α : ℂ)) * Complex.I = ((-(2 * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma cos_pos_of_abs_lt_pi_div_two {α : ℝ} (hα : |α| < Real.pi / 2) :
    0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp hα)

/-- Half-plane parametrization $V_\alpha = -\frac{1}{2} + e^{i\alpha} \overline{\mathbb{H}}$ for
$\overline{\mathbb{H}} = \{u \in \mathbb{C} : \mathrm{Re}(u) \ge 0\}$. -/
theorem parabolaValueSet_eq_halfPlane (α : ℝ) :
    parabolaValueSet α =
      (fun u : ℂ ↦ -(1 / 2 : ℂ) + Complex.exp ((α : ℂ) * Complex.I) * u) ''
        {u : ℂ | 0 ≤ u.re} := by
  ext w
  rw [mem_parabolaValueSet_iff, Set.mem_image]
  constructor
  · intro hw
    refine ⟨(w + 1 / 2) * Complex.exp (-(α : ℂ) * Complex.I), ?_, ?_⟩
    · change 0 ≤ ((w + 1 / 2) * Complex.exp (-(α : ℂ) * Complex.I)).re
      rw [add_mul, Complex.add_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul, exp_neg_real_mul_I_re]
      linarith
    · calc
        -(1 / 2 : ℂ) + Complex.exp ((α : ℂ) * Complex.I) *
            ((w + 1 / 2) * Complex.exp (-(α : ℂ) * Complex.I)) =
            -(1 / 2 : ℂ) + (w + 1 / 2) * (Complex.exp ((α : ℂ) * Complex.I) *
              Complex.exp (-(α : ℂ) * Complex.I)) := by ring
        _ = w := by
          rw [← Complex.exp_add, show ((α : ℂ) * Complex.I) + (-(α : ℂ) * Complex.I) = 0 by ring,
            Complex.exp_zero, mul_one]; ring
  · rintro ⟨u, hu, rfl⟩
    change 0 ≤ u.re at hu
    rw [add_mul, mul_assoc, mul_comm u _, ← mul_assoc, ← Complex.exp_add,
      show ((α : ℂ) * Complex.I) + (-(α : ℂ) * Complex.I) = 0 by ring, Complex.exp_zero, one_mul,
      Complex.add_re, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, exp_neg_real_mul_I_re]
    linarith

/-- For $|\alpha| < \pi/2$, every real number $x \ge -1/2$ lies in $V_\alpha$. -/
theorem ofReal_mem_parabolaValueSet {α : ℝ} (hα : |α| < Real.pi / 2) {x : ℝ}
    (hx : -(1 / 2 : ℝ) ≤ x) : (x : ℂ) ∈ parabolaValueSet α := by
  rw [mem_parabolaValueSet_iff, Complex.re_ofReal_mul, exp_neg_real_mul_I_re]
  have hcos : 0 < Real.cos α := cos_pos_of_abs_lt_pi_div_two hα
  nlinarith

/-- For $|\alpha| < \pi/2$, $0 \in V_\alpha$. -/
theorem zero_mem_parabolaValueSet {α : ℝ} (hα : |α| < Real.pi / 2) :
    (0 : ℂ) ∈ parabolaValueSet α := by
  simpa using ofReal_mem_parabolaValueSet hα (by norm_num : -(1 / 2 : ℝ) ≤ 0)

/-- For $|\alpha| < \pi/2$, $-1 \notin V_\alpha$. -/
theorem neg_one_notMem_parabolaValueSet {α : ℝ} (hα : |α| < Real.pi / 2) :
    (-1 : ℂ) ∉ parabolaValueSet α := by
  rw [mem_parabolaValueSet_iff]
  have hcos : 0 < Real.cos α := cos_pos_of_abs_lt_pi_div_two hα
  have hre : ((-1 : ℂ) * Complex.exp (-(α : ℂ) * Complex.I)).re = -Real.cos α := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, exp_neg_real_mul_I_re]
    ring
  rw [hre]
  linarith

/-- The value set $V_\alpha$ is convex over $\mathbb{R}$. -/
theorem convex_parabolaValueSet (α : ℝ) : Convex ℝ (parabolaValueSet α) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [mem_parabolaValueSet_iff] at hx hy ⊢
  rw [Complex.real_smul, Complex.real_smul, add_mul, mul_assoc, mul_assoc, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hcomb : a * (-(1 / 2) * Real.cos α) + b * (-(1 / 2) * Real.cos α) =
      -(1 / 2) * Real.cos α := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- For every $\alpha \in \mathbb{R}$, $0 \in E_\alpha$. -/
theorem zero_mem_parabolaElementSet (α : ℝ) : (0 : ℂ) ∈ parabolaElementSet α := by
  rw [mem_parabolaElementSet_iff, norm_zero, zero_mul, Complex.zero_re, sub_zero]; positivity

/-- For every $\alpha \in \mathbb{R}$, $-1/4 \in E_\alpha$. -/
theorem neg_one_fourth_mem_parabolaElementSet (α : ℝ) :
    (-(1 / 4 : ℂ)) ∈ parabolaElementSet α := by
  rw [mem_parabolaElementSet_iff, show -(1 / 4 : ℂ) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs, Complex.re_ofReal_mul, exp_neg_two_real_mul_I_re,
    Real.cos_two_mul]
  norm_num; linarith

/-- The parabola element set $E_\alpha$ is convex over $\mathbb{R}$. -/
theorem convex_parabolaElementSet (α : ℝ) : Convex ℝ (parabolaElementSet α) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  rw [mem_parabolaElementSet_iff] at hx hy ⊢
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hre : ((a • x + b • y) * Complex.exp (-(2 * α : ℂ) * Complex.I)).re =
      a * (x * Complex.exp (-(2 * α : ℂ) * Complex.I)).re +
        b * (y * Complex.exp (-(2 * α : ℂ) * Complex.I)).re := by
    rw [Complex.real_smul, Complex.real_smul, add_mul, mul_assoc, mul_assoc, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hcomb : a * (1 / 2 * Real.cos α ^ 2) + b * (1 / 2 * Real.cos α ^ 2) =
      1 / 2 * Real.cos α ^ 2 := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private lemma div_one_add_mul_exp_re {α : ℝ} {a w : ℂ}
    (hz_ne : (1 + w) * Complex.exp (-(α : ℂ) * Complex.I) ≠ 0) :
    ((a / (1 + w)) * Complex.exp (-(α : ℂ) * Complex.I)).re =
      ((a * Complex.exp (-(2 * α : ℂ) * Complex.I)).re *
          ((1 + w) * Complex.exp (-(α : ℂ) * Complex.I)).re +
        (a * Complex.exp (-(2 * α : ℂ) * Complex.I)).im *
          ((1 + w) * Complex.exp (-(α : ℂ) * Complex.I)).im) /
        (((1 + w) * Complex.exp (-(α : ℂ) * Complex.I)).re ^ 2 +
          ((1 + w) * Complex.exp (-(α : ℂ) * Complex.I)).im ^ 2) := by
  set e₁ := Complex.exp (-(α : ℂ) * Complex.I)
  set e₂ := Complex.exp (-(2 * α : ℂ) * Complex.I)
  set z := (1 + w) * e₁
  set b := a * e₂
  have he₁_ne : e₁ ≠ 0 := Complex.exp_ne_zero _
  have he₁_sq : e₁ * e₁ = e₂ := by
    change Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) =
      Complex.exp (-(2 * α : ℂ) * Complex.I)
    rw [← Complex.exp_add]
    congr 1
    ring
  have hw_ne : 1 + w ≠ 0 := fun hw0 ↦ hz_ne (by change (1 + w) * e₁ = 0; rw [hw0, zero_mul])
  have hratio_eq : (a / (1 + w)) * e₁ = b / z := by
    calc
      (a / (1 + w)) * e₁ = (a * (e₁ * e₁)) / ((1 + w) * e₁) := by field_simp [hw_ne, he₁_ne]
      _ = b / z := by rw [he₁_sq]
  have hns_val : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
  rw [hratio_eq, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im, hns_val]
  ring

/-- The Parabola Theorem: for $|\alpha| < \pi/2$, $E_\alpha$ equals the element set
$\{a \in \mathbb{C} : a / (1 + V_\alpha) \subseteq V_\alpha\}$ corresponding to $V_\alpha$. -/
theorem parabolaElementSet_eq_elementSet {α : ℝ} (hα : |α| < Real.pi / 2) :
    parabolaElementSet α = elementSet (parabolaValueSet α) := by
  have hc_cos : 0 < Real.cos α := cos_pos_of_abs_lt_pi_div_two hα
  let c : ℝ := 1 / 2 * Real.cos α
  have hc : 0 < c := by dsimp [c]; positivity
  let e₁ : ℂ := Complex.exp (-(α : ℂ) * Complex.I)
  let e₂ : ℂ := Complex.exp (-(2 * α : ℂ) * Complex.I)
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]
    rw [show -(2 * (α : ℂ)) * Complex.I = ((-(2 * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have he₁_re : e₁.re = 2 * c := by
    dsimp [e₁, c]
    rw [exp_neg_real_mul_I_re]
    ring
  have hneg_c : -(1 / 2 : ℝ) * Real.cos α = -c := by dsimp [c]; ring
  ext a
  rw [mem_parabolaElementSet_iff, mem_elementSet_iff]
  let b : ℂ := a * e₂
  let p : ℝ := b.re
  let q : ℝ := b.im
  have hbnorm : ‖b‖ = ‖a‖ := by rw [norm_mul, he₂_norm, mul_one]
  have hb_sq : p ^ 2 + q ^ 2 = ‖a‖ ^ 2 := by
    have hns : Complex.normSq b = ‖b‖ ^ 2 := Complex.normSq_eq_norm_sq b
    rw [Complex.normSq_apply, ← sq, ← sq, hbnorm] at hns
    exact hns
  have hcos_sq : 1 / 2 * Real.cos α ^ 2 = 2 * c ^ 2 := by dsimp [c]; ring
  have h_quad_equiv :
      (∀ w ∈ parabolaValueSet α, 1 + w ≠ 0 ∧ a / (1 + w) ∈ parabolaValueSet α) ↔
        ∀ u ≥ c, ∀ y : ℝ, 0 ≤ c * u ^ 2 + p * u + c * y ^ 2 + q * y := by
    constructor
    · intro ha u hu y
      let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
      let w : ℂ := z * Complex.exp ((α : ℂ) * Complex.I) - 1
      have hz_eq : (1 + w) * e₁ = z := by
        dsimp [w, e₁]
        rw [add_sub_cancel, mul_assoc, ← Complex.exp_add]
        have hexp : ((α : ℂ) * Complex.I) + (-(α : ℂ) * Complex.I) = 0 := by ring
        rw [hexp, Complex.exp_zero, mul_one]
      have hz_re : z.re = u := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hw_mem : w ∈ parabolaValueSet α := by
        rw [mem_parabolaValueSet_iff, hneg_c]
        have hre1 : ((1 + w) * e₁).re = 2 * c + (w * e₁).re := by
          rw [add_mul, one_mul, Complex.add_re, he₁_re]
        rw [hz_eq, hz_re] at hre1
        linarith
      have hdiv_mem := (ha w hw_mem).2
      rw [mem_parabolaValueSet_iff, hneg_c] at hdiv_mem
      have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0, Complex.zero_re] at hz_re; linarith
      have hdiv_re := div_one_add_mul_exp_re (α := α) (a := a) (w := w)
        (by change (1 + w) * e₁ ≠ 0; rw [hz_eq]; exact hz_ne)
      change ((a / (1 + w)) * e₁).re = (p * ((1 + w) * e₁).re + q * ((1 + w) * e₁).im) /
        (((1 + w) * e₁).re ^ 2 + ((1 + w) * e₁).im ^ 2) at hdiv_re
      rw [hz_eq, hz_re, hz_im] at hdiv_re
      have hns_pos : 0 < u ^ 2 + y ^ 2 := by
        have := Complex.normSq_pos.mpr hz_ne
        rw [Complex.normSq_apply, hz_re, hz_im] at this
        linarith
      change -c ≤ ((a / (1 + w)) * e₁).re at hdiv_mem
      rw [hdiv_re, le_div_iff₀ hns_pos] at hdiv_mem
      linarith
    · intro hquad w hw
      rw [mem_parabolaValueSet_iff, hneg_c] at hw ⊢
      let z : ℂ := (1 + w) * e₁
      let u : ℝ := z.re
      let y : ℝ := z.im
      have hu : c ≤ u := by
        have hre1 : z.re = 2 * c + (w * e₁).re := by
          dsimp [z]
          rw [add_mul, one_mul, Complex.add_re, he₁_re]
        linarith
      have hz_ne : z ≠ 0 := fun hz0 ↦ by
        have : z.re = 0 := by rw [hz0, Complex.zero_re]
        linarith
      have hw_ne : 1 + w ≠ 0 := fun h0 ↦ hz_ne (by dsimp [z]; rw [h0, zero_mul])
      refine ⟨hw_ne, ?_⟩
      have hdiv_re := div_one_add_mul_exp_re (α := α) (a := a) (w := w) hz_ne
      have hns_pos : 0 < u ^ 2 + y ^ 2 := by
        have := Complex.normSq_pos.mpr hz_ne
        rw [Complex.normSq_apply] at this
        change u * u + y * y > 0 at this
        linarith
      have hq_nonneg := hquad u hu y
      change -c ≤ ((a / (1 + w)) * e₁).re
      change ((a / (1 + w)) * e₁).re = (p * u + q * y) / (u ^ 2 + y ^ 2) at hdiv_re
      rw [hdiv_re, le_div_iff₀ hns_pos]
      linarith
  rw [h_quad_equiv, hcos_sq]
  change ‖a‖ - p ≤ 2 * c ^ 2 ↔ ∀ u ≥ c, ∀ y : ℝ, 0 ≤ c * u ^ 2 + p * u + c * y ^ 2 + q * y
  constructor
  · intro ha u hu y
    have hnorm_le : ‖a‖ ≤ p + 2 * c ^ 2 := by linarith
    have hp_nonneg : 0 ≤ p + 2 * c ^ 2 := (norm_nonneg a).trans hnorm_le
    have hsq : ‖a‖ ^ 2 ≤ (p + 2 * c ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg a) hnorm_le 2
    rw [← hb_sq] at hsq
    have hdisc : 0 ≤ p * c + c ^ 3 - q ^ 2 / (4 * c) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 4 * c)]; nlinarith
    set d : ℝ := u - c
    have hid : c * u ^ 2 + p * u + c * y ^ 2 + q * y =
        (p * c + c ^ 3 - q ^ 2 / (4 * c)) + d * (p + 2 * c ^ 2) +
          c * d ^ 2 + c * (y + q / (2 * c)) ^ 2 := by
      dsimp [d]; field_simp [hc.ne']; ring
    rw [hid]
    have h1 : 0 ≤ d * (p + 2 * c ^ 2) := mul_nonneg (sub_nonneg.mpr hu) hp_nonneg
    have h2 : 0 ≤ c * d ^ 2 := mul_nonneg hc.le (sq_nonneg d)
    have h3 : 0 ≤ c * (y + q / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  · intro hquad
    have htest := hquad c le_rfl (-q / (2 * c))
    have h4c : 0 < 4 * c := by positivity
    have hsimp : c * c ^ 2 + p * c + c * (-q / (2 * c)) ^ 2 + q * (-q / (2 * c)) =
        (4 * c ^ 4 + 4 * c ^ 2 * p - q ^ 2) / (4 * c) := by
      field_simp [hc.ne']; ring
    rw [hsimp, div_nonneg_iff] at htest
    have hnum : 0 ≤ 4 * c ^ 4 + 4 * c ^ 2 * p - q ^ 2 :=
      htest.elim And.left fun ⟨_, h2⟩ ↦ by linarith
    have hp_pos : 0 < p + 2 * c ^ 2 := by
      have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
      have h4c2 : 0 < 4 * c ^ 2 := by positivity
      have hc2p : 0 ≤ c ^ 2 + p := by nlinarith
      nlinarith [sq_pos_of_pos hc]
    have hsq : ‖a‖ ^ 2 ≤ (p + 2 * c ^ 2) ^ 2 := by rw [← hb_sq]; linarith
    have hle : ‖a‖ ≤ p + 2 * c ^ 2 := by nlinarith [norm_nonneg a, hp_pos]
    linarith

/-- Extended-plane Parabola Theorem: for $|\alpha| < \pi/2$, $E_\alpha$ equals the extended
element set of $(V_\alpha) \subseteq \hat{\mathbb{C}}$. -/
theorem parabolaElementSet_eq_extElementSet {α : ℝ} (hα : |α| < Real.pi / 2) :
    parabolaElementSet α =
      extElementSet ((OnePoint.some : ℂ → OnePoint ℂ) '' parabolaValueSet α) := by
  rw [parabolaElementSet_eq_elementSet hα, extElementSet_image_eq_elementSet]

end ParabolaTheorem

/-! ### 3. Explicit `sternParabola` ($E_{\pi/12}$), Theorem 5 Counterexample, and Criteria -/

section SternParabolaCriterion

/-- Exact value $\cos^2(\pi / 12) = (2 + \sqrt{3}) / 4$. -/
theorem cos_pi_div_twelve_sq : Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
  have h2 := Real.cos_two_mul (Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h2
  linarith

/-- Characterization of $E = E_{\pi/12}$ via $|a| - \mathrm{Re}(a e^{-\pi i / 6}) \le
\frac{2 + \sqrt{3}}{8}$. -/
theorem mem_sternParabola_iff_re {a : ℂ} :
    a ∈ sternParabola ↔
      ‖a‖ - (a * Complex.exp (-(Real.pi / 6 : ℂ) * Complex.I)).re ≤ (2 + Real.sqrt 3) / 8 := by
  rw [mem_sternParabola_iff, mem_parabolaElementSet_iff, cos_pi_div_twelve_sq,
    show -(2 * (Real.pi / 12 : ℝ) : ℂ) * Complex.I = -(Real.pi / 6 : ℂ) * Complex.I by
      push_cast; ring,
    show (1 / 2 : ℝ) * ((2 + Real.sqrt 3) / 4) = (2 + Real.sqrt 3) / 8 by ring]

private lemma exp_neg_pi_div_six_mul_I :
    Complex.exp (-(Real.pi / 6 : ℂ) * Complex.I) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show -(Real.pi / 6 : ℂ) * Complex.I = ((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_six,
    ← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_six]
  push_cast; ring

/-- Characterization of $E = E_{\pi/12}$ via $|a| \le \frac{\sqrt{3}}{2}\mathrm{Re}(a) +
\frac{1}{2}\mathrm{Im}(a) + \frac{2 + \sqrt{3}}{8}$. -/
theorem mem_sternParabola_iff_norm_le {a : ℂ} :
    a ∈ sternParabola ↔
      ‖a‖ ≤ Real.sqrt 3 / 2 * a.re + 1 / 2 * a.im + (2 + Real.sqrt 3) / 8 := by
  rw [mem_sternParabola_iff_re, exp_neg_pi_div_six_mul_I]
  have hre : (a * (((Real.sqrt 3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I)).re =
      Real.sqrt 3 / 2 * a.re + 1 / 2 * a.im := by
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
  rw [hre]; constructor <;> intro h <;> linarith

/-- Explicit $(x, y)$-coordinate characterization of $E = E_{\pi/12}$:
$\sqrt{x^2 + y^2} \le \frac{\sqrt{3}}{2} x + \frac{1}{2} y + \frac{2 + \sqrt{3}}{8}$. -/
theorem mem_sternParabola_iff_re_im {a : ℂ} :
    a ∈ sternParabola ↔
      Real.sqrt (a.re ^ 2 + a.im ^ 2) ≤
        Real.sqrt 3 / 2 * a.re + 1 / 2 * a.im + (2 + Real.sqrt 3) / 8 := by
  rw [mem_sternParabola_iff_norm_le, Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]

/-- The Stern parabola $E = E_{\pi/12}$ is convex over $\mathbb{R}$. -/
theorem convex_sternParabola : Convex ℝ sternParabola := by
  rw [sternParabola_def]
  exact convex_parabolaElementSet (Real.pi / 12)

/-- $E = E_{\pi/12}$ is the element set corresponding to $V_{\pi/12}$. -/
theorem sternParabola_eq_elementSet :
    sternParabola = elementSet (parabolaValueSet (Real.pi / 12)) := by
  rw [sternParabola_def]
  exact parabolaElementSet_eq_elementSet (by
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos])

/-- At $z = 0$, every finite geometric sum $(0)_a = 1$ ($a \ge 1$) is nonzero and every Stern
ratio $0_{a,b} = 0$ lies in $E$, while $S_2(0) = 0$. -/
theorem sternRatio_zero_mem_sternParabola_and_eval_two_eq_zero :
    (∀ a ≥ 1, sternGeom ℂ 0 a = 1) ∧
    (∀ a ≥ 1, ∀ b ≥ 1, sternRatio 0 a b ∈ sternParabola) ∧
    eval (0 : ℂ) (sternPoly ℂ 2) = 0 := by
  refine ⟨fun a ha ↦ sternGeom_zero_left (by omega), fun a ha b hb ↦ ?_,
    eval_zero_sternPoly_of_even even_two⟩
  rw [sternRatio_apply, zero_pow (by omega), zero_div, sternParabola_def]
  exact zero_mem_parabolaElementSet (Real.pi / 12)

private lemma sternContFracPairs_den_ne_zero {z : ℂ} (hgeom : ∀ a ≥ 1, sternGeom ℂ z a ≠ 0) :
    ∀ (a₁ : ℕ) (bs : List ℕ), (∀ m ∈ bs, 1 ≤ m) →
      ∀ p ∈ sternContFracPairs z a₁ bs, p.2 ≠ 0 := by
  intro a₁ bs hbs p hp
  induction bs generalizing a₁ with
  | nil => simp [sternContFracPairs_nil] at hp
  | cons a₂ tail ih =>
    have ha₂ : 1 ≤ a₂ := hbs a₂ List.mem_cons_self
    rw [sternContFracPairs_cons, List.mem_cons] at hp
    rcases hp with rfl | htail_p
    · exact hgeom a₂ ha₂
    · exact ih a₂ (fun m hm ↦ hbs m (List.mem_cons_of_mem a₂ hm)) htail_p

private lemma eval_sternPoly_sternBracket_ne_zero_aux {α : ℝ} (hα : |α| < Real.pi / 2)
    {z : ℂ} (hgeom : ∀ a ≥ 1, sternGeom ℂ z a ≠ 0)
    (hratio : ∀ a ≥ 1, ∀ b ≥ 1, sternRatio z a b ∈ parabolaElementSet α) :
    ∀ bs : List ℕ, (∀ m ∈ bs, 1 ≤ m) → eval z (sternPoly ℂ (sternBracket bs)) ≠ 0 := by
  intro bs
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    intro hbs
    rcases bs with _ | ⟨a₁, rest⟩
    · simp [sternBracket_nil]
    · rcases rest with _ | ⟨a₂, tail⟩
      · have ha₁ : 1 ≤ a₁ := hbs a₁ List.mem_cons_self
        rw [sternBracket_singleton, eval_sternPoly_two_pow_sub_one]
        exact hgeom a₁ ha₁
      · have ha₁ : 1 ≤ a₁ := hbs a₁ List.mem_cons_self
        have ha₂ : 1 ≤ a₂ := hbs a₂ (List.mem_cons_of_mem a₁ List.mem_cons_self)
        have htail : ∀ m ∈ tail, 1 ≤ m :=
          fun m hm ↦ hbs m (List.mem_cons_of_mem a₁ (List.mem_cons_of_mem a₂ hm))
        have hdrop : ∀ k ≤ tail.length,
            eval z (sternPoly ℂ (sternBracket ((a₂ :: tail).drop k))) ≠ 0 := by
          intro k _
          have hlt : ((a₂ :: tail).drop k).length < n := by
            rw [← hlen, List.length_cons, List.length_drop, List.length_cons]
            omega
          have hmem : ∀ m ∈ (a₂ :: tail).drop k, 1 ≤ m := by
            intro m hm
            exact hbs m (List.mem_cons_of_mem a₁ (List.mem_of_mem_drop hm))
          exact ih _ hlt _ rfl hmem
        have hcf := eval_sternPoly_sternBracket_div_eq_finGenContFrac z ha₁ ha₂ htail hdrop
        have hb_ne := sternContFracPairs_den_ne_zero hgeom a₁ (a₂ :: tail)
          (fun m hm ↦ hbs m (List.mem_cons_of_mem a₁ hm))
        have heq := finGenContFrac_eq_mul_normContFracPairs (hgeom a₁ ha₁) hb_ne
        rw [normContFracPairs_sternContFracPairs] at heq
        have h0V : (0 : ℂ) ∈ parabolaValueSet α := zero_mem_parabolaValueSet hα
        have hnegV : (-1 : ℂ) ∉ parabolaValueSet α := neg_one_notMem_parabolaValueSet hα
        have hlist : ∀ r ∈ sternRatioList z a₁ (a₂ :: tail),
            r ∈ elementSet (parabolaValueSet α) := by
          intro r hr
          have hset := mem_sternRatioSet_of_mem_sternRatioList ha₁
            (fun m hm ↦ hbs m (List.mem_cons_of_mem a₁ hm)) hr
          rcases mem_sternRatioSet_iff.mp hset with ⟨u, hu, v, hv, rfl⟩
          rw [← parabolaElementSet_eq_elementSet hα]
          exact hratio u hu v hv
        have h1ne : finGenContFrac (1 : ℂ) ((sternRatioList z a₁ (a₂ :: tail)).map (·, (1 : ℂ))) ≠
            0 := by
          rw [finGenContFrac_one_eq_one_add_zero]
          exact one_add_finGenContFrac_zero_ne_zero_of_mem_elementSet h0V hnegV hlist
        have hquot_ne : eval z (sternPoly ℂ (sternBracket (a₁ :: a₂ :: tail))) /
            eval z (sternPoly ℂ (sternBracket (a₂ :: tail))) ≠ 0 := by
          rw [hcf, heq]
          exact mul_ne_zero (hgeom a₁ ha₁) h1ne
        intro hnum0
        rw [hnum0, zero_div] at hquot_ne
        exact hquot_ne rfl

/-- Nonvanishing criterion for any $|\alpha| < \pi/2$: if every $(z)_a \neq 0$ and every
ratio $z_{a,b}$ ($a, b \ge 1$) lies in $E_\alpha$, then $z \notin \mathcal{S}$. -/
theorem not_mem_oddRootSet_of_sternRatio_mem_parabolaElementSet {α : ℝ}
    (hα : |α| < Real.pi / 2) {z : ℂ} (hgeom : ∀ a ≥ 1, sternGeom ℂ z a ≠ 0)
    (hratio : ∀ a ≥ 1, ∀ b ≥ 1, sternRatio z a b ∈ parabolaElementSet α) :
    z ∉ oddRootSet := by
  intro hz
  rcases mem_oddRootSet_iff.mp hz with ⟨n, hn, heval⟩
  obtain ⟨as, has, rfl⟩ := exists_sternBracket_of_odd hn
  exact eval_sternPoly_sternBracket_ne_zero_aux hα hgeom hratio as has heval

/-- Nonvanishing criterion specialized to $E = E_{\pi/12}$: if every $(z)_a \neq 0$ and every ratio
$z_{a,b} \in E$ ($a, b \ge 1$), then $z \notin \mathcal{S}$. -/
theorem not_mem_oddRootSet_of_sternRatio_mem_sternParabola {z : ℂ}
    (hgeom : ∀ a ≥ 1, sternGeom ℂ z a ≠ 0)
    (hratio : ∀ a ≥ 1, ∀ b ≥ 1, sternRatio z a b ∈ sternParabola) :
    z ∉ oddRootSet :=
  not_mem_oddRootSet_of_sternRatio_mem_parabolaElementSet
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
    hgeom (fun a ha b hb ↦ mem_sternParabola_iff.mp (hratio a ha b hb))

/-- Nonvanishing of all Stern polynomials: if $z \neq 0$, $(z)_a \neq 0$ for all $a \ge 1$, and
$z_{a,b} \in E$ for all $a, b \ge 1$, then $S_n(z) \neq 0$ for every $n \neq 0$. -/
theorem eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola {z : ℂ} (hz : z ≠ 0)
    (hgeom : ∀ a ≥ 1, sternGeom ℂ z a ≠ 0)
    (hratio : ∀ a ≥ 1, ∀ b ≥ 1, sternRatio z a b ∈ sternParabola)
    {n : ℕ} (hn : n ≠ 0) : eval z (sternPoly ℂ n) ≠ 0 := by
  intro heval
  rcases mem_oddRootSet_or_eq_zero_of_eval_eq_zero hn heval with hodd | ⟨_, hz0⟩
  · exact not_mem_oddRootSet_of_sternRatio_mem_sternParabola hgeom hratio hodd
  · exact hz hz0

/-- Extended-plane Stern ratio $z_{a,b} = z^a / ((z)_a (z)_b) \in \hat{\mathbb{C}}$, taking the
value $\infty$ when $(z)_a (z)_b = 0$. -/
noncomputable def sternRatioExt (z : ℂ) (a b : ℕ) : OnePoint ℂ :=
  if sternGeom ℂ z a * sternGeom ℂ z b = 0 then OnePoint.infty
  else ((sternRatio z a b : ℂ) : OnePoint ℂ)
theorem sternRatioExt_def (z : ℂ) (a b : ℕ) :
    sternRatioExt z a b =
      if sternGeom ℂ z a * sternGeom ℂ z b = 0 then OnePoint.infty
      else ((sternRatio z a b : ℂ) : OnePoint ℂ) := rfl
/-- When $(z)_a (z)_b = 0$, the extended Stern ratio `sternRatioExt z a b` equals $\infty$. -/
theorem sternRatioExt_of_mul_eq_zero {z : ℂ} {a b : ℕ}
    (h : sternGeom ℂ z a * sternGeom ℂ z b = 0) :
    sternRatioExt z a b = OnePoint.infty := by simp [sternRatioExt_def, h]
/-- When $(z)_a (z)_b \neq 0$, `sternRatioExt z a b` agrees with the complex ratio `sternRatio`. -/
theorem sternRatioExt_of_mul_ne_zero {z : ℂ} {a b : ℕ}
    (h : sternGeom ℂ z a * sternGeom ℂ z b ≠ 0) :
    sternRatioExt z a b = ((sternRatio z a b : ℂ) : OnePoint ℂ) := by simp [sternRatioExt_def, h]

/-- Extended-plane nonvanishing criterion: if $z \neq 0$ and every extended ratio
`sternRatioExt z a b` ($a, b \ge 1$) lies in the finite image of $E$ in $\hat{\mathbb{C}}$, then
$S_n(z) \neq 0$ for every $n \neq 0$. -/
theorem eval_sternPoly_ne_zero_of_sternRatioExt_mem_sternParabola {z : ℂ} (hz : z ≠ 0)
    (hratio : ∀ a ≥ 1, ∀ b ≥ 1,
      sternRatioExt z a b ∈ (OnePoint.some : ℂ → OnePoint ℂ) '' sternParabola)
    {n : ℕ} (hn : n ≠ 0) : eval z (sternPoly ℂ n) ≠ 0 := by
  have hgeom : ∀ a ≥ 1, sternGeom ℂ z a ≠ 0 := by
    intro a ha h0
    have hm := hratio a ha a ha
    rw [sternRatioExt_of_mul_eq_zero (by rw [h0, zero_mul])] at hm
    exact OnePoint.infty_notMem_image_coe hm
  have hratio_c : ∀ a ≥ 1, ∀ b ≥ 1, sternRatio z a b ∈ sternParabola := by
    intro a ha b hb
    have hmul : sternGeom ℂ z a * sternGeom ℂ z b ≠ 0 := mul_ne_zero (hgeom a ha) (hgeom b hb)
    have hm := hratio a ha b hb
    rw [sternRatioExt_of_mul_ne_zero hmul] at hm
    rcases hm with ⟨w, hw, hweq⟩
    exact (OnePoint.coe_injective hweq) ▸ hw
  exact eval_sternPoly_ne_zero_of_sternRatio_mem_sternParabola hz hgeom hratio_c hn

end SternParabolaCriterion

end Papers.arxiv_2511_03847
