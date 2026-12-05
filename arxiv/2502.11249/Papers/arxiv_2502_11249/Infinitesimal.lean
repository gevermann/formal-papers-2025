module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, "Hadamard's lemma in
   separable Hilbert spaces", arXiv:2502.11249, https://arxiv.org/abs/2502.11249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Papers.arxiv_2502_11249.Vanishing

/-!
# Infinitesimal Analysis on Dual Hilbert Spaces

Formalization of Section 4.3 (`Infinitesimal analysis`, Theorem `th:infinitesimal-rules` and
the subsequent remark on the canonical map $\Psi : C^\infty(\mathcal{H}) \to
(\mathcal{H}[\varepsilon] \to \mathbb{R}[\varepsilon])$) of Arian Bërdëllima,
*Hadamard's lemma in separable Hilbert spaces* (`arXiv:2502.11249`).

## Main declarations

* `Papers.arxiv_2502_11249.DualHilbert`: the dual Hilbert space $\mathcal{H}[\varepsilon] =
  \mathrm{TrivSqZeroExt} \mathcal{H} \mathcal{H}$ of elements $x + \varepsilon y$.
* `Papers.arxiv_2502_11249.dualHilbertMk`: canonical embedding $x + \varepsilon y \in
  \mathcal{H}[\varepsilon]$.
* `Papers.arxiv_2502_11249.dualEval`: the Taylor-induced extension
  $\Psi(f)(x + \varepsilon y) = f(x) + \varepsilon \langle \nabla f(x), y \rangle \in
  \mathbb{R}[\varepsilon]$.
* `Papers.arxiv_2502_11249.infinitesimal_order_eval` and
  `Papers.arxiv_2502_11249.infinitesimal_diff_rules`: Theorem 6 (`th:infinitesimal-rules`),
  deriving the constant, scalar, sum, and product rules for gradients from dual-number calculus.
* `Papers.arxiv_2502_11249.dualEval_mul` and `Papers.arxiv_2502_11249.dualEval_one`:
  Remark 7 of Section 4.3 showing that $\Psi$ is an $\mathbb{R}$-algebra homomorphism from
  $C^\infty(\mathcal{H})$ to $\mathbb{R}[\varepsilon]^{\mathcal{H}[\varepsilon]}$.
* `Papers.arxiv_2502_11249.ell2Nat_nonvacuity_check`: joint satisfiability check instantiating
  the main theorems on $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

* Theorem 6 (`th:infinitesimal-rules`, lines 378–442 of
  `Hadamard_Lemma.tex`).
* Remark 7 (lines 444–459 of `Hadamard_Lemma.tex`).

## Formalization Notes

None in Section 4.3; see `README.md#formalization-notes` for Section 4.2.
-/

@[expose] public section

namespace Papers.arxiv_2502_11249

open Set Topology Filter
open scoped InnerProductSpace

section DualNumbers

/-- The dual space $\mathcal{H}[\varepsilon]$ of elements $x + \varepsilon y$ with $x, y \in H$. -/
abbrev DualHilbert (H : Type*) : Type _ :=
  TrivSqZeroExt H H

/-- Construct $x + \varepsilon y \in \mathcal{H}[\varepsilon]$ from $x, y \in H$. -/
def dualHilbertMk {H : Type*} [AddZeroClass H] (x y : H) : DualHilbert H :=
  (TrivSqZeroExt.inl x : DualHilbert H) + (TrivSqZeroExt.inr y : DualHilbert H)

@[simp]
theorem fst_dualHilbertMk {H : Type*} [AddZeroClass H] (x y : H) :
    (dualHilbertMk x y).fst = x := by
  simp [dualHilbertMk]

@[simp]
theorem snd_dualHilbertMk {H : Type*} [AddZeroClass H] (x y : H) :
    (dualHilbertMk x y).snd = y := by
  simp [dualHilbertMk]

/-- The infinitesimal unit $\varepsilon \in \mathbb{R}[\varepsilon]$ is nonzero. -/
theorem dualEps_ne_zero : (DualNumber.eps : DualNumber ℝ) ≠ 0 := by
  intro h
  have hsnd := congrArg TrivSqZeroExt.snd h
  simp at hsnd

private lemma dualEps_sq : (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 :=
  DualNumber.eps_pow_two

/-- Extracting the $\varepsilon$-coefficient in $\mathbb{R}[\varepsilon]$:
if $a + \varepsilon r = a + \varepsilon s$, then $r = s$. -/
theorem dualNumber_eps_part_eq {a r s : ℝ}
    (h : TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl r =
      TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl s) :
    r = s := by
  have hsnd := congrArg TrivSqZeroExt.snd h
  simpa using hsnd

private lemma dualNumber_taylor_truncate (a b c : ℝ) :
    TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl b +
      (DualNumber.eps : DualNumber ℝ) ^ 2 * TrivSqZeroExt.inl c =
    TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl b := by
  rw [dualEps_sq, zero_mul, add_zero]

end DualNumbers

section InfinitesimalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical dual-number extension $\Psi(f) : \mathcal{H}[\varepsilon] \to \mathbb{R}[\varepsilon]$
defined by $\Psi(f)(x + \varepsilon y) = f(x) + \varepsilon \langle \nabla f(x), y \rangle$. -/
noncomputable def dualEval (f : H → ℝ) (z : DualHilbert H) : DualNumber ℝ :=
  TrivSqZeroExt.inl (f z.fst) +
    DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f z.fst, z.snd⟫_ℝ : ℝ)

/-- First-order infinitesimal evaluation formula \eqref{eq:epsilon-order}:
$\Psi(f)(x + \varepsilon y) = f(x) + \varepsilon \langle \nabla f(x), y \rangle$. -/
theorem infinitesimal_order_eval (f : H → ℝ) (x y : H) :
    dualEval f (dualHilbertMk x y) =
      TrivSqZeroExt.inl (f x) +
        DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x, y⟫_ℝ : ℝ) := by
  simp [dualEval]

/-- Justification of `infinitesimal_order_eval` from the order-1 Taylor expansion (Theorem 2):
substituting $y \mapsto \varepsilon y$ annihilates the second-order remainder
$\sum_{i,j} y_i y_j g_{ij}(x)$ via $\varepsilon^2 = 0$. -/
theorem infinitesimal_order_eval_of_taylor {f : H → ℝ} (b : HilbertBasis ℕ ℝ H)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : H) :
    ∃ g : (Fin 2 → ℕ) → H → ℝ,
      (∀ idx : Fin 2 → ℕ, ContDiff ℝ (⊤ : ℕ∞) (g idx)) ∧
      IteratedCoordSummable b y (fun idx ↦ g idx (x + y)) ∧
      TrivSqZeroExt.inl (f x) +
          DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x, y⟫_ℝ : ℝ) +
        (DualNumber.eps : DualNumber ℝ) ^ 2 *
          TrivSqZeroExt.inl (iteratedCoordTSum b y (fun idx ↦ g idx (x + y))) =
        dualEval f (dualHilbertMk x y) := by
  obtain ⟨_, g, _, hg_smooth, hrep⟩ :=
    taylor_expansion b isOpen_univ (starConvex_univ x) hf.contDiffOn 1
  obtain ⟨_, hsumm, htsum⟩ := hrep (x + y) (mem_univ _)
  simp only [add_sub_cancel_left] at hsumm htsum
  refine ⟨g, fun idx ↦ contDiffOn_univ.mp (hg_smooth idx), hsumm, ?_⟩
  rw [dualNumber_taylor_truncate, infinitesimal_order_eval]

omit [CompleteSpace H] in
/-- Hilbert-space nondegeneracy of the inner product used in lines 408–441 of the source paper:
if $\langle u, y \rangle = \langle v, y \rangle$ for all $y \in H$, then $u = v$. -/
theorem inner_eq_of_forall_inner_eq {u v : H} (h : ∀ y : H, ⟪u, y⟫_ℝ = ⟪v, y⟫_ℝ) :
    u = v := by
  have hzero : ⟪u - v, u - v⟫_ℝ = 0 := by
    rw [inner_sub_left, h (u - v), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma hasGradientAt_of_contDiff {f : H → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : H) :
    HasGradientAt f (gradient f x) x :=
  (hf.differentiable (by simp) x).hasGradientAt

private lemma hasGradientAt_const_val (c : ℝ) (x : H) :
    HasGradientAt (fun _ : H ↦ c) (0 : H) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  exact hasFDerivAt_const c x

private lemma hasGradientAt_smul_val {f : H → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) (x : H) :
    HasGradientAt (fun z ↦ c * f z) (c • gradient f x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_of_contDiff hf x).hasFDerivAt.const_smul c

private lemma hasGradientAt_add_val {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : H) :
    HasGradientAt (fun z ↦ f z + g z) (gradient f x + gradient g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_of_contDiff hf x).hasFDerivAt.add
    (hasGradientAt_of_contDiff hg x).hasFDerivAt

private lemma hasGradientAt_mul_val {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : H) :
    HasGradientAt (fun z ↦ f z * g z) (g x • gradient f x + f x • gradient g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, add_comm]
  exact (hasGradientAt_of_contDiff hf x).hasFDerivAt.mul
    (hasGradientAt_of_contDiff hg x).hasFDerivAt

private lemma dualEval_const_eq (c : ℝ) (z : DualHilbert H) :
    dualEval (fun _ : H ↦ c) z = TrivSqZeroExt.inl c := by
  simp [dualEval, (hasGradientAt_const_val c z.fst).gradient]

private lemma dualEval_smul_eq {f : H → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ)
    (z : DualHilbert H) :
    dualEval (fun w ↦ c * f w) z = TrivSqZeroExt.inl c * dualEval f z := by
  have hg := (hasGradientAt_smul_val hf c z.fst).gradient
  ext <;> simp [dualEval, hg, inner_smul_left]

private lemma dualEval_add_eq {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : DualHilbert H) :
    dualEval (fun w ↦ f w + g w) z = dualEval f z + dualEval g z := by
  have hgrad := (hasGradientAt_add_val hf hg z.fst).gradient
  ext <;> simp [dualEval, hgrad, inner_add_left]

private lemma dualEval_mul_eq {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : DualHilbert H) :
    dualEval (fun w ↦ f w * g w) z = dualEval f z * dualEval g z := by
  have hgrad := (hasGradientAt_mul_val hf hg z.fst).gradient
  ext <;> simp [dualEval, hgrad, inner_add_left, inner_smul_left]; ring

/-- **Theorem 6 (`th:infinitesimal-rules`)**: Infinitesimal calculus rules for gradients on a
Hilbert space $H$ deduced from the dual-number evaluation identity
$\Psi(f)(x + \varepsilon y) = f(x) + \varepsilon \langle \nabla f(x), y \rangle$:
1. $\nabla(\mathrm{const})(x) = 0$ and $\nabla(c f)(x) = c \nabla f(x)$,
2. $\nabla(f + g)(x) = \nabla f(x) + \nabla g(x)$,
3. $\nabla(f \cdot g)(x) = g(x)\,\nabla f(x) + f(x)\,\nabla g(x)$. -/
theorem infinitesimal_diff_rules {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (x : H) :
    gradient (fun _ : H ↦ c) x = 0 ∧
    gradient (fun z ↦ c * f z) x = c • gradient f x ∧
    gradient (fun z ↦ f z + g z) x = gradient f x + gradient g x ∧
    gradient (fun z ↦ f z * g z) x = g x • gradient f x + f x • gradient g x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine inner_eq_of_forall_inner_eq fun y ↦ ?_
    have h1 := dualEval_const_eq c (dualHilbertMk x y)
    rw [infinitesimal_order_eval] at h1
    have h2 : TrivSqZeroExt.inl c +
          DualNumber.eps * TrivSqZeroExt.inl (⟪gradient (fun _ ↦ c) x, y⟫_ℝ : ℝ) =
        TrivSqZeroExt.inl c + DualNumber.eps * TrivSqZeroExt.inl (0 : ℝ) := by
      simp
    rw [dualNumber_eps_part_eq h2, inner_zero_left]
  · refine inner_eq_of_forall_inner_eq fun y ↦ ?_
    have h1 := dualEval_smul_eq hf c (dualHilbertMk x y)
    rw [infinitesimal_order_eval, infinitesimal_order_eval] at h1
    have h2 : TrivSqZeroExt.inl (c * f x) +
          DualNumber.eps * TrivSqZeroExt.inl (⟪gradient (fun z ↦ c * f z) x, y⟫_ℝ : ℝ) =
        TrivSqZeroExt.inl (c * f x) +
          DualNumber.eps * TrivSqZeroExt.inl (⟪c • gradient f x, y⟫_ℝ : ℝ) := by
      have hrhs : TrivSqZeroExt.inl c *
          (TrivSqZeroExt.inl (f x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x, y⟫_ℝ : ℝ)) =
          TrivSqZeroExt.inl (c * f x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪c • gradient f x, y⟫_ℝ : ℝ) := by
        ext <;> simp [inner_smul_left]
      exact h1.trans hrhs
    exact dualNumber_eps_part_eq h2
  · refine inner_eq_of_forall_inner_eq fun y ↦ ?_
    have h1 := dualEval_add_eq hf hg (dualHilbertMk x y)
    rw [infinitesimal_order_eval, infinitesimal_order_eval, infinitesimal_order_eval] at h1
    have h2 : TrivSqZeroExt.inl (f x + g x) +
          DualNumber.eps * TrivSqZeroExt.inl (⟪gradient (fun z ↦ f z + g z) x, y⟫_ℝ : ℝ) =
        TrivSqZeroExt.inl (f x + g x) +
          DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x + gradient g x, y⟫_ℝ : ℝ) := by
      have hrhs :
          (TrivSqZeroExt.inl (f x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x, y⟫_ℝ : ℝ)) +
          (TrivSqZeroExt.inl (g x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪gradient g x, y⟫_ℝ : ℝ)) =
          TrivSqZeroExt.inl (f x + g x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x + gradient g x, y⟫_ℝ : ℝ) := by
        ext <;> simp [inner_add_left]
      exact h1.trans hrhs
    exact dualNumber_eps_part_eq h2
  · refine inner_eq_of_forall_inner_eq fun y ↦ ?_
    have h1 := dualEval_mul_eq hf hg (dualHilbertMk x y)
    rw [infinitesimal_order_eval, infinitesimal_order_eval, infinitesimal_order_eval] at h1
    have h2 : TrivSqZeroExt.inl (f x * g x) +
          DualNumber.eps * TrivSqZeroExt.inl (⟪gradient (fun z ↦ f z * g z) x, y⟫_ℝ : ℝ) =
        TrivSqZeroExt.inl (f x * g x) +
          DualNumber.eps *
            TrivSqZeroExt.inl (⟪g x • gradient f x + f x • gradient g x, y⟫_ℝ : ℝ) := by
      have hrhs :
          (TrivSqZeroExt.inl (f x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪gradient f x, y⟫_ℝ : ℝ)) *
          (TrivSqZeroExt.inl (g x) +
            DualNumber.eps * TrivSqZeroExt.inl (⟪gradient g x, y⟫_ℝ : ℝ)) =
          TrivSqZeroExt.inl (f x * g x) +
            DualNumber.eps *
              TrivSqZeroExt.inl (⟪g x • gradient f x + f x • gradient g x, y⟫_ℝ : ℝ) := by
        ext <;> simp [inner_add_left, inner_smul_left]; ring
      exact h1.trans hrhs
    exact dualNumber_eps_part_eq h2

/-- **Remark 7 (multiplicativity of $\Psi$)**: For $f, g \in C^\infty(H)$,
$\Psi(f \cdot g)(x + \varepsilon y) =
\Psi(f)(x + \varepsilon y) \cdot \Psi(g)(x + \varepsilon y)$. -/
theorem dualEval_mul {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : DualHilbert H) :
    dualEval (fun w ↦ f w * g w) z = dualEval f z * dualEval g z :=
  dualEval_mul_eq hf hg z

/-- **Remark 7 (unitality of $\Psi$)**: For the constant unit function $1 \in C^\infty(H)$,
$\Psi(1)(x + \varepsilon y) = 1$. -/
theorem dualEval_one (z : DualHilbert H) :
    dualEval (fun _ : H ↦ (1 : ℝ)) z = (1 : DualNumber ℝ) := by
  rw [dualEval_const_eq]
  rfl

/-- **Remark 7 (additivity of $\Psi$)**: For $f, g \in C^\infty(H)$,
$\Psi(f + g)(x + \varepsilon y) = \Psi(f)(x + \varepsilon y) + \Psi(g)(x + \varepsilon y)$. -/
theorem dualEval_add {f g : H → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (z : DualHilbert H) :
    dualEval (fun w ↦ f w + g w) z = dualEval f z + dualEval g z :=
  dualEval_add_eq hf hg z

/-- **Remark 7 ($\mathbb{R}$-linearity of $\Psi$)**: For $f \in C^\infty(H)$ and $c \in \mathbb{R}$,
$\Psi(c \cdot f)(x + \varepsilon y) = c \cdot \Psi(f)(x + \varepsilon y)$. -/
theorem dualEval_smul {f : H → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) (z : DualHilbert H) :
    dualEval (fun w ↦ c * f w) z = c • dualEval f z := by
  rw [dualEval_smul_eq hf c z]
  ext <;> simp

end InfinitesimalCalculus

section NonVacuityCheck

/-- Joint satisfiability check on the canonical infinite-dimensional separable real Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$ with `ell2NatHilbertBasis`, instantiating `hadamard_lemma`,
`taylor_expansion`, `vanishing_on_axis`, `sum_two_functions_vanishing`, and
`infinitesimal_diff_rules` on the smooth quadratic function $f(x) = \langle x, e_0 \rangle
\langle x, e_1 \rangle$. -/
theorem ell2Nat_nonvacuity_check :
    let H₀ := lp (fun _ : ℕ ↦ ℝ) 2
    let b := ell2NatHilbertBasis
    let f : H₀ → ℝ := fun x ↦ coord b 0 x * coord b 1 x
    ContDiff ℝ (⊤ : ℕ∞) f ∧
    (∀ n : ℕ, ∀ t : ℝ, f (t • b n) = 0) ∧
    (∃ g : H₀ → H₀, ContDiffOn ℝ (⊤ : ℕ∞) g univ ∧ IsCoordSmoothOn b g univ ∧
      ∀ x : H₀, f x = f 0 + ⟪g x, x - 0⟫_ℝ ∧
        HasSum (fun k ↦ coord b k (x - 0) * coord b k (g x)) (f x - f 0)) ∧
    (∃ g h : ℕ → H₀ → ℝ,
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (g m)) ∧
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (h m)) ∧
      (∀ m : ℕ, g m (b 0) = 0) ∧
      (∀ m : ℕ, h m (b 1) = 0) ∧
      ∀ x : H₀, HasSum (fun m : ℕ ↦ g m x * h m x) (f x)) := by
  intro H₀ b f
  have hcoord_smooth : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (coord b k) := by
    intro k
    have heq : coord b k = (InnerProductSpace.toDual ℝ H₀ (b k)) := by
      ext x
      simp only [coord_apply, InnerProductSpace.toDual_apply_apply]
      exact real_inner_comm _ _
    rw [heq]
    exact (InnerProductSpace.toDual ℝ H₀ (b k)).contDiff
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (hcoord_smooth 0).mul (hcoord_smooth 1)
  have haxis : ∀ n : ℕ, ∀ t : ℝ, f (t • b n) = 0 := by
    intro n t
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : coord b 1 (t • b 0) = 0 := by
        simp [coord_apply, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal 0 1]
      simp only [f, h1, mul_zero]
    · have h0 : coord b 0 (t • b n) = 0 := by
        simp [coord_apply, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal n 0, hn0]
      simp only [f, h0, zero_mul]
  have hne : b 0 ≠ b 1 := by
    intro h
    have h01 := orthonormal_iff_ite.mp b.orthonormal 0 1
    rw [h, real_inner_self_eq_norm_sq, b.orthonormal.1 1] at h01
    simp at h01
  obtain ⟨g₀, hg₀, hcoord₀, hrep₀⟩ :=
    hadamard_lemma b isOpen_univ (starConvex_univ (0 : H₀)) hf.contDiffOn
  refine ⟨hf, haxis, ⟨g₀, hg₀, hcoord₀, fun x ↦ hrep₀ x (mem_univ x)⟩,
    sum_two_functions_vanishing b hf hne (by simpa using haxis 0 1)
      (by simpa using haxis 1 1)⟩

end NonVacuityCheck

end Papers.arxiv_2502_11249
