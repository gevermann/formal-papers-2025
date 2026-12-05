module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.Defs
public import PaperLib.Optimization.SumOfSquares.GramMatrix

/-!
# Truncated Quadratic Subspaces, SOS Modulus Predicates, and Gram Polynomials

This module defines the linear, diagonal, and bilinear constraint polynomials, the truncated
degree-two observation and square subspaces $I_2$ and $J_2$, sum-of-squares congruence predicates
over $\Sigma_{N,2}$, augmented $(N + 1) \times (N + 1)$ Gram polynomials, and square-restricted
propagation sequences studied in Cifuentes and Li, *Solving exact and noisy rank-one tensor
completion with semidefinite programming* (`arXiv:2511.06062v1`).

## Main declarations

* `Papers.arxiv_2511_06062.fPoly`, `Papers.arxiv_2511_06062.gPoly`,
  `Papers.arxiv_2511_06062.hPoly`: linear, diagonal quadratic, and bilinear constraint
  polynomials in `MvPolynomial (TensorGrid n) ℝ`.
* `Papers.arxiv_2511_06062.obsSubspaceI2`, `Papers.arxiv_2511_06062.squareSubspaceJ2`:
  truncated degree-two observation and rank-one square subspaces $I_2(\Omega, \hat{T})$ and $J_2$.
* `Papers.arxiv_2511_06062.ModEqSubspace`, `Papers.arxiv_2511_06062.MemSOSMod`:
  congruence of multivariate polynomials and degree-$\le 2$ sum-of-squares membership modulo a
  subspace.
* `Papers.arxiv_2511_06062.liftedVec`, `Papers.arxiv_2511_06062.quadGramPoly`:
  augmented vector $[1; x]$ and quadratic Gram polynomial $[1; x]^T Q [1; x]$.
* `Papers.arxiv_2511_06062.IsSRPropagationSeq`: square-restricted propagation sequence from an
  unobserved index into $\Omega$.

## Source correspondence

* Section 4.3 (`Background on Sums of Squares`), Lemma `\label{lem:sos1}`, and equation
  `\label{eq:sdp-sufficient}`: `fPoly`, `gPoly`, `hPoly`, `obsSubspaceI2`, `squareSubspaceJ2`,
  `ModEqSubspace`, `MemSOSMod`, `liftedVec`, `quadGramPoly`.
* Appendix `\label{append:lem:sdp2}`, Definition of SR-propagation sequence:
  `IsSRPropagationSeq`.

## Formalization notes

None. All definitions in this module match `arXiv:2511.06062v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_06062

open MvPolynomial Matrix Optimization.SumOfSquares
open scoped BigOperators

/-! ### 1. Constraint polynomials and truncated quadratic subspaces -/

/-- Linear constraint polynomial $f_\alpha(x) = x_\alpha - T_\alpha$ in
`MvPolynomial (TensorGrid n) ℝ`. -/
noncomputable def fPoly {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) (α : TensorGrid n) :
    MvPolynomial (TensorGrid n) ℝ :=
  X α - C (T α)

theorem fPoly_def {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) (α : TensorGrid n) :
    fPoly T α = X α - C (T α) := by
  rfl

@[simp]
theorem eval_fPoly {d : ℕ} {n : Fin d → ℕ} (T x : TensorGrid n → ℝ) (α : TensorGrid n) :
    eval x (fPoly T α) = x α - T α := by
  simp [fPoly]

/-- Diagonal quadratic constraint polynomial $g_\alpha(x) = x_\alpha^2 - T_\alpha^2$. -/
noncomputable def gPoly {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) (α : TensorGrid n) :
    MvPolynomial (TensorGrid n) ℝ :=
  X α ^ 2 - C (T α ^ 2)

theorem gPoly_def {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) (α : TensorGrid n) :
    gPoly T α = X α ^ 2 - C (T α ^ 2) := by
  rfl

@[simp]
theorem eval_gPoly {d : ℕ} {n : Fin d → ℕ} (T x : TensorGrid n → ℝ) (α : TensorGrid n) :
    eval x (gPoly T α) = x α ^ 2 - T α ^ 2 := by
  simp [gPoly]

/-- Bilinear constraint polynomial $h_{\alpha_1, \alpha_2}(x) = x_{\alpha_1} x_{\alpha_2} -
T_{\alpha_1} T_{\alpha_2}$. -/
noncomputable def hPoly {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ)
    (α₁ α₂ : TensorGrid n) : MvPolynomial (TensorGrid n) ℝ :=
  X α₁ * X α₂ - C (T α₁ * T α₂)

theorem hPoly_def {d : ℕ} {n : Fin d → ℕ} (T : TensorGrid n → ℝ) (α₁ α₂ : TensorGrid n) :
    hPoly T α₁ α₂ = X α₁ * X α₂ - C (T α₁ * T α₂) := by
  rfl

@[simp]
theorem eval_hPoly {d : ℕ} {n : Fin d → ℕ} (T x : TensorGrid n → ℝ) (α₁ α₂ : TensorGrid n) :
    eval x (hPoly T α₁ α₂) = x α₁ * x α₂ - T α₁ * T α₂ := by
  simp [hPoly]

/-- Truncated degree-two observation subspace $I_2(\Omega, \hat{T}) \subset \mathbb{R}[x]_2$ spanned
by $x_\alpha - \hat{T}_\alpha$ and $x_\alpha^2 - \hat{T}_\alpha^2$ for $\alpha \in \Omega$. -/
noncomputable def obsSubspaceI2 {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (T_hat : Ω → ℝ) : Submodule ℝ (MvPolynomial (TensorGrid n) ℝ) :=
  Submodule.span ℝ
    ((Set.range fun α : Ω ↦ X α.1 - C (T_hat α)) ∪
      (Set.range fun α : Ω ↦ X α.1 ^ 2 - C (T_hat α ^ 2)))

theorem obsSubspaceI2_def {d : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (T_hat : Ω → ℝ) :
    obsSubspaceI2 Ω T_hat =
      Submodule.span ℝ
        ((Set.range fun α : Ω ↦ X α.1 - C (T_hat α)) ∪
          (Set.range fun α : Ω ↦ X α.1 ^ 2 - C (T_hat α ^ 2))) := by
  rfl

/-- Truncated degree-two rank-one subspace $J_2 \subset \mathbb{R}[x]_2$ spanned by the square
binomials $x_{\alpha_1} x_{\alpha_2} - x_{\alpha_3} x_{\alpha_4}$ over all squares
$\{\alpha_1, \alpha_2 ; \alpha_3, \alpha_4\}$. -/
noncomputable def squareSubspaceJ2 {d : ℕ} (n : Fin d → ℕ) :
    Submodule ℝ (MvPolynomial (TensorGrid n) ℝ) :=
  Submodule.span ℝ
    {p | ∃ α₁ α₂ α₃ α₄ : TensorGrid n,
      IsSquare α₁ α₂ α₃ α₄ ∧ p = X α₁ * X α₂ - X α₃ * X α₄}

theorem squareSubspaceJ2_def {d : ℕ} (n : Fin d → ℕ) :
    squareSubspaceJ2 n =
      Submodule.span ℝ
        {p | ∃ α₁ α₂ α₃ α₄ : TensorGrid n,
          IsSquare α₁ α₂ α₃ α₄ ∧ p = X α₁ * X α₂ - X α₃ * X α₄} := by
  rfl

/-- Congruence of polynomials modulo a linear subspace $G \subset \mathbb{R}[x]$: `p = q mod G`
means `p + g = q` for some `g ∈ G` (equivalently `q - p ∈ G`). -/
def ModEqSubspace {σ : Type*} (G : Submodule ℝ (MvPolynomial σ ℝ))
    (p q : MvPolynomial σ ℝ) : Prop :=
  ∃ g ∈ G, p + g = q

theorem modEqSubspace_def {σ : Type*} (G : Submodule ℝ (MvPolynomial σ ℝ))
    (p q : MvPolynomial σ ℝ) : ModEqSubspace G p q = (∃ g ∈ G, p + g = q) := by
  rfl

@[simp]
theorem modEqSubspace_iff_sub_mem {σ : Type*} {G : Submodule ℝ (MvPolynomial σ ℝ)}
    {p q : MvPolynomial σ ℝ} :
    ModEqSubspace G p q ↔ q - p ∈ G :=
  ⟨fun ⟨g, hg, h⟩ ↦ by rwa [← h, add_sub_cancel_left], fun h ↦ ⟨q - p, h, add_sub_cancel p q⟩⟩

/-- Degree-$\le 2$ sum-of-squares membership modulo a subspace $G$: `p ∈ Σ_{N,2} mod G` iff
`p + g` belongs to `IsBoundedDegreeSOS 1` for some `g ∈ G`. -/
def MemSOSMod {σ : Type*} (G : Submodule ℝ (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ g ∈ G, IsBoundedDegreeSOS 1 (p + g)

theorem memSOSMod_def {σ : Type*} (G : Submodule ℝ (MvPolynomial σ ℝ)) (p : MvPolynomial σ ℝ) :
    MemSOSMod G p = (∃ g ∈ G, IsBoundedDegreeSOS 1 (p + g)) := by
  rfl

@[simp]
theorem memSOSMod_iff {σ : Type*} {G : Submodule ℝ (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ} :
    MemSOSMod G p ↔ ∃ g ∈ G, IsBoundedDegreeSOS 1 (p + g) := by
  rfl

/-! ### 2. Augmented vectors, $(N + 1) \times (N + 1)$ Gram polynomials, and SR sequences -/

/-- Augmented vector $[1; x] : \mathrm{Unit} \oplus \sigma \to \mathbb{R}$. -/
def liftedVec {σ : Type*} (x : σ → ℝ) : Unit ⊕ σ → ℝ :=
  Sum.elim (fun _ ↦ 1) x

theorem liftedVec_def {σ : Type*} (x : σ → ℝ) : liftedVec x = Sum.elim (fun _ ↦ 1) x := by
  rfl

@[simp]
theorem liftedVec_inl {σ : Type*} (x : σ → ℝ) (u : Unit) : liftedVec x (.inl u) = 1 := by
  rfl

@[simp]
theorem liftedVec_inr {σ : Type*} (x : σ → ℝ) (α : σ) : liftedVec x (.inr α) = x α := by
  rfl

/-- Quadratic polynomial $[1; x]^T Q [1; x] \in \mathbb{R}[x]_{\le 2}$ associated to a matrix
`Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ`. -/
noncomputable def quadGramPoly {σ : Type*} [Fintype σ]
    (Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) : MvPolynomial σ ℝ :=
  C (Q (.inl ()) (.inl ())) +
    ∑ α : σ, C (Q (.inl ()) (.inr α) + Q (.inr α) (.inl ())) * X α +
    ∑ α : σ, ∑ β : σ, C (Q (.inr α) (.inr β)) * (X α * X β)

theorem quadGramPoly_def {σ : Type*} [Fintype σ] (Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ) :
    quadGramPoly Q =
      C (Q (.inl ()) (.inl ())) +
        ∑ α : σ, C (Q (.inl ()) (.inr α) + Q (.inr α) (.inl ())) * X α +
        ∑ α : σ, ∑ β : σ, C (Q (.inr α) (.inr β)) * (X α * X β) := by
  rfl

@[simp]
theorem eval_quadGramPoly {σ : Type*} [Fintype σ] (Q : Matrix (Unit ⊕ σ) (Unit ⊕ σ) ℝ)
    (x : σ → ℝ) :
    eval x (quadGramPoly Q) = dotProduct (liftedVec x) (Q.mulVec (liftedVec x)) := by
  simp only [quadGramPoly, map_add, map_sum, map_mul, eval_C, eval_X, dotProduct, mulVec,
    Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, liftedVec_inl, liftedVec_inr,
    one_mul, mul_one, mul_add, Finset.sum_add_distrib]
  have hlin :
      (∑ i : σ, Q (.inl ()) (.inr i) * x i + ∑ a : σ, x a * Q (.inr a) (.inl ())) =
        ∑ α : σ, (Q (.inl ()) (.inr α) + Q (.inr α) (.inl ())) * x α := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hquad :
      (∑ a : σ, x a * ∑ j : σ, Q (.inr a) (.inr j) * x j) =
        ∑ α : σ, ∑ β : σ, Q (.inr α) (.inr β) * (x α * x β) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hquad]
  linarith [hlin]

/-- Square-restricted propagation sequence $s(\beta) = (\beta^{(0)}, \dots, \beta^{(m)})$ starting
at $\beta^{(0)} = \beta$, ending in $\Omega$, and stepping via squares
$\{\alpha_i, \beta^{(i)} ; \tilde{\alpha}_{i+1}, \beta^{(i+1)}\}$ with
$\alpha_i, \tilde{\alpha}_{i+1} \in \Omega$. -/
def IsSRPropagationSeq {d m : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n)) (β : TensorGrid n)
    (seq : Fin (m + 1) → TensorGrid n) : Prop :=
  seq 0 = β ∧
    seq (Fin.last m) ∈ Ω ∧
    ∀ i : Fin m, ∃ α α_tilde : TensorGrid n,
      α ∈ Ω ∧ α_tilde ∈ Ω ∧
        IsSquare α (seq i.castSucc) α_tilde (seq i.succ)

theorem isSRPropagationSeq_def {d m : ℕ} {n : Fin d → ℕ} (Ω : Finset (TensorGrid n))
    (β : TensorGrid n) (seq : Fin (m + 1) → TensorGrid n) :
    IsSRPropagationSeq Ω β seq =
      (seq 0 = β ∧
        seq (Fin.last m) ∈ Ω ∧
        ∀ i : Fin m, ∃ α α_tilde : TensorGrid n,
          α ∈ Ω ∧ α_tilde ∈ Ω ∧
            IsSquare α (seq i.castSucc) α_tilde (seq i.succ)) := by
  rfl

@[simp]
theorem isSRPropagationSeq_iff {d m : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {β : TensorGrid n} {seq : Fin (m + 1) → TensorGrid n} :
    IsSRPropagationSeq Ω β seq ↔
      seq 0 = β ∧
        seq (Fin.last m) ∈ Ω ∧
        ∀ i : Fin m, ∃ α α_tilde : TensorGrid n,
          α ∈ Ω ∧ α_tilde ∈ Ω ∧
            IsSquare α (seq i.castSucc) α_tilde (seq i.succ) := by
  rfl

/-! ### 3. Subspace generator membership lemmas -/

theorem sub_C_mem_obsSubspaceI2 {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} (α : Ω) :
    X α.1 - C (T_hat α) ∈ obsSubspaceI2 Ω T_hat :=
  Submodule.subset_span (Or.inl ⟨α, rfl⟩)

theorem sq_sub_C_mem_obsSubspaceI2 {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} (α : Ω) :
    X α.1 ^ 2 - C (T_hat α ^ 2) ∈ obsSubspaceI2 Ω T_hat :=
  Submodule.subset_span (Or.inr ⟨α, rfl⟩)

theorem fPoly_mem_obsSubspaceI2 {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} {T : TensorGrid n → ℝ} {α : TensorGrid n} (hα : α ∈ Ω)
    (hT : T α = T_hat ⟨α, hα⟩) :
    fPoly T α ∈ obsSubspaceI2 Ω T_hat := by
  rw [fPoly_def, hT]
  exact sub_C_mem_obsSubspaceI2 ⟨α, hα⟩

theorem gPoly_mem_obsSubspaceI2 {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} {T : TensorGrid n → ℝ} {α : TensorGrid n} (hα : α ∈ Ω)
    (hT : T α = T_hat ⟨α, hα⟩) :
    gPoly T α ∈ obsSubspaceI2 Ω T_hat := by
  rw [gPoly_def, hT]
  exact sq_sub_C_mem_obsSubspaceI2 ⟨α, hα⟩

theorem mul_sub_mul_mem_squareSubspaceJ2 {d : ℕ} {n : Fin d → ℕ}
    {α₁ α₂ α₃ α₄ : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ α₄) :
    X α₁ * X α₂ - X α₃ * X α₄ ∈ squareSubspaceJ2 n :=
  Submodule.subset_span ⟨α₁, α₂, α₃, α₄, hsq, rfl⟩

theorem hPoly_sub_hPoly_mem_squareSubspaceJ2 {d : ℕ} {n : Fin d → ℕ} {T : TensorGrid n → ℝ}
    {α₁ α₂ α₃ α₄ : TensorGrid n} (hsq : IsSquare α₁ α₂ α₃ α₄)
    (hT : T α₁ * T α₂ = T α₃ * T α₄) :
    hPoly T α₁ α₂ - hPoly T α₃ α₄ ∈ squareSubspaceJ2 n := by
  have heq : hPoly T α₁ α₂ - hPoly T α₃ α₄ = X α₁ * X α₂ - X α₃ * X α₄ := by
    simp only [hPoly_def, hT]
    ring
  rw [heq]
  exact mul_sub_mul_mem_squareSubspaceJ2 hsq

end Papers.arxiv_2511_06062
