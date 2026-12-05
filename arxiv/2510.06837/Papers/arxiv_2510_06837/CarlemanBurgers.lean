module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Carleman Linearization and Burgers' Equation (`arXiv:2510.06837`, §4.3 & App. E--F)

This module formalizes Section 4.3 (`sec:Burgers_equation`), Appendix E
(`sec:Carleman_Linearization`), and Appendix F (`sec:Linearization_Burgers`) of Abhishek Setty,
*A Quantum Linear Systems Pathway for Solving Differential Equations* (`arXiv:2510.06837`),
under standard Lean axioms:

- Quadratic ODEs (`eq:quadratic_ode`), Kronecker tensor powers $u^{\otimes j}$, and the Carleman
  hierarchy operators $A_{j+1}^j, A_j^j, A_{j-1}^j$ (`main.tex:629,633,637`).
- Exact product-rule differentiation theorem for the Carleman hierarchy (`eq:Carleman_equation`)
  for every order $j \ge 1$ and state dimension $n \in \mathbb{N}$.
- Exact Carleman matrix dimension formula $\sum_{j=1}^N n^j = (n^{N+1} - n)/(n - 1)$
  (`eq:Dim_A`) and implicit Euler linear system equivalence (`eq:Carleman_linear_system`).
- Central-difference spatial discretization of 1D Burgers' equation (`eq:Burgers_quadratic_ODE`)
  with Dirichlet boundary conditions, its matrices $F_1, F_2$, and a compiling disproof of the
  sign discrepancy between $\lambda_2 = -1/(2\Delta x)$ (`main.tex:672`) and the printed entries
  of $F_2$ (`main.tex:689`--`698`).
- Order $N = 2$ Carleman matrix $A$ (`eq:A_truncation`, $A_1^2 = 0$) and implicit system matrix
  $L = I - \Delta t A$, specialized to the $30 \times 30$ benchmark ($S = 7$, $\nu = 0.01$,
  $\Delta x = 1/6$, $\Delta t = 0.1$) feeding `BlockEncoding.lean`.
-/

public section

namespace Papers.arxiv_2510_06837

open Matrix

/-! ### Quadratic ODEs & Carleman Hierarchy (Appendix E `sec:Carleman_Linearization`) -/

/-- The $j$-th Kronecker tensor power $u^{\otimes j}$ indexed by multi-indices
$\alpha : \mathrm{Fin}\; j \to \mathrm{Fin}\; n$. -/
def tensorPow {n : ℕ} (u : Fin n → ℝ) (j : ℕ) : (Fin j → Fin n) → ℝ :=
  fun α ↦ ∏ m : Fin j, u (α m)

/-- Insertion of a pair `(a, b)` replacing slot `r` in a multi-index `α : Fin j → Fin n`,
producing a multi-index in `Fin (j + 1) → Fin n`. -/
def insertPair {n j : ℕ} (r : Fin j) (p : Fin n × Fin n) (α : Fin j → Fin n) :
    Fin (j + 1) → Fin n :=
  fun k ↦
    if hlt : k.val < r.val then α ⟨k.val, by omega⟩
    else if k.val = r.val then p.1
    else if k.val = r.val + 1 then p.2
    else α ⟨k.val - 1, by omega⟩

/-- Key product factorization for `tensorPow` evaluated at `insertPair`:
$u^{\otimes (j+1)}(\mathrm{insertPair}\; r\; (a, b)\; \alpha) =
(u_a u_b) \prod_{m \ne r} u_{\alpha_m}$. -/
theorem tensorPow_insertPair {n j : ℕ} (u : Fin n → ℝ) (r : Fin j) (p : Fin n × Fin n)
    (α : Fin j → Fin n) :
    tensorPow u (j + 1) (insertPair r p α) =
      (u p.1 * u p.2) * ∏ m ∈ Finset.univ.erase r, u (α m) := by
  unfold tensorPow
  let k1 : Fin (j + 1) := ⟨r.val, by omega⟩
  let k2 : Fin (j + 1) := ⟨r.val + 1, by omega⟩
  have hk12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this
  have h1 : u (insertPair r p α k1) = u p.1 := by
    simp [insertPair, k1]
  have h2 : u (insertPair r p α k2) = u p.2 := by
    have hnot1 : ¬ (r.val + 1 < r.val) := by omega
    simp [insertPair, k2, hnot1]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k1)]
  have hk2_mem : k2 ∈ Finset.univ.erase k1 := Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase k1) _ hk2_mem, ← mul_assoc, h1, h2]
  congr 1
  refine Finset.prod_bij (fun k hk ↦
      if hlt : k.val < r.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have h1' : k.val ≠ r.val + 1 := fun hv ↦ hk.1 (Fin.ext hv)
        have h2' : k.val ≠ r.val := fun hv ↦ hk.2 (Fin.ext hv)
        omega⟩)
      ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    have h1' : k.val ≠ r.val + 1 := fun hv ↦ hk.1 (Fin.ext hv)
    have h2' : k.val ≠ r.val := fun hv ↦ hk.2 (Fin.ext hv)
    split_ifs with hlt <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega
  · intro a ha b hb hab
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
    have ha1 : a.val ≠ r.val + 1 := fun hv ↦ ha.1 (Fin.ext hv)
    have ha2 : a.val ≠ r.val := fun hv ↦ ha.2 (Fin.ext hv)
    have hb1 : b.val ≠ r.val + 1 := fun hv ↦ hb.1 (Fin.ext hv)
    have hb2 : b.val ≠ r.val := fun hv ↦ hb.2 (Fin.ext hv)
    apply Fin.ext
    split_ifs at hab with h1' h2' h2' <;> have hv := congrArg Fin.val hab <;> simp at hv <;> omega
  · intro m hm
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
    have hmr : m.val ≠ r.val := fun hv ↦ hm (Fin.ext hv)
    by_cases hlt : m.val < r.val
    · refine ⟨⟨m.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp [k1, k2] at hv <;> omega
      · apply Fin.ext; simp [hlt]
    · refine ⟨⟨m.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp [k1, k2] at hv <;> omega
      · apply Fin.ext
        have hnot : ¬ (m.val + 1 < r.val) := by omega
        simp [hnot]
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    have h1' : k.val ≠ r.val + 1 := fun hv ↦ hk.1 (Fin.ext hv)
    have h2' : k.val ≠ r.val := fun hv ↦ hk.2 (Fin.ext hv)
    unfold insertPair
    split_ifs with hlt <;> simp_all

/-- Quadratic ODE predicate (`eq:quadratic_ode`):
$\frac{du}{dt} = F_2 u^{\otimes 2} + F_1 u + F_0(t)$ at time $t$. -/
def SatisfiesQuadraticODE {n : ℕ}
    (F2 : Matrix (Fin n) (Fin n × Fin n) ℝ) (F1 : Matrix (Fin n) (Fin n) ℝ)
    (F0 : ℝ → Fin n → ℝ) (u : ℝ → Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin n,
    HasDerivAt (fun s ↦ u s i)
      ((∑ p : Fin n × Fin n, F2 i p * (u t p.1 * u t p.2)) +
        (∑ k : Fin n, F1 i k * u t k) + F0 t i) t

/-- Upper Carleman block operator $A_{j+1}^j$ (`main.tex:629`):
$A_{j+1}^j = \sum_{r=0}^{j-1} I^{\otimes r} \otimes F_2 \otimes I^{\otimes (j - 1 - r)}$. -/
def carlemanAUp {n : ℕ} (F2 : Matrix (Fin n) (Fin n × Fin n) ℝ) (j : ℕ)
    (w : (Fin (j + 1) → Fin n) → ℝ) : (Fin j → Fin n) → ℝ :=
  fun α ↦ ∑ r : Fin j, ∑ p : Fin n × Fin n, F2 (α r) p * w (insertPair r p α)

/-- Diagonal Carleman block operator $A_j^j$ (`main.tex:633`):
$A_j^j = \sum_{r=0}^{j-1} I^{\otimes r} \otimes F_1 \otimes I^{\otimes (j - 1 - r)}$. -/
def carlemanADiag {n : ℕ} (F1 : Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (w : (Fin j → Fin n) → ℝ) : (Fin j → Fin n) → ℝ :=
  fun α ↦ ∑ r : Fin j, ∑ k : Fin n, F1 (α r) k * w (Function.update α r k)

/-- Lower Carleman block operator $A_j^{j+1}$ (`main.tex:637`, and inhomogeneous vector $F_0(t)$
at $j = 0$):
$A_j^{j+1} = \sum_{r=0}^{j} I^{\otimes r} \otimes F_0(t) \otimes I^{\otimes (j - r)}$. -/
def carlemanADown {n : ℕ} (f0 : Fin n → ℝ) (j : ℕ)
    (w : (Fin j → Fin n) → ℝ) : (Fin (j + 1) → Fin n) → ℝ :=
  fun α ↦ ∑ r : Fin (j + 1), f0 (α r) * w (α ∘ r.succAbove)

/-- Action of `carlemanAUp` on `tensorPow u (j + 1)`. -/
private theorem carlemanAUp_tensorPow {n : ℕ} (F2 : Matrix (Fin n) (Fin n × Fin n) ℝ) (j : ℕ)
    (u : Fin n → ℝ) (α : Fin j → Fin n) :
    carlemanAUp F2 j (tensorPow u (j + 1)) α =
      ∑ r : Fin j, (∑ p : Fin n × Fin n, F2 (α r) p * (u p.1 * u p.2)) *
        ∏ m ∈ Finset.univ.erase r, u (α m) := by
  unfold carlemanAUp
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tensorPow_insertPair]; ring

/-- Action of `carlemanADiag` on `tensorPow u j`. -/
private theorem carlemanADiag_tensorPow {n : ℕ} (F1 : Matrix (Fin n) (Fin n) ℝ) (j : ℕ)
    (u : Fin n → ℝ) (α : Fin j → Fin n) :
    carlemanADiag F1 j (tensorPow u j) α =
      ∑ r : Fin j, (∑ k : Fin n, F1 (α r) k * u k) *
        ∏ m ∈ Finset.univ.erase r, u (α m) := by
  unfold carlemanADiag
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hupd : tensorPow u j (Function.update α r k) =
      u k * ∏ m ∈ Finset.univ.erase r, u (α m) := by
    unfold tensorPow
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
  rw [hupd]; ring

/-- Action of `carlemanADown` on `tensorPow u j`. -/
private theorem carlemanADown_tensorPow {n : ℕ} (f0 : Fin n → ℝ) (j : ℕ)
    (u : Fin n → ℝ) (α : Fin (j + 1) → Fin n) :
    carlemanADown f0 j (tensorPow u j) α =
      ∑ r : Fin (j + 1), f0 (α r) * ∏ m ∈ Finset.univ.erase r, u (α m) := by
  unfold carlemanADown tensorPow
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  refine Finset.prod_bij (fun k _ ↦ r.succAbove k) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne r k, Finset.mem_univ _⟩
  · intro k1 _ k2 _ heq; exact Fin.succAbove_right_injective heq
  · intro m hm
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
    exact ⟨k, Finset.mem_univ _, hk⟩
  · intro k _; rfl

/-- **Carleman Linearization Differentiation Theorem (`eq:Carleman_equation`)**:
If $u(t) \in \mathbb{R}^n$ satisfies the quadratic ODE $\dot{u} = F_2 u^{\otimes 2} + F_1 u +
F_0(t)$ at time $t$, then for every order $j = m + 1 \ge 1$ and every multi-index $\alpha$,
$\frac{d}{dt} u^{\otimes (m+1)}_\alpha =
(A_{m+2}^{m+1} u^{\otimes (m+2)} + A_{m+1}^{m+1} u^{\otimes (m+1)} +
A_m^{m+1} u^{\otimes m})_\alpha$.
At $m = 0$, the last term equals $F_0(t)_{\alpha_0}$ (the inhomogeneous vector $b(t)$). -/
theorem carleman_hierarchy_hasDerivAt {n : ℕ}
    {F2 : Matrix (Fin n) (Fin n × Fin n) ℝ} {F1 : Matrix (Fin n) (Fin n) ℝ}
    {F0 : ℝ → Fin n → ℝ} {u : ℝ → Fin n → ℝ} {t : ℝ}
    (hode : SatisfiesQuadraticODE F2 F1 F0 u t) (m : ℕ) (α : Fin (m + 1) → Fin n) :
    HasDerivAt (fun s ↦ tensorPow (u s) (m + 1) α)
      (carlemanAUp F2 (m + 1) (tensorPow (u t) (m + 2)) α +
        carlemanADiag F1 (m + 1) (tensorPow (u t) (m + 1)) α +
        carlemanADown (F0 t) m (tensorPow (u t) m) α) t := by
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin (m + 1))))
    (f := fun r s ↦ u s (α r))
    (f' := fun r ↦ (∑ p : Fin n × Fin n, F2 (α r) p * (u t p.1 * u t p.2)) +
      (∑ k : Fin n, F1 (α r) k * u t k) + F0 t (α r))
    (fun r _ ↦ hode (α r))
  change HasDerivAt (fun x ↦ ∏ i, u x (α i)) _ t
  convert hprod using 1
  rw [carlemanAUp_tensorPow, carlemanADiag_tensorPow, carlemanADown_tensorPow,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by simp only [smul_eq_mul]; ring

/-- Dimension of the order-$N$ truncated Carleman matrix (`eq:Dim_A`):
$\mathrm{Dim}(A) = \sum_{j=1}^N n^j$. -/
def carlemanDim (n N : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 N, n ^ j

/-- Exact geometric-series identity (`eq:Dim_A`):
$(n - 1) \cdot \mathrm{Dim}(A) = n^{N + 1} - n$ for every $n \ge 1$ and $N \in \mathbb{N}$. -/
theorem carlemanDim_mul_sub_one {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (n - 1) * carlemanDim n N = n ^ (N + 1) - n := by
  induction N with
  | zero =>
    simp [carlemanDim]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    have hpow : n ≤ n ^ (N + 1) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (N + 1) := Nat.pow_le_pow_right hn (by omega)
    have hstep : (n - 1) * n ^ (N + 1) = n ^ (N + 1 + 1) - n ^ (N + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    unfold carlemanDim at ih ⊢
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih, hstep]
    have hle : n ^ (N + 1) ≤ n ^ (N + 1 + 1) := Nat.pow_le_pow_right hn (by omega)
    omega

/-- Real closed-form formula (`eq:Dim_A`): for $n \ge 2$,
$\mathrm{Dim}(A) = \frac{n^{N+1} - n}{n - 1}$. -/
theorem carlemanDim_real_eq {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    (carlemanDim n N : ℝ) = ((n : ℝ) ^ (N + 1) - (n : ℝ)) / ((n : ℝ) - 1) := by
  have hnat := carlemanDim_mul_sub_one (by omega : 1 ≤ n) N
  have hpow : n ≤ n ^ (N + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcast : (((n - 1 : ℕ) : ℝ)) * (carlemanDim n N : ℝ) =
      ((n ^ (N + 1) - n : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hpow] at hcast
  push_cast at hcast
  have hne : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [eq_div_iff hne, mul_comm]
  exact hcast

/-- Implicit Euler equivalence (`eq:Carleman_linear_system`): for $\Delta t \ne 0$,
$\frac{\vec{y}^{k+1} - \vec{y}^k}{\Delta t} = A \vec{y}^{k+1} + b \iff
(I - \Delta t A) \vec{y}^{k+1} = \vec{y}^k + \Delta t b$. -/
theorem carleman_implicit_euler_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (yPrev yNext b : ι → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    (Δt⁻¹ • (yNext - yPrev) = A *ᵥ yNext + b) ↔
    ((1 - Δt • A) *ᵥ yNext = yPrev + Δt • b) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor
  · intro h
    have h1 := congrArg (Δt • ·) h
    simp only [smul_smul, mul_inv_cancel₀ hΔt, one_smul, smul_add] at h1
    ext i
    have hi := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hΔt]
    linarith

/-! ### 1D Burgers' Equation & Order-$N=2$ Carleman Matrix (Appendix F & §4.3) -/

/-- Diffusion parameter $\lambda_1 = \nu / \Delta x^2$ (`main.tex:672`). -/
noncomputable def burgersLambda1 (ν Δx : ℝ) : ℝ :=
  ν / Δx ^ 2

/-- Convection parameter $\lambda_2 = -1 / (2\Delta x)$ (`main.tex:672`). -/
noncomputable def burgersLambda2 (Δx : ℝ) : ℝ :=
  -(1 / (2 * Δx))

/-- Linear diffusion matrix $F_1 \in \mathbb{R}^{m \times m}$ (`main.tex:674`--`685`):
tridiagonal with $-2\lambda_1$ on the diagonal and $\lambda_1$ on the $\pm 1$ off-diagonals. -/
def burgersF1 (m : ℕ) (lam1 : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -2 * lam1
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then lam1
    else 0

/-- Corrected quadratic convection matrix $F_2 \in \mathbb{R}^{m \times m^2}$ matching both
`eq:Burgers_quadratic_ODE` (`main.tex:670`) and Table 1 (`table1:Burgers_operations`):
for row $i$ and pair $(a, b)$, entry is $+\lambda_2$ when $a = i, b = i + 1$, $-\lambda_2$ when
$a = i, b = i - 1$, and $0$ otherwise. -/
def burgersF2 (m : ℕ) (lam2 : ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun i p ↦
    if p.1 = i ∧ p.2.val = i.val + 1 then lam2
    else if p.1 = i ∧ p.2.val + 1 = i.val then -lam2
    else 0

/-- Literal matrix $F_2^{\mathrm{lit}}$ printed in `main.tex:689`--`698`, with opposite signs
($-\lambda_2$ at $(i, i+1)$ and $+\lambda_2$ at $(i, i-1)$). -/
def burgersF2Literal (m : ℕ) (lam2 : ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun i p ↦
    if p.1 = i ∧ p.2.val = i.val + 1 then -lam2
    else if p.1 = i ∧ p.2.val + 1 = i.val then lam2
    else 0

/-- Entrywise characterization of `burgersF1`. -/
theorem burgersF1_apply (m : ℕ) (lam1 : ℝ) (i j : Fin m) :
    burgersF1 m lam1 i j =
      if i = j then -2 * lam1
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then lam1
      else 0 := by
  simp [burgersF1]

/-- Entrywise characterization of `burgersF2`. -/
theorem burgersF2_apply (m : ℕ) (lam2 : ℝ) (i : Fin m) (p : Fin m × Fin m) :
    burgersF2 m lam2 i p =
      if p.1 = i ∧ p.2.val = i.val + 1 then lam2
      else if p.1 = i ∧ p.2.val + 1 = i.val then -lam2
      else 0 := by
  simp [burgersF2]

/-- Entrywise characterization of `burgersF2Literal`. -/
theorem burgersF2Literal_apply (m : ℕ) (lam2 : ℝ) (i : Fin m) (p : Fin m × Fin m) :
    burgersF2Literal m lam2 i p =
      if p.1 = i ∧ p.2.val = i.val + 1 then -lam2
      else if p.1 = i ∧ p.2.val + 1 = i.val then lam2
      else 0 := by
  simp [burgersF2Literal]

/-- **Source Note #3 Disproof (`main.tex:672` vs. `main.tex:689`--`698`)**:
With $\lambda_2 = -1/(2\Delta x)$ (`main.tex:672`), the literal $F_2$ printed in
`main.tex:689`--`698` yields the **opposite sign** $+\frac{1}{2\Delta x} u_i(u_{i+1} - u_{i-1})$
to `eq:Burgers_quadratic_ODE` (`main.tex:670`, $-\frac{1}{2\Delta x} u_i(u_{i+1} - u_{i-1})$).
At the benchmark spacing $\Delta x = 1/6$ ($m = 5$, $\lambda_2 = -3$) and vector
$u = [1, 1, 0, 0, 0]^T$, row $0$ of $F_2^{\mathrm{lit}} u^{\otimes 2}$ evaluates to $+3$, whereas
`eq:Burgers_quadratic_ODE` and corrected `burgersF2` both give $-3$. -/
theorem burgersF2_literal_sign_mismatch :
    let lam2 := burgersLambda2 (1 / 6)
    let u : Fin 5 → ℝ := ![1, 1, 0, 0, 0]
    let u2 : Fin 5 × Fin 5 → ℝ := fun p ↦ u p.1 * u p.2
    (burgersF2Literal 5 lam2 *ᵥ u2) 0 = 3 ∧
    (burgersF2 5 lam2 *ᵥ u2) 0 = -3 ∧
    -(1 / (2 * (1 / 6 : ℝ))) * u 0 * (u 1 - 0) = -3 ∧
    (burgersF2Literal 5 lam2 *ᵥ u2) 0 ≠ -(1 / (2 * (1 / 6 : ℝ))) * u 0 * (u 1 - 0) := by
  intro lam2 u u2
  have hlam2 : lam2 = -3 := by unfold lam2 burgersLambda2; norm_num
  have hlit : (burgersF2Literal 5 lam2 *ᵥ u2) 0 = 3 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Fin.sum_univ_five, burgersF2Literal_apply, u2, u, hlam2]
  have hcorr : (burgersF2 5 lam2 *ᵥ u2) 0 = -3 := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Fin.sum_univ_five, burgersF2_apply, u2, u, hlam2]
  refine ⟨hlit, hcorr, ?_, ?_⟩
  · simp [u]; norm_num
  · rw [hlit]; simp [u]; norm_num

/-- Exact equivalence between the central-difference spatial discretization of Burgers' equation
(`eq:Burgers_quadratic_ODE`) with Dirichlet BCs $u_0 = u_{m+1} = 0$ and the matrix form
$F_1 \vec{u} + F_2 \vec{u}^{\otimes 2}$ using corrected `burgersF2`. -/
theorem burgers_spatial_discretization_eq (m : ℕ) (ν Δx : ℝ)
    (uFull : ℕ → ℝ) (hleft : uFull 0 = 0) (hright : uFull (m + 1) = 0) (i : Fin m) :
    let u : Fin m → ℝ := fun k ↦ uFull (k.val + 1)
    let u2 : Fin m × Fin m → ℝ := fun p ↦ u p.1 * u p.2
    (burgersF1 m (burgersLambda1 ν Δx) *ᵥ u) i +
        (burgersF2 m (burgersLambda2 Δx) *ᵥ u2) i =
      (ν / Δx ^ 2) * (uFull (i.val + 2) - 2 * uFull (i.val + 1) + uFull i.val) -
        (1 / (2 * Δx)) * uFull (i.val + 1) * (uFull (i.val + 2) - uFull i.val) := by
  intro u u2
  have hF1 : (burgersF1 m (burgersLambda1 ν Δx) *ᵥ u) i =
      burgersLambda1 ν Δx * (uFull (i.val + 2) - 2 * uFull (i.val + 1) + uFull i.val) := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∑ j : Fin m, burgersF1 m (burgersLambda1 ν Δx) i j * u j =
        -2 * burgersLambda1 ν Δx * u i +
        (if h1 : i.val + 1 < m then burgersLambda1 ν Δx * u ⟨i.val + 1, h1⟩ else 0) +
        (if h2 : 0 < i.val then burgersLambda1 ν Δx * u ⟨i.val - 1, by omega⟩ else 0) := by
      have hterm : ∀ j : Fin m, burgersF1 m (burgersLambda1 ν Δx) i j * u j =
          (if j = i then -2 * burgersLambda1 ν Δx * u j else 0) +
          (if i.val + 1 = j.val then burgersLambda1 ν Δx * u j else 0) +
          (if j.val + 1 = i.val then burgersLambda1 ν Δx * u j else 0) := by
        intro j
        rw [burgersF1_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · have hji : j ≠ i := Ne.symm hij
          by_cases h1 : i.val + 1 = j.val
          · have h2 : j.val + 1 ≠ i.val := by omega
            simp [hij, hji, h1, h2]
          · by_cases h2 : j.val + 1 = i.val
            · simp [hij, hji, h1, h2]
            · simp [hij, hji, h1, h2]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp
        · by_cases h1 : i.val + 1 < m
          · simp only [h1, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨i.val + 1, h1⟩]
            · simp
            · intro j _ hne
              have : i.val + 1 ≠ j.val := fun hv ↦ hne (Fin.ext hv.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [h1, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have : i.val + 1 ≠ j.val := by omega
            simp [this]
      · by_cases h2 : 0 < i.val
        · simp only [h2, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have : i.val - 1 + 1 = i.val := by omega
            simp [this]
          · intro j _ hne
            have : j.val + 1 ≠ i.val := fun hv ↦ hne (Fin.ext (show j.val = i.val - 1 by omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [h2, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have : j.val + 1 ≠ i.val := by omega
          simp [this]
    rw [hsplit]
    have hplus : (if h1 : i.val + 1 < m then burgersLambda1 ν Δx * u ⟨i.val + 1, h1⟩ else 0) =
        burgersLambda1 ν Δx * uFull (i.val + 2) := by
      by_cases h1 : i.val + 1 < m
      · simp [h1, u]
      · have hm : i.val + 2 = m + 1 := by omega
        simp [h1, hm, hright]
    have hminus : (if h2 : 0 < i.val then burgersLambda1 ν Δx * u ⟨i.val - 1, by omega⟩ else 0) =
        burgersLambda1 ν Δx * uFull i.val := by
      by_cases h2 : 0 < i.val
      · have hsub : i.val - 1 + 1 = i.val := by omega
        simp [h2, u, hsub]
      · have hi0 : i.val = 0 := by omega
        simp [hi0, hleft]
    rw [hplus, hminus]
    simp only [u]; ring
  have hF2 : (burgersF2 m (burgersLambda2 Δx) *ᵥ u2) i =
      burgersLambda2 Δx * uFull (i.val + 1) * (uFull (i.val + 2) - uFull i.val) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · have hterm : ∀ b : Fin m, burgersF2 m (burgersLambda2 Δx) i (i, b) * u2 (i, b) =
          (if b.val = i.val + 1 then burgersLambda2 Δx * (u i * u b) else 0) +
          (if b.val + 1 = i.val then -burgersLambda2 Δx * (u i * u b) else 0) := by
        intro b
        rw [burgersF2_apply]
        by_cases h1 : b.val = i.val + 1
        · have h2 : i.val + 1 + 1 ≠ i.val := by omega
          simp [h1, h2, u2]
        · by_cases h2 : b.val + 1 = i.val
          · simp [h1, h2, u2]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_add_distrib]
      have hplus : (∑ b : Fin m, if b.val = i.val + 1 then burgersLambda2 Δx * (u i * u b) else 0) =
          burgersLambda2 Δx * (uFull (i.val + 1) * uFull (i.val + 2)) := by
        by_cases h1 : i.val + 1 < m
        · rw [Finset.sum_eq_single ⟨i.val + 1, h1⟩]
          · simp [u]
          · intro b _ hne
            have : b.val ≠ i.val + 1 := fun hv ↦ hne (Fin.ext hv)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hm : i.val + 2 = m + 1 := by omega
          rw [hm, hright, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have : b.val ≠ i.val + 1 := by omega
          simp [this]
      have hminus :
          (∑ b : Fin m, if b.val + 1 = i.val then -burgersLambda2 Δx * (u i * u b) else 0) =
          -burgersLambda2 Δx * (uFull (i.val + 1) * uFull i.val) := by
        by_cases h2 : 0 < i.val
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have hsub : i.val - 1 + 1 = i.val := by omega
            simp [u, hsub]
          · intro b _ hne
            have : b.val + 1 ≠ i.val := fun hv ↦ hne (Fin.ext (show b.val = i.val - 1 by omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hi0 : i.val = 0 := by omega
          rw [hi0, hleft, mul_zero, mul_zero]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp
      rw [hplus, hminus]; ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [burgersF2_apply, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hF1, hF2]
  unfold burgersLambda1 burgersLambda2
  ring

/-- Order-$N=2$ Carleman matrix $A \in \mathbb{R}^{(m + m^2) \times (m + m^2)}$ for Burgers'
equation (`eq:A_truncation`):
$A = \begin{bmatrix} F_1 & F_2 \\ 0 & F_1 \otimes I + I \otimes F_1 \end{bmatrix}$
(with $A_1^2 = 0$ since $F_0 = 0$). -/
def burgersCarlemanA (m : ℕ) (lam1 lam2 : ℝ) :
    Matrix (Fin (m + m * m)) (Fin (m + m * m)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < m then
      if hj : j.val < m then
        burgersF1 m lam1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        let idx := j.val - m
        let a := idx / m
        let b := idx % m
        have hm0 : 0 < m := by omega
        have ha : a < m := Nat.div_lt_of_lt_mul (by omega)
        have hb : b < m := Nat.mod_lt _ hm0
        burgersF2 m lam2 ⟨i.val, hi⟩ (⟨a, ha⟩, ⟨b, hb⟩)
    else
      if hj : j.val < m then
        0
      else
        let rIdx := i.val - m
        let cIdx := j.val - m
        have hm0 : 0 < m := by
          by_contra h
          have : m = 0 := by omega
          subst this; omega
        let r1 := rIdx / m
        let r2 := rIdx % m
        let c1 := cIdx / m
        let c2 := cIdx % m
        have hr1 : r1 < m := Nat.div_lt_of_lt_mul (by omega)
        have hr2 : r2 < m := Nat.mod_lt _ hm0
        have hc1 : c1 < m := Nat.div_lt_of_lt_mul (by omega)
        have hc2 : c2 < m := Nat.mod_lt _ hm0
        (if r2 = c2 then burgersF1 m lam1 ⟨r1, hr1⟩ ⟨c1, hc1⟩ else 0) +
          (if r1 = c1 then burgersF1 m lam1 ⟨r2, hr2⟩ ⟨c2, hc2⟩ else 0)

/-- Entrywise characterization of `burgersCarlemanA`. -/
theorem burgersCarlemanA_apply (m : ℕ) (lam1 lam2 : ℝ) (i j : Fin (m + m * m)) :
    burgersCarlemanA m lam1 lam2 i j =
      if hi : i.val < m then
        if hj : j.val < m then
          burgersF1 m lam1 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else
          have hm0 : 0 < m := by omega
          burgersF2 m lam2 ⟨i.val, hi⟩
            (⟨(j.val - m) / m, Nat.div_lt_of_lt_mul (by omega)⟩,
             ⟨(j.val - m) % m, Nat.mod_lt _ hm0⟩)
      else
        if hj : j.val < m then
          0
        else
          have hm0 : 0 < m := by
            by_contra h
            have : m = 0 := by omega
            subst this; omega
          (if (i.val - m) % m = (j.val - m) % m then
              burgersF1 m lam1
                ⟨(i.val - m) / m, Nat.div_lt_of_lt_mul (by omega)⟩
                ⟨(j.val - m) / m, Nat.div_lt_of_lt_mul (by omega)⟩
            else 0) +
          (if (i.val - m) / m = (j.val - m) / m then
              burgersF1 m lam1
                ⟨(i.val - m) % m, Nat.mod_lt _ hm0⟩
                ⟨(j.val - m) % m, Nat.mod_lt _ hm0⟩
            else 0) := by
  simp [burgersCarlemanA]

/-- The bottom-left block $A_1^2$ of `burgersCarlemanA` vanishes identically (`main.tex:708`,
since $F_0 = 0$). -/
theorem burgersCarlemanA_bottomLeft_zero (m : ℕ) (lam1 lam2 : ℝ) {i j : Fin (m + m * m)}
    (hi : m ≤ i.val) (hj : j.val < m) :
    burgersCarlemanA m lam1 lam2 i j = 0 := by
  have hnot : ¬ i.val < m := by omega
  simp [burgersCarlemanA_apply, hnot, hj]

/-- Implicit Burgers' Carleman linear-system matrix $L = I - \Delta t A$
(`eq:Carleman_linear_system`, §4.3). -/
def burgersMatrixL (m : ℕ) (lam1 lam2 Δt : ℝ) :
    Matrix (Fin (m + m * m)) (Fin (m + m * m)) ℝ :=
  1 - Δt • burgersCarlemanA m lam1 lam2

/-- Entrywise evaluation of `burgersMatrixL`. -/
theorem burgersMatrixL_apply (m : ℕ) (lam1 lam2 Δt : ℝ) (i j : Fin (m + m * m)) :
    burgersMatrixL m lam1 lam2 Δt i j =
      (if i = j then 1 else 0) - Δt * burgersCarlemanA m lam1 lam2 i j := by
  simp [burgersMatrixL, Matrix.one_apply]

/-- Exact verification of the $30 \times 30$ Burgers' benchmark parameters (`sec:Burgers_equation`,
$S = 7$, $m = 5$, $\Delta x = 1/6$, $\nu = 0.01$, $\Delta t = 0.1$, $N = 2$):
$\mathrm{Dim}(A) = 30$, $\lambda_1 = 0.36$, $\lambda_2 = -3$, and key entries of
$L^\dagger = L^T$ match Table 1 (`a_2 = 1.072`, `a_3 = 1.144`, `a_1 = -0.036`, `a_6 = +0.3`,
`a_7 = -0.3`). -/
theorem burgers_benchmark_30x30 :
    carlemanDim 5 2 = 30 ∧
    burgersLambda1 (1 / 100) (1 / 6) = 9 / 25 ∧
    burgersLambda2 (1 / 6) = -3 ∧
    let L := burgersMatrixL 5 (9 / 25) (-3) (1 / 10)
    L 0 0 = 134 / 125 ∧
    L 5 5 = 143 / 125 ∧
    L 0 1 = -(9 / 250) ∧
    L 0 6 = 3 / 10 ∧
    L 1 10 = -(3 / 10) ∧
    L 5 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · unfold burgersLambda1; norm_num
  · unfold burgersLambda2; norm_num
  · simp [burgersMatrixL, burgersCarlemanA_apply, burgersF1_apply]; norm_num
  · simp [burgersMatrixL, burgersCarlemanA_apply, burgersF1_apply]; norm_num
  · simp [burgersMatrixL, burgersCarlemanA_apply, burgersF1_apply]; norm_num
  · simp [burgersMatrixL, burgersCarlemanA_apply, burgersF2_apply]; norm_num
  · simp [burgersMatrixL, burgersCarlemanA_apply, burgersF2_apply]; norm_num
  · simp [burgersMatrixL, burgersCarlemanA_apply]

end Papers.arxiv_2510_06837
