module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Context Spaces, Pointer Algebras, and Internal Cartan Charges (`arXiv:2512.12944v1`, §§1–2)

Formalizes the foundational objects of N–Q–S intrinsic geometry from Sections 1 and 2 of
Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A Riemannian-Style Framework
for Quantum Channels* (`arXiv:2512.12944v1`):

- **Context spaces** (`ContextGraph`): finite undirected graphs (`SimpleGraph V`) equipped with
  symmetric non-negative ghost-coupling edge weights `w : V → V → ℝ`.
- **Pointer algebras and internal symmetries**: finite-dimensional matrix C⋆-algebras
  `Matrix n n ℂ`, unitary conjugation `*`-automorphisms via canonical `Matrix.unitaryChannel`,
  mutually commuting Hermitian Cartan generators `{H_a}` (`IsCartanFamily`), and real Cartan
  charges `q_a(ρ) = Re Tr(ρ H_a)` (`cartanCharge`, `cartanChargeVec`) together with symmetry
  invariance and Frobenius norm bounds.

## Main declarations

- `ContextGraph`: undirected context graph with symmetric non-negative coupling weights.
- `IsCartanFamily`: predicate for mutually commuting Hermitian Cartan generators.
- `cartanCharge`, `cartanChargeVec`: Cartan expectation values in `ℝ` and
  `EuclideanSpace ℝ (Fin r)`.
- `cartanCharge_unitaryChannel_of_commute`: invariance of Cartan charges under unitary symmetries
  commuting with the Cartan generators.
- `abs_cartanCharge_le_frobenius`: Frobenius-norm bound on Cartan charges.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`):
- Section 1 (`\label{def:NQS-architecture}`): structural context/pointer/charge components.
- Section 2 (Context space, Pointer algebra and internal symmetry): `ContextGraph`,
  `IsCartanFamily`, `cartanCharge`, `cartanChargeVec`.
- Section 5 (Definition 5.1, Context graph and weights): `ContextGraph`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_12944

/-! ### Section 1: Context Graphs and Coupling Weights -/

/-- A finite undirected context graph `G` equipped with symmetric non-negative ghost-coupling
weights `w u v` supported on edges of `G`. -/
@[ext]
structure ContextGraph (V : Type*) [Fintype V] where
  /-- Underlying undirected adjacency graph on contexts. -/
  graph : SimpleGraph V
  /-- Symmetric non-negative ghost-coupling strength between contexts. -/
  weight : V → V → ℝ
  /-- Symmetry of ghost couplings `w_{CC'} = w_{C'C}`. -/
  weight_symm : ∀ u v : V, weight u v = weight v u
  /-- Non-negativity of ghost couplings `w_{CC'} ≥ 0`. -/
  weight_nonneg : ∀ u v : V, 0 ≤ weight u v
  /-- Coupling weights vanish off edges of `graph`. -/
  weight_eq_zero_of_not_adj : ∀ u v : V, ¬ graph.Adj u v → weight u v = 0

namespace ContextGraph

variable {V : Type*} [Fintype V] (C : ContextGraph V)

@[simp]
theorem weight_self (u : V) : C.weight u u = 0 :=
  C.weight_eq_zero_of_not_adj u u (C.graph.loopless.irrefl u)

theorem weight_comm (u v : V) : C.weight u v = C.weight v u :=
  C.weight_symm u v

end ContextGraph

/-! ### Section 2: Pointer Algebras, Unitary Symmetries, and Cartan Charges -/

section CartanCharges

variable {n : Type*} [Fintype n]

/-- A family `{H_a}_{a ∈ Fin r}` of pointer observables is a *Cartan family* if every `H_a` is
Hermitian (self-adjoint) and any two generators commute. -/
def IsCartanFamily {r : ℕ} (H : Fin r → Matrix n n ℂ) : Prop :=
  (∀ a : Fin r, (H a).IsHermitian) ∧ (∀ a b : Fin r, Commute (H a) (H b))

theorem isCartanFamily_def {r : ℕ} (H : Fin r → Matrix n n ℂ) :
    IsCartanFamily H = ((∀ a, (H a).IsHermitian) ∧ (∀ a b, Commute (H a) (H b))) := by rfl

@[simp]
theorem isCartanFamily_iff {r : ℕ} {H : Fin r → Matrix n n ℂ} :
    IsCartanFamily H ↔ (∀ a, (H a).IsHermitian) ∧ (∀ a b, Commute (H a) (H b)) := by
  exact Iff.rfl

/-- The `a`-th Cartan charge `q_a(ρ) = Re Tr(ρ H_a)` of a state or operator `ρ`. -/
noncomputable def cartanCharge {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (a : Fin r) : ℝ :=
  RCLike.re (ρ * H a).trace

theorem cartanCharge_def {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ : Matrix n n ℂ) (a : Fin r) :
    cartanCharge H ρ a = RCLike.re (ρ * H a).trace := by rfl

@[simp]
theorem cartanCharge_zero {r : ℕ} (H : Fin r → Matrix n n ℂ) (a : Fin r) :
    cartanCharge H 0 a = 0 := by
  simp [cartanCharge_def]

@[simp]
theorem cartanCharge_add {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ₁ ρ₂ : Matrix n n ℂ) (a : Fin r) :
    cartanCharge H (ρ₁ + ρ₂) a = cartanCharge H ρ₁ a + cartanCharge H ρ₂ a := by
  simp [cartanCharge_def, Matrix.add_mul, Matrix.trace_add]

@[simp]
theorem cartanCharge_sub {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ₁ ρ₂ : Matrix n n ℂ) (a : Fin r) :
    cartanCharge H (ρ₁ - ρ₂) a = cartanCharge H ρ₁ a - cartanCharge H ρ₂ a := by
  simp [cartanCharge_def, Matrix.sub_mul, Matrix.trace_sub]

@[simp]
theorem cartanCharge_smul {r : ℕ} (H : Fin r → Matrix n n ℂ) (c : ℝ) (ρ : Matrix n n ℂ)
    (a : Fin r) :
    cartanCharge H (c • ρ) a = c * cartanCharge H ρ a := by
  have hsmul : (c • ρ) * H a = (c : ℂ) • (ρ * H a) := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  simp [cartanCharge_def, hsmul, Matrix.trace_smul]

/-- The Cartan charge vector `q(ρ) ∈ EuclideanSpace ℝ (Fin r)` associated with `{H_a}`. -/
noncomputable def cartanChargeVec {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun a ↦ cartanCharge H ρ a)

@[simp]
theorem cartanChargeVec_apply {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ : Matrix n n ℂ) (a : Fin r) :
    cartanChargeVec H ρ a = cartanCharge H ρ a := by rfl

@[simp]
theorem cartanChargeVec_sub {r : ℕ} (H : Fin r → Matrix n n ℂ) (ρ₁ ρ₂ : Matrix n n ℂ) :
    cartanChargeVec H (ρ₁ - ρ₂) = cartanChargeVec H ρ₁ - cartanChargeVec H ρ₂ := by
  ext a
  simp

/-- Cartan charges are invariant under any internal unitary symmetry `U` (acting via
`Matrix.unitaryChannel`) that commutes with the Cartan generator `H_a`. -/
theorem cartanCharge_unitaryChannel_of_commute [DecidableEq n] {r : ℕ}
    (H : Fin r → Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) (a : Fin r)
    (hcomm : Commute (U : Matrix n n ℂ) (H a)) :
    cartanCharge H (Matrix.unitaryChannel (U : Matrix n n ℂ) ρ) a = cartanCharge H ρ a := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have htr : (Matrix.unitaryChannel (U : Matrix n n ℂ) ρ * H a).trace = (ρ * H a).trace := by
    rw [Matrix.unitaryChannel_apply]
    calc
      ((U : Matrix n n ℂ) * ρ * (U : Matrix n n ℂ)ᴴ * H a).trace
        = ((U : Matrix n n ℂ) * ρ * ((U : Matrix n n ℂ)ᴴ * H a)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (((U : Matrix n n ℂ)ᴴ * H a) * ((U : Matrix n n ℂ) * ρ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((U : Matrix n n ℂ)ᴴ * (H a * (U : Matrix n n ℂ)) * ρ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * H a) * ρ).trace := by
          rw [hcomm.eq]
      _ = (((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * (H a * ρ)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (H a * ρ).trace := by rw [hU, Matrix.one_mul]
      _ = (ρ * H a).trace := Matrix.trace_mul_comm (H a) ρ
  simp only [cartanCharge_def, htr]

/-- Entrywise Frobenius bound for a single Cartan charge `|q_a(ρ)| ≤ ‖H_a‖_F * ‖ρ‖_F`. -/
theorem abs_cartanCharge_le_frobenius {r : ℕ} (H : Fin r → Matrix n n ℂ)
    (ρ : Matrix n n ℂ) (a : Fin r) :
    let := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := n) (α := ℂ)
    |cartanCharge H ρ a| ≤ ‖H a‖ * ‖ρ‖ := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := n) (α := ℂ)
  have h1 : |RCLike.re (ρ * H a).trace| ≤ ‖(ρ * H a).trace‖ := Complex.abs_re_le_norm _
  have h2 : ‖(ρ * H a).trace‖ ≤ ∑ i : n, ‖(ρ * H a) i i‖ := by
    simpa [Matrix.trace] using norm_sum_le (Finset.univ : Finset n) (fun i ↦ (ρ * H a) i i)
  have h3 : ∑ i : n, ‖(ρ * H a) i i‖ ≤ ∑ i : n, ∑ j : n, ‖ρ i j‖ * ‖H a j i‖ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by simp)
  have hcs :
      (∑ i : n, ∑ j : n, ‖H a j i‖ * ‖ρ i j‖) ^ 2 ≤
        (∑ i : n, ∑ j : n, ‖H a j i‖ ^ 2) * (∑ i : n, ∑ j : n, ‖ρ i j‖ ^ 2) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : n × n ↦ ‖H a p.2 p.1‖) (fun p : n × n ↦ ‖ρ p.1 p.2‖)
  have hswap : ∑ i : n, ∑ j : n, ‖H a j i‖ ^ 2 = ∑ i : n, ∑ j : n, ‖H a i j‖ ^ 2 :=
    Finset.sum_comm
  have hfrobH : ‖H a‖ = Real.sqrt (∑ i : n, ∑ j : n, ‖H a i j‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def]
    norm_num [Real.rpow_two, Real.sqrt_eq_rpow]
  have hfrobρ : ‖ρ‖ = Real.sqrt (∑ i : n, ∑ j : n, ‖ρ i j‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def]
    norm_num [Real.rpow_two, Real.sqrt_eq_rpow]
  have hsum_comm :
      ∑ i : n, ∑ j : n, ‖ρ i j‖ * ‖H a j i‖ = ∑ i : n, ∑ j : n, ‖H a j i‖ * ‖ρ i j‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcs_sqrt :
      ∑ i : n, ∑ j : n, ‖H a j i‖ * ‖ρ i j‖ ≤ ‖H a‖ * ‖ρ‖ := by
    rw [hfrobH, hfrobρ, ← hswap, ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans (h2.trans (h3.trans (by rw [hsum_comm]; exact hcs_sqrt)))

end CartanCharges

end Papers.arxiv_2512_12944
