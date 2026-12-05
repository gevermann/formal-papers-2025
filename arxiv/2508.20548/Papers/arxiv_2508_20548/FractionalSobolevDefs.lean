module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Definitions and Algebraic Structure of Nonarchimedean Fractional Sobolev Spaces

Formalization of the definitions in Section 3 (`\eqref{3-1}`, `\eqref{3-2}`) of Alexandra V.
Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong solutions*
(`arXiv:2508.20548v1`) under standard Lean axioms.

Over a nonarchimedean local field $K$ with ultrametric supremum norm $\lVert \cdot \rVert_{K^n}$
on $K^n$, normalized product Haar measure $\mu_{K^n}$, closed ball $\Omega = B_N(K^n)$, weight
$\rho : K^n \to \mathbb{R}$, and fractional order $\alpha \in \mathbb{R}$, this module defines:

1. The off-complement integration domain $(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)$,
   the nonlocal Neumann Gagliardo bilinear form, and the weighted fractional Sobolev squared norm
   and inner product.
2. The membership predicate `MemFractionalSobolev` and quotient space `FractionalSobolevSpace`
   $H^\alpha_{B_N(K^n), \rho}$ modulo $\mu_{K^n}$-almost-everywhere equality, together with its
   real vector space structure.

## Main declarations

* `Papers.arxiv_2508_20548.offComplDomain`,
  `Papers.arxiv_2508_20548.measurableSet_offComplDomain`: off-complement integration domain
  $(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)$.
* `Papers.arxiv_2508_20548.gagliardoEnergy`, `Papers.arxiv_2508_20548.sobolevNormSq`,
  `Papers.arxiv_2508_20548.sobolevInner`: nonlocal Gagliardo bilinear energy and weighted
  fractional Sobolev squared norm and inner product.
* `Papers.arxiv_2508_20548.MemFractionalSobolev`,
  `Papers.arxiv_2508_20548.FractionalSobolevSpace`: membership predicate and quotient carrier
  for $H^\alpha_{B_N(K^n), \rho}$ with `AddCommGroup` and `Module ℝ` instances.

## Source correspondence

* `Neumann_AK-10.tex`:
  - `\eqref{3-1}`, `\eqref{3-2}`: `offComplDomain`, `gagliardoEnergy`, `sobolevNormSq`,
    `sobolevInner`, `MemFractionalSobolev`, `FractionalSobolevSpace`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2508_20548

/-! ### Off-Complement Domain and Gagliardo Bilinear Energy -/

section OffComplDomain

/-- The off-complement integration domain $(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)$
consisting of pairs $(x, y) \in K^n \times K^n$ with $x \in \Omega$ or $y \in \Omega$. -/
def offComplDomain {K : Type*} (n : ℕ) (Ω : Set (Fin n → K)) :
    Set ((Fin n → K) × (Fin n → K)) :=
  (Ωᶜ ×ˢ Ωᶜ)ᶜ

theorem offComplDomain_def {K : Type*} (n : ℕ) (Ω : Set (Fin n → K)) :
    offComplDomain n Ω = (Ωᶜ ×ˢ Ωᶜ)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_offComplDomain_iff {K : Type*} {n : ℕ} {Ω : Set (Fin n → K)}
    {p : (Fin n → K) × (Fin n → K)} :
    p ∈ offComplDomain n Ω ↔ p.1 ∈ Ω ∨ p.2 ∈ Ω := by
  simp only [offComplDomain, mem_compl_iff, mem_prod, not_and_or, not_not]

/-- Whenever $\Omega \subseteq K^n$ is measurable, $(K^n \times K^n) \setminus
(\Omega^c \times \Omega^c)$ is measurable. -/
theorem measurableSet_offComplDomain {K : Type*} [MeasurableSpace K] {n : ℕ}
    {Ω : Set (Fin n → K)} (hΩ : MeasurableSet Ω) :
    MeasurableSet (offComplDomain n Ω) :=
  (hΩ.compl.prod hΩ.compl).compl

/-- Left-anchored product $\Omega \times S$ lies inside `offComplDomain n Ω`. -/
theorem prod_subset_offComplDomain_left {K : Type*} {n : ℕ} {Ω S : Set (Fin n → K)} :
    Ω ×ˢ S ⊆ offComplDomain n Ω :=
  fun _ hp ↦ mem_offComplDomain_iff.mpr (Or.inl hp.1)

/-- Right-anchored product $S \times \Omega$ lies inside `offComplDomain n Ω`. -/
theorem prod_subset_offComplDomain_right {K : Type*} {n : ℕ} {Ω S : Set (Fin n → K)} :
    S ×ˢ Ω ⊆ offComplDomain n Ω :=
  fun _ hp ↦ mem_offComplDomain_iff.mpr (Or.inr hp.2)

/-- Union decomposition $(K^n \times K^n) \setminus (\Omega^c \times \Omega^c) =
(\Omega \times K^n) \cup (K^n \times \Omega)$. -/
theorem offComplDomain_eq_union {K : Type*} (n : ℕ) (Ω : Set (Fin n → K)) :
    offComplDomain n Ω = (Ω ×ˢ univ) ∪ (univ ×ˢ Ω) := by
  ext p; simp [mem_offComplDomain_iff]

/-- Disjoint decomposition $(K^n \times K^n) \setminus (\Omega^c \times \Omega^c) =
(\Omega \times \Omega) \cup (\Omega \times \Omega^c) \cup (\Omega^c \times \Omega)$. -/
theorem offComplDomain_eq_three_pieces {K : Type*} (n : ℕ) (Ω : Set (Fin n → K)) :
    offComplDomain n Ω = (Ω ×ˢ Ω) ∪ (Ω ×ˢ Ωᶜ) ∪ (Ωᶜ ×ˢ Ω) := by
  ext ⟨x, y⟩
  simp only [mem_offComplDomain_iff, mem_union, mem_prod, mem_compl_iff]
  tauto

end OffComplDomain

section Forms

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The nonlocal Neumann Gagliardo bilinear energy
$$\iint_{(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)}
  \frac{(u(x) - u(y))(v(x) - v(y))}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy.$$ -/
noncomputable def gagliardoEnergy (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (u v : (Fin n → K) → ℝ) : ℝ :=
  ∫ p in offComplDomain n Ω,
    (u p.1 - u p.2) * (v p.1 - v p.2) /
      (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
    ∂((localVecAddHaar K n).prod (localVecAddHaar K n))

/-- Squared fractional Sobolev norm $\lVert u \rVert_{H^\alpha_{\Omega, \rho}}^2$:
$$\int_\Omega u(x)^2\, dx + \int_{K^n \setminus \Omega} \lvert \rho(x) \rvert u(x)^2\, dx
  + \iint_{(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)}
    \frac{\lvert u(x) - u(y) \rvert^2}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy.$$ -/
noncomputable def sobolevNormSq (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u : (Fin n → K) → ℝ) : ℝ :=
  (∫ x in Ω, u x ^ 2 ∂(localVecAddHaar K n)) +
    (∫ x in Ωᶜ, |ρ x| * u x ^ 2 ∂(localVecAddHaar K n)) +
    gagliardoEnergy K n α Ω u u

/-- Weighted fractional Sobolev inner product $(u, v)_{H^\alpha_{\Omega, \rho}}$:
$$\int_\Omega u(x) v(x)\, dx + \int_{K^n \setminus \Omega} \lvert \rho(x) \rvert u(x) v(x)\, dx
  + \iint_{(K^n \times K^n) \setminus (\Omega^c \times \Omega^c)}
    \frac{(u(x) - u(y))(v(x) - v(y))}{\lVert x - y \rVert_{K^n}^{n + \alpha}}\, dx\, dy.$$ -/
noncomputable def sobolevInner (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u v : (Fin n → K) → ℝ) : ℝ :=
  (∫ x in Ω, u x * v x ∂(localVecAddHaar K n)) +
    (∫ x in Ωᶜ, |ρ x| * (u x * v x) ∂(localVecAddHaar K n)) +
    gagliardoEnergy K n α Ω u v

variable {K}

theorem gagliardoEnergy_def (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K)) (u v : (Fin n → K) → ℝ) :
    gagliardoEnergy K n α Ω u v =
      ∫ p in offComplDomain n Ω,
        (u p.1 - u p.2) * (v p.1 - v p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ ((n : ℝ) + α)
        ∂((localVecAddHaar K n).prod (localVecAddHaar K n)) := by
  rfl

theorem sobolevNormSq_def (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u : (Fin n → K) → ℝ) :
    sobolevNormSq K n α Ω ρ u =
      (∫ x in Ω, u x ^ 2 ∂(localVecAddHaar K n)) +
        (∫ x in Ωᶜ, |ρ x| * u x ^ 2 ∂(localVecAddHaar K n)) +
        gagliardoEnergy K n α Ω u u := by
  rfl

theorem sobolevInner_def (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u v : (Fin n → K) → ℝ) :
    sobolevInner K n α Ω ρ u v =
      (∫ x in Ω, u x * v x ∂(localVecAddHaar K n)) +
        (∫ x in Ωᶜ, |ρ x| * (u x * v x) ∂(localVecAddHaar K n)) +
        gagliardoEnergy K n α Ω u v := by
  rfl

/-- Self-pairing `sobolevInner K n α Ω ρ u u` coincides with `sobolevNormSq K n α Ω ρ u`. -/
theorem sobolevInner_self (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u : (Fin n → K) → ℝ) :
    sobolevInner K n α Ω ρ u u = sobolevNormSq K n α Ω ρ u := by
  simp only [sobolevInner_def, sobolevNormSq_def, gagliardoEnergy_def, sq]

/-- Symmetry of `gagliardoEnergy`. -/
theorem gagliardoEnergy_symm (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K)) (u v : (Fin n → K) → ℝ) :
    gagliardoEnergy K n α Ω u v = gagliardoEnergy K n α Ω v u := by
  simp only [gagliardoEnergy_def]; congr 1 with p; ring

/-- Vanishing of `gagliardoEnergy` against a constant function on the right. -/
@[simp] theorem gagliardoEnergy_const_right (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (u : (Fin n → K) → ℝ) (c : ℝ) :
    gagliardoEnergy K n α Ω u (fun _ ↦ c) = 0 := by
  simp [gagliardoEnergy_def]

/-- Vanishing of `gagliardoEnergy` against a constant function on the left. -/
@[simp] theorem gagliardoEnergy_const_left (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (c : ℝ) (v : (Fin n → K) → ℝ) :
    gagliardoEnergy K n α Ω (fun _ ↦ c) v = 0 := by
  simp [gagliardoEnergy_def]

/-- Symmetry of `sobolevInner`. -/
theorem sobolevInner_symm (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u v : (Fin n → K) → ℝ) :
    sobolevInner K n α Ω ρ u v = sobolevInner K n α Ω ρ v u := by
  simp only [sobolevInner_def, gagliardoEnergy_symm, mul_comm]

/-- Nonnegativity of `gagliardoEnergy K n α Ω u u`. -/
theorem gagliardoEnergy_nonneg (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K)) (u : (Fin n → K) → ℝ) :
    0 ≤ gagliardoEnergy K n α Ω u u := by
  rw [gagliardoEnergy_def]
  refine setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [← sq]
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (localSupNorm_nonneg _) _)

/-- Nonnegativity of `sobolevNormSq K n α Ω ρ u`. -/
theorem sobolevNormSq_nonneg (n : ℕ) (α : ℝ) (Ω : Set (Fin n → K))
    (ρ : (Fin n → K) → ℝ) (u : (Fin n → K) → ℝ) :
    0 ≤ sobolevNormSq K n α Ω ρ u := by
  rw [sobolevNormSq_def]
  have h1 : 0 ≤ ∫ x in Ω, u x ^ 2 ∂(localVecAddHaar K n) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∫ x in Ωᶜ, |ρ x| * u x ^ 2 ∂(localVecAddHaar K n) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (abs_nonneg _) (sq_nonneg _))
  linarith [gagliardoEnergy_nonneg (K := K) n α Ω u]

end Forms

/-! ### Membership Predicate and Quotient Fractional Sobolev Space -/

section FractionalSobolevSpaceDef

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Membership predicate characterizing functions $u : K^n \to \mathbb{R}$ belonging to the
weighted fractional Sobolev space $H^\alpha_{B_N(K^n), \rho}$:
1. $u$ is $\mu_{K^n}$-a.e. strongly measurable;
2. $u \in L^2(B_N(K^n))$;
3. $\lvert \rho \rvert^{1/2} u \in L^2(K^n \setminus B_N(K^n))$;
4. $(x, y) \mapsto (u(x) - u(y)) / \lVert x - y \rVert_{K^n}^{(n + \alpha)/2} \in
   L^2((K^n \times K^n) \setminus (B_N(K^n)^c \times B_N(K^n)^c))$. -/
structure MemFractionalSobolev (n : ℕ) (α : ℝ) (N : ℤ) (ρ : (Fin n → K) → ℝ)
    (u : (Fin n → K) → ℝ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable u (localVecAddHaar K n)
  memLp_ball : MemLp u 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))
  memLp_compl : MemLp (fun x ↦ Real.sqrt |ρ x| * u x) 2
    ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ)
  memLp_offCompl : MemLp (fun p : (Fin n → K) × (Fin n → K) ↦
    (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) 2
    (((localVecAddHaar K n).prod (localVecAddHaar K n)).restrict
      (offComplDomain n (localClosedBall K n N)))

/-- Almost-everywhere equality setoid on `MemFractionalSobolev` functions. -/
@[expose] def fractionalSobolevSetoid (n : ℕ) (α : ℝ) (N : ℤ) (ρ : (Fin n → K) → ℝ) :
    Setoid {u : (Fin n → K) → ℝ // MemFractionalSobolev K n α N ρ u} where
  r u v := u.1 =ᵐ[localVecAddHaar K n] v.1
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The weighted fractional Sobolev space $H^\alpha_{B_N(K^n), \rho}$ on $K^n$ over a
nonarchimedean local field $K$, realized as the quotient of `MemFractionalSobolev` functions by
`localVecAddHaar K n`-almost-everywhere equality. -/
@[expose] def FractionalSobolevSpace (n : ℕ) (α : ℝ) (N : ℤ) (ρ : (Fin n → K) → ℝ) : Type _ :=
  Quotient (fractionalSobolevSetoid K n α N ρ)

variable {K}

theorem memFractionalSobolev_iff {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {u : (Fin n → K) → ℝ} :
    MemFractionalSobolev K n α N ρ u ↔
      AEStronglyMeasurable u (localVecAddHaar K n) ∧
      MemLp u 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) ∧
      MemLp (fun x ↦ Real.sqrt |ρ x| * u x) 2
        ((localVecAddHaar K n).restrict (localClosedBall K n N)ᶜ) ∧
      MemLp (fun p : (Fin n → K) × (Fin n → K) ↦
        (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) 2
        (((localVecAddHaar K n).prod (localVecAddHaar K n)).restrict
          (offComplDomain n (localClosedBall K n N))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Zero belongs to `MemFractionalSobolev`. -/
theorem memFractionalSobolev_zero (n : ℕ) (α : ℝ) (N : ℤ) (ρ : (Fin n → K) → ℝ) :
    MemFractionalSobolev K n α N ρ 0 := by
  refine ⟨aestronglyMeasurable_zero, MemLp.zero, ?_, ?_⟩
  · simp
  · simp

/-- Closure of `MemFractionalSobolev` under addition. -/
theorem MemFractionalSobolev.add {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {u v : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u)
    (hv : MemFractionalSobolev K n α N ρ v) :
    MemFractionalSobolev K n α N ρ (u + v) := by
  refine ⟨hu.aestronglyMeasurable.add hv.aestronglyMeasurable,
    hu.memLp_ball.add hv.memLp_ball, ?_, ?_⟩
  · have hsum : (fun x ↦ Real.sqrt |ρ x| * (u + v) x) =
        (fun x ↦ Real.sqrt |ρ x| * u x) + (fun x ↦ Real.sqrt |ρ x| * v x) := by
      ext x; simp [mul_add]
    rw [hsum]; exact hu.memLp_compl.add hv.memLp_compl
  · have hsum : (fun p : (Fin n → K) × (Fin n → K) ↦
        ((u + v) p.1 - (u + v) p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) =
        (fun p : (Fin n → K) × (Fin n → K) ↦
          (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) +
        (fun p : (Fin n → K) × (Fin n → K) ↦
          (v p.1 - v p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) := by
      ext p; simp only [Pi.add_apply]; ring
    rw [hsum]; exact hu.memLp_offCompl.add hv.memLp_offCompl

/-- Closure of `MemFractionalSobolev` under negation. -/
theorem MemFractionalSobolev.neg {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    MemFractionalSobolev K n α N ρ (-u) := by
  refine ⟨hu.aestronglyMeasurable.neg, hu.memLp_ball.neg, ?_, ?_⟩
  · have hneg : (fun x ↦ Real.sqrt |ρ x| * (-u) x) = -(fun x ↦ Real.sqrt |ρ x| * u x) := by
      ext x; simp
    rw [hneg]; exact hu.memLp_compl.neg
  · have hneg : (fun p : (Fin n → K) × (Fin n → K) ↦
        ((-u) p.1 - (-u) p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) =
        -(fun p : (Fin n → K) × (Fin n → K) ↦
          (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) := by
      ext p; simp only [Pi.neg_apply]; ring
    rw [hneg]; exact hu.memLp_offCompl.neg

/-- Closure of `MemFractionalSobolev` under subtraction. -/
theorem MemFractionalSobolev.sub {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {u v : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u)
    (hv : MemFractionalSobolev K n α N ρ v) :
    MemFractionalSobolev K n α N ρ (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Closure of `MemFractionalSobolev` under real scalar multiplication. -/
theorem MemFractionalSobolev.smul {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (c : ℝ) {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    MemFractionalSobolev K n α N ρ (c • u) := by
  refine ⟨hu.aestronglyMeasurable.const_smul c, hu.memLp_ball.const_smul c, ?_, ?_⟩
  · have hsmul : (fun x ↦ Real.sqrt |ρ x| * (c • u) x) =
        c • (fun x ↦ Real.sqrt |ρ x| * u x) := by
      ext x; simp [mul_left_comm]
    rw [hsmul]; exact hu.memLp_compl.const_smul c
  · have hsmul : (fun p : (Fin n → K) × (Fin n → K) ↦
        ((c • u) p.1 - (c • u) p.2) /
          (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) =
        c • (fun p : (Fin n → K) × (Fin n → K) ↦
          (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) := by
      ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul]; exact hu.memLp_offCompl.const_smul c

/-- Every `MemFractionalSobolev K n α N ρ` function also belongs to the unweighted space
`MemFractionalSobolev K n α N 0`. -/
theorem MemFractionalSobolev.toZero {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    MemFractionalSobolev K n α N 0 u :=
  ⟨hu.aestronglyMeasurable, hu.memLp_ball, by simp, hu.memLp_offCompl⟩

/-- Almost-everywhere congruence of the half-power Gagliardo difference quotient under product
Haar measure. -/
theorem gagliardoIntegrand_ae_eq {n : ℕ} {α : ℝ} {u v : (Fin n → K) → ℝ}
    (huv : u =ᵐ[localVecAddHaar K n] v) :
    (fun p : (Fin n → K) × (Fin n → K) ↦
      (u p.1 - u p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) =ᵐ[
      (localVecAddHaar K n).prod (localVecAddHaar K n)]
      (fun p : (Fin n → K) × (Fin n → K) ↦
        (v p.1 - v p.2) / (localSupNorm K n (p.1 - p.2)) ^ (((n : ℝ) + α) / 2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with p hp1 hp2
  rw [hp1, hp2]

/-- Invariance of `MemFractionalSobolev` under `localVecAddHaar K n`-a.e. equality. -/
theorem MemFractionalSobolev.congr_ae {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    {u v : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u)
    (huv : u =ᵐ[localVecAddHaar K n] v) :
    MemFractionalSobolev K n α N ρ v :=
  ⟨hu.aestronglyMeasurable.congr huv,
    hu.memLp_ball.ae_eq (ae_restrict_of_ae huv),
    hu.memLp_compl.ae_eq ((ae_restrict_of_ae huv).mono fun x hx ↦ by dsimp only; rw [hx]),
    hu.memLp_offCompl.ae_eq (ae_restrict_of_ae (gagliardoIntegrand_ae_eq huv))⟩

/-- Invariance of `gagliardoEnergy` under `localVecAddHaar K n`-a.e. equality in both arguments. -/
theorem gagliardoEnergy_congr_ae {n : ℕ} (α : ℝ) (Ω : Set (Fin n → K))
    {u₁ u₂ v₁ v₂ : (Fin n → K) → ℝ}
    (hu : u₁ =ᵐ[localVecAddHaar K n] u₂) (hv : v₁ =ᵐ[localVecAddHaar K n] v₂) :
    gagliardoEnergy K n α Ω u₁ v₁ = gagliardoEnergy K n α Ω u₂ v₂ := by
  rw [gagliardoEnergy_def, gagliardoEnergy_def]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hu,
    Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hu1 hu2 hv1 hv2
  rw [hu1, hu2, hv1, hv2]

namespace FractionalSobolevSpace

variable {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}

/-- Construct an element of `FractionalSobolevSpace K n α N ρ` from a function satisfying
`MemFractionalSobolev`. -/
@[expose] def mk (u : (Fin n → K) → ℝ) (hu : MemFractionalSobolev K n α N ρ u) :
    FractionalSobolevSpace K n α N ρ :=
  Quotient.mk _ ⟨u, hu⟩

/-- Induction principle on `FractionalSobolevSpace K n α N ρ`. -/
@[elab_as_elim]
theorem induction_on {motive : FractionalSobolevSpace K n α N ρ → Prop}
    (f : FractionalSobolevSpace K n α N ρ)
    (h : ∀ (u : (Fin n → K) → ℝ) (hu : MemFractionalSobolev K n α N ρ u), motive (mk u hu)) :
    motive f :=
  Quotient.inductionOn f fun ⟨u, hu⟩ ↦ h u hu

/-- Two representatives define the same class in `FractionalSobolevSpace` iff they agree
`localVecAddHaar K n`-almost everywhere. -/
theorem mk_eq_mk_iff {u v : (Fin n → K) → ℝ}
    {hu : MemFractionalSobolev K n α N ρ u} {hv : MemFractionalSobolev K n α N ρ v} :
    mk u hu = mk v hv ↔ u =ᵐ[localVecAddHaar K n] v :=
  Quotient.eq

/-- Choice of a function representative `rep u : (Fin n → K) → ℝ` for
`u : FractionalSobolevSpace K n α N ρ`. -/
noncomputable def rep (u : FractionalSobolevSpace K n α N ρ) : (Fin n → K) → ℝ :=
  (Quotient.out u).1

/-- Every representative `rep u` satisfies `MemFractionalSobolev K n α N ρ`. -/
theorem rep_mem (u : FractionalSobolevSpace K n α N ρ) :
    MemFractionalSobolev K n α N ρ (rep u) :=
  (Quotient.out u).2

/-- Quotienting `rep u` recovers `u`. -/
@[simp]
theorem mk_rep (u : FractionalSobolevSpace K n α N ρ) :
    mk (rep u) (rep_mem u) = u :=
  Quotient.out_eq u

/-- The chosen representative of `mk u hu` agrees `localVecAddHaar K n`-a.e. with `u`. -/
theorem coe_mk_ae_eq {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    rep (mk u hu) =ᵐ[localVecAddHaar K n] u :=
  mk_eq_mk_iff.mp (mk_rep (mk u hu))

instance instZero : Zero (FractionalSobolevSpace K n α N ρ) where
  zero := mk 0 (memFractionalSobolev_zero n α N ρ)

instance instAdd : Add (FractionalSobolevSpace K n α N ρ) where
  add := Quotient.lift₂
    (fun u v ↦ mk (u.1 + v.1) (u.2.add v.2))
    (fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (h₁.add h₂))

instance instNeg : Neg (FractionalSobolevSpace K n α N ρ) where
  neg := Quotient.lift
    (fun u ↦ mk (-u.1) u.2.neg)
    (fun _ _ h ↦ mk_eq_mk_iff.mpr h.neg)

instance instSub : Sub (FractionalSobolevSpace K n α N ρ) where
  sub u v := u + -v

instance instSMulReal : SMul ℝ (FractionalSobolevSpace K n α N ρ) where
  smul c := Quotient.lift
    (fun u ↦ mk (c • u.1) (u.2.smul c))
    (fun _ _ h ↦ mk_eq_mk_iff.mpr (h.const_smul c))

@[simp] theorem mk_zero :
    mk 0 (memFractionalSobolev_zero (K := K) n α N ρ) = 0 := by
  rfl

@[simp] theorem mk_add {u v : (Fin n → K) → ℝ}
    (hu : MemFractionalSobolev K n α N ρ u) (hv : MemFractionalSobolev K n α N ρ v) :
    mk (u + v) (hu.add hv) = mk u hu + mk v hv := by
  rfl

@[simp] theorem mk_neg {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    mk (-u) hu.neg = -mk u hu := by
  rfl

@[simp] theorem mk_smul (c : ℝ) {u : (Fin n → K) → ℝ} (hu : MemFractionalSobolev K n α N ρ u) :
    mk (c • u) (hu.smul c) = c • mk u hu := by
  rfl

instance instAddCommGroup : AddCommGroup (FractionalSobolevSpace K n α N ρ) where
  add_assoc a b c :=
    induction_on a fun u _ ↦ induction_on b fun v _ ↦ induction_on c fun w _ ↦
      mk_eq_mk_iff.mpr (EventuallyEq.of_eq (add_assoc u v w))
  zero_add a := induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (zero_add u))
  add_zero a := induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (add_zero u))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a :=
    induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (neg_add_cancel u))
  add_comm a b :=
    induction_on a fun u _ ↦ induction_on b fun v _ ↦
      mk_eq_mk_iff.mpr (EventuallyEq.of_eq (add_comm u v))

instance instModuleReal : Module ℝ (FractionalSobolevSpace K n α N ρ) where
  one_smul a := induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (one_smul ℝ u))
  mul_smul c d a := induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (mul_smul c d u))
  smul_zero c := mk_eq_mk_iff.mpr (EventuallyEq.of_eq (smul_zero c))
  smul_add c a b :=
    induction_on a fun u _ ↦ induction_on b fun v _ ↦
      mk_eq_mk_iff.mpr (EventuallyEq.of_eq (smul_add c u v))
  add_smul c d a := induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (add_smul c d u))
  zero_smul a := induction_on a fun u _ ↦ mk_eq_mk_iff.mpr (EventuallyEq.of_eq (zero_smul ℝ u))

@[simp] theorem mk_sub {u v : (Fin n → K) → ℝ}
    (hu : MemFractionalSobolev K n α N ρ u) (hv : MemFractionalSobolev K n α N ρ v) :
    mk (u - v) (hu.sub hv) = mk u hu - mk v hv := by
  change mk (u - v) (hu.sub hv) = mk u hu + -mk v hv
  rw [← mk_neg, ← mk_add]
  exact mk_eq_mk_iff.mpr (EventuallyEq.of_eq (sub_eq_add_neg u v))

theorem rep_zero_ae_eq :
    rep (0 : FractionalSobolevSpace K n α N ρ) =ᵐ[localVecAddHaar K n] 0 :=
  coe_mk_ae_eq _

theorem rep_add_ae_eq (u v : FractionalSobolevSpace K n α N ρ) :
    rep (u + v) =ᵐ[localVecAddHaar K n] rep u + rep v := by
  have h1 : mk (rep u + rep v) ((rep_mem u).add (rep_mem v)) = u + v := by
    rw [mk_add (rep_mem u) (rep_mem v), mk_rep, mk_rep]
  rw [← h1]; exact coe_mk_ae_eq _

theorem rep_neg_ae_eq (u : FractionalSobolevSpace K n α N ρ) :
    rep (-u) =ᵐ[localVecAddHaar K n] -rep u := by
  have h1 : mk (-rep u) (rep_mem u).neg = -u := by rw [mk_neg (rep_mem u), mk_rep]
  rw [← h1]; exact coe_mk_ae_eq _

theorem rep_sub_ae_eq (u v : FractionalSobolevSpace K n α N ρ) :
    rep (u - v) =ᵐ[localVecAddHaar K n] rep u - rep v := by
  have h1 : mk (rep u - rep v) ((rep_mem u).sub (rep_mem v)) = u - v := by
    rw [mk_sub (rep_mem u) (rep_mem v), mk_rep, mk_rep]
  rw [← h1]; exact coe_mk_ae_eq _

theorem rep_smul_ae_eq (c : ℝ) (u : FractionalSobolevSpace K n α N ρ) :
    rep (c • u) =ᵐ[localVecAddHaar K n] c • rep u := by
  have h1 : mk (c • rep u) ((rep_mem u).smul c) = c • u := by rw [mk_smul c (rep_mem u), mk_rep]
  rw [← h1]; exact coe_mk_ae_eq _

end FractionalSobolevSpace

end FractionalSobolevSpaceDef

end Papers.arxiv_2508_20548
