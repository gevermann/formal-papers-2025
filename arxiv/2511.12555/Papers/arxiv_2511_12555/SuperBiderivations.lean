module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Oubba, "Local superderivation and
   super-biderivation on generalized quaternion algebra", arXiv:2511.12555,
   https://arxiv.org/abs/2511.12555v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_12555/README.md.
-/

public import Papers.arxiv_2511_12555.Superderivations
public import Mathlib.Algebra.Order.Star.Rat

/-!
# Classification of Super-biderivations of Generalized Quaternion Algebras

This module formalizes Section 4 (Definition 4.1, $\mathrm{BDer}(\mathcal{H}^{a,b}) =
\mathrm{BDer}_0(\mathcal{H}^{a,b}) \oplus \mathrm{BDer}_1(\mathcal{H}^{a,b})$, and
Theorems 4.1–4.6) of `arXiv:2511.12555`:

1. Definition 4.1 of homogeneous super-biderivations $\delta$ of degree $\gamma \in \mathbb{Z}_2$,
   skew-super-biderivations, symmetric super-biderivations, and the direct-sum and
   symmetric/skew decompositions over commutative rings with $2 \in R^\times$.
2. **Theorems 4.1–4.3**: Every symmetric
   super-biderivation of degree $0$ on $\mathcal{H}^{a,b}$ vanishes, and every skew (hence every)
   super-biderivation of degree $0$ has the form
   $$\delta(x, y) = -b\lambda(x_3 y_3 + a x_4 y_4) + a\lambda(x_4 y_2 - x_2 y_4)j +
   \lambda(x_2 y_3 - x_3 y_2)k = \frac{\lambda}{2}[x, y]_s.$$
3. **Theorems 4.4–4.6 (`\label{thb4}`, and $\mathrm{BDer}_1 = \{0\}$)**: Every
   skew and every symmetric super-biderivation of degree $1$ on $\mathcal{H}^{a,b}$ vanishes, so
   $\mathrm{BDer}_1(\mathcal{H}^{a,b}) = \{0\}$.
4. Formal counterexample (`errata_thm_4_1_formula_counterexample`) demonstrating why the scalar
   factor in the printed formula of Theorems 4.1 and 4.3 (`-ab\lambda(x_3 y_3 + x_4 y_4)`) is
   `-b\lambda(x_3 y_3 + a x_4 y_4)`.

## Main declarations

- `IsHomogeneousSuperbiderivation`, `superbiderivationSubmodule`,
  `totalSuperbiderivationSubmodule`, `IsSuperbiderivation`, `IsSkewSuperbiderivation`,
  `IsSymmSuperbiderivation`: Definition 4.1 and super-biderivation submodules.
- `thm_4_1_skew_superbiderivation_zero`, `thm_4_2_symm_superbiderivation_zero`,
  `thm_4_3_superbiderivation_zero`: characterization of $\mathrm{BDer}_0(\mathcal{H}^{a,b})$.
- `thm_4_4_skew_superbiderivation_one`, `thm_4_5_symm_superbiderivation_one`,
  `thm_4_6_superbiderivation_one_eq_zero`, `thm_4_6_superbiderivationSubmodule_one_eq_bot`:
  vanishing of $\mathrm{BDer}_1(\mathcal{H}^{a,b})$.
- `errata_thm_4_1_formula_counterexample`: explicit refutation of the printed `-ab\lambda`
  factor on $\mathcal{H}^{2,1}(\mathbb{Q})$.

## Source correspondence

- `main.tex`: Definition 4.1 and $\mathrm{BDer} = \mathrm{BDer}_0
  \oplus \mathrm{BDer}_1$ (lines 390–410), Theorem 4.1 (`\label{thb1}`, lines 414–481),
  Theorem 4.2 (`\label{thb2}`, lines 483–542), Theorem 4.3 (`\label{thb3}`, lines 544–547),
  Theorem 4.4 (`\label{thb4}`, lines 551–612), Theorem 4.5 (`\label{thb5}`, lines 614–660),
  and Theorem 4.6 (lines 661–664).

## Formalization Notes

- In Theorems 4.1 and 4.3 (`\label{thb1}`, lines 416, 479, 546), the paper
  factors `-b\lambda x_3 y_3 - ab\lambda x_4 y_4` as `-ab\lambda(x_3 y_3 + x_4 y_4)` instead of
  `-b\lambda(x_3 y_3 + a x_4 y_4) = (\lambda/2)[x, y]_s`.
- In Theorem 4.5 (`\label{thb5}`, line 615), the statement prints "degree $0$" instead of
  "degree $1$" (matching the section heading and proof on lines 613 and 618). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_12555

open Superalgebra

/-! ### Definition 4.1: Super-biderivations, parity decomposition, and symmetry -/

section SuperbiderivationDef

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A)

/-- **Definition 4.1**: An $R$-bilinear map $\delta : A \times A \to A$ is a *homogeneous
super-biderivation* of degree $\gamma \in \mathbb{Z}_2$ if
$\delta(\mathcal{A}_\alpha, \mathcal{A}_\beta) \subseteq \mathcal{A}_{\alpha+\beta+\gamma}$ and
for all homogeneous $x \in \mathcal{A}_\alpha$, $y \in \mathcal{A}_\beta$, $z \in \mathcal{A}_\eta$:
1. $\delta(xy, z) = (-1)^{\gamma \alpha} x \delta(y, z) + (-1)^{\beta \eta} \delta(x, z) y$,
2. $\delta(x, yz) = \delta(x, y) z + (-1)^{(\gamma + \alpha)\beta} y \delta(x, z)$. -/
def IsHomogeneousSuperbiderivation (γ : ZMod 2) (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsHomogeneousBilinearMap 𝒜 γ δ ∧
    (∀ ⦃α β η : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 α → y ∈ 𝒜 β → z ∈ 𝒜 η →
      δ (x * y) z =
        koszulSign γ α • (x * δ y z) + koszulSign β η • (δ x z * y)) ∧
    (∀ ⦃α β η : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 α → y ∈ 𝒜 β → z ∈ 𝒜 η →
      δ x (y * z) =
        δ x y * z + koszulSign (γ + α) β • (y * δ x z))

/-- Definitional unfolding of `IsHomogeneousSuperbiderivation 𝒜 γ δ`. -/
theorem isHomogeneousSuperbiderivation_def (γ : ZMod 2) (δ : A →ₗ[R] A →ₗ[R] A) :
    IsHomogeneousSuperbiderivation 𝒜 γ δ =
      (IsHomogeneousBilinearMap 𝒜 γ δ ∧
        (∀ ⦃α β η : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 α → y ∈ 𝒜 β → z ∈ 𝒜 η →
          δ (x * y) z =
            koszulSign γ α • (x * δ y z) + koszulSign β η • (δ x z * y)) ∧
        (∀ ⦃α β η : ZMod 2⦄ ⦃x y z : A⦄, x ∈ 𝒜 α → y ∈ 𝒜 β → z ∈ 𝒜 η →
          δ x (y * z) =
            δ x y * z + koszulSign (γ + α) β • (y * δ x z))) := by rfl

/-- The zero bilinear map is a homogeneous super-biderivation of every degree $\gamma$. -/
theorem isHomogeneousSuperbiderivation_zero (γ : ZMod 2) :
    IsHomogeneousSuperbiderivation 𝒜 γ (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨IsHomogeneousBilinearMap.zero 𝒜 γ,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp,
   fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Sum of two homogeneous super-biderivations of degree $\gamma$. -/
theorem IsHomogeneousSuperbiderivation.add {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2}
    {δ₁ δ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : IsHomogeneousSuperbiderivation 𝒜 γ δ₁)
    (h₂ : IsHomogeneousSuperbiderivation 𝒜 γ δ₂) :
    IsHomogeneousSuperbiderivation 𝒜 γ (δ₁ + δ₂) := by
  refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
  · intro α β η x y z hx hy hz
    simp only [LinearMap.add_apply, h₁.2.1 hx hy hz, h₂.2.1 hx hy hz, mul_add, add_mul, smul_add]
    abel
  · intro α β η x y z hx hy hz
    simp only [LinearMap.add_apply, h₁.2.2 hx hy hz, h₂.2.2 hx hy hz, add_mul, mul_add, smul_add]
    abel

/-- Scalar multiple of a homogeneous super-biderivation of degree $\gamma$. -/
theorem IsHomogeneousSuperbiderivation.smul {𝒜 : ZMod 2 → Submodule R A} {γ : ZMod 2}
    {δ : A →ₗ[R] A →ₗ[R] A}
    (hδ : IsHomogeneousSuperbiderivation 𝒜 γ δ) (r : R) :
    IsHomogeneousSuperbiderivation 𝒜 γ (r • δ) := by
  refine ⟨hδ.1.smul r, ?_, ?_⟩
  · intro α β η x y z hx hy hz
    simp only [LinearMap.smul_apply, hδ.2.1 hx hy hz, mul_smul_comm, smul_mul_assoc, smul_add]
    rcases Int.units_eq_one_or (koszulSign γ α) with h1 | h1 <;>
      rcases Int.units_eq_one_or (koszulSign β η) with h2 | h2 <;> simp [h1, h2]
  · intro α β η x y z hx hy hz
    simp only [LinearMap.smul_apply, hδ.2.2 hx hy hz, smul_mul_assoc, mul_smul_comm, smul_add]
    rcases Int.units_eq_one_or (koszulSign (γ + α) β) with h1 | h1 <;> simp [h1]

/-- For every homogeneous element $x \in \mathcal{A}_\alpha$, the right section
$y \mapsto \delta(x, y)$ of a homogeneous super-biderivation $\delta$ of degree $\gamma$ is a
superderivation of degree $\gamma + \alpha$. -/
theorem IsHomogeneousSuperbiderivation.isSuperderivation_apply
    {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜] {γ α : ZMod 2}
    {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsHomogeneousSuperbiderivation 𝒜 γ δ)
    {x : A} (hx : x ∈ 𝒜 α) :
    IsSuperderivation 𝒜 (γ + α) (δ x) := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun β y hy ↦ ?_, fun β y hy z ↦ ?_⟩
  · have hmem : δ x y ∈ 𝒜 (α + β + γ) := hδ.1 hx hy
    have hdeg : α + β + γ = β + (γ + α) := by ac_rfl
    rwa [hdeg] at hmem
  · conv_lhs => rw [← proj_zero_add_proj_one 𝒜 z, mul_add, map_add]
    conv_rhs => rw [← proj_zero_add_proj_one 𝒜 z, mul_add, map_add]
    rw [hδ.2.2 hx hy (proj_mem 𝒜 0 z), hδ.2.2 hx hy (proj_mem 𝒜 1 z), mul_add, smul_add]
    abel

/-- The $R$-submodule $\mathrm{BDer}_\gamma(\mathcal{A})$ of super-biderivations of degree
$\gamma \in \mathbb{Z}_2$. -/
def superbiderivationSubmodule (γ : ZMod 2) : Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {δ | IsHomogeneousSuperbiderivation 𝒜 γ δ}
  zero_mem' := isHomogeneousSuperbiderivation_zero 𝒜 γ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ hδ := hδ.smul r

@[simp, grind =] theorem mem_superbiderivationSubmodule_iff {γ : ZMod 2}
    {δ : A →ₗ[R] A →ₗ[R] A} :
    δ ∈ superbiderivationSubmodule 𝒜 γ ↔ IsHomogeneousSuperbiderivation 𝒜 γ δ := Iff.rfl

/-- The total $R$-submodule $\mathrm{BDer}(\mathcal{A}) = \mathrm{BDer}_0(\mathcal{A}) \sqcup
\mathrm{BDer}_1(\mathcal{A})$ of super-biderivations of $\mathcal{A}$. -/
def totalSuperbiderivationSubmodule : Submodule R (A →ₗ[R] A →ₗ[R] A) :=
  superbiderivationSubmodule 𝒜 0 ⊔ superbiderivationSubmodule 𝒜 1

/-- Predicate stating that $\delta \in \mathrm{BDer}(\mathcal{A}) = \mathrm{BDer}_0(\mathcal{A})
\oplus \mathrm{BDer}_1(\mathcal{A})$. -/
def IsSuperbiderivation (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  δ ∈ totalSuperbiderivationSubmodule 𝒜

/-- Even and odd super-biderivation submodules intersect trivially:
$\mathrm{BDer}_0(\mathcal{A}) \cap \mathrm{BDer}_1(\mathcal{A}) = \{0\}$. -/
theorem disjoint_superbiderivationSubmodule_zero_one [DirectSum.Decomposition 𝒜] :
    Disjoint (superbiderivationSubmodule 𝒜 0) (superbiderivationSubmodule 𝒜 1) := by
  rw [Submodule.disjoint_def]
  intro δ h0 h1
  refine bilinearMap_ext_of_mem 𝒜 fun α β x hx y hy ↦ ?_
  have hm0 : δ x y ∈ 𝒜 (α + β + 0) := h0.1 hx hy
  have hm1 : δ x y ∈ 𝒜 (α + β + 1) := h1.1 hx hy
  rw [add_zero] at hm0
  exact eq_zero_of_mem_of_mem_add_one 𝒜 hm0 hm1

/-- Decomposition $\delta = \delta_0 + \delta_1$ of any super-biderivation into its even and odd
homogeneous components. -/
theorem mem_totalSuperbiderivationSubmodule_iff {δ : A →ₗ[R] A →ₗ[R] A} :
    IsSuperbiderivation 𝒜 δ ↔
      ∃ δ₀ δ₁, IsHomogeneousSuperbiderivation 𝒜 0 δ₀ ∧
        IsHomogeneousSuperbiderivation 𝒜 1 δ₁ ∧ δ = δ₀ + δ₁ := by
  change δ ∈ superbiderivationSubmodule 𝒜 0 ⊔ superbiderivationSubmodule 𝒜 1 ↔ _
  rw [Submodule.mem_sup]
  exact ⟨fun ⟨δ₀, h₀, δ₁, h₁, hsum⟩ ↦ ⟨δ₀, δ₁, h₀, h₁, hsum.symm⟩,
    fun ⟨δ₀, δ₁, h₀, h₁, hsum⟩ ↦ ⟨δ₀, h₀, δ₁, h₁, hsum.symm⟩⟩

/-- A bilinear map $\delta$ is a *skew-super-biderivation* (graded skew-symmetric) if
$\delta(x, y) = -(-1)^{|x||y|} \delta(y, x)$ on homogeneous elements. -/
def IsSkewSuperbiderivation (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ ⦃α β : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 α → y ∈ 𝒜 β →
    δ x y = -(koszulSign α β • δ y x)

/-- A bilinear map $\delta$ is a *symmetric super-biderivation* (graded symmetric) if
$\delta(x, y) = (-1)^{|x||y|} \delta(y, x)$ on homogeneous elements. -/
def IsSymmSuperbiderivation (δ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  ∀ ⦃α β : ZMod 2⦄ ⦃x y : A⦄, x ∈ 𝒜 α → y ∈ 𝒜 β →
    δ x y = koszulSign α β • δ y x

end SuperbiderivationDef

/-! ### Super-transpose and symmetric/skew decomposition of homogeneous super-biderivations -/

section SymmSkewDecomp

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A)

private def superTransposeTerm [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A) (i j : ZMod 2) (x y : A) : A :=
  koszulSign i j • δ (proj 𝒜 j y) (proj 𝒜 i x)

private lemma superTransposeTerm_add_left [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A) (i j : ZMod 2) (x₁ x₂ y : A) :
    superTransposeTerm 𝒜 δ i j (x₁ + x₂) y =
      superTransposeTerm 𝒜 δ i j x₁ y + superTransposeTerm 𝒜 δ i j x₂ y := by
  simp only [superTransposeTerm, map_add, smul_add]

private lemma superTransposeTerm_smul_left [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A) (i j : ZMod 2) (r : R) (x y : A) :
    superTransposeTerm 𝒜 δ i j (r • x) y = r • superTransposeTerm 𝒜 δ i j x y := by
  simp only [superTransposeTerm, map_smul]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private lemma superTransposeTerm_add_right [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A) (i j : ZMod 2) (x y₁ y₂ : A) :
    superTransposeTerm 𝒜 δ i j x (y₁ + y₂) =
      superTransposeTerm 𝒜 δ i j x y₁ + superTransposeTerm 𝒜 δ i j x y₂ := by
  simp only [superTransposeTerm, map_add, LinearMap.add_apply, smul_add]

private lemma superTransposeTerm_smul_right [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A) (i j : ZMod 2) (r : R) (x y : A) :
    superTransposeTerm 𝒜 δ i j x (r • y) = r • superTransposeTerm 𝒜 δ i j x y := by
  simp only [superTransposeTerm, map_smul, LinearMap.smul_apply]
  rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h]

private def superTransposeBilinear [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun x y ↦
      superTransposeTerm 𝒜 δ 0 0 x y + superTransposeTerm 𝒜 δ 0 1 x y +
      superTransposeTerm 𝒜 δ 1 0 x y + superTransposeTerm 𝒜 δ 1 1 x y)
    (fun x₁ x₂ y ↦ by simp only [superTransposeTerm_add_left]; abel)
    (fun r x y ↦ by simp only [superTransposeTerm_smul_left, smul_add])
    (fun x y₁ y₂ ↦ by simp only [superTransposeTerm_add_right]; abel)
    (fun r x y ↦ by simp only [superTransposeTerm_smul_right, smul_add])

private lemma superTransposeBilinear_apply_of_mem [DirectSum.Decomposition 𝒜]
    (δ : A →ₗ[R] A →ₗ[R] A)
    {α β : ZMod 2} {x y : A} (hx : x ∈ 𝒜 α) (hy : y ∈ 𝒜 β) :
    superTransposeBilinear 𝒜 δ x y = koszulSign α β • δ y x := by
  have hx' : proj 𝒜 (α + 1) x = 0 :=
    proj_of_mem_ne 𝒜 hx (by rcases eq_zero_or_eq_one α with rfl | rfl <;> decide)
  have hy' : proj 𝒜 (β + 1) y = 0 :=
    proj_of_mem_ne 𝒜 hy (by rcases eq_zero_or_eq_one β with rfl | rfl <;> decide)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  change superTransposeTerm 𝒜 δ 0 0 x y + superTransposeTerm 𝒜 δ 0 1 x y +
    superTransposeTerm 𝒜 δ 1 0 x y + superTransposeTerm 𝒜 δ 1 1 x y = _
  rcases eq_zero_or_eq_one α with rfl | rfl <;> rcases eq_zero_or_eq_one β with rfl | rfl <;>
    simp_all [superTransposeTerm, proj_of_mem_same 𝒜 hx, proj_of_mem_same 𝒜 hy]

private lemma units_smul_mul_left (u : ℤˣ) (a b : A) :
    (u • a) * b = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_right (u : ℤˣ) (a b : A) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma isHomogeneousSuperbiderivation_superTransposeBilinear [GradedAlgebra 𝒜]
    {γ : ZMod 2} {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsHomogeneousSuperbiderivation 𝒜 γ δ) :
    IsHomogeneousSuperbiderivation 𝒜 γ (superTransposeBilinear 𝒜 δ) := by
  refine ⟨fun α β x y hx hy ↦ ?_, ?_, ?_⟩
  · rw [superTransposeBilinear_apply_of_mem 𝒜 δ hx hy]
    have hmem : δ y x ∈ 𝒜 (β + α + γ) := hδ.1 hy hx
    have hdeg : β + α + γ = α + β + γ := by ac_rfl
    rw [hdeg] at hmem
    rcases Int.units_eq_one_or (koszulSign α β) with h | h <;> simp [h, hmem]
  · intro α β η x y z hx hy hz
    rw [superTransposeBilinear_apply_of_mem 𝒜 δ (SetLike.mul_mem_graded hx hy) hz,
      superTransposeBilinear_apply_of_mem 𝒜 δ hy hz,
      superTransposeBilinear_apply_of_mem 𝒜 δ hx hz,
      hδ.2.2 hz hx hy, smul_add, smul_smul,
      units_smul_mul_right, smul_smul, units_smul_mul_left]
    have h1 : koszulSign (α + β) η * koszulSign (γ + η) α =
        koszulSign γ α * koszulSign β η := by
      rcases eq_zero_or_eq_one γ with rfl | rfl <;>
        rcases eq_zero_or_eq_one α with rfl | rfl <;>
        rcases eq_zero_or_eq_one β with rfl | rfl <;>
        rcases eq_zero_or_eq_one η with rfl | rfl <;>
        decide
    have h2 : koszulSign (α + β) η = koszulSign β η * koszulSign α η := by
      rcases eq_zero_or_eq_one α with rfl | rfl <;>
        rcases eq_zero_or_eq_one β with rfl | rfl <;>
        rcases eq_zero_or_eq_one η with rfl | rfl <;>
        decide
    rw [h1, h2, mul_smul, mul_smul, add_comm]
  · intro α β η x y z hx hy hz
    rw [superTransposeBilinear_apply_of_mem 𝒜 δ hx (SetLike.mul_mem_graded hy hz),
      superTransposeBilinear_apply_of_mem 𝒜 δ hx hy,
      superTransposeBilinear_apply_of_mem 𝒜 δ hx hz,
      hδ.2.1 hy hz hx, smul_add, smul_smul,
      units_smul_mul_right, smul_smul, units_smul_mul_left]
    have h1 : koszulSign α (β + η) * koszulSign γ β =
        koszulSign (γ + α) β * koszulSign α η := by
      rcases eq_zero_or_eq_one γ with rfl | rfl <;>
        rcases eq_zero_or_eq_one α with rfl | rfl <;>
        rcases eq_zero_or_eq_one β with rfl | rfl <;>
        rcases eq_zero_or_eq_one η with rfl | rfl <;>
        decide
    have h2 : koszulSign α (β + η) * koszulSign η α = koszulSign α β := by
      rcases eq_zero_or_eq_one α with rfl | rfl <;>
        rcases eq_zero_or_eq_one β with rfl | rfl <;>
        rcases eq_zero_or_eq_one η with rfl | rfl <;>
        decide
    rw [h1, h2, mul_smul, add_comm]

private lemma superbiderivation_decomp_symm_skew [GradedAlgebra 𝒜] [Invertible (2 : R)]
    {γ : ZMod 2} {δ : A →ₗ[R] A →ₗ[R] A} (hδ : IsHomogeneousSuperbiderivation 𝒜 γ δ) :
    ∃ δ_symm δ_skew : A →ₗ[R] A →ₗ[R] A,
      IsHomogeneousSuperbiderivation 𝒜 γ δ_symm ∧ IsSymmSuperbiderivation 𝒜 δ_symm ∧
      IsHomogeneousSuperbiderivation 𝒜 γ δ_skew ∧ IsSkewSuperbiderivation 𝒜 δ_skew ∧
      δ = δ_symm + δ_skew := by
  let δT := superTransposeBilinear 𝒜 δ
  have hδT : IsHomogeneousSuperbiderivation 𝒜 γ δT :=
    isHomogeneousSuperbiderivation_superTransposeBilinear 𝒜 hδ
  let δ_symm : A →ₗ[R] A →ₗ[R] A := (⅟(2 : R)) • (δ + δT)
  let δ_skew : A →ₗ[R] A →ₗ[R] A := (⅟(2 : R)) • (δ + (-1 : R) • δT)
  refine ⟨δ_symm, δ_skew, (hδ.add hδT).smul _, ?_, (hδ.add (hδT.smul (-1))).smul _, ?_, ?_⟩
  · intro α β x y hx hy
    have hxy := superTransposeBilinear_apply_of_mem 𝒜 δ hx hy
    have hyx := superTransposeBilinear_apply_of_mem 𝒜 δ hy hx
    simp only [δ_symm, δT, LinearMap.smul_apply, LinearMap.add_apply, hxy, hyx, smul_add]
    rcases eq_zero_or_eq_one α with rfl | rfl <;>
      rcases eq_zero_or_eq_one β with rfl | rfl <;>
      simp [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one, add_comm]
  · intro α β x y hx hy
    have hxy := superTransposeBilinear_apply_of_mem 𝒜 δ hx hy
    have hyx := superTransposeBilinear_apply_of_mem 𝒜 δ hy hx
    simp only [δ_skew, δT, LinearMap.smul_apply, LinearMap.add_apply, hxy, hyx, smul_add]
    rcases eq_zero_or_eq_one α with rfl | rfl <;>
      rcases eq_zero_or_eq_one β with rfl | rfl <;>
      simp [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one]
  · ext x y
    simp only [δ_symm, δ_skew, LinearMap.add_apply, LinearMap.smul_apply]
    rw [← smul_add]
    have hcomb : δ x y + δT x y + (δ x y + (-1 : R) • δT x y) = (2 : R) • δ x y := by
      rw [two_smul, neg_one_smul]; abel
    rw [hcomb, smul_smul, invOf_mul_self, one_smul]

end SymmSkewDecomp

/-! ### Basis expansion helper for bilinear maps on $\mathcal{H}^{a,b}$ -/

section QuatBilinearHelper

variable {R : Type*} [CommRing R] {a b : Rˣ}

private lemma quat_basis_mem_zero_one :
    (1 : GenQuat R a b) ∈ quatGrading R a b 0 := by
  rw [mem_quatGrading_zero_iff]; exact ⟨by simp, by simp⟩

private lemma quat_basis_mem_zero_i :
    qi R a b ∈ quatGrading R a b 0 := by
  rw [mem_quatGrading_zero_iff]; exact ⟨by simp, by simp⟩

private lemma quat_basis_mem_one_j :
    qj R a b ∈ quatGrading R a b 1 := by
  rw [mem_quatGrading_one_iff]; exact ⟨by simp, by simp⟩

private lemma quat_basis_mem_one_k :
    qk R a b ∈ quatGrading R a b 1 := by
  rw [mem_quatGrading_one_iff]; exact ⟨by simp, by simp⟩

private lemma quat_bilinear_expand (δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b)
    (x y : GenQuat R a b) :
    δ x y =
      x.re • (y.re • δ 1 1 + y.imI • δ 1 (qi R a b) +
              y.imJ • δ 1 (qj R a b) + y.imK • δ 1 (qk R a b)) +
      x.imI • (y.re • δ (qi R a b) 1 + y.imI • δ (qi R a b) (qi R a b) +
               y.imJ • δ (qi R a b) (qj R a b) + y.imK • δ (qi R a b) (qk R a b)) +
      x.imJ • (y.re • δ (qj R a b) 1 + y.imI • δ (qj R a b) (qi R a b) +
               y.imJ • δ (qj R a b) (qj R a b) +
               y.imK • δ (qj R a b) (qk R a b)) +
      x.imK • (y.re • δ (qk R a b) 1 + y.imI • δ (qk R a b) (qi R a b) +
               y.imJ • δ (qk R a b) (qj R a b) +
               y.imK • δ (qk R a b) (qk R a b)) := by
  have hx : δ x =
      x.re • δ 1 + x.imI • δ (qi R a b) + x.imJ • δ (qj R a b) + x.imK • δ (qk R a b) := by
    conv_lhs => rw [genQuat_eq_sum x]
    simp only [map_add, map_smul]
  have hy : ∀ u : GenQuat R a b,
      δ u y = y.re • δ u 1 + y.imI • δ u (qi R a b) +
        y.imJ • δ u (qj R a b) + y.imK • δ u (qk R a b) := by
    intro u
    conv_lhs => rw [genQuat_eq_sum y]
    simp only [map_add, map_smul]
  rw [hx]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hy]

private lemma cancel_two_bider [Invertible (2 : R)]
    {x : R} (h : (2 : R) * x = 0) : x = 0 := by
  have h1 : ⅟(2 : R) * ((2 : R) * x) = 0 := by rw [h, mul_zero]
  rwa [← mul_assoc, invOf_mul_self, one_mul] at h1

end QuatBilinearHelper

/-! ### Characterization of $\mathrm{BDer}_0(\mathcal{H}^{a,b})$ (Theorems 4.1–4.3) -/

section DegreeZeroBider

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

/-- **Theorem 4.1**: Every skew-super-biderivation $\delta$ of degree $0$ on
$\mathcal{H}^{a,b}$ has the explicit form
$$\delta(x, y) = -b\lambda(x_3 y_3 + a x_4 y_4) + a\lambda(x_4 y_2 - x_2 y_4)j +
\lambda(x_2 y_3 - x_3 y_2)k = \frac{\lambda}{2}[x, y]_s$$
for some $\lambda \in R$. -/
theorem thm_4_1_skew_superbiderivation_zero
    {δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b}
    (hδ : IsHomogeneousSuperbiderivation (quatGrading R a b) 0 δ)
    (hskew : IsSkewSuperbiderivation (quatGrading R a b) δ) :
    ∃ lam : R, ∀ x y : GenQuat R a b,
      δ x y =
        ⟨-(b : R) * lam * (x.imJ * y.imJ + (a : R) * x.imK * y.imK),
          0,
          (a : R) * lam * (x.imK * y.imI - x.imI * y.imK),
          lam * (x.imI * y.imJ - x.imJ * y.imI)⟩ ∧
      δ x y = (⅟(2 : R) * lam) • (quatLieSuperalgebra R a b).bracket x y := by
  have hd1 : IsSuperderivation (quatGrading R a b) 0 (δ 1) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_one
  have hdi : IsSuperderivation (quatGrading R a b) 0 (δ (qi R a b)) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_i
  have hdj : IsSuperderivation (quatGrading R a b) 1 (δ (qj R a b)) := by
    simpa only [zero_add] using hδ.isSuperderivation_apply quat_basis_mem_one_j
  have hdk : IsSuperderivation (quatGrading R a b) 1 (δ (qk R a b)) := by
    simpa only [zero_add] using hδ.isSuperderivation_apply quat_basis_mem_one_k
  rcases isSuperderivation_zero_basis hd1 with ⟨lam1, h1_1, h1_i, h1_j, h1_k⟩
  rcases isSuperderivation_zero_basis hdi with ⟨lamI, hi_1, hi_i, hi_j, hi_k⟩
  rcases isSuperderivation_one_basis hdj with ⟨muJ, nuJ, hj_1, hj_i, hj_j, hj_k⟩
  rcases isSuperderivation_one_basis hdk with ⟨muK, nuK, hk_1, hk_i, hk_j, hk_k⟩
  have hskew_1j := hskew quat_basis_mem_zero_one quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, h1_j, hj_1, neg_zero] at hskew_1j
  have hlam1 : lam1 = 0 := by
    simpa using congrArg QuaternionAlgebra.imK hskew_1j
  have hskew_ij := hskew quat_basis_mem_zero_i quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, hi_j, hj_i] at hskew_ij
  have hnuJ : nuJ = 0 := by
    have himJ : (0 : R) = -(-((b⁻¹ : Rˣ) : R) * nuJ) := by
      simpa using congrArg QuaternionAlgebra.imJ hskew_ij
    have hbn : ((b⁻¹ : Rˣ) : R) * nuJ = 0 := by
      calc
        ((b⁻¹ : Rˣ) : R) * nuJ = -(-((b⁻¹ : Rˣ) : R) * nuJ) := by ring
        _ = 0 := himJ.symm
    calc
      nuJ = ((b : R) * ((b⁻¹ : Rˣ) : R)) * nuJ := by simp
      _ = (b : R) * (((b⁻¹ : Rˣ) : R) * nuJ) := by ring
      _ = 0 := by rw [hbn, mul_zero]
  have hmuJ : muJ = -(b : R) * lamI := by
    have himK : lamI = -(((b⁻¹ : Rˣ) : R) * muJ) := by
      simpa using congrArg QuaternionAlgebra.imK hskew_ij
    calc
      muJ = ((b : R) * ((b⁻¹ : Rˣ) : R)) * muJ := by simp
      _ = -(b : R) * (-(((b⁻¹ : Rˣ) : R) * muJ)) := by ring
      _ = -(b : R) * lamI := by rw [← himK]
  have hskew_ik := hskew quat_basis_mem_zero_i quat_basis_mem_one_k
  rw [koszulSign_zero_left, one_smul, hi_k, hk_i] at hskew_ik
  have hmuK : muK = 0 := by
    have himK : (0 : R) = -(((b⁻¹ : Rˣ) : R) * muK) := by
      simpa using congrArg QuaternionAlgebra.imK hskew_ik
    have hbm : ((b⁻¹ : Rˣ) : R) * muK = 0 := by
      calc
        ((b⁻¹ : Rˣ) : R) * muK = -(-(((b⁻¹ : Rˣ) : R) * muK)) := by ring
        _ = 0 := by rw [← himK, neg_zero]
    calc
      muK = ((b : R) * ((b⁻¹ : Rˣ) : R)) * muK := by simp
      _ = (b : R) * (((b⁻¹ : Rˣ) : R) * muK) := by ring
      _ = 0 := by rw [hbm, mul_zero]
  have hnuK : nuK = -(a : R) * (b : R) * lamI := by
    have himJ : -(a : R) * lamI = -(-((b⁻¹ : Rˣ) : R) * nuK) := by
      simpa using congrArg QuaternionAlgebra.imJ hskew_ik
    calc
      nuK = ((b : R) * ((b⁻¹ : Rˣ) : R)) * nuK := by simp
      _ = (b : R) * (-(-((b⁻¹ : Rˣ) : R) * nuK)) := by ring
      _ = (b : R) * (-(a : R) * lamI) := by rw [← himJ]
      _ = -(a : R) * (b : R) * lamI := by ring
  refine ⟨lamI, fun x y ↦ ?_⟩
  have hexp := quat_bilinear_expand δ x y
  rw [h1_1, h1_i, h1_j, h1_k, hi_1, hi_i, hi_j, hi_k,
    hj_1, hj_i, hj_j, hj_k, hk_1, hk_i, hk_j, hk_k,
    hlam1, hnuJ, hmuJ, hmuK, hnuK] at hexp
  have hb_inv : ((b⁻¹ : Rˣ) : R) * (b : R) = 1 := Units.inv_mul b
  have hcoord_imJ :
      -(x.imI * (y.imK * ((a : R) * lamI))) +
          x.imK * (y.imI * (((b⁻¹ : Rˣ) : R) * ((a : R) * (b : R) * lamI))) =
        (a : R) * lamI * (x.imK * y.imI - x.imI * y.imK) := by
    calc
      -(x.imI * (y.imK * ((a : R) * lamI))) +
          x.imK * (y.imI * (((b⁻¹ : Rˣ) : R) * ((a : R) * (b : R) * lamI)))
          = -(x.imI * y.imK * (a : R) * lamI) +
              (a : R) * lamI * x.imK * y.imI * (((b⁻¹ : Rˣ) : R) * (b : R)) := by ring
      _ = (a : R) * lamI * (x.imK * y.imI - x.imI * y.imK) := by rw [hb_inv]; ring
  have hcoord : δ x y =
      ⟨-(b : R) * lamI * (x.imJ * y.imJ + (a : R) * x.imK * y.imK),
        0,
        (a : R) * lamI * (x.imK * y.imI - x.imI * y.imK),
        lamI * (x.imI * y.imJ - x.imJ * y.imI)⟩ := by
    rw [hexp]
    ext
    · simp; ring
    · simp
    · simp only [smul_zero, add_zero, zero_smul, mul_zero, zero_add, neg_mul, neg_smul,
        smul_neg, smul_add, mul_neg, Units.inv_mul_cancel_left, neg_neg,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul, imJ_qk, smul_eq_mul,
        QuaternionAlgebra.imJ_neg, imJ_qj, mul_one, neg_zero, QuaternionAlgebra.imJ_one]
      exact hcoord_imJ
    · simp; ring
  refine ⟨hcoord, ?_⟩
  rw [hcoord, quatLieSuperalgebra_bracket_apply]
  have htwo : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  have hre_id :
      -(b : R) * lamI * (x.imJ * y.imJ + (a : R) * x.imK * y.imK) =
        ⅟(2 : R) * lamI *
          (-(2 : R) * (b : R) * (x.imJ * y.imJ + (a : R) * x.imK * y.imK)) := by
    calc
      -(b : R) * lamI * (x.imJ * y.imJ + (a : R) * x.imK * y.imK)
          = -((2 : R) * ⅟(2 : R)) * (b : R) * lamI *
              (x.imJ * y.imJ + (a : R) * x.imK * y.imK) := by rw [htwo]; ring
      _ = ⅟(2 : R) * lamI *
            (-(2 : R) * (b : R) * (x.imJ * y.imJ + (a : R) * x.imK * y.imK)) := by ring
  have himJ_id :
      (a : R) * lamI * (x.imK * y.imI - x.imI * y.imK) =
        ⅟(2 : R) * lamI * ((2 : R) * (a : R) * (x.imK * y.imI - x.imI * y.imK)) := by
    calc
      (a : R) * lamI * (x.imK * y.imI - x.imI * y.imK)
          = ((2 : R) * ⅟(2 : R)) * (a : R) * lamI *
              (x.imK * y.imI - x.imI * y.imK) := by rw [htwo]; ring
      _ = ⅟(2 : R) * lamI * ((2 : R) * (a : R) * (x.imK * y.imI - x.imI * y.imK)) := by ring
  have himK_id :
      lamI * (x.imI * y.imJ - x.imJ * y.imI) =
        ⅟(2 : R) * lamI * ((2 : R) * (x.imI * y.imJ - x.imJ * y.imI)) := by
    calc
      lamI * (x.imI * y.imJ - x.imJ * y.imI)
          = ((2 : R) * ⅟(2 : R)) * lamI * (x.imI * y.imJ - x.imJ * y.imI) := by rw [htwo]; ring
      _ = ⅟(2 : R) * lamI * ((2 : R) * (x.imI * y.imJ - x.imJ * y.imI)) := by ring
  ext
  · exact hre_id
  · simp
  · exact himJ_id
  · exact himK_id

/-- **Theorem 4.2**: Every symmetric super-biderivation of degree $0$ on
$\mathcal{H}^{a,b}$ vanishes identically. -/
theorem thm_4_2_symm_superbiderivation_zero
    {δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b}
    (hδ : IsHomogeneousSuperbiderivation (quatGrading R a b) 0 δ)
    (hsymm : IsSymmSuperbiderivation (quatGrading R a b) δ) :
    δ = 0 := by
  have hd1 : IsSuperderivation (quatGrading R a b) 0 (δ 1) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_one
  have hdi : IsSuperderivation (quatGrading R a b) 0 (δ (qi R a b)) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_i
  have hdj : IsSuperderivation (quatGrading R a b) 1 (δ (qj R a b)) := by
    simpa only [zero_add] using hδ.isSuperderivation_apply quat_basis_mem_one_j
  have hdk : IsSuperderivation (quatGrading R a b) 1 (δ (qk R a b)) := by
    simpa only [zero_add] using hδ.isSuperderivation_apply quat_basis_mem_one_k
  rcases isSuperderivation_zero_basis hd1 with ⟨lam1, h1_1, h1_i, h1_j, h1_k⟩
  rcases isSuperderivation_zero_basis hdi with ⟨lamI, hi_1, hi_i, hi_j, hi_k⟩
  rcases isSuperderivation_one_basis hdj with ⟨muJ, nuJ, hj_1, hj_i, hj_j, hj_k⟩
  rcases isSuperderivation_one_basis hdk with ⟨muK, nuK, hk_1, hk_i, hk_j, hk_k⟩
  have hsymm_1j := hsymm quat_basis_mem_zero_one quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, h1_j, hj_1] at hsymm_1j
  have hlam1 : lam1 = 0 := by
    simpa using congrArg QuaternionAlgebra.imK hsymm_1j
  have hsymm_jj := hsymm quat_basis_mem_one_j quat_basis_mem_one_j
  rw [koszulSign_one_one, Units.neg_smul, one_smul, hj_j] at hsymm_jj
  have hmuJ : muJ = 0 := by
    have hre : muJ = -muJ := by simpa using congrArg QuaternionAlgebra.re hsymm_jj
    have h2 : (2 : R) * muJ = 0 := by
      calc
        (2 : R) * muJ = muJ + muJ := two_mul muJ
        _ = muJ + (-muJ) := by conv_lhs => rhs; rw [hre]
        _ = 0 := add_neg_cancel muJ
    exact cancel_two_bider h2
  have hsymm_kk := hsymm quat_basis_mem_one_k quat_basis_mem_one_k
  rw [koszulSign_one_one, Units.neg_smul, one_smul, hk_k] at hsymm_kk
  have hnuK : nuK = 0 := by
    have hre : nuK = -nuK := by simpa using congrArg QuaternionAlgebra.re hsymm_kk
    have h2 : (2 : R) * nuK = 0 := by
      calc
        (2 : R) * nuK = nuK + nuK := two_mul nuK
        _ = nuK + (-nuK) := by conv_lhs => rhs; rw [hre]
        _ = 0 := add_neg_cancel nuK
    exact cancel_two_bider h2
  have hsymm_ij := hsymm quat_basis_mem_zero_i quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, hi_j, hj_i, hmuJ] at hsymm_ij
  have hlamI : lamI = 0 := by simpa using congrArg QuaternionAlgebra.imK hsymm_ij
  have hnuJ : nuJ = 0 := by
    have himJ : (0 : R) = -((b⁻¹ : Rˣ) : R) * nuJ := by
      simpa using congrArg QuaternionAlgebra.imJ hsymm_ij
    have hbn : ((b⁻¹ : Rˣ) : R) * nuJ = 0 := by
      calc
        ((b⁻¹ : Rˣ) : R) * nuJ = -(-((b⁻¹ : Rˣ) : R) * nuJ) := by ring
        _ = 0 := by rw [← himJ, neg_zero]
    calc
      nuJ = ((b : R) * ((b⁻¹ : Rˣ) : R)) * nuJ := by simp
      _ = (b : R) * (((b⁻¹ : Rˣ) : R) * nuJ) := by ring
      _ = 0 := by rw [hbn, mul_zero]
  have hsymm_ik := hsymm quat_basis_mem_zero_i quat_basis_mem_one_k
  rw [koszulSign_zero_left, one_smul, hi_k, hk_i, hlamI, hnuK] at hsymm_ik
  have hmuK : muK = 0 := by
    have himK : (0 : R) = ((b⁻¹ : Rˣ) : R) * muK := by
      simpa using congrArg QuaternionAlgebra.imK hsymm_ik
    calc
      muK = ((b : R) * ((b⁻¹ : Rˣ) : R)) * muK := by simp
      _ = (b : R) * (((b⁻¹ : Rˣ) : R) * muK) := by ring
      _ = 0 := by rw [← himK, mul_zero]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hexp := quat_bilinear_expand δ x y
  rw [h1_1, h1_i, h1_j, h1_k, hi_1, hi_i, hi_j, hi_k,
    hj_1, hj_i, hj_j, hj_k, hk_1, hk_i, hk_j, hk_k,
    hlam1, hlamI, hmuJ, hnuJ, hmuK, hnuK] at hexp
  simp [hexp]

/-- **Theorem 4.3**: Every super-biderivation $\delta$ of degree $0$ on
$\mathcal{H}^{a,b}$ has the form
$$\delta(x, y) = -b\lambda(x_3 y_3 + a x_4 y_4) + a\lambda(x_4 y_2 - x_2 y_4)j +
\lambda(x_2 y_3 - x_3 y_2)k = \frac{\lambda}{2}[x, y]_s$$
for some $\lambda \in R$. -/
theorem thm_4_3_superbiderivation_zero
    {δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b}
    (hδ : IsHomogeneousSuperbiderivation (quatGrading R a b) 0 δ) :
    ∃ lam : R, ∀ x y : GenQuat R a b,
      δ x y =
        ⟨-(b : R) * lam * (x.imJ * y.imJ + (a : R) * x.imK * y.imK),
          0,
          (a : R) * lam * (x.imK * y.imI - x.imI * y.imK),
          lam * (x.imI * y.imJ - x.imJ * y.imI)⟩ ∧
      δ x y = (⅟(2 : R) * lam) • (quatLieSuperalgebra R a b).bracket x y := by
  rcases superbiderivation_decomp_symm_skew (quatGrading R a b) hδ with
    ⟨δ_symm, δ_skew, hsymm_bd, hsymm, hskew_bd, hskew, hsum⟩
  have hsymm_zero : δ_symm = 0 := thm_4_2_symm_superbiderivation_zero hsymm_bd hsymm
  rcases thm_4_1_skew_superbiderivation_zero hskew_bd hskew with ⟨lam, hform⟩
  refine ⟨lam, fun x y ↦ ?_⟩
  rw [hsum, hsymm_zero, zero_add]
  exact hform x y

end DegreeZeroBider

/-! ### Subsection 4.2: Vanishing of $\mathrm{BDer}_1(\mathcal{H}^{a,b})$ (Theorems 4.4–4.6) -/

section DegreeOneBider

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {a b : Rˣ}

/-- **Theorem 4.4**: Every skew-super-biderivation of degree $1$ on
$\mathcal{H}^{a,b}$ vanishes identically. -/
theorem thm_4_4_skew_superbiderivation_one
    {δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b}
    (hδ : IsHomogeneousSuperbiderivation (quatGrading R a b) 1 δ)
    (hskew : IsSkewSuperbiderivation (quatGrading R a b) δ) :
    δ = 0 := by
  have hd1 : IsSuperderivation (quatGrading R a b) 1 (δ 1) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_one
  have hdi : IsSuperderivation (quatGrading R a b) 1 (δ (qi R a b)) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_i
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hdj : IsSuperderivation (quatGrading R a b) 0 (δ (qj R a b)) := by
    simpa only [h11] using hδ.isSuperderivation_apply quat_basis_mem_one_j
  have hdk : IsSuperderivation (quatGrading R a b) 0 (δ (qk R a b)) := by
    simpa only [h11] using hδ.isSuperderivation_apply quat_basis_mem_one_k
  rcases isSuperderivation_one_basis hd1 with ⟨mu1, nu1, h1_1, h1_i, h1_j, h1_k⟩
  rcases isSuperderivation_one_basis hdi with ⟨muI, nuI, hi_1, hi_i, hi_j, hi_k⟩
  rcases isSuperderivation_zero_basis hdj with ⟨lamJ, hj_1, hj_i, hj_j, hj_k⟩
  rcases isSuperderivation_zero_basis hdk with ⟨lamK, hk_1, hk_i, hk_j, hk_k⟩
  have hskew_1j := hskew quat_basis_mem_zero_one quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, h1_j, hj_1, neg_zero] at hskew_1j
  have hmu1 : mu1 = 0 := by simpa using congrArg QuaternionAlgebra.re hskew_1j
  have hskew_1k := hskew quat_basis_mem_zero_one quat_basis_mem_one_k
  rw [koszulSign_zero_left, one_smul, h1_k, hk_1, neg_zero] at hskew_1k
  have hnu1 : nu1 = 0 := by simpa using congrArg QuaternionAlgebra.re hskew_1k
  have hskew_ij := hskew quat_basis_mem_zero_i quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, hi_j, hj_i, neg_zero] at hskew_ij
  have hmuI : muI = 0 := by simpa using congrArg QuaternionAlgebra.re hskew_ij
  have hskew_ik := hskew quat_basis_mem_zero_i quat_basis_mem_one_k
  rw [koszulSign_zero_left, one_smul, hi_k, hk_i, neg_zero] at hskew_ik
  have hnuI : nuI = 0 := by simpa using congrArg QuaternionAlgebra.re hskew_ik
  have hskew_jk := hskew quat_basis_mem_one_j quat_basis_mem_one_k
  rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, hj_k, hk_j] at hskew_jk
  have hlamK : lamK = 0 := by
    have himK : (0 : R) = lamK := by simpa using congrArg QuaternionAlgebra.imK hskew_jk
    exact himK.symm
  have hlamJ : lamJ = 0 := by
    have himJ : -(a : R) * lamJ = 0 := by
      simpa using congrArg QuaternionAlgebra.imJ hskew_jk
    have ha_eq : (a : R) * lamJ = 0 := by
      calc
        (a : R) * lamJ = -(-(a : R) * lamJ) := by ring
        _ = 0 := by rw [himJ, neg_zero]
    calc
      lamJ = ((a⁻¹ : Rˣ) : R) * ((a : R) * lamJ) := by simp
      _ = 0 := by rw [ha_eq, mul_zero]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hexp := quat_bilinear_expand δ x y
  rw [h1_1, h1_i, h1_j, h1_k, hi_1, hi_i, hi_j, hi_k,
    hj_1, hj_i, hj_j, hj_k, hk_1, hk_i, hk_j, hk_k,
    hmu1, hnu1, hmuI, hnuI, hlamJ, hlamK] at hexp
  simp [hexp]

/-- **Theorem 4.5**: Every symmetric super-biderivation of degree $1$ on
$\mathcal{H}^{a,b}$ vanishes identically. -/
theorem thm_4_5_symm_superbiderivation_one
    {δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b}
    (hδ : IsHomogeneousSuperbiderivation (quatGrading R a b) 1 δ)
    (hsymm : IsSymmSuperbiderivation (quatGrading R a b) δ) :
    δ = 0 := by
  have hd1 : IsSuperderivation (quatGrading R a b) 1 (δ 1) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_one
  have hdi : IsSuperderivation (quatGrading R a b) 1 (δ (qi R a b)) := by
    simpa only [add_zero] using hδ.isSuperderivation_apply quat_basis_mem_zero_i
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hdj : IsSuperderivation (quatGrading R a b) 0 (δ (qj R a b)) := by
    simpa only [h11] using hδ.isSuperderivation_apply quat_basis_mem_one_j
  have hdk : IsSuperderivation (quatGrading R a b) 0 (δ (qk R a b)) := by
    simpa only [h11] using hδ.isSuperderivation_apply quat_basis_mem_one_k
  rcases isSuperderivation_one_basis hd1 with ⟨mu1, nu1, h1_1, h1_i, h1_j, h1_k⟩
  rcases isSuperderivation_one_basis hdi with ⟨muI, nuI, hi_1, hi_i, hi_j, hi_k⟩
  rcases isSuperderivation_zero_basis hdj with ⟨lamJ, hj_1, hj_i, hj_j, hj_k⟩
  rcases isSuperderivation_zero_basis hdk with ⟨lamK, hk_1, hk_i, hk_j, hk_k⟩
  have hsymm_1j := hsymm quat_basis_mem_zero_one quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, h1_j, hj_1] at hsymm_1j
  have hmu1 : mu1 = 0 := by simpa using congrArg QuaternionAlgebra.re hsymm_1j
  have hsymm_1k := hsymm quat_basis_mem_zero_one quat_basis_mem_one_k
  rw [koszulSign_zero_left, one_smul, h1_k, hk_1] at hsymm_1k
  have hnu1 : nu1 = 0 := by simpa using congrArg QuaternionAlgebra.re hsymm_1k
  have hsymm_ij := hsymm quat_basis_mem_zero_i quat_basis_mem_one_j
  rw [koszulSign_zero_left, one_smul, hi_j, hj_i] at hsymm_ij
  have hmuI : muI = 0 := by simpa using congrArg QuaternionAlgebra.re hsymm_ij
  have hsymm_ik := hsymm quat_basis_mem_zero_i quat_basis_mem_one_k
  rw [koszulSign_zero_left, one_smul, hi_k, hk_i] at hsymm_ik
  have hnuI : nuI = 0 := by simpa using congrArg QuaternionAlgebra.re hsymm_ik
  have hsymm_jk := hsymm quat_basis_mem_one_j quat_basis_mem_one_k
  rw [koszulSign_one_one, Units.neg_smul, one_smul, hj_k, hk_j] at hsymm_jk
  have hlamK : lamK = 0 := by
    have himK : (0 : R) = -lamK := by simpa using congrArg QuaternionAlgebra.imK hsymm_jk
    calc
      lamK = -(-lamK) := by ring
      _ = 0 := by rw [← himK, neg_zero]
  have hlamJ : lamJ = 0 := by
    have himJ : -(a : R) * lamJ = 0 := by
      simpa using congrArg QuaternionAlgebra.imJ hsymm_jk
    have ha_eq : (a : R) * lamJ = 0 := by
      calc
        (a : R) * lamJ = -(-(a : R) * lamJ) := by ring
        _ = 0 := by rw [himJ, neg_zero]
    calc
      lamJ = ((a⁻¹ : Rˣ) : R) * ((a : R) * lamJ) := by simp
      _ = 0 := by rw [ha_eq, mul_zero]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hexp := quat_bilinear_expand δ x y
  rw [h1_1, h1_i, h1_j, h1_k, hi_1, hi_i, hi_j, hi_k,
    hj_1, hj_i, hj_j, hj_k, hk_1, hk_i, hk_j, hk_k,
    hmu1, hnu1, hmuI, hnuI, hlamJ, hlamK] at hexp
  simp [hexp]

/-- **Theorem 4.6**: Every super-biderivation of degree $1$ on $\mathcal{H}^{a,b}$ vanishes
identically. -/
theorem thm_4_6_superbiderivation_one_eq_zero
    {δ : GenQuat R a b →ₗ[R] GenQuat R a b →ₗ[R] GenQuat R a b}
    (hδ : IsHomogeneousSuperbiderivation (quatGrading R a b) 1 δ) :
    δ = 0 := by
  rcases superbiderivation_decomp_symm_skew (quatGrading R a b) hδ with
    ⟨δ_symm, δ_skew, hsymm_bd, hsymm, hskew_bd, hskew, hsum⟩
  rw [hsum, thm_4_5_symm_superbiderivation_one hsymm_bd hsymm,
    thm_4_4_skew_superbiderivation_one hskew_bd hskew, add_zero]

/-- **Theorem 4.6 (Submodule form)**: $\mathrm{BDer}_1(\mathcal{H}^{a,b}) = \{0\}$. -/
theorem thm_4_6_superbiderivationSubmodule_one_eq_bot :
    superbiderivationSubmodule (quatGrading R a b) 1 = ⊥ := by
  rw [eq_bot_iff]
  intro δ hδ
  rw [Submodule.mem_bot]
  exact thm_4_6_superbiderivation_one_eq_zero hδ

end DegreeOneBider

/-! ### Non-degenerate witnesses and formal errata counterexample -/

section WitnessesAndErrata

/-- The Lie superbracket $[x, y]_s$ on $\mathcal{H}^{a,b}$ is a skew-super-biderivation of
degree $0$. -/
theorem isHomogeneousSuperbiderivation_zero_bracket
    {R : Type*} [CommRing R] {a b : Rˣ} :
    IsHomogeneousSuperbiderivation (quatGrading R a b) 0 (quatLieSuperalgebra R a b).bracket ∧
      IsSkewSuperbiderivation (quatGrading R a b) (quatLieSuperalgebra R a b).bracket := by
  refine ⟨⟨(quatLieSuperalgebra R a b).isHomogeneousBilinearMap_zero_bracket, ?_, ?_⟩, ?_⟩
  · intro α β η x y z hx hy hz
    rw [koszulSign_zero_left, one_smul]
    have hbr := quatLieSuperalgebra_bracket_apply R a b
    rw [hbr (x * y) z, hbr y z, hbr x z]
    rcases eq_zero_or_eq_one α with rfl | rfl <;>
      rcases eq_zero_or_eq_one β with rfl | rfl <;>
      rcases eq_zero_or_eq_one η with rfl | rfl
    all_goals
      try rcases (mem_quatGrading_zero_iff R a b).mp hx with ⟨hxj, hxk⟩
      try rcases (mem_quatGrading_one_iff R a b).mp hx with ⟨hxr, hxi⟩
      try rcases (mem_quatGrading_zero_iff R a b).mp hy with ⟨hyj, hyk⟩
      try rcases (mem_quatGrading_one_iff R a b).mp hy with ⟨hyr, hyi⟩
      try rcases (mem_quatGrading_zero_iff R a b).mp hz with ⟨hzj, hzk⟩
      try rcases (mem_quatGrading_one_iff R a b).mp hz with ⟨hzr, hzi⟩
      ext <;> simp_all [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one] <;> ring
  · intro α β η x y z hx hy hz
    rw [zero_add]
    have hbr := quatLieSuperalgebra_bracket_apply R a b
    rw [hbr x (y * z), hbr x y, hbr x z]
    rcases eq_zero_or_eq_one α with rfl | rfl <;>
      rcases eq_zero_or_eq_one β with rfl | rfl <;>
      rcases eq_zero_or_eq_one η with rfl | rfl
    all_goals
      try rcases (mem_quatGrading_zero_iff R a b).mp hx with ⟨hxj, hxk⟩
      try rcases (mem_quatGrading_one_iff R a b).mp hx with ⟨hxr, hxi⟩
      try rcases (mem_quatGrading_zero_iff R a b).mp hy with ⟨hyj, hyk⟩
      try rcases (mem_quatGrading_one_iff R a b).mp hy with ⟨hyr, hyi⟩
      try rcases (mem_quatGrading_zero_iff R a b).mp hz with ⟨hzj, hzk⟩
      try rcases (mem_quatGrading_one_iff R a b).mp hz with ⟨hzr, hzi⟩
      ext <;> simp_all [koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one] <;> ring
  · intro α β x y hx hy
    exact (quatLieSuperalgebra R a b).bracket_skew hx hy

/-- **Errata witness for Theorems 4.1 & 4.3**: On $\mathcal{H}^{2,1}(\mathbb{Q})$ ($a = 2, b = 1$),
the Lie superbracket $\delta(x, y) = [x, y]_s$ is a non-zero skew-super-biderivation of degree $0$
for which no $\lambda \in \mathbb{Q}$ satisfies the printed formula
$-ab\lambda(x_3 y_3 + x_4 y_4) + \cdots$ (since $(j, j)$ forces $\lambda = 1$ while $(k, k)$
gives $-4 \ne -2$), whereas the corrected formula $-b\lambda(x_3 y_3 + a x_4 y_4) + \cdots$
holds with $\lambda = 2$. -/
theorem errata_thm_4_1_formula_counterexample :
    let a : ℚˣ := Units.mk0 2 (by norm_num)
    let b : ℚˣ := Units.mk0 1 (by norm_num)
    let δ := (quatLieSuperalgebra ℚ a b).bracket
    IsHomogeneousSuperbiderivation (quatGrading ℚ a b) 0 δ ∧
      IsSkewSuperbiderivation (quatGrading ℚ a b) δ ∧
      δ ≠ 0 ∧
      ¬ ∃ lam : ℚ, ∀ x y : GenQuat ℚ a b,
        δ x y =
          ⟨-(a : ℚ) * (b : ℚ) * lam * (x.imJ * y.imJ + x.imK * y.imK),
            0,
            (a : ℚ) * lam * (x.imK * y.imI - x.imI * y.imK),
            lam * (x.imI * y.imJ - x.imJ * y.imI)⟩ := by
  intro a b
  dsimp only
  refine ⟨isHomogeneousSuperbiderivation_zero_bracket.1,
    isHomogeneousSuperbiderivation_zero_bracket.2, ?_, ?_⟩
  · intro hzero
    have hjj := LinearMap.congr_fun
      (LinearMap.congr_fun hzero (qj ℚ a b)) (qj ℚ a b)
    rw [LinearMap.zero_apply, LinearMap.zero_apply, quatLieSuperalgebra_bracket_apply] at hjj
    have hre := congrArg QuaternionAlgebra.re hjj
    simp [a, b] at hre
  · rintro ⟨lam, hlam⟩
    have hjj := congrArg QuaternionAlgebra.re (hlam (qj ℚ a b) (qj ℚ a b))
    have hkk := congrArg QuaternionAlgebra.re (hlam (qk ℚ a b) (qk ℚ a b))
    rw [quatLieSuperalgebra_bracket_apply] at hjj hkk
    simp [a, b] at hjj hkk
    linarith

end WitnessesAndErrata

end Papers.arxiv_2511_12555
