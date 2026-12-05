module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Papers.arxiv_2512_05779.KuperbergNetwork
public import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Kuperberg's Quantum Invariants, Group-Hopf Evaluations, Corollary 20, and Theorem 15

This module formalizes the Hopf-algebraic evaluation and algorithmic contraction results of
Section 5 (`tensor.tex`) and Appendix D (`app-tensor.tex`) of Kristóf Huszár and Clément Maria,
*On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`), under standard Lean axioms:

1. **Involutory Hopf algebras and finite group Hopf algebras**:
   `IsInvolutoryHopfAlgebra`, `instIsInvolutoryHopfAlgebraOfCommRing`,
   `instIsInvolutoryHopfAlgebraMonoidAlgebra`, `groupAlgebra_mul_single_one`,
   `groupAlgebra_comul_single_one`, `groupAlgebra_antipode_single_one`, `finrank_monoidAlgebra`,
   and the concrete 6-dimensional non-abelian witness $\mathbb{F}[S_3]$ (`Example 17`, `tensor.tex`
   lines 100–102).
2. **$(1, 1)$-contraction, cyclic trace symmetry, and Kuperberg's normalization formula**:
   `contraction11`, `contraction11_comp_comm`, `contraction11_comp_cycle`,
   `contraction11_listProd_append_comm`, `contraction11_listProd_rotate` (Figure
   `fig:hopf-tensors-shorthand`), and `HeegaardDiagram.kuperbergExponent` / `kuperbergInvariant`
   (`\label{eq:kuperberg}`, `tensor.tex` line 86) with minimal ($-g$) and triangulation
   ($1 - v - 2n$) specializations.
3. **Coordinate-free Kuperberg evaluation and group-Hopf evaluations**:
   `CyclicOrientedHeegaardDiagram.kuperbergZ`, `kuperbergInvariantOfCyclic`,
   `Triangulation3D.kuperbergZ`, `Triangulation3D.kuperbergInvariant`, the general basis-sum
   formula `kuperbergZ_monoidAlgebra`, and concrete evaluations on $S^3$ (`s3CyclicDiagram`:
   $\mathscr{Z} = |G|$, $\sharp = 1$) and $\mathbb{RP}^3$ (`rp3CyclicDiagram`:
   $\mathscr{Z} = |\{g \in G : g^2 = 1\}| \cdot |G|$, $\sharp = |\{g \in G : g^2 = 1\}|$,
   giving $\sharp = 4$ for $G = S_3$).
4. **Corollary 20 and Theorem 15**:
   wired directly to `TensorNetwork.contraction_tree_eval`, plus concrete instantiations on
   `oneTetTriangulation` and `twoTetTriangulation`.
-/

public section

open Finset SimpleGraph
open scoped TensorProduct

namespace Papers.arxiv_2512_05779

/-! ### 1. Involutory Hopf Algebras and Finite Group Hopf Algebras -/

/-- A Hopf algebra $\mathcal{H}$ over a field $\mathbb{F}$ is *involutory* if its antipode
$\mathsf{S} : \mathcal{H} \to \mathcal{H}$ satisfies
$\mathsf{S} \circ \mathsf{S} = \mathrm{id}_{\mathcal{H}}$. -/
class IsInvolutoryHopfAlgebra (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] : Prop where
  /-- Applying the antipode twice recovers the original element. -/
  antipode_antipode : ∀ x : H, HopfAlgebra.antipode 𝔽 (HopfAlgebra.antipode 𝔽 x) = x

namespace IsInvolutoryHopfAlgebra

variable {𝔽 H : Type*} [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] [IsInvolutoryHopfAlgebra 𝔽 H]

/-- In an involutory Hopf algebra, $\mathsf{S}(\mathsf{S}(x)) = x$ for every $x \in \mathcal{H}$.
-/
@[simp]
theorem antipode_antipode_apply (x : H) :
    HopfAlgebra.antipode 𝔽 (HopfAlgebra.antipode 𝔽 x) = x :=
  IsInvolutoryHopfAlgebra.antipode_antipode x

variable (𝔽 H) in
/-- Linear-map formulation of involutoriness:
$\mathsf{S} \circ \mathsf{S} = \mathrm{id}_{\mathcal{H}}$. -/
@[simp]
theorem antipode_comp_antipode :
    (HopfAlgebra.antipode 𝔽 ∘ₗ HopfAlgebra.antipode 𝔽 : H →ₗ[𝔽] H) = LinearMap.id := by
  ext x; exact antipode_antipode x

end IsInvolutoryHopfAlgebra

/-- Characterization of `IsInvolutoryHopfAlgebra` by $\mathsf{S} \circ \mathsf{S} = \mathrm{id}$.
-/
theorem isInvolutoryHopfAlgebra_iff (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] :
    IsInvolutoryHopfAlgebra 𝔽 H ↔
      (HopfAlgebra.antipode 𝔽 ∘ₗ HopfAlgebra.antipode 𝔽 : H →ₗ[𝔽] H) = LinearMap.id :=
  ⟨fun _ ↦ IsInvolutoryHopfAlgebra.antipode_comp_antipode 𝔽 H,
    fun h ↦ ⟨fun x ↦ DFunLike.congr_fun h x⟩⟩

/-- Every commutative Hopf algebra over a field $\mathbb{F}$ is involutory. -/
instance instIsInvolutoryHopfAlgebraOfCommRing (𝔽 H : Type*) [Field 𝔽] [CommRing H]
    [HopfAlgebra 𝔽 H] : IsInvolutoryHopfAlgebra 𝔽 H where
  antipode_antipode := TauCeti.HopfAlgebra.antipode_antipode

/-- For any group $G$ and field $\mathbb{F}$, the group Hopf algebra $\mathbb{F}[G]$ is
involutory, since $\mathsf{S}(g) = g^{-1}$ satisfies $(g^{-1})^{-1} = g$. -/
instance instIsInvolutoryHopfAlgebraMonoidAlgebra (𝔽 G : Type*) [Field 𝔽] [Group G] :
    IsInvolutoryHopfAlgebra 𝔽 (MonoidAlgebra 𝔽 G) := by
  rw [isInvolutoryHopfAlgebra_iff]
  ext g : 2
  simp [MonoidAlgebra.antipode_single, inv_inv]

/-- In $\mathbb{F}[G]$, multiplication acts on group basis elements by $\mathsf{M}(g \otimes h) =
gh$. -/
theorem groupAlgebra_mul_single_one (𝔽 : Type*) [Field 𝔽] {G : Type*} [Group G] (g h : G) :
    MonoidAlgebra.single g (1 : 𝔽) * MonoidAlgebra.single h (1 : 𝔽) =
      MonoidAlgebra.single (g * h) (1 : 𝔽) := by
  rw [MonoidAlgebra.single_mul_single, one_mul]

/-- In $\mathbb{F}[G]$, comultiplication acts on group basis elements by $\mathsf{\Delta}(g) =
g \otimes g$. -/
theorem groupAlgebra_comul_single_one (𝔽 : Type*) [Field 𝔽] {G : Type*} (g : G) :
    Coalgebra.comul (R := 𝔽) (MonoidAlgebra.single g (1 : 𝔽)) =
      MonoidAlgebra.single g (1 : 𝔽) ⊗ₜ[𝔽] MonoidAlgebra.single g (1 : 𝔽) := by
  simp

/-- In $\mathbb{F}[G]$, the antipode acts on group basis elements by $\mathsf{S}(g) = g^{-1}$. -/
theorem groupAlgebra_antipode_single_one (𝔽 : Type*) [Field 𝔽] {G : Type*} [Group G] (g : G) :
    HopfAlgebra.antipode 𝔽 (MonoidAlgebra.single g (1 : 𝔽)) =
      MonoidAlgebra.single g⁻¹ (1 : 𝔽) := by
  simp [MonoidAlgebra.antipode_single]

/-- For any finite type $G$ and field $\mathbb{F}$, $\mathbb{F}[G]$ is finite-dimensional. -/
instance instFiniteDimensionalMonoidAlgebra (𝔽 G : Type*) [Field 𝔽] [Finite G] :
    FiniteDimensional 𝔽 (MonoidAlgebra 𝔽 G) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact Module.Finite.of_basis (MonoidAlgebra.basis G 𝔽)

/-- The $\mathbb{F}$-dimension of $\mathbb{F}[G]$ equals $|G|$. -/
@[simp]
theorem finrank_monoidAlgebra (𝔽 G : Type*) [Field 𝔽] [Fintype G] :
    Module.finrank 𝔽 (MonoidAlgebra 𝔽 G) = Fintype.card G :=
  Module.finrank_eq_card_basis (MonoidAlgebra.basis G 𝔽)

/-- Concrete non-abelian 6-dimensional involutory group Hopf algebra $\mathbb{F}[S_3]$. -/
theorem symmGroup3_groupHopfAlgebra_involutory_and_finrank (𝔽 : Type*) [Field 𝔽] :
    IsInvolutoryHopfAlgebra 𝔽 (MonoidAlgebra 𝔽 (Equiv.Perm (Fin 3))) ∧
      Module.finrank 𝔽 (MonoidAlgebra 𝔽 (Equiv.Perm (Fin 3))) = 6 := by
  refine ⟨inferInstance, ?_⟩
  rw [finrank_monoidAlgebra]; decide

/-! ### 2. $(1, 1)$-Contraction, Cyclic Trace Symmetry, and Kuperberg's Formula -/

/-- The $(1, 1)$-contraction map $C_{1, 1} = \mathrm{Tr} : \mathrm{End}_{\mathbb{F}}(V) \to
\mathbb{F}$. -/
noncomputable def contraction11 (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] :
    (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽 :=
  LinearMap.trace 𝔽 V

lemma contraction11_def (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] :
    contraction11 𝔽 V = LinearMap.trace 𝔽 V := by unfold contraction11; rfl

@[simp]
theorem contraction11_apply (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (A : V →ₗ[𝔽] V) : contraction11 𝔽 V A = LinearMap.trace 𝔽 V A := by
  unfold contraction11; rfl

theorem contraction11_comp_comm {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (A B : V →ₗ[𝔽] V) : contraction11 𝔽 V (A ∘ₗ B) = contraction11 𝔽 V (B ∘ₗ A) :=
  LinearMap.trace_mul_comm 𝔽 A B

theorem contraction11_comp_cycle {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (A B C : V →ₗ[𝔽] V) :
    contraction11 𝔽 V (A ∘ₗ B ∘ₗ C) = contraction11 𝔽 V (C ∘ₗ A ∘ₗ B) :=
  LinearMap.trace_mul_cycle 𝔽 A B C

theorem contraction11_id (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V] : contraction11 𝔽 V LinearMap.id = (Module.finrank 𝔽 V : 𝔽) :=
  LinearMap.trace_id 𝔽 V

/-- Cyclic trace symmetry for a split finite product of linear endomorphisms:
$\mathrm{Tr}(L_1 L_2) = \mathrm{Tr}(L_2 L_1)$ (Figure `fig:hopf-tensors-shorthand`). -/
theorem contraction11_listProd_append_comm {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (L₁ L₂ : List (Module.End 𝔽 V)) :
    contraction11 𝔽 V (L₁ ++ L₂).prod = contraction11 𝔽 V (L₂ ++ L₁).prod := by
  rw [List.prod_append, List.prod_append]
  exact LinearMap.trace_mul_comm 𝔽 L₁.prod L₂.prod

/-- Cyclic invariance of $(1, 1)$-contraction under arbitrary cyclic rotation of a finite list of
linear endomorphisms (`tensor.tex`, Footnote 11). -/
theorem contraction11_listProd_rotate {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (L : List (Module.End 𝔽 V)) (k : ℕ) :
    contraction11 𝔽 V (L.rotate k).prod = contraction11 𝔽 V L.prod := by
  rw [List.rotate_eq_drop_append_take_mod]
  simpa [List.take_append_drop] using
    contraction11_listProd_append_comm (L.drop (k % L.length)) (L.take (k % L.length))

namespace HeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : HeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- The dimension exponent $g(\mathscr{S}) - |\bm{\alpha}| - |\bm{\beta}| \in \mathbb{Z}$. -/
def kuperbergExponent : ℤ :=
  (D.surfaceGenus : ℤ) - (D.numAlphaCurves : ℤ) - (D.numBetaCurves : ℤ)

lemma kuperbergExponent_def :
    D.kuperbergExponent =
      (D.surfaceGenus : ℤ) - (D.numAlphaCurves : ℤ) - (D.numBetaCurves : ℤ) := by
  unfold kuperbergExponent; rfl

theorem kuperbergExponent_of_isMinimal (h : D.IsMinimal) :
    D.kuperbergExponent = -(D.surfaceGenus : ℤ) := by
  rcases h with ⟨hα, hβ⟩; rw [kuperbergExponent_def, hα, hβ]; ring

/-- Kuperberg's normalization formula (`\label{eq:kuperberg}`, `tensor.tex` line 86):
$\sharp(\vec{\mathcal{D}}, \mathcal{H}) := Z \cdot
(\dim_{\mathbb{F}} \mathcal{H})^{g(\mathscr{S}) - |\bm{\alpha}| - |\bm{\beta}|}$. -/
@[nolint unusedArguments]
noncomputable def kuperbergInvariant (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (Z : 𝔽) : 𝔽 :=
  Z * (Module.finrank 𝔽 H : 𝔽) ^
    ((D.surfaceGenus : ℤ) - (D.numAlphaCurves : ℤ) - (D.numBetaCurves : ℤ))

lemma kuperbergInvariant_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (Z : 𝔽) :
    D.kuperbergInvariant 𝔽 H Z =
      Z * (Module.finrank 𝔽 H : 𝔽) ^
        ((D.surfaceGenus : ℤ) - (D.numAlphaCurves : ℤ) - (D.numBetaCurves : ℤ)) := by
  unfold kuperbergInvariant; rfl

theorem kuperbergInvariant_eq_mul_zpow_kuperbergExponent (𝔽 H : Type*) [Field 𝔽] [Ring H]
    [HopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H] (Z : 𝔽) :
    D.kuperbergInvariant 𝔽 H Z = Z * (Module.finrank 𝔽 H : 𝔽) ^ D.kuperbergExponent := by
  rw [kuperbergInvariant_def, kuperbergExponent_def]

theorem kuperbergInvariant_of_isMinimal (h : D.IsMinimal) (𝔽 H : Type*) [Field 𝔽] [Ring H]
    [HopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H] (Z : 𝔽) :
    D.kuperbergInvariant 𝔽 H Z = Z * (Module.finrank 𝔽 H : 𝔽) ^ (-(D.surfaceGenus : ℤ)) := by
  rw [kuperbergInvariant_eq_mul_zpow_kuperbergExponent, D.kuperbergExponent_of_isMinimal h]

@[simp]
theorem kuperbergInvariant_monoidAlgebra (𝔽 G : Type*) [Field 𝔽] [Group G] [Fintype G] (Z : 𝔽) :
    D.kuperbergInvariant 𝔽 (MonoidAlgebra 𝔽 G) Z =
      Z * (Fintype.card G : 𝔽) ^
        ((D.surfaceGenus : ℤ) - (D.numAlphaCurves : ℤ) - (D.numBetaCurves : ℤ)) := by
  rw [kuperbergInvariant_def, finrank_monoidAlgebra]

end HeegaardDiagram

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- For $\mathcal{D}(\mathcal{T})$ ($g = n + 1$, $|\bm{\alpha}| = v + n$, $|\bm{\beta}| = 2n$),
the Kuperberg dimension exponent equals $1 - v - 2n$. -/
@[simp]
theorem kuperbergExponent_inducedHeegaardDiagram :
    T.inducedHeegaardDiagram.kuperbergExponent =
      1 - (T.numVertices : ℤ) - 2 * (T.numTetrahedra : ℤ) := by
  have he := T.numEdges_eq_numVertices_add_numTetrahedra
  have hf := T.numTriangles_eq_two_mul_numTetrahedra
  rw [HeegaardDiagram.kuperbergExponent_def, HeegaardDiagram.numAlphaCurves_def,
    HeegaardDiagram.numBetaCurves_def]
  change ((T.splittingGenus : ℤ) - (T.numEdges : ℤ) - (T.numTriangles : ℤ)) =
    1 - (T.numVertices : ℤ) - 2 * (T.numTetrahedra : ℤ)
  rw [splittingGenus_def, he, hf]; push_cast; ring

/-- For $\mathcal{D}(\mathcal{T})$, $\sharp(\mathcal{D}(\mathcal{T}), \mathcal{H}) =
Z \cdot (\dim_{\mathbb{F}} \mathcal{H})^{1 - v - 2n}$. -/
theorem kuperbergInvariant_inducedHeegaardDiagram (𝔽 H : Type*) [Field 𝔽] [Ring H]
    [HopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H] (Z : 𝔽) :
    T.inducedHeegaardDiagram.kuperbergInvariant 𝔽 H Z =
      Z * (Module.finrank 𝔽 H : 𝔽) ^ (1 - (T.numVertices : ℤ) - 2 * (T.numTetrahedra : ℤ)) := by
  rw [HeegaardDiagram.kuperbergInvariant_eq_mul_zpow_kuperbergExponent,
    T.kuperbergExponent_inducedHeegaardDiagram]

end Triangulation3D

/-! ### 3. Coordinate-Free & Group-Hopf Evaluations of Kuperberg Tensor Networks -/

namespace CyclicOrientedHeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : CyclicOrientedHeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- Genuine coordinate-free Kuperberg tensor network evaluation
$\mathscr{Z}(\vec{\mathcal{D}}, \mathcal{H}) :=
\mathscr{Z}(\mathcal{K}(\vec{\mathcal{D}}, \mathcal{H})) \in \mathbb{F}$. -/
noncomputable def kuperbergZ (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] : 𝔽 :=
  (D.kuperbergTensorNetwork 𝔽 H).eval

lemma kuperbergZ_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] :
    D.kuperbergZ 𝔽 H = (D.kuperbergTensorNetwork 𝔽 H).eval := by
  unfold kuperbergZ; rfl

/-- Genuine normalized Kuperberg invariant $\sharp(\vec{\mathcal{D}}, \mathcal{H})$. -/
noncomputable def kuperbergInvariantOfCyclic (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] : 𝔽 :=
  D.toHeegaardDiagram.kuperbergInvariant 𝔽 H (D.kuperbergZ 𝔽 H)

lemma kuperbergInvariantOfCyclic_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] :
    D.kuperbergInvariantOfCyclic 𝔽 H =
      D.toHeegaardDiagram.kuperbergInvariant 𝔽 H (D.kuperbergZ 𝔽 H) := by
  unfold kuperbergInvariantOfCyclic; rfl

/-- A valid $G$-labeling `(x, y)` of the $\alpha$- and $\beta$-wires of `D`:
`y` is constant along each $\beta$-cycle, and `x` obeys the $\alpha$-multiplication relation at
every crossing `c` with an inverse at negative crossings. -/
def IsValidGroupLabeling {G : Type*} [Group G] (x y : Crossing → G) : Prop :=
  (∀ c : Crossing, y (D.betaNext c) = y c) ∧
    (∀ c : Crossing,
      x c = (if D.isNegativeCrossing c = true then (y c)⁻¹ else y c) * x (D.alphaNext.symm c))

lemma isValidGroupLabeling_def {G : Type*} [Group G] (x y : Crossing → G) :
    D.IsValidGroupLabeling x y =
      ((∀ c : Crossing, y (D.betaNext c) = y c) ∧
        (∀ c : Crossing,
          x c = (if D.isNegativeCrossing c = true then (y c)⁻¹ else y c) *
            x (D.alphaNext.symm c))) := by
  unfold IsValidGroupLabeling; rfl

@[simp, grind =]
lemma isValidGroupLabeling_iff {G : Type*} [Group G] {x y : Crossing → G} :
    D.IsValidGroupLabeling x y ↔
      (∀ c : Crossing, y (D.betaNext c) = y c) ∧
        (∀ c : Crossing,
          x c = (if D.isNegativeCrossing c = true then (y c)⁻¹ else y c) *
            x (D.alphaNext.symm c)) := by
  rw [isValidGroupLabeling_def]

instance instDecidableIsValidGroupLabeling {G : Type*} [Group G] [DecidableEq G]
    (x y : Crossing → G) : Decidable (D.IsValidGroupLabeling x y) :=
  decidable_of_iff _ D.isValidGroupLabeling_iff.symm

private abbrev kMulOut (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] (c : Crossing) :
    (D.kuperbergTensorNetwork 𝔽 H).OutPort :=
  ⟨⟨.inl (c, false), (0 : Fin 3)⟩, rfl⟩

private abbrev kComulBeta (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] (c : Crossing) :
    (D.kuperbergTensorNetwork 𝔽 H).OutPort :=
  ⟨⟨.inl (c, true), (0 : Fin 3)⟩, rfl⟩

private abbrev kComulCross (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] (c : Crossing) :
    (D.kuperbergTensorNetwork 𝔽 H).OutPort :=
  ⟨⟨.inl (c, true), (1 : Fin 3)⟩, rfl⟩

private abbrev kAntipodeOut (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] (s : D.SCoupon) :
    (D.kuperbergTensorNetwork 𝔽 H).OutPort :=
  ⟨⟨.inr s, (0 : Fin 2)⟩, rfl⟩

private abbrev kMulCrossIn (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] (c : Crossing) :
    (D.kuperbergTensorNetwork 𝔽 H).InPort :=
  ⟨⟨.inl (c, false), (1 : Fin 3)⟩, rfl⟩

private lemma monoidAlgebra_basis_apply_eq {𝔽 G : Type*} [Field 𝔽] (g : G) :
    MonoidAlgebra.basis G 𝔽 g = MonoidAlgebra.single g (1 : 𝔽) := by
  simp [MonoidAlgebra.basis]

private lemma monoidAlgebra_dualBasis_basis {𝔽 G : Type*} [Field 𝔽] [Finite G]
    [DecidableEq G] (g h : G) :
    (MonoidAlgebra.basis G 𝔽).dualBasis g (MonoidAlgebra.basis G 𝔽 h) =
      if h = g then (1 : 𝔽) else 0 :=
  Module.Basis.dualBasis_apply_self (MonoidAlgebra.basis G 𝔽) g h

private lemma kuperberg_mul_factor {𝔽 G : Type*} [Field 𝔽] [Group G] [Finite G] [DecidableEq G]
    (f : (D.kuperbergTensorNetwork 𝔽 (MonoidAlgebra 𝔽 G)).OutPort → G) (c : Crossing) :
    let H := MonoidAlgebra 𝔽 G
    let N := D.kuperbergTensorNetwork 𝔽 H
    let b := MonoidAlgebra.basis G 𝔽
    N.tensor (.inl (c, false)) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false))) =
      if f (N.wire.symm (D.kMulCrossIn 𝔽 H c)) * f (D.kMulOut 𝔽 H (D.alphaNext.symm c)) =
        f (D.kMulOut 𝔽 H c)
      then (1 : 𝔽) else 0 := by
  let H := MonoidAlgebra 𝔽 G
  let N := D.kuperbergTensorNetwork 𝔽 H
  let b := MonoidAlgebra.basis G 𝔽
  have h0 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false)) (0 : Fin 3) =
      b.dualBasis (f (D.kMulOut 𝔽 H c)) :=
    (N.wirePortArg_out (b.dualBasis ∘ f) (b ∘ f)
      (c := .inl (c, false)) (p := (0 : Fin 3)) rfl).trans (PortArg.castLinear_rfl _)
  have h1 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false)) (1 : Fin 3) =
      ULift.up (b (f (N.wire.symm (D.kMulCrossIn 𝔽 H c)))) :=
    (N.wirePortArg_inn (b.dualBasis ∘ f) (b ∘ f)
      (c := .inl (c, false)) (p := (1 : Fin 3)) rfl).trans (PortArg.castLinear_rfl _)
  have h2 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false)) (2 : Fin 3) =
      ULift.up (b (f (D.kMulOut 𝔽 H (D.alphaNext.symm c)))) := by
    have h2' := N.wirePortArg_inn (b.dualBasis ∘ f) (b ∘ f)
      (c := .inl (c, false)) (p := (2 : Fin 3)) rfl
    refine h2'.trans ?_
    change ULift.up (b (f (D.kuperbergWire.symm ⟨⟨.inl (c, false), 2⟩, rfl⟩))) = _
    rw [D.kuperbergWire_symm_mul_alpha]; rfl
  refine (bilinearMapTensor_apply (LinearMap.mul 𝔽 H)
    (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false)))).trans ?_
  rw [h0, h1, h2]
  change (b.dualBasis (f (D.kMulOut 𝔽 H c)))
    (b (f (N.wire.symm (D.kMulCrossIn 𝔽 H c))) * b (f (D.kMulOut 𝔽 H (D.alphaNext.symm c)))) = _
  rw [monoidAlgebra_basis_apply_eq, monoidAlgebra_basis_apply_eq, groupAlgebra_mul_single_one,
    ← monoidAlgebra_basis_apply_eq]
  exact monoidAlgebra_dualBasis_basis _ _

private lemma kuperberg_comul_factor {𝔽 G : Type*} [Field 𝔽] [Group G] [Finite G] [DecidableEq G]
    (f : (D.kuperbergTensorNetwork 𝔽 (MonoidAlgebra 𝔽 G)).OutPort → G) (c : Crossing) :
    let H := MonoidAlgebra 𝔽 G
    let N := D.kuperbergTensorNetwork 𝔽 H
    let b := MonoidAlgebra.basis G 𝔽
    N.tensor (.inl (c, true)) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true))) =
      if f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulBeta 𝔽 H c) ∧
          f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulCross 𝔽 H c)
      then (1 : 𝔽) else 0 := by
  let H := MonoidAlgebra 𝔽 G
  let N := D.kuperbergTensorNetwork 𝔽 H
  let b := MonoidAlgebra.basis G 𝔽
  have h0 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true)) (0 : Fin 3) =
      b.dualBasis (f (D.kComulBeta 𝔽 H c)) :=
    (N.wirePortArg_out (b.dualBasis ∘ f) (b ∘ f) (c := .inl (c, true)) (p := (0 : Fin 3)) rfl).trans
      (PortArg.castLinear_rfl _)
  have h1 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true)) (1 : Fin 3) =
      b.dualBasis (f (D.kComulCross 𝔽 H c)) :=
    (N.wirePortArg_out (b.dualBasis ∘ f) (b ∘ f) (c := .inl (c, true)) (p := (1 : Fin 3)) rfl).trans
      (PortArg.castLinear_rfl _)
  have h2 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true)) (2 : Fin 3) =
      ULift.up (b (f (D.kComulBeta 𝔽 H (D.betaNext.symm c)))) := by
    have h2' := N.wirePortArg_inn (b.dualBasis ∘ f) (b ∘ f)
      (c := .inl (c, true)) (p := (2 : Fin 3)) rfl
    refine h2'.trans ?_
    change ULift.up (b (f (D.kuperbergWire.symm ⟨⟨.inl (c, true), 2⟩, rfl⟩))) = _
    rw [D.kuperbergWire_symm_comul_beta]; rfl
  refine (comulTensor_apply (Coalgebra.comul (R := 𝔽))
    (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true)))).trans ?_
  rw [h0, h1, h2]
  change (TensorProduct.lid 𝔽 𝔽)
    ((TensorProduct.map (b.dualBasis (f (D.kComulBeta 𝔽 H c)))
        (b.dualBasis (f (D.kComulCross 𝔽 H c))))
      (Coalgebra.comul (R := 𝔽) (b (f (D.kComulBeta 𝔽 H (D.betaNext.symm c)))))) = _
  rw [monoidAlgebra_basis_apply_eq, groupAlgebra_comul_single_one,
    ← monoidAlgebra_basis_apply_eq, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    smul_eq_mul, monoidAlgebra_dualBasis_basis, monoidAlgebra_dualBasis_basis]
  by_cases h1' : f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulBeta 𝔽 H c)
  · by_cases h2' : f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulCross 𝔽 H c)
    · have h12 : f (D.kComulBeta 𝔽 H c) = f (D.kComulCross 𝔽 H c) := h1'.symm.trans h2'
      simp [h1', h12]
    · have h12 : f (D.kComulBeta 𝔽 H c) ≠ f (D.kComulCross 𝔽 H c) := fun h ↦ h2' (h1'.trans h)
      simp [h1', h12]
  · simp [h1']

private lemma kuperberg_antipode_factor {𝔽 G : Type*} [Field 𝔽] [Group G] [Finite G]
    [DecidableEq G] (f : (D.kuperbergTensorNetwork 𝔽 (MonoidAlgebra 𝔽 G)).OutPort → G)
    (s : D.SCoupon) :
    let H := MonoidAlgebra 𝔽 G
    let N := D.kuperbergTensorNetwork 𝔽 H
    let b := MonoidAlgebra.basis G 𝔽
    N.tensor (.inr s) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inr s)) =
      if (f (D.kComulCross 𝔽 H s.1))⁻¹ = f (D.kAntipodeOut 𝔽 H s) then (1 : 𝔽) else 0 := by
  let H := MonoidAlgebra 𝔽 G
  let N := D.kuperbergTensorNetwork 𝔽 H
  let b := MonoidAlgebra.basis G 𝔽
  have h0 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inr s) (0 : Fin 2) =
      b.dualBasis (f (D.kAntipodeOut 𝔽 H s)) :=
    (N.wirePortArg_out (b.dualBasis ∘ f) (b ∘ f) (c := .inr s) (p := (0 : Fin 2)) rfl).trans
      (PortArg.castLinear_rfl _)
  have h1 : N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inr s) (1 : Fin 2) =
      ULift.up (b (f (D.kComulCross 𝔽 H s.1))) := by
    have h1' := N.wirePortArg_inn (b.dualBasis ∘ f) (b ∘ f)
      (c := .inr s) (p := (1 : Fin 2)) rfl
    refine h1'.trans ?_
    change ULift.up (b (f (D.kuperbergWire.symm ⟨⟨.inr s, 1⟩, rfl⟩))) = _
    rw [D.kuperbergWire_symm_antipode_inn]; rfl
  refine (linearMapTensor_apply (HopfAlgebra.antipode 𝔽)
    (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inr s))).trans ?_
  rw [h0, h1]
  change (b.dualBasis (f (D.kAntipodeOut 𝔽 H s)))
    (HopfAlgebra.antipode 𝔽 (b (f (D.kComulCross 𝔽 H s.1)))) = _
  rw [monoidAlgebra_basis_apply_eq, groupAlgebra_antipode_single_one,
    ← monoidAlgebra_basis_apply_eq]
  exact monoidAlgebra_dualBasis_basis _ _

private lemma prod_ite_one_zero {α 𝔽 : Type*} [Fintype α] [Field 𝔽]
    (P : α → Prop) [DecidablePred P] :
    (∏ a : α, if P a then (1 : 𝔽) else 0) = if ∀ a : α, P a then (1 : 𝔽) else 0 := by
  by_cases h : ∀ a : α, P a
  · simp [h]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (h hc).elim)]
    push Not at h
    rcases h with ⟨a₀, ha₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])

private lemma ite_mul_ite_mul_ite_one_zero {𝔽 : Type*} [Field 𝔽] (P Q R : Prop)
    [Decidable P] [Decidable Q] [Decidable R] :
    ((if Q then (1 : 𝔽) else 0) * (if P then (1 : 𝔽) else 0)) * (if R then (1 : 𝔽) else 0) =
      if P ∧ Q ∧ R then (1 : 𝔽) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp [hP, hQ, hR]

/-- **Group-Hopf evaluation theorem**: for any cyclic oriented Heegaard diagram `D` and finite
group `G`, $\mathscr{Z}(\vec{\mathcal{D}}, \mathbb{F}[G])$ equals the number (in `𝔽`) of valid
$G$-labelings of the $\alpha$- and $\beta$-wires. -/
theorem kuperbergZ_monoidAlgebra {𝔽 G : Type*} [Field 𝔽] [Group G] [Fintype G] [DecidableEq G] :
    D.kuperbergZ 𝔽 (MonoidAlgebra 𝔽 G) =
      (Fintype.card {p : (Crossing → G) × (Crossing → G) //
        D.IsValidGroupLabeling p.1 p.2} : 𝔽) := by
  classical
  let H := MonoidAlgebra 𝔽 G
  let N := D.kuperbergTensorNetwork 𝔽 H
  let b := MonoidAlgebra.basis G 𝔽
  rw [D.kuperbergZ_def, N.eval_eq_sum_basis b]
  let Cond (f : N.OutPort → G) : Prop :=
    (∀ c : Crossing,
      f (N.wire.symm (D.kMulCrossIn 𝔽 H c)) * f (D.kMulOut 𝔽 H (D.alphaNext.symm c)) =
        f (D.kMulOut 𝔽 H c)) ∧
    (∀ c : Crossing,
      f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulBeta 𝔽 H c) ∧
        f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulCross 𝔽 H c)) ∧
    (∀ s : D.SCoupon, (f (D.kComulCross 𝔽 H s.1))⁻¹ = f (D.kAntipodeOut 𝔽 H s))
  have hterm : ∀ f : N.OutPort → G,
      (∏ c : N.Coupon, N.tensor c (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) c)) =
        if Cond f then (1 : 𝔽) else 0 := by
    intro f
    change (∏ c : (Crossing × Bool) ⊕ D.SCoupon, _) = _
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type_right, Fintype.prod_bool]
    have hM : (∏ c : Crossing,
        N.tensor (.inl (c, false)) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false)))) =
        if ∀ c : Crossing, f (N.wire.symm (D.kMulCrossIn 𝔽 H c)) *
            f (D.kMulOut 𝔽 H (D.alphaNext.symm c)) = f (D.kMulOut 𝔽 H c)
        then (1 : 𝔽) else 0 := by
      have htermM : ∀ c : Crossing,
          N.tensor (.inl (c, false)) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, false))) =
            if f (N.wire.symm (D.kMulCrossIn 𝔽 H c)) *
                f (D.kMulOut 𝔽 H (D.alphaNext.symm c)) = f (D.kMulOut 𝔽 H c)
            then (1 : 𝔽) else 0 :=
        fun c ↦ D.kuperberg_mul_factor f c
      simp_rw [htermM]; exact prod_ite_one_zero _
    have hD : (∏ c : Crossing,
        N.tensor (.inl (c, true)) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true)))) =
        if ∀ c : Crossing, f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulBeta 𝔽 H c) ∧
            f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulCross 𝔽 H c)
        then (1 : 𝔽) else 0 := by
      have htermD : ∀ c : Crossing,
          N.tensor (.inl (c, true)) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inl (c, true))) =
            if f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulBeta 𝔽 H c) ∧
                f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulCross 𝔽 H c)
            then (1 : 𝔽) else 0 :=
        fun c ↦ D.kuperberg_comul_factor f c
      simp_rw [htermD]; exact prod_ite_one_zero _
    have hS : (∏ s : D.SCoupon,
        N.tensor (.inr s) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inr s))) =
        if ∀ s : D.SCoupon, (f (D.kComulCross 𝔽 H s.1))⁻¹ = f (D.kAntipodeOut 𝔽 H s)
        then (1 : 𝔽) else 0 := by
      have htermS : ∀ s : D.SCoupon,
          N.tensor (.inr s) (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) (.inr s)) =
            if (f (D.kComulCross 𝔽 H s.1))⁻¹ = f (D.kAntipodeOut 𝔽 H s)
            then (1 : 𝔽) else 0 :=
        fun s ↦ D.kuperberg_antipode_factor f s
      simp_rw [htermS]; exact prod_ite_one_zero _
    rw [hM, hD, hS]
    exact ite_mul_ite_mul_ite_one_zero (𝔽 := 𝔽)
      (∀ c : Crossing,
        f (N.wire.symm (D.kMulCrossIn 𝔽 H c)) * f (D.kMulOut 𝔽 H (D.alphaNext.symm c)) =
          f (D.kMulOut 𝔽 H c))
      (∀ c : Crossing,
        f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulBeta 𝔽 H c) ∧
          f (D.kComulBeta 𝔽 H (D.betaNext.symm c)) = f (D.kComulCross 𝔽 H c))
      (∀ s : D.SCoupon, (f (D.kComulCross 𝔽 H s.1))⁻¹ = f (D.kAntipodeOut 𝔽 H s))
  simp_rw [hterm]
  have hsum : (∑ f : N.OutPort → G, if Cond f then (1 : 𝔽) else 0) =
      (Fintype.card {f : N.OutPort → G // Cond f} : 𝔽) := by
    rw [Fintype.card_subtype, Finset.sum_boole]
  rw [hsum]; congr 1
  refine Fintype.card_congr
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨(fun c ↦ f (D.kMulOut 𝔽 H c), fun c ↦ f (D.kComulBeta 𝔽 H c)), ?_⟩
      invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        ⟨(fun e ↦
          match e with
          | ⟨⟨.inl (c, false), ⟨0, _⟩⟩, _⟩ => x c
          | ⟨⟨.inl (_, false), ⟨1, _⟩⟩, h⟩ => by cases h
          | ⟨⟨.inl (_, false), ⟨2, _⟩⟩, h⟩ => by cases h
          | ⟨⟨.inl (c, true), ⟨0, _⟩⟩, _⟩ => y c
          | ⟨⟨.inl (c, true), ⟨1, _⟩⟩, _⟩ => y c
          | ⟨⟨.inl (_, true), ⟨2, _⟩⟩, h⟩ => by cases h
          | ⟨⟨.inr ⟨c, _⟩, ⟨0, _⟩⟩, _⟩ => (y c)⁻¹
          | ⟨⟨.inr _, ⟨1, _⟩⟩, h⟩ => by cases h), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rcases hf with ⟨hM, hD, hS⟩
    refine D.isValidGroupLabeling_iff.mpr ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · have h := (hD (D.betaNext c)).1; simpa using h.symm
    · have hMc := (hM c).symm
      by_cases hneg : D.isNegativeCrossing c = true
      · simp only [hneg, ↓reduceIte]
        have hw : N.wire.symm (D.kMulCrossIn 𝔽 H c) = D.kAntipodeOut 𝔽 H ⟨c, hneg⟩ :=
          D.kuperbergWire_symm_mul_cross_neg hneg
        rw [hw, ← hS ⟨c, hneg⟩, ← (hD c).2, (hD c).1] at hMc; exact hMc
      · have hpos : D.isNegativeCrossing c = false := Bool.eq_false_iff.mpr hneg
        simp only [hneg]
        have hw : N.wire.symm (D.kMulCrossIn 𝔽 H c) = D.kComulCross 𝔽 H c :=
          D.kuperbergWire_symm_mul_cross_pos hpos
        rw [hw, ← (hD c).2, (hD c).1] at hMc; exact hMc
  · rcases D.isValidGroupLabeling_iff.mp hxy with ⟨hβ, hα⟩
    refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun _ ↦ rfl⟩
    · have hc := (hα c).symm
      by_cases hneg : D.isNegativeCrossing c = true
      · have hw : N.wire.symm (D.kMulCrossIn 𝔽 H c) = D.kAntipodeOut 𝔽 H ⟨c, hneg⟩ :=
          D.kuperbergWire_symm_mul_cross_neg hneg
        rw [hw]; simpa [hneg] using hc
      · have hpos : D.isNegativeCrossing c = false := Bool.eq_false_iff.mpr hneg
        have hw : N.wire.symm (D.kMulCrossIn 𝔽 H c) = D.kComulCross 𝔽 H c :=
          D.kuperbergWire_symm_mul_cross_pos hpos
        rw [hw]; simpa [hneg] using hc
    · have hy : y (D.betaNext.symm c) = y c := by
        have h := hβ (D.betaNext.symm c)
        simpa using h.symm
      exact ⟨hy, hy⟩
  · rintro ⟨f, _, hD, hS⟩
    apply Subtype.ext; funext ⟨⟨u, p⟩, hp⟩
    rcases u with ⟨c, false | true⟩ | ⟨c, hc⟩ <;> rcases p with ⟨i, hi⟩
    · interval_cases i
      · rfl
      · cases hp
      · cases hp
    · interval_cases i
      · rfl
      · exact ((hD c).1.symm.trans (hD c).2)
      · cases hp
    · interval_cases i
      · exact (congrArg Inv.inv ((hD c).1.symm.trans (hD c).2)).trans (hS ⟨c, hc⟩)
      · cases hp
  · rintro ⟨⟨_, _⟩, _⟩; rfl

end CyclicOrientedHeegaardDiagram

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- Genuine Kuperberg tensor network evaluation $\mathscr{Z}(\mathcal{T}, \mathcal{H})$. -/
noncomputable def kuperbergZ (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (signs : T.Crossing → Bool) : 𝔽 :=
  (T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergZ 𝔽 H

lemma kuperbergZ_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (signs : T.Crossing → Bool) :
    T.kuperbergZ 𝔽 H signs = (T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergZ 𝔽 H := by
  unfold kuperbergZ; rfl

/-- Genuine normalized Kuperberg invariant $\sharp(\mathcal{T}, \mathcal{H})$. -/
noncomputable def kuperbergInvariant (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (signs : T.Crossing → Bool) : 𝔽 :=
  (T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergInvariantOfCyclic 𝔽 H

lemma kuperbergInvariant_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (signs : T.Crossing → Bool) :
    T.kuperbergInvariant 𝔽 H signs =
      (T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergInvariantOfCyclic 𝔽 H := by
  unfold kuperbergInvariant; rfl

/-- Explicit normalization on triangulations:
$\sharp(\mathcal{T}, \mathcal{H}) = \mathscr{Z}(\mathcal{T}, \mathcal{H}) \cdot
(\dim_{\mathbb{F}} \mathcal{H})^{1 - v - 2n}$. -/
theorem kuperbergInvariant_eq_mul_zpow (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] (signs : T.Crossing → Bool) :
    T.kuperbergInvariant 𝔽 H signs =
      T.kuperbergZ 𝔽 H signs *
        (Module.finrank 𝔽 H : 𝔽) ^ (1 - (T.numVertices : ℤ) - 2 * (T.numTetrahedra : ℤ)) := by
  rw [T.kuperbergInvariant_def, CyclicOrientedHeegaardDiagram.kuperbergInvariantOfCyclic_def,
    T.toHeegaardDiagram_inducedCyclicOrientedHeegaardDiagram,
    T.kuperbergInvariant_inducedHeegaardDiagram, T.kuperbergZ_def]

end Triangulation3D

/-! #### 3.1 Concrete Group-Hopf Evaluations on $S^3$ and $\mathbb{RP}^3$ -/

section ConcreteEvaluations

/-- Standard 1-crossing genus-1 cyclic oriented Heegaard diagram of $S^3 = L(1, 1)$. -/
@[expose] def s3CyclicDiagram (signs : ZMod 1 → Bool) :
    CyclicOrientedHeegaardDiagram (ZMod 1) (Fin 1) (Fin 1) :=
  CyclicOrientedHeegaardDiagram.ofRegionSystem
    (TauCeti.HeegaardRegionSystem.lensSpace 1 1 (0 : ZMod 1)) signs

/-- On `s3CyclicDiagram`, for any finite group $G$ and sign choice `signs`,
$\mathscr{Z}(S^3, \mathbb{F}[G]) = |G|$ in $\mathbb{F}$. -/
theorem s3CyclicDiagram_kuperbergZ_monoidAlgebra {𝔽 G : Type*} [Field 𝔽] [Group G] [Fintype G]
    (signs : ZMod 1 → Bool) :
    (s3CyclicDiagram signs).kuperbergZ 𝔽 (MonoidAlgebra 𝔽 G) = (Fintype.card G : 𝔽) := by
  classical
  rw [(s3CyclicDiagram signs).kuperbergZ_monoidAlgebra]
  congr 1
  refine Fintype.card_congr
    { toFun := fun p ↦ p.1.1 0
      invFun := fun g ↦ ⟨(fun _ ↦ g, fun _ ↦ 1), ?_⟩
      left_inv := ?_
      right_inv := fun _ ↦ rfl }
  · refine (s3CyclicDiagram signs).isValidGroupLabeling_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    split_ifs <;> simp
  · rintro ⟨⟨x, y⟩, hxy⟩
    rcases (s3CyclicDiagram signs).isValidGroupLabeling_iff.mp hxy with ⟨_, hα⟩
    have h0 := hα 0
    have hsym : (s3CyclicDiagram signs).alphaNext.symm 0 = 0 := Subsingleton.elim _ _
    rw [hsym] at h0
    have hy0 : y 0 = 1 := by
      split_ifs at h0
      · have h1 : (y 0)⁻¹ = 1 := by
          simpa using mul_right_cancel (h0.symm.trans (one_mul (x 0)).symm)
        exact inv_eq_one.mp h1
      · exact mul_right_cancel (h0.symm.trans (one_mul (x 0)).symm)
    apply Subtype.ext; apply Prod.ext
    · dsimp only; funext c; rw [Subsingleton.elim c 0]
    · dsimp only; funext c; rw [Subsingleton.elim c 0, hy0]

/-- On `s3CyclicDiagram`, for any finite group $G$ with $|G| \ne 0$ in $\mathbb{F}$,
$\sharp(S^3, \mathbb{F}[G]) = |\mathrm{Hom}(\pi_1(S^3), G)| = 1$. -/
theorem s3CyclicDiagram_kuperbergInvariant_monoidAlgebra {𝔽 G : Type*} [Field 𝔽] [Group G]
    [Fintype G] (signs : ZMod 1 → Bool) (hcard : (Fintype.card G : 𝔽) ≠ 0) :
    (s3CyclicDiagram signs).kuperbergInvariantOfCyclic 𝔽 (MonoidAlgebra 𝔽 G) = 1 := by
  rw [CyclicOrientedHeegaardDiagram.kuperbergInvariantOfCyclic_def,
    s3CyclicDiagram_kuperbergZ_monoidAlgebra]
  have hmin : (s3CyclicDiagram signs).toHeegaardDiagram.IsMinimal := ⟨rfl, rfl⟩
  rw [HeegaardDiagram.kuperbergInvariant_of_isMinimal _ hmin, finrank_monoidAlgebra]
  change (Fintype.card G : 𝔽) * (Fintype.card G : 𝔽) ^ (-(1 : ℤ)) = 1
  rw [zpow_neg_one, mul_inv_cancel₀ hcard]

/-- Standard 2-crossing genus-1 cyclic oriented Heegaard diagram of $\mathbb{RP}^3 = L(2, 1)$. -/
@[expose] def rp3CyclicDiagram (signs : ZMod 2 → Bool) :
    CyclicOrientedHeegaardDiagram (ZMod 2) (Fin 1) (Fin 1) :=
  CyclicOrientedHeegaardDiagram.ofRegionSystem
    (TauCeti.HeegaardRegionSystem.lensSpace 2 1 (0 : ZMod 2)) signs

private lemma zmod2_eq_zero_or_one (j : ZMod 2) : j = 0 ∨ j = 1 := by
  revert j; decide

private lemma rp3CyclicDiagram_alphaNext_symm_zero (signs : ZMod 2 → Bool) :
    (rp3CyclicDiagram signs).alphaNext.symm 0 = 1 := by
  rw [rp3CyclicDiagram, CyclicOrientedHeegaardDiagram.alphaNext_ofRegionSystem,
    TauCeti.HeegaardRegionSystem.lensSpace_alphaNext_symm_apply]
  decide

private lemma rp3CyclicDiagram_alphaNext_symm_one (signs : ZMod 2 → Bool) :
    (rp3CyclicDiagram signs).alphaNext.symm 1 = 0 := by
  rw [rp3CyclicDiagram, CyclicOrientedHeegaardDiagram.alphaNext_ofRegionSystem,
    TauCeti.HeegaardRegionSystem.lensSpace_alphaNext_symm_apply]
  decide

/-- On `rp3CyclicDiagram` with consistent torus orientation (`signs 0 = signs 1`), for any finite
group $G$: $\mathscr{Z}(\mathbb{RP}^3, \mathbb{F}[G]) = |\{g \in G : g^2 = 1\}| \cdot |G|$. -/
theorem rp3CyclicDiagram_kuperbergZ_monoidAlgebra {𝔽 G : Type*} [Field 𝔽] [Group G] [Fintype G]
    [DecidableEq G] (signs : ZMod 2 → Bool) (hsign : signs 0 = signs 1) :
    (rp3CyclicDiagram signs).kuperbergZ 𝔽 (MonoidAlgebra 𝔽 G) =
      (Fintype.card {g : G // g * g = 1} * Fintype.card G : 𝔽) := by
  classical
  rw [(rp3CyclicDiagram signs).kuperbergZ_monoidAlgebra, ← Nat.cast_mul]
  congr 1
  rw [← Fintype.card_prod]
  let e : {p : (ZMod 2 → G) × (ZMod 2 → G) //
      (rp3CyclicDiagram signs).IsValidGroupLabeling p.1 p.2} ≃
      {g : G // g * g = 1} × G :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
        ⟨⟨y 0, by
          rcases (rp3CyclicDiagram signs).isValidGroupLabeling_iff.mp hxy with ⟨hβ, hα⟩
          dsimp only at hβ hα
          have hy1 : y 1 = y 0 := by
            have h := hβ 0
            rw [rp3CyclicDiagram, CyclicOrientedHeegaardDiagram.betaNext_ofRegionSystem,
              TauCeti.HeegaardRegionSystem.lensSpace_betaNext_apply] at h
            simpa using h
          have hα0 := hα 0
          have hα1 := hα 1
          rw [rp3CyclicDiagram_alphaNext_symm_zero] at hα0
          rw [rp3CyclicDiagram_alphaNext_symm_one, hy1] at hα1
          have hneg0 : (rp3CyclicDiagram signs).isNegativeCrossing 0 = signs 0 := rfl
          have hneg1 : (rp3CyclicDiagram signs).isNegativeCrossing 1 = signs 1 := rfl
          rw [hneg0] at hα0; rw [hneg1, ← hsign] at hα1
          cases hb : signs 0
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hα0 hα1
            rw [hα1, ← mul_assoc] at hα0
            exact mul_right_cancel (hα0.symm.trans (one_mul (x 0)).symm)
          · simp only [hb, ↓reduceIte] at hα0 hα1
            rw [hα1, ← mul_assoc] at hα0
            have hinv : (y 0)⁻¹ * (y 0)⁻¹ = 1 :=
              mul_right_cancel (hα0.symm.trans (one_mul (x 0)).symm)
            rw [← mul_inv_rev] at hinv; exact inv_eq_one.mp hinv⟩, x 0⟩
      invFun := fun ⟨⟨g, hg⟩, a⟩ ↦
        ⟨(fun j ↦ if j = 0 then a else (if signs 0 = true then g⁻¹ else g) * a, fun _ ↦ g), by
          refine (rp3CyclicDiagram signs).isValidGroupLabeling_iff.mpr ⟨fun _ ↦ rfl, fun c ↦ ?_⟩
          dsimp only
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · rw [rp3CyclicDiagram_alphaNext_symm_zero]
            have hneg0 : (rp3CyclicDiagram signs).isNegativeCrossing 0 = signs 0 := rfl
            rw [hneg0]
            cases signs 0
            · simp [← mul_assoc, hg]
            · have hginv : g⁻¹ * g⁻¹ = 1 := by rw [← mul_inv_rev, hg, inv_one]
              simp [← mul_assoc, hginv]
          · rw [rp3CyclicDiagram_alphaNext_symm_one]
            have hneg1 : (rp3CyclicDiagram signs).isNegativeCrossing 1 = signs 1 := rfl
            rw [hneg1, ← hsign]; simp⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, hxy⟩
        rcases (rp3CyclicDiagram signs).isValidGroupLabeling_iff.mp hxy with ⟨hβ, hα⟩
        dsimp only at hβ hα
        have hy1 : y 1 = y 0 := by
          have h := hβ 0
          rw [rp3CyclicDiagram, CyclicOrientedHeegaardDiagram.betaNext_ofRegionSystem,
            TauCeti.HeegaardRegionSystem.lensSpace_betaNext_apply] at h
          simpa using h
        have hα1 := hα 1
        rw [rp3CyclicDiagram_alphaNext_symm_one, hy1] at hα1
        have hneg1 : (rp3CyclicDiagram signs).isNegativeCrossing 1 = signs 1 := rfl
        rw [hneg1, ← hsign] at hα1
        apply Subtype.ext; apply Prod.ext
        · funext j; rcases zmod2_eq_zero_or_one j with rfl | rfl
          · simp
          · simpa using hα1.symm
        · funext j; rcases zmod2_eq_zero_or_one j with rfl | rfl
          · rfl
          · exact hy1.symm
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  exact Fintype.card_congr e

/-- On `rp3CyclicDiagram` with `signs 0 = signs 1` and `(Fintype.card G : 𝔽) ≠ 0`,
$\sharp(\mathbb{RP}^3, \mathbb{F}[G]) = |\{g \in G : g^2 = 1\}|$. -/
theorem rp3CyclicDiagram_kuperbergInvariant_monoidAlgebra {𝔽 G : Type*} [Field 𝔽] [Group G]
    [Fintype G] [DecidableEq G] (signs : ZMod 2 → Bool) (hsign : signs 0 = signs 1)
    (hcard : (Fintype.card G : 𝔽) ≠ 0) :
    (rp3CyclicDiagram signs).kuperbergInvariantOfCyclic 𝔽 (MonoidAlgebra 𝔽 G) =
      (Fintype.card {g : G // g * g = 1} : 𝔽) := by
  rw [CyclicOrientedHeegaardDiagram.kuperbergInvariantOfCyclic_def,
    rp3CyclicDiagram_kuperbergZ_monoidAlgebra signs hsign]
  have hmin : (rp3CyclicDiagram signs).toHeegaardDiagram.IsMinimal := ⟨rfl, rfl⟩
  rw [HeegaardDiagram.kuperbergInvariant_of_isMinimal _ hmin, finrank_monoidAlgebra]
  change (Fintype.card {g : G // g * g = 1} : 𝔽) * (Fintype.card G : 𝔽) *
      (Fintype.card G : 𝔽) ^ (-(1 : ℤ)) = _
  rw [zpow_neg_one, mul_assoc, mul_inv_cancel₀ hcard, mul_one]

/-- Concrete non-abelian evaluation: $\sharp(\mathbb{RP}^3, \mathbb{F}[S_3]) = 4$. -/
theorem rp3CyclicDiagram_kuperbergInvariant_symmGroup3 {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    (signs : ZMod 2 → Bool) (hsign : signs 0 = signs 1) :
    (rp3CyclicDiagram signs).kuperbergInvariantOfCyclic 𝔽
      (MonoidAlgebra 𝔽 (Equiv.Perm (Fin 3))) = 4 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : 𝔽) ≠ 0 := by
    have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [hc]; norm_num
  rw [rp3CyclicDiagram_kuperbergInvariant_monoidAlgebra signs hsign hcard]
  have h4 : Fintype.card {g : Equiv.Perm (Fin 3) // g * g = 1} = 4 := by decide
  rw [h4]; norm_num

end ConcreteEvaluations

/-! ### 4. Corollary 20 and Theorem 15 -/

namespace CyclicOrientedHeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : CyclicOrientedHeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- **Corollary 20 (`\label{cor:contraction}`, `tensor.tex` lines 219–222)**: for any cyclic
oriented Heegaard diagram `D` and finite-dimensional Hopf algebra `H`, `D.kuperbergTensorNetwork`
admits a pruned subcubic contraction tree `(Tree, η)` on `m ≤ max 1 (6 * D.numVertices)` nodes
rooted at `o` computing `D.kuperbergZ 𝔽 H`, with cut size `≤ 9 * (D.treewidth + 1)` and boundary
port rank `≤ 18 * (D.treewidth + 1)` at every node. -/
theorem kuperberg_contraction_tree (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] :
    let N := D.kuperbergTensorNetwork 𝔽 H
    ∃ (m : ℕ), m ≤ max 1 (6 * D.numVertices) ∧
      ∃ (Tree : SimpleGraph (Fin m)) (η : N.Coupon → Fin m)
        (hL : N.networkGraph.IsTreeLayoutOfCongestionLe Tree η N.wireCongestion)
        (o : Fin m),
        (∀ t : Fin m, (N.cutSimpleEdges hL.isTree η o t).card ≤ 9 * (D.treewidth + 1)) ∧
        (∀ t : Fin m,
          Fintype.card (N.BoundaryPort hL.isTree η o t) ≤ 18 * (D.treewidth + 1)) ∧
        (∀ t : Fin m, (N.localCoupons η t).card ≤ 1) ∧
        (∀ t : Fin m, (TensorNetwork.nodeChildren hL.isTree o t).card ≤ 3) ∧
        N.bottomUpTensor hL.isTree η o o isEmptyElim = D.kuperbergZ 𝔽 H := by
  let N := D.kuperbergTensorNetwork 𝔽 H
  obtain ⟨m, hm, Tree, η, hL, o, hcut, hbdry, hloc, hch, heval⟩ :=
    TensorNetwork.contraction_tree_eval N
  have hcoupons : Fintype.card N.Coupon ≤ 3 * D.numVertices :=
    D.numCoupons_le_three_mul_numVertices
  have hm' : m ≤ max 1 (6 * D.numVertices) := hm.trans (max_le_max_left 1 (by omega))
  have hvc : N.wireCongestion ≤ 9 * (D.treewidth + 1) :=
    D.wireCongestion_kuperbergTensorNetwork_le 𝔽 H
  have hmult : N.wireMultiplicity ≤ 2 :=
    D.wireMultiplicity_kuperbergTensorNetwork_le_two 𝔽 H
  refine ⟨m, hm', Tree, η, hL, o,
    fun t ↦ (hcut t).trans hvc,
    fun t ↦ (hbdry t).trans ((Nat.mul_le_mul hmult hvc).trans (by omega)),
    hloc, hch, ?_⟩
  rw [D.kuperbergZ_def]; exact heval

end CyclicOrientedHeegaardDiagram

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- **Theorem 15 (`\label{thm:kuperberg-fpt}`, `tensor.tex` lines 15–18 and 211–225)**: for any
closed orientable 3-manifold triangulation `T` with `n` tetrahedra, `v` vertices, and treewidth
`t = T.treewidth`, crossing signs `signs`, and finite-dimensional involutory Hopf algebra `H`,
there is a pruned subcubic contraction tree `(Tree, η)` on `m ≤ max 1 (36 * n)` nodes rooted at
`o` with cut size `≤ 108 * (t + 1)` and boundary port rank `≤ 216 * (t + 1)` whose bottom-up
contraction computes `Z = T.kuperbergZ 𝔽 H signs` and yields `T.kuperbergInvariant 𝔽 H signs`
after multiplying by `(Module.finrank 𝔽 H : 𝔽) ^ (1 - v - 2n)`. -/
theorem kuperberg_fpt_theorem (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [IsInvolutoryHopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H] (signs : T.Crossing → Bool) :
    let D := T.inducedCyclicOrientedHeegaardDiagram signs
    let N := D.kuperbergTensorNetwork 𝔽 H
    (HopfAlgebra.antipode 𝔽 ∘ₗ HopfAlgebra.antipode 𝔽 : H →ₗ[𝔽] H) = LinearMap.id ∧
      ∃ (m : ℕ), m ≤ max 1 (36 * T.numTetrahedra) ∧
        ∃ (Tree : SimpleGraph (Fin m)) (η : N.Coupon → Fin m)
          (hL : N.networkGraph.IsTreeLayoutOfCongestionLe Tree η N.wireCongestion)
          (o : Fin m),
          (∀ t : Fin m, (N.cutSimpleEdges hL.isTree η o t).card ≤ 108 * (T.treewidth + 1)) ∧
          (∀ t : Fin m,
            Fintype.card (N.BoundaryPort hL.isTree η o t) ≤ 216 * (T.treewidth + 1)) ∧
          (∀ t : Fin m, (N.localCoupons η t).card ≤ 1) ∧
          (∀ t : Fin m, (TensorNetwork.nodeChildren hL.isTree o t).card ≤ 3) ∧
          N.bottomUpTensor hL.isTree η o o isEmptyElim = T.kuperbergZ 𝔽 H signs ∧
          N.bottomUpTensor hL.isTree η o o isEmptyElim *
              (Module.finrank 𝔽 H : 𝔽) ^
                (1 - (T.numVertices : ℤ) - 2 * (T.numTetrahedra : ℤ)) =
            T.kuperbergInvariant 𝔽 H signs := by
  let D := T.inducedCyclicOrientedHeegaardDiagram signs
  obtain ⟨m, hm, Tree, η, hL, o, hcut, hbdry, hloc, hch, heval⟩ :=
    D.kuperberg_contraction_tree 𝔽 H
  have hnv : D.numVertices = 6 * T.numTetrahedra := T.numVertices_inducedHeegaardDiagram
  have htw : D.treewidth ≤ 12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  have hm' : m ≤ max 1 (36 * T.numTetrahedra) := by
    rw [hnv] at hm; exact hm.trans (max_le_max_left 1 (by omega))
  refine ⟨IsInvolutoryHopfAlgebra.antipode_comp_antipode 𝔽 H, m, hm', Tree, η, hL, o,
    fun t ↦ (hcut t).trans (by omega),
    fun t ↦ (hbdry t).trans (by omega),
    hloc, hch, heval, ?_⟩
  rw [T.kuperbergInvariant_eq_mul_zpow, heval]; rfl

/-- Canonical Kuperberg partition function $\mathscr{Z}(\vec{\mathcal{T}}, \mathcal{H})$ evaluated
on the canonical induced oriented Heegaard diagram `T.canonicalInducedCyclicDiagram`. -/
noncomputable def canonicalKuperbergZ (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] : 𝔽 :=
  T.kuperbergZ 𝔽 H T.inducedCrossingSign

lemma canonicalKuperbergZ_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] :
    T.canonicalKuperbergZ 𝔽 H = T.kuperbergZ 𝔽 H T.inducedCrossingSign := by
  unfold canonicalKuperbergZ; rfl

/-- Canonical Kuperberg quantum invariant $\sharp(\vec{\mathcal{T}}, \mathcal{H})$ of an
oriented 3-manifold triangulation `T` (`tensor.tex`, line 10 and Equation \eqref{eq:kuperberg}),
determined solely by `T` and `H`. -/
noncomputable def canonicalKuperbergInvariant (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] : 𝔽 :=
  T.kuperbergInvariant 𝔽 H T.inducedCrossingSign

lemma canonicalKuperbergInvariant_def (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [FiniteDimensional 𝔽 H] :
    T.canonicalKuperbergInvariant 𝔽 H = T.kuperbergInvariant 𝔽 H T.inducedCrossingSign := by
  unfold canonicalKuperbergInvariant; rfl

/-- **Theorem 15 (`\label{thm:kuperberg-fpt}`, `tensor.tex` lines 15–18) — canonical
sign-parameter-free statement**: given only an oriented triangulation `T` with `n` tetrahedra,
`v` vertices, and treewidth `t`, and a finite-dimensional involutory Hopf algebra `H`, the
canonical Kuperberg tensor network `N` of `T.canonicalInducedCyclicDiagram` admits a pruned
subcubic contraction tree on `m ≤ max 1 (36 * n)` nodes with cut size `≤ 108 * (t + 1)` and
boundary port rank `≤ 216 * (t + 1)` computing `T.canonicalKuperbergZ 𝔽 H` and hence
`T.canonicalKuperbergInvariant 𝔽 H`. -/
theorem canonical_kuperberg_fpt_theorem (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [IsInvolutoryHopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H] :
    let D := T.canonicalInducedCyclicDiagram
    let N := D.kuperbergTensorNetwork 𝔽 H
    (HopfAlgebra.antipode 𝔽 ∘ₗ HopfAlgebra.antipode 𝔽 : H →ₗ[𝔽] H) = LinearMap.id ∧
      ∃ (m : ℕ), m ≤ max 1 (36 * T.numTetrahedra) ∧
        ∃ (Tree : SimpleGraph (Fin m)) (η : N.Coupon → Fin m)
          (hL : N.networkGraph.IsTreeLayoutOfCongestionLe Tree η N.wireCongestion)
          (o : Fin m),
          (∀ t : Fin m, (N.cutSimpleEdges hL.isTree η o t).card ≤ 108 * (T.treewidth + 1)) ∧
          (∀ t : Fin m,
            Fintype.card (N.BoundaryPort hL.isTree η o t) ≤ 216 * (T.treewidth + 1)) ∧
          (∀ t : Fin m, (N.localCoupons η t).card ≤ 1) ∧
          (∀ t : Fin m, (TensorNetwork.nodeChildren hL.isTree o t).card ≤ 3) ∧
          N.bottomUpTensor hL.isTree η o o isEmptyElim = T.canonicalKuperbergZ 𝔽 H ∧
          N.bottomUpTensor hL.isTree η o o isEmptyElim *
              (Module.finrank 𝔽 H : 𝔽) ^
                (1 - (T.numVertices : ℤ) - 2 * (T.numTetrahedra : ℤ)) =
            T.canonicalKuperbergInvariant 𝔽 H :=
  T.kuperberg_fpt_theorem 𝔽 H T.inducedCrossingSign

end Triangulation3D

/-! ### 5. Concrete Instantiations on `oneTetTriangulation` and `twoTetTriangulation` -/

section ConcreteFPT

/-- Theorem 15 on `oneTetTriangulation` ($n = 1, v = 1, \mathrm{tw} = 0$):
$m \le 36$, cut size $\le 108$, boundary port rank $\le 216$, and normalization exponent $-2$. -/
theorem oneTetTriangulation_kuperberg_fpt (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [IsInvolutoryHopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H]
    (signs : oneTetTriangulation.Crossing → Bool) :
    let D := oneTetTriangulation.inducedCyclicOrientedHeegaardDiagram signs
    let N := D.kuperbergTensorNetwork 𝔽 H
    ∃ (m : ℕ), m ≤ 36 ∧
      ∃ (Tree : SimpleGraph (Fin m)) (η : N.Coupon → Fin m)
        (hL : N.networkGraph.IsTreeLayoutOfCongestionLe Tree η N.wireCongestion)
        (o : Fin m),
        (∀ t : Fin m, (N.cutSimpleEdges hL.isTree η o t).card ≤ 108) ∧
        (∀ t : Fin m, Fintype.card (N.BoundaryPort hL.isTree η o t) ≤ 216) ∧
        (∀ t : Fin m, (N.localCoupons η t).card ≤ 1) ∧
        (∀ t : Fin m, (TensorNetwork.nodeChildren hL.isTree o t).card ≤ 3) ∧
        N.bottomUpTensor hL.isTree η o o isEmptyElim *
            (Module.finrank 𝔽 H : 𝔽) ^ (-2 : ℤ) =
          oneTetTriangulation.kuperbergInvariant 𝔽 H signs := by
  obtain ⟨_, m, hm, Tree, η, hL, o, hcut, hbdry, hloc, hch, _, hinv⟩ :=
    oneTetTriangulation.kuperberg_fpt_theorem 𝔽 H signs
  have hcnt := oneTetTriangulation_counts
  have htw : oneTetTriangulation.treewidth = 0 := oneTetTriangulation_treewidth
  rw [hcnt.1] at hm; rw [htw] at hcut hbdry; rw [hcnt.1, hcnt.2.2.2.1] at hinv
  refine ⟨m, by omega, Tree, η, hL, o,
    fun t ↦ (hcut t).trans (by omega), fun t ↦ (hbdry t).trans (by omega),
    hloc, hch, ?_⟩
  simpa using hinv

/-- Theorem 15 on `twoTetTriangulation` ($n = 2, v = 4, \mathrm{tw} = 1$):
$m \le 72$, cut size $\le 216$, boundary port rank $\le 432$, and normalization exponent $-7$. -/
theorem twoTetTriangulation_kuperberg_fpt (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    [IsInvolutoryHopfAlgebra 𝔽 H] [FiniteDimensional 𝔽 H]
    (signs : twoTetTriangulation.Crossing → Bool) :
    let D := twoTetTriangulation.inducedCyclicOrientedHeegaardDiagram signs
    let N := D.kuperbergTensorNetwork 𝔽 H
    ∃ (m : ℕ), m ≤ 72 ∧
      ∃ (Tree : SimpleGraph (Fin m)) (η : N.Coupon → Fin m)
        (hL : N.networkGraph.IsTreeLayoutOfCongestionLe Tree η N.wireCongestion)
        (o : Fin m),
        (∀ t : Fin m, (N.cutSimpleEdges hL.isTree η o t).card ≤ 216) ∧
        (∀ t : Fin m, Fintype.card (N.BoundaryPort hL.isTree η o t) ≤ 432) ∧
        (∀ t : Fin m, (N.localCoupons η t).card ≤ 1) ∧
        (∀ t : Fin m, (TensorNetwork.nodeChildren hL.isTree o t).card ≤ 3) ∧
        N.bottomUpTensor hL.isTree η o o isEmptyElim *
            (Module.finrank 𝔽 H : 𝔽) ^ (-7 : ℤ) =
          twoTetTriangulation.kuperbergInvariant 𝔽 H signs := by
  obtain ⟨_, m, hm, Tree, η, hL, o, hcut, hbdry, hloc, hch, _, hinv⟩ :=
    twoTetTriangulation.kuperberg_fpt_theorem 𝔽 H signs
  have hcnt := twoTetTriangulation_counts
  have htw : twoTetTriangulation.treewidth = 1 := twoTetTriangulation_treewidth
  rw [hcnt.1] at hm; rw [htw] at hcut hbdry; rw [hcnt.1, hcnt.2.2.2.1] at hinv
  refine ⟨m, by omega, Tree, η, hL, o,
    fun t ↦ (hcut t).trans (by omega), fun t ↦ (hbdry t).trans (by omega),
    hloc, hch, ?_⟩
  simpa using hinv

end ConcreteFPT

end Papers.arxiv_2512_05779
