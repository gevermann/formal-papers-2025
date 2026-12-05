module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2512_03367.NilpotentPairsAndBalance

import Papers.arxiv_2512_03367.FiniteFieldPairCounts
import TauCeti.LinearAlgebra.Submodule.Prod

/-!
# Two-Space Balanced Vector Bijection and Equal-Average Theorem

This module formalizes the two-space Leinster bijection for balanced vectors of nilpotent pairs and
its finite-field consequence on the average number of balanced vectors from Section 3.2 of
`arXiv:2512.03367v1` under standard Lean axioms:

- **Canonical carriers for balanced triples**: `BalancedTriple`, `BalancedTripleRight`, together
  with uncurried `NilpotentPair` product and dependent-sum equivalences
  (`balancedTripleEquivNilpotentPairProd`, `balancedTripleEquivSigma`,
  `balancedTripleRightEquivNilpotentPairProd`, `balancedTripleRightEquivSigma`,
  `balancedTripleRightEquivSwap`).
- **Four-step two-space balanced bijection**:
  1. Stratification by equal-dimension invariant subspaces
     $(U_1, W_1) = ((g \circ f)[v], (f \circ g)[f(v)])$ (`balancedTripleStep1Equiv`).
  2. Upper-triangular block decomposition with respect to fixed complements $U_1^\perp \le V$ and
     $W_1^\perp \le W$, and block nilpotency equivalence
     (`glueUpperTriangularHom`, `compatibleHomEquivBlocks`,
     `isNilpotent_comp_glueUpperTriangularHom_iff`, `balancedTripleStep2Equiv`).
  3. Equivalence between cyclic balanced triples $(f_1, g_1, u_1)$ on $(U_1, W_1)$, pairs of ordered
     bases $(b_U, b_W)$, and pairs of linear isomorphisms
     $(S_1 : U_1 \simeq_K W_1, S_2 : W_1 \simeq_K U_1)$
     (`cyclicBalancedCoreEquivFinBasisPair`, `cyclicBalancedCoreEquivBasisPair`,
     `cyclicBalancedCoreEquivLinearEquivPair`).
  4. Complement transport via $S_2 \circ A$ and $S_1 \circ B$, two-space conjugation of the
     complement nilpotent pair, and Fitting block-diagonal assembly
     (`complNilpotentPairEquiv`, `balancedTripleEquivHomPairOfCompl`, `balancedTripleEquivHomPair`,
     `balancedTripleRightEquivHomPair`, `balancedTripleEquivRight`).
- **Finite-field cardinalities and equal-average theorem**: `natCard_balancedTriple_eq`,
  `natCard_balancedTripleRight_eq`, `natCard_balancedTriple_eq_right`, `avgBalancedVectorsLeft`,
  `avgBalancedVectorsRight`, `avgBalancedVectors_eq`, and explicit benchmark verifications on
  $V = \mathbb{F}_2^2$, $W = \mathbb{F}_2^1$.

## Main declarations

- `Papers.arxiv_2512_03367.BalancedTriple`,
  `Papers.arxiv_2512_03367.BalancedTripleRight`,
  `Papers.arxiv_2512_03367.balancedTripleEquivNilpotentPairProd`,
  `Papers.arxiv_2512_03367.balancedTripleRightEquivNilpotentPairProd`
- `Papers.arxiv_2512_03367.balancedTripleStep1Equiv`,
  `Papers.arxiv_2512_03367.isNilpotent_comp_glueUpperTriangularHom_iff`,
  `Papers.arxiv_2512_03367.balancedTripleStep2Equiv`,
  `Papers.arxiv_2512_03367.cyclicBalancedCoreEquivBasisPair`,
  `Papers.arxiv_2512_03367.cyclicBalancedCoreEquivLinearEquivPair`,
  `Papers.arxiv_2512_03367.complNilpotentPairEquiv`
- `Papers.arxiv_2512_03367.balancedTripleEquivHomPairOfCompl`,
  `Papers.arxiv_2512_03367.balancedTripleEquivHomPair`,
  `Papers.arxiv_2512_03367.balancedTripleRightEquivHomPair`,
  `Papers.arxiv_2512_03367.balancedTripleEquivRight`
- `Papers.arxiv_2512_03367.natCard_balancedTriple_eq`,
  `Papers.arxiv_2512_03367.natCard_balancedTriple_eq_right`,
  `Papers.arxiv_2512_03367.avgBalancedVectorsLeft`,
  `Papers.arxiv_2512_03367.avgBalancedVectorsRight`,
  `Papers.arxiv_2512_03367.avgBalancedVectors_eq`

## Source correspondence

Corresponds to Section 3.2 (`\label{subsection_nilp_pairs_balanced_vec}`, lines 515--595) of
`arXiv:2512.03367v1` (`main.tex`, `fig_00009.tex`, `fig_00010.tex`):
- Theorem 3.6 (`\label{thm_gen_nilpotent_two_vs}`, lines 518--589, including Equation (1)
  `\label{eqn_f_g_nilp_pair}`): `balancedTripleStep1Equiv`, `glueUpperTriangularHom`,
  `compatibleHomEquivBlocks`, `isNilpotent_comp_glueUpperTriangularHom_iff`,
  `balancedTripleStep2Equiv`, `cyclicBalancedCoreEquivFinBasisPair`,
  `cyclicBalancedCoreEquivBasisPair`, `cyclicBalancedCoreEquivLinearEquivPair`,
  `complNilpotentPairEquiv`, `balancedTripleEquivHomPairOfCompl`, `balancedTripleEquivHomPair`.
- Corollary 3.7 (`\label{cor_averages_bal}`, lines 591--595):
  `balancedTripleRightEquivHomPair`, `balancedTripleEquivRight`, `natCard_balancedTriple_eq`,
  `natCard_balancedTripleRight_eq`, `natCard_balancedTriple_eq_right`, `avgBalancedVectorsLeft`,
  `avgBalancedVectorsRight`, `avgBalancedVectors_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

private lemma end_pow_succ_apply_bb {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = T ((T ^ k) x) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma end_pow_add_apply_bb {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (a b : ℕ) (x : V) : (T ^ (a + b)) x = (T ^ a) ((T ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

private lemma linearMap_ext_of_isCompl_bb {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {f f' : V →ₗ[K] W} (h₁ : ∀ x : V₁, f (x : V) = f' (x : V))
    (h₂ : ∀ y : V₂, f (y : V) = f' (y : V)) : f = f' := by
  ext v
  obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl V₁ V₂ hV).surjective v
  change f ((x : V) + (y : V)) = f' ((x : V) + (y : V))
  rw [map_add, map_add, h₁ x, h₂ y]

private lemma sigma1_ext_bb {α : Type*} {β : α → Type*} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (ha : a₁ = a₂) (hb : ha ▸ b₁ = b₂) : (⟨a₁, b₁⟩ : Σ x, β x) = ⟨a₂, b₂⟩ := by
  subst ha; subst hb; rfl

/-! ### Canonical Carriers for Balanced Triples -/

section Carriers

/-- The type of triples $(f, g, v)$ consisting of linear maps $f : V \to W$ and $g : W \to V$
forming a nilpotent pair together with a balanced vector $v \in V$. -/
abbrev BalancedTriple (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  {t : (V →ₗ[K] W) × (W →ₗ[K] V) × V // IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.1 t.2.1 t.2.2}

/-- Symmetric $W$-side carrier of triples $(f, g, w)$ consisting of a nilpotent pair
$(f : V \to W, g : W \to V)$ together with a vector $w \in W$ balanced for $(g, f)$. -/
abbrev BalancedTripleRight (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  {t : (V →ₗ[K] W) × (W →ₗ[K] V) × W // IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.2.1 t.1 t.2.2}

section
variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The zero nilpotent pair $(0, 0) \in \mathcal{N}(V, W)$. -/
def zeroNilpotentPair : NilpotentPair K V W :=
  ⟨(0, 0), IsNilpotentPair.zero_left 0⟩

/-- The type $\mathcal{N}(V, W)$ of nilpotent pairs is always nonempty. -/
theorem nonempty_nilpotentPair : Nonempty (NilpotentPair K V W) :=
  ⟨zeroNilpotentPair K V W⟩

/-- The zero balanced triple $(0, 0, 0)$ in `BalancedTriple K V W`. -/
def zeroBalancedTriple : BalancedTriple K V W :=
  ⟨(0, 0, 0), ⟨IsNilpotentPair.zero_left 0, isBalanced_zero 0 0⟩⟩

/-- The zero right-balanced triple $(0, 0, 0)$ in `BalancedTripleRight K V W`. -/
def zeroBalancedTripleRight : BalancedTripleRight K V W :=
  ⟨(0, 0, 0), ⟨IsNilpotentPair.zero_left 0, isBalanced_zero 0 0⟩⟩

/-- `BalancedTriple K V W` is always nonempty. -/
theorem nonempty_balancedTriple : Nonempty (BalancedTriple K V W) :=
  ⟨zeroBalancedTriple K V W⟩

/-- `BalancedTripleRight K V W` is always nonempty. -/
theorem nonempty_balancedTripleRight : Nonempty (BalancedTripleRight K V W) :=
  ⟨zeroBalancedTripleRight K V W⟩

/-- Equivalence between `BalancedTriple K V W` and its `NilpotentPair`-uncurried product subtype
`{p : NilpotentPair K V W × V // IsBalanced p.1.1.1 p.1.1.2 p.2}`. -/
def balancedTripleEquivNilpotentPairProd :
    BalancedTriple K V W ≃ {p : NilpotentPair K V W × V // IsBalanced p.1.1.1 p.1.1.2 p.2} where
  toFun t := ⟨(⟨(t.1.1, t.1.2.1), t.2.1⟩, t.1.2.2), t.2.2⟩
  invFun p := ⟨(p.1.1.1.1, p.1.1.1.2, p.1.2), ⟨p.1.1.2, p.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

/-- Fiberwise dependent-sum equivalence for `BalancedTriple K V W` over `NilpotentPair K V W`. -/
def balancedTripleEquivSigma :
    BalancedTriple K V W ≃ Σ p : NilpotentPair K V W, {v : V // IsBalanced p.1.1 p.1.2 v} where
  toFun t := ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, ⟨t.1.2.2, t.2.2⟩⟩
  invFun s := ⟨(s.1.1.1, s.1.1.2, s.2.1), ⟨s.1.2, s.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Equivalence between `BalancedTripleRight K V W` and its `NilpotentPair`-uncurried product
subtype `{p : NilpotentPair K V W × W // IsBalanced p.1.1.2 p.1.1.1 p.2}`. -/
def balancedTripleRightEquivNilpotentPairProd :
    BalancedTripleRight K V W ≃
      {p : NilpotentPair K V W × W // IsBalanced p.1.1.2 p.1.1.1 p.2} where
  toFun t := ⟨(⟨(t.1.1, t.1.2.1), t.2.1⟩, t.1.2.2), t.2.2⟩
  invFun p := ⟨(p.1.1.1.1, p.1.1.1.2, p.1.2), ⟨p.1.1.2, p.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

/-- Fiberwise dependent-sum equivalence for `BalancedTripleRight K V W` over
`NilpotentPair K V W`. -/
def balancedTripleRightEquivSigma :
    BalancedTripleRight K V W ≃
      Σ p : NilpotentPair K V W, {w : W // IsBalanced p.1.2 p.1.1 w} where
  toFun t := ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, ⟨t.1.2.2, t.2.2⟩⟩
  invFun s := ⟨(s.1.1.1, s.1.1.2, s.2.1), ⟨s.1.2, s.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Symmetry swap equivalence `BalancedTripleRight K V W ≃ BalancedTriple K W V` sending
$(f, g, w) \mapsto (g, f, w)$. -/
def balancedTripleRightEquivSwap :
    BalancedTripleRight K V W ≃ BalancedTriple K W V where
  toFun t := ⟨(t.1.2.1, t.1.1, t.1.2.2), ⟨isNilpotentPair_comm.mp t.2.1, t.2.2⟩⟩
  invFun t := ⟨(t.1.2.1, t.1.1, t.1.2.2), ⟨isNilpotentPair_comm.mp t.2.1, t.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

end

@[simp, grind =]
theorem coe_balancedTripleEquivNilpotentPairProd_snd {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (t : BalancedTriple K V W) :
    (balancedTripleEquivNilpotentPairProd K V W t).1.2 = t.1.2.2 := by rfl

@[simp, grind =]
theorem coe_balancedTripleRightEquivSwap_apply {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (t : BalancedTripleRight K V W) :
    (balancedTripleRightEquivSwap K V W t).1 = (t.1.2.1, t.1.1, t.1.2.2) := by rfl

end Carriers

/-! ### Step 1: Stratification by Equal-Dimension Cyclic Subspaces -/

section Step1Stratification

/-- Restriction of a linear map $f : V \to W$ to compatible submodules $U_1 \le V$ and $W_1 \le W$
satisfying $\forall x \in U_1, f(x) \in W_1$. -/
def restrictLinearMap {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (U₁ : Submodule K V) (W₁ : Submodule K W)
    (hf : ∀ x ∈ U₁, f x ∈ W₁) : U₁ →ₗ[K] W₁ :=
  (f.comp U₁.subtype).codRestrict W₁ fun x ↦ hf x.1 x.2

/-- Coerced evaluation of `restrictLinearMap`. -/
@[simp, grind =]
theorem coe_restrictLinearMap_apply {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (U₁ : Submodule K V) (W₁ : Submodule K W)
    (hf : ∀ x ∈ U₁, f x ∈ W₁) (x : U₁) :
    (restrictLinearMap f U₁ W₁ hf x : W) = f (x : V) := by rfl

/-- Pairs of subspaces $(U_1 \le V, W_1 \le W)$ of equal `finrank`. -/
abbrev EqualDimSubspacePair (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  {UW : Submodule K V × Submodule K W // Module.finrank K UW.1 = Module.finrank K UW.2}

/-- Compatible pairs of linear maps $(f : V \to W, g : W \to V)$ preserving $(U_1, W_1)$. -/
abbrev CompatibleHomPair {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (U₁ : Submodule K V) (W₁ : Submodule K W) :=
  {fg : (V →ₗ[K] W) × (W →ₗ[K] V) //
    (∀ x ∈ U₁, fg.1 x ∈ W₁) ∧ (∀ y ∈ W₁, fg.2 y ∈ U₁)}

/-- Fiber over a pair of equal-dimension subspaces $(U_1, W_1)$ in the stratification of
`BalancedTriple K V W`. -/
abbrev BalancedSubspaceFiber {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (U₁ : Submodule K V) (W₁ : Submodule K W) :=
  {p : CompatibleHomPair U₁ W₁ × U₁ //
    IsNilpotentPair p.1.1.1 p.1.1.2 ∧
      cyclicSubspace ((restrictLinearMap p.1.1.2 W₁ U₁ p.1.2.2).comp
        (restrictLinearMap p.1.1.1 U₁ W₁ p.1.2.1)) p.2 = ⊤ ∧
      Function.Bijective (restrictLinearMap p.1.1.1 U₁ W₁ p.1.2.1)}

private lemma pow_comp_restrictLinearMap_apply {K V W : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (U₁ : Submodule K V) (W₁ : Submodule K W) (hf : ∀ x ∈ U₁, f x ∈ W₁)
    (hg : ∀ y ∈ W₁, g y ∈ U₁) (k : ℕ) (x : U₁) :
    ((((restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf)) ^ k) x : V) =
      ((g.comp f) ^ k) (x : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [end_pow_succ_apply_bb, end_pow_succ_apply_bb]
    change g (f ((((restrictLinearMap g W₁ U₁ hg).comp
      (restrictLinearMap f U₁ W₁ hf)) ^ k) x : V)) = g (f (((g.comp f) ^ k) (x : V)))
    rw [ih]

private lemma cyclicSubspace_comp_restrict_top {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V)
    (hf : ∀ x ∈ cyclicSubspace (g.comp f) v, f x ∈ cyclicSubspace (f.comp g) (f v))
    (hg : ∀ y ∈ cyclicSubspace (f.comp g) (f v), g y ∈ cyclicSubspace (g.comp f) v) :
    cyclicSubspace
      ((restrictLinearMap g _ _ hg).comp (restrictLinearMap f _ _ hf))
      ⟨v, mem_cyclicSubspace_self (g.comp f) v⟩ = ⊤ := by
  let U₁ := cyclicSubspace (g.comp f) v
  let W₁ := cyclicSubspace (f.comp g) (f v)
  let u₁ : U₁ := ⟨v, mem_cyclicSubspace_self (g.comp f) v⟩
  let T₁ := (restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf)
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hle : U₁ ≤ (cyclicSubspace T₁ u₁).map U₁.subtype := by
    change cyclicSubspace (g.comp f) v ≤ (cyclicSubspace T₁ u₁).map U₁.subtype
    rw [cyclicSubspace_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(T₁ ^ k) u₁, pow_apply_mem_cyclicSubspace T₁ u₁ k,
      pow_comp_restrictLinearMap_apply f g U₁ W₁ hf hg k u₁⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

private lemma cyclicSubspace_eq_of_comp_restrict_top {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (U₁ : Submodule K V) (W₁ : Submodule K W) (hf : ∀ x ∈ U₁, f x ∈ W₁)
    (hg : ∀ y ∈ W₁, g y ∈ U₁) (u₁ : U₁)
    (htop : cyclicSubspace ((restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf))
      u₁ = ⊤) :
    cyclicSubspace (g.comp f) (u₁ : V) = U₁ := by
  let T₁ := (restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf)
  refine le_antisymm ((cyclicSubspace_le_iff fun x hx ↦ hg (f x) (hf x hx)).mpr u₁.2) fun x hx ↦ ?_
  have hmap : (cyclicSubspace T₁ u₁).map U₁.subtype ≤ cyclicSubspace (g.comp f) (u₁ : V) := by
    rw [cyclicSubspace_def, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, ⟨k, rfl⟩, rfl⟩
    change ((T₁ ^ k) u₁ : V) ∈ cyclicSubspace (g.comp f) (u₁ : V)
    rw [pow_comp_restrictLinearMap_apply f g U₁ W₁ hf hg k u₁]
    exact pow_apply_mem_cyclicSubspace (g.comp f) (u₁ : V) k
  exact hmap ⟨⟨x, hx⟩, htop ▸ trivial, rfl⟩

/-- On compatible subspaces $(U_1, W_1)$, if $(g_1 \circ f_1)[u_1] = \top$ and $f_1$ is bijective,
then $(f_1 \circ g_1)[f_1(u_1)] = \top$ on $W_1$. -/
theorem cyclicSubspace_image_top_of_bijective {K U₁ W₁ : Type*} [Semiring K]
    [AddCommMonoid U₁] [Module K U₁] [AddCommMonoid W₁] [Module K W₁]
    {f₁ : U₁ →ₗ[K] W₁} {g₁ : W₁ →ₗ[K] U₁} {u₁ : U₁}
    (htop : cyclicSubspace (g₁.comp f₁) u₁ = ⊤) (hbij : Function.Bijective f₁) :
    cyclicSubspace (f₁.comp g₁) (f₁ u₁) = ⊤ := by
  rw [← map_cyclicSubspace_comp f₁ g₁ u₁, htop, Submodule.map_top, LinearMap.range_eq_top]
  exact hbij.2

/-- **Step 1 of the Balanced Bijection**: a balanced triple $(f, g, v)$ corresponds bijectively to
a pair of subspaces $(U_1 \le V, W_1 \le W)$ of equal `finrank` together with compatible maps
$(f, g)$ and a cyclic generator $u_1 \in U_1$ whose restricted map $f_1 : U_1 \to W_1$ is
bijective. -/
noncomputable def balancedTripleStep1Equiv (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    BalancedTriple K V W ≃
      Σ UW : EqualDimSubspacePair K V W, BalancedSubspaceFiber UW.1.1 UW.1.2 where
  toFun t :=
    let f := t.1.1
    let g := t.1.2.1
    let v := t.1.2.2
    let U₁ := cyclicSubspace (g.comp f) v
    let W₁ := cyclicSubspace (f.comp g) (f v)
    have hf : ∀ x ∈ U₁, f x ∈ W₁ := fun x hx ↦ by
      change f x ∈ cyclicSubspace (f.comp g) (f v)
      rw [← map_cyclicSubspace_comp f g v]
      exact Submodule.mem_map_of_mem hx
    have hg : ∀ y ∈ W₁, g y ∈ U₁ := fun y hy ↦ by
      have hmap : W₁.map g ≤ U₁ := by
        change (cyclicSubspace (f.comp g) (f v)).map g ≤ cyclicSubspace (g.comp f) v
        rw [map_cyclicSubspace_comp g f (f v)]
        exact cyclicSubspace_le_of_mem (apply_mem_cyclicSubspace (mem_cyclicSubspace_self _ v))
      exact hmap (Submodule.mem_map_of_mem hy)
    have hbij : Function.Bijective (restrictLinearMap f U₁ W₁ hf) := by
      have hfeq : restrictLinearMap f U₁ W₁ hf = cyclicMapRestrict f g v :=
        LinearMap.ext fun x ↦ Subtype.ext
          ((coe_restrictLinearMap_apply f U₁ W₁ hf x).trans
            (coe_cyclicMapRestrict_apply f g v x).symm)
      rw [hfeq]
      exact (isBalanced_iff_bijective_cyclicMapRestrict t.2.1 v).mp t.2.2
    ⟨⟨(U₁, W₁), (isBalanced_def f g v).mp t.2.2⟩,
      ⟨(⟨(f, g), ⟨hf, hg⟩⟩, ⟨v, mem_cyclicSubspace_self (g.comp f) v⟩),
        ⟨t.2.1, cyclicSubspace_comp_restrict_top f g v hf hg, hbij⟩⟩⟩
  invFun s :=
    let U₁ := s.1.1.1
    let W₁ := s.1.1.2
    let f := s.2.1.1.1.1
    let g := s.2.1.1.1.2
    let hf := s.2.1.1.2.1
    let hg := s.2.1.1.2.2
    let u₁ := s.2.1.2
    have hU₁ : cyclicSubspace (g.comp f) (u₁ : V) = U₁ :=
      cyclicSubspace_eq_of_comp_restrict_top f g U₁ W₁ hf hg u₁ s.2.2.2.1
    have htopW : cyclicSubspace
        ((restrictLinearMap f U₁ W₁ hf).comp (restrictLinearMap g W₁ U₁ hg))
        (restrictLinearMap f U₁ W₁ hf u₁) = ⊤ :=
      cyclicSubspace_image_top_of_bijective s.2.2.2.1 s.2.2.2.2
    have hW₁ : cyclicSubspace (f.comp g) (f (u₁ : V)) = W₁ :=
      cyclicSubspace_eq_of_comp_restrict_top g f W₁ U₁ hg hf (restrictLinearMap f U₁ W₁ hf u₁)
        htopW
    have hbal : IsBalanced f g (u₁ : V) := by
      rw [isBalanced_def, hU₁, hW₁]
      exact s.1.2
    ⟨(f, g, (u₁ : V)), ⟨s.2.2.1, hbal⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨⟨⟨U₁, W₁⟩, hdim⟩, ⟨⟨⟨⟨f, g⟩, ⟨hf, hg⟩⟩, u₁⟩, ⟨hnil, htop, hbij⟩⟩⟩ ↦ by
    have hU₁ : cyclicSubspace (g.comp f) (u₁ : V) = U₁ :=
      cyclicSubspace_eq_of_comp_restrict_top f g U₁ W₁ hf hg u₁ htop
    have htopW : cyclicSubspace
        ((restrictLinearMap f U₁ W₁ hf).comp (restrictLinearMap g W₁ U₁ hg))
        (restrictLinearMap f U₁ W₁ hf u₁) = ⊤ :=
      cyclicSubspace_image_top_of_bijective htop hbij
    have hW₁ : cyclicSubspace (f.comp g) (f (u₁ : V)) = W₁ :=
      cyclicSubspace_eq_of_comp_restrict_top g f W₁ U₁ hg hf (restrictLinearMap f U₁ W₁ hf u₁)
        htopW
    have hUW : (⟨(cyclicSubspace (g.comp f) (u₁ : V), cyclicSubspace (f.comp g) (f (u₁ : V))),
        by rw [hU₁, hW₁]; exact hdim⟩ : EqualDimSubspacePair K V W) = ⟨(U₁, W₁), hdim⟩ :=
      Subtype.ext (Prod.ext hU₁ hW₁)
    refine sigma1_ext_bb hUW ?_
    have hcast : ∀ (UW₀ : EqualDimSubspacePair K V W) (h : UW₀ = ⟨(U₁, W₁), hdim⟩)
        (q : BalancedSubspaceFiber UW₀.1.1 UW₀.1.2),
        q.1.1.1 = (f, g) → (q.1.2 : V) = (u₁ : V) →
        h ▸ q = ⟨(⟨(f, g), ⟨hf, hg⟩⟩, u₁), ⟨hnil, htop, hbij⟩⟩ := by
      rintro UW₀ rfl ⟨⟨⟨fg', hfg'⟩, u₀⟩, hq⟩ rfl hu₀
      exact Subtype.ext (Prod.ext rfl (Subtype.ext hu₀))
    exact hcast _ hUW _ rfl rfl

end Step1Stratification

/-! ### Step 2: Upper-Triangular Block Decomposition and Block Nilpotency -/

section Step2UpperTriangular

/-- Glues $(f_1 : U_1 \to W_1, A : U_2 \to W_1, N_1 : U_2 \to W_2)$ into an upper-triangular
block linear map $V \to W$ relative to $V = U_1 \oplus U_2$ and $W = W_1 \oplus W_2$. -/
noncomputable def glueUpperTriangularHom {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (f₁ : U₁ →ₗ[K] W₁) (A : U₂ →ₗ[K] W₁) (N₁ : U₂ →ₗ[K] W₂) : V →ₗ[K] W :=
  (Submodule.prodEquivOfIsCompl W₁ W₂ hW).toLinearMap.comp
    (((f₁.comp (LinearMap.fst K U₁ U₂) + A.comp (LinearMap.snd K U₁ U₂)).prod
      (N₁.comp (LinearMap.snd K U₁ U₂))).comp
      (Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm.toLinearMap)

/-- Evaluating `glueUpperTriangularHom` on $U_1$ agrees with $f_1$. -/
@[simp, grind =]
theorem glueUpperTriangularHom_apply_left {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (f₁ : U₁ →ₗ[K] W₁) (A : U₂ →ₗ[K] W₁) (N₁ : U₂ →ₗ[K] W₂) (x : U₁) :
    glueUpperTriangularHom hV hW f₁ A N₁ (x : V) = (f₁ x : W) := by
  simp [glueUpperTriangularHom]

/-- Evaluating `glueUpperTriangularHom` on $U_2$ yields $(A y : W) + (N_1 y : W)$. -/
@[simp, grind =]
theorem glueUpperTriangularHom_apply_right {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (f₁ : U₁ →ₗ[K] W₁) (A : U₂ →ₗ[K] W₁) (N₁ : U₂ →ₗ[K] W₂) (y : U₂) :
    glueUpperTriangularHom hV hW f₁ A N₁ (y : V) = (A y : W) + (N₁ y : W) := by
  simp [glueUpperTriangularHom]

/-- Composing two compatible upper-triangular block maps multiplies their diagonal blocks and
forms the upper-right block $g_1 \circ A + B \circ N_1$. -/
@[simp, grind =]
theorem glueUpperTriangularHom_comp {K U V W : Type*} [Ring K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (g₁ : V₁ →ₗ[K] W₁) (B : V₂ →ₗ[K] W₁) (N₂ : V₂ →ₗ[K] W₂)
    (f₁ : U₁ →ₗ[K] V₁) (A : U₂ →ₗ[K] V₁) (N₁ : U₂ →ₗ[K] V₂) :
    (glueUpperTriangularHom hV hW g₁ B N₂).comp (glueUpperTriangularHom hU hV f₁ A N₁) =
      glueUpperTriangularHom hU hW (g₁.comp f₁) (g₁.comp A + B.comp N₁) (N₂.comp N₁) := by
  refine linearMap_ext_of_isCompl_bb hU (fun x ↦ by simp) (fun y ↦ ?_)
  simp [map_add, Submodule.coe_add, add_assoc]

private lemma pow_glueUpperTriangularEnd_left {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    (C : Module.End K U₁) (D : U₂ →ₗ[K] U₁) (E : Module.End K U₂) (k : ℕ) (x : U₁) :
    ((glueUpperTriangularHom hV hV C D E) ^ k) (x : V) = ((C ^ k) x : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [end_pow_succ_apply_bb, ih, glueUpperTriangularHom_apply_left, end_pow_succ_apply_bb]

private lemma snd_pow_glueUpperTriangularEnd_bb {K V : Type*} [Ring K] [AddCommGroup V]
    [Module K V] {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    (C : Module.End K U₁) (D : U₂ →ₗ[K] U₁) (E : Module.End K U₂) (k : ℕ) (v : V) :
    ((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm
      (((glueUpperTriangularHom hV hV C D E) ^ k) v)).2 =
      (E ^ k) (((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm v).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let u := ((glueUpperTriangularHom hV hV C D E) ^ k) v
    obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.prodEquivOfIsCompl U₁ U₂ hV).surjective u
    have hsymm : (Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm u = (x, y) :=
      (Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm_apply_eq.mpr hxy.symm
    have hy : y = (E ^ k) (((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm v).2) := by
      have h1 := ih
      change ((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm u).2 = _ at h1
      rwa [hsymm] at h1
    have hTu : glueUpperTriangularHom hV hV C D E u =
        Submodule.prodEquivOfIsCompl U₁ U₂ hV (C x + D y, E y) := by
      rw [← hxy]
      change glueUpperTriangularHom hV hV C D E ((x : V) + (y : V)) =
        ((C x + D y : U₁) : V) + (E y : V)
      rw [map_add, glueUpperTriangularHom_apply_left, glueUpperTriangularHom_apply_right,
        Submodule.coe_add, add_assoc]
    rw [end_pow_succ_apply_bb]
    change ((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm
      (glueUpperTriangularHom hV hV C D E u)).2 =
      (E ^ (k + 1)) (((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm v).2)
    rw [hTu, LinearEquiv.symm_apply_apply, hy, end_pow_succ_apply_bb]

/-- An upper-triangular block endomorphism $\begin{pmatrix} C & D \\ 0 & E \end{pmatrix}$ on
$V = U_1 \oplus U_2$ is nilpotent if and only if both diagonal blocks $C$ and $E$ are nilpotent. -/
theorem isNilpotent_glueUpperTriangularEnd_iff_both {K V : Type*} [Ring K]
    [AddCommGroup V] [Module K V] {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    (C : Module.End K U₁) (D : U₂ →ₗ[K] U₁) (E : Module.End K U₂) :
    IsNilpotent (glueUpperTriangularHom hV hV C D E) ↔ IsNilpotent C ∧ IsNilpotent E := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
    · ext x; simpa [hk] using (pow_glueUpperTriangularEnd_left hV C D E k x).symm
    · ext y
      simpa [hk, Submodule.prodEquivOfIsCompl_symm_apply_right] using
        (snd_pow_glueUpperTriangularEnd_bb hV C D E k (y : V)).symm
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨k₁ + k₂, ?_⟩
    ext v
    have hsnd : ((Submodule.prodEquivOfIsCompl U₁ U₂ hV).symm
        (((glueUpperTriangularHom hV hV C D E) ^ k₂) v)).2 = 0 := by
      rw [snd_pow_glueUpperTriangularEnd_bb, hk₂, LinearMap.zero_apply]
    have hmem : ((glueUpperTriangularHom hV hV C D E) ^ k₂) v ∈ U₁ :=
      (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U₁ U₂ hV).mp hsnd
    rw [end_pow_add_apply_bb]
    simpa [hk₁] using pow_glueUpperTriangularEnd_left hV C D E k₁ ⟨_, hmem⟩

/-- For upper-triangular block maps $f : V \to W$ and $g : W \to V$ along $V = U_1 \oplus U_2$ and
$W = W_1 \oplus W_2$, the composite $g \circ f$ is nilpotent iff both $g_1 \circ f_1$ and
$N_2 \circ N_1$ are nilpotent. -/
theorem isNilpotent_comp_glueUpperTriangularHom_iff {K V W : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (f₁ : U₁ →ₗ[K] W₁) (A : U₂ →ₗ[K] W₁) (N₁ : U₂ →ₗ[K] W₂)
    (g₁ : W₁ →ₗ[K] U₁) (B : W₂ →ₗ[K] U₁) (N₂ : W₂ →ₗ[K] U₂) :
    IsNilpotent ((glueUpperTriangularHom hW hV g₁ B N₂).comp
      (glueUpperTriangularHom hV hW f₁ A N₁)) ↔
      IsNilpotent (g₁.comp f₁) ∧ IsNilpotent (N₂.comp N₁) := by
  rw [glueUpperTriangularHom_comp, isNilpotent_glueUpperTriangularEnd_iff_both]

/-- Equivalence between linear maps $f : V \to W$ mapping $U_1$ into $W_1$ and upper-triangular
block triples $(f_1 : U_1 \to W_1, A : U_2 \to W_1, N_1 : U_2 \to W_2)$ relative to complements
$V = U_1 \oplus U_2$ and $W = W_1 \oplus W_2$. -/
noncomputable def compatibleHomEquivBlocks {K V W : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂) :
    {f : V →ₗ[K] W // ∀ x ∈ U₁, f x ∈ W₁} ≃
      (U₁ →ₗ[K] W₁) × (U₂ →ₗ[K] W₁) × (U₂ →ₗ[K] W₂) where
  toFun f :=
    (restrictLinearMap f.1 U₁ W₁ f.2,
      (LinearMap.fst K W₁ W₂).comp
        ((Submodule.prodEquivOfIsCompl W₁ W₂ hW).symm.toLinearMap.comp (f.1.comp U₂.subtype)),
      (LinearMap.snd K W₁ W₂).comp
        ((Submodule.prodEquivOfIsCompl W₁ W₂ hW).symm.toLinearMap.comp (f.1.comp U₂.subtype)))
  invFun b :=
    ⟨glueUpperTriangularHom hV hW b.1 b.2.1 b.2.2, fun x hx ↦ by
      rw [glueUpperTriangularHom_apply_left hV hW b.1 b.2.1 b.2.2 ⟨x, hx⟩]
      exact (b.1 ⟨x, hx⟩).2⟩
  left_inv f := by
    refine Subtype.ext (linearMap_ext_of_isCompl_bb hV (fun x ↦ by simp) (fun y ↦ ?_))
    rw [glueUpperTriangularHom_apply_right]
    exact (Submodule.prodEquivOfIsCompl W₁ W₂ hW).apply_symm_apply (f.1 (y : V))
  right_inv := fun ⟨f₁, A, N₁⟩ ↦ by
    refine Prod.ext (LinearMap.ext fun x ↦ Subtype.ext
      (glueUpperTriangularHom_apply_left hV hW f₁ A N₁ x))
      (Prod.ext (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun y ↦ ?_))
    · have hval : glueUpperTriangularHom hV hW f₁ A N₁ (y : V) =
          Submodule.prodEquivOfIsCompl W₁ W₂ hW (A y, N₁ y) :=
        glueUpperTriangularHom_apply_right hV hW f₁ A N₁ y
      change ((Submodule.prodEquivOfIsCompl W₁ W₂ hW).symm
        (glueUpperTriangularHom hV hW f₁ A N₁ (y : V))).1 = A y
      rw [hval, LinearEquiv.symm_apply_apply]
    · have hval : glueUpperTriangularHom hV hW f₁ A N₁ (y : V) =
          Submodule.prodEquivOfIsCompl W₁ W₂ hW (A y, N₁ y) :=
        glueUpperTriangularHom_apply_right hV hW f₁ A N₁ y
      change ((Submodule.prodEquivOfIsCompl W₁ W₂ hW).symm
        (glueUpperTriangularHom hV hW f₁ A N₁ (y : V))).2 = N₁ y
      rw [hval, LinearEquiv.symm_apply_apply]

/-- Core cyclic balanced data $(f_1 : U_1 \to W_1, g_1 : W_1 \to U_1, u_1 \in U_1)$ on subspaces
$(U_1, W_1)$: $(f_1, g_1)$ is a nilpotent pair, $(g_1 \circ f_1)[u_1] = \top$, and $f_1$ is
bijective. -/
abbrev CyclicBalancedCore (K U₁ W₁ : Type*) [Field K] [AddCommGroup U₁] [Module K U₁]
    [AddCommGroup W₁] [Module K W₁] :=
  {q : (U₁ →ₗ[K] W₁) × (W₁ →ₗ[K] U₁) × U₁ //
    IsNilpotentPair q.1 q.2.1 ∧
      cyclicSubspace (q.2.1.comp q.1) q.2.2 = ⊤ ∧
      Function.Bijective q.1}

/-- **Step 2 of the Balanced Bijection**: relative to fixed complements $V = U_1 \oplus U_2$ and
$W = W_1 \oplus W_2$, `BalancedSubspaceFiber U₁ W₁` decomposes bijectively into
`CyclicBalancedCore K U₁ W₁` together with off-diagonal blocks $(A : U_2 \to W_1, B : W_2 \to U_1)$
and a nilpotent pair $(N_1, N_2) \in \mathcal{N}(U_2, W_2)$. -/
noncomputable def balancedTripleStep2Equiv {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂) :
    BalancedSubspaceFiber U₁ W₁ ≃
      CyclicBalancedCore K U₁ W₁ ×
        ((U₂ →ₗ[K] W₁) × (W₂ →ₗ[K] U₁) × NilpotentPair K U₂ W₂) :=
  let ef := compatibleHomEquivBlocks hV hW
  let eg := compatibleHomEquivBlocks hW hV
  { toFun := fun p ↦
      let bf := ef ⟨p.1.1.1.1, p.1.1.2.1⟩
      let bg := eg ⟨p.1.1.1.2, p.1.1.2.2⟩
      have hnil : IsNilpotent (bg.1.comp bf.1) ∧ IsNilpotent (bg.2.2.comp bf.2.2) := by
        have hf_eq : (ef.symm bf).1 = p.1.1.1.1 :=
          congrArg Subtype.val (ef.symm_apply_apply ⟨p.1.1.1.1, p.1.1.2.1⟩)
        have hg_eq : (eg.symm bg).1 = p.1.1.1.2 :=
          congrArg Subtype.val (eg.symm_apply_apply ⟨p.1.1.1.2, p.1.1.2.2⟩)
        have hcomp_nil : IsNilpotent ((eg.symm bg).1.comp (ef.symm bf).1) := by
          rw [hf_eq, hg_eq]
          exact (isNilpotentPair_def p.1.1.1.1 p.1.1.1.2).mp p.2.1
        exact (isNilpotent_comp_glueUpperTriangularHom_iff hV hW bf.1 bf.2.1 bf.2.2
          bg.1 bg.2.1 bg.2.2).mp hcomp_nil
      (⟨(bf.1, bg.1, p.1.2), ⟨(isNilpotentPair_def bf.1 bg.1).mpr hnil.1, p.2.2.1, p.2.2.2⟩⟩,
        (bf.2.1, bg.2.1, ⟨(bf.2.2, bg.2.2), (isNilpotentPair_def bf.2.2 bg.2.2).mpr hnil.2⟩))
    invFun r :=
      let bf := (r.1.1.1, r.2.1, r.2.2.2.1.1)
      let bg := (r.1.1.2.1, r.2.2.1, r.2.2.2.1.2)
      let f := ef.symm bf
      let g := eg.symm bg
      have hnil : IsNilpotentPair f.1 g.1 :=
        (isNilpotentPair_def f.1 g.1).mpr
          ((isNilpotent_comp_glueUpperTriangularHom_iff hV hW bf.1 bf.2.1 bf.2.2
            bg.1 bg.2.1 bg.2.2).mpr
            ⟨(isNilpotentPair_def r.1.1.1 r.1.1.2.1).mp r.1.2.1,
              (isNilpotentPair_def r.2.2.2.1.1 r.2.2.2.1.2).mp r.2.2.2.2⟩)
      have hrf : restrictLinearMap f.1 U₁ W₁ f.2 = r.1.1.1 :=
        congrArg Prod.fst (ef.apply_symm_apply bf)
      have hrg : restrictLinearMap g.1 W₁ U₁ g.2 = r.1.1.2.1 :=
        congrArg Prod.fst (eg.apply_symm_apply bg)
      ⟨(⟨(f.1, g.1), ⟨f.2, g.2⟩⟩, r.1.1.2.2),
        ⟨hnil, by rw [hrf, hrg]; exact r.1.2.2.1, by rw [hrf]; exact r.1.2.2.2⟩⟩
    left_inv := fun p ↦ by
      have hf := congrArg Subtype.val (ef.symm_apply_apply ⟨p.1.1.1.1, p.1.1.2.1⟩)
      have hg := congrArg Subtype.val (eg.symm_apply_apply ⟨p.1.1.1.2, p.1.1.2.2⟩)
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hf hg)) rfl)
    right_inv := fun ⟨⟨⟨f₁, g₁, u₁⟩, hq⟩, ⟨A, B, ⟨⟨N₁, N₂⟩, hN⟩⟩⟩ ↦ by
      have hbf := ef.apply_symm_apply (f₁, A, N₁)
      have hbg := eg.apply_symm_apply (g₁, B, N₂)
      have hf1 : (ef (ef.symm (f₁, A, N₁))).1 = f₁ := congrArg Prod.fst hbf
      have hA : (ef (ef.symm (f₁, A, N₁))).2.1 = A := congrArg (fun z ↦ z.2.1) hbf
      have hN1 : (ef (ef.symm (f₁, A, N₁))).2.2 = N₁ := congrArg (fun z ↦ z.2.2) hbf
      have hg1 : (eg (eg.symm (g₁, B, N₂))).1 = g₁ := congrArg Prod.fst hbg
      have hB : (eg (eg.symm (g₁, B, N₂))).2.1 = B := congrArg (fun z ↦ z.2.1) hbg
      have hN2 : (eg (eg.symm (g₁, B, N₂))).2.2 = N₂ := congrArg (fun z ↦ z.2.2) hbg
      exact Prod.ext (Subtype.ext (Prod.ext hf1 (Prod.ext hg1 rfl)))
        (Prod.ext hA (Prod.ext hB (Subtype.ext (Prod.ext hN1 hN2)))) }

end Step2UpperTriangular

/-! ### Step 3: Cyclic Balanced Triples, Ordered Bases, and Isomorphism Pairs -/

section Step3OrderedBases

private noncomputable def jordanMapOfBases {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁] {ℓ : ℕ}
    (bU : Module.Basis (Fin ℓ) K U₁) (bW : Module.Basis (Fin ℓ) K W₁) : W₁ →ₗ[K] U₁ :=
  bW.constr K fun i : Fin ℓ ↦ if h : (i : ℕ) + 1 < ℓ then bU ⟨(i : ℕ) + 1, h⟩ else 0

private lemma jordanMapOfBases_apply {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁] {ℓ : ℕ}
    (bU : Module.Basis (Fin ℓ) K U₁) (bW : Module.Basis (Fin ℓ) K W₁) (i : Fin ℓ) :
    jordanMapOfBases bU bW (bW i) =
      if h : (i : ℕ) + 1 < ℓ then bU ⟨(i : ℕ) + 1, h⟩ else 0 :=
  bW.constr_basis K _ i

private lemma comp_id_jordanMapOfBases_apply {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁] {ℓ : ℕ}
    (bU : Module.Basis (Fin ℓ) K U₁) (bW : Module.Basis (Fin ℓ) K W₁) (i : Fin ℓ) :
    ((jordanMapOfBases bU bW).comp (bU.equiv bW (Equiv.refl (Fin ℓ))).toLinearMap) (bU i) =
      if h : (i : ℕ) + 1 < ℓ then bU ⟨(i : ℕ) + 1, h⟩ else 0 := by
  simp [jordanMapOfBases_apply]

private lemma pow_comp_id_jordanMapOfBases_zero {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁] {m : ℕ}
    (bU : Module.Basis (Fin (m + 1)) K U₁) (bW : Module.Basis (Fin (m + 1)) K W₁)
    (j : ℕ) (hj : j < m + 1) :
    (((jordanMapOfBases bU bW).comp (bU.equiv bW (Equiv.refl (Fin (m + 1)))).toLinearMap) ^ j)
      (bU ⟨0, Nat.zero_lt_succ m⟩) = bU ⟨j, hj⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [end_pow_succ_apply_bb, ih (Nat.lt_of_succ_lt hj), comp_id_jordanMapOfBases_apply]
    exact dite_eq_left hj

private lemma pow_comp_id_jordanMapOfBases_eq_zero {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup W₁] [Module K W₁] {ℓ : ℕ}
    (bU : Module.Basis (Fin ℓ) K U₁) (bW : Module.Basis (Fin ℓ) K W₁) :
    ((jordanMapOfBases bU bW).comp (bU.equiv bW (Equiv.refl (Fin ℓ))).toLinearMap) ^ ℓ = 0 := by
  let T : Module.End K U₁ :=
    (jordanMapOfBases bU bW).comp (bU.equiv bW (Equiv.refl (Fin ℓ))).toLinearMap
  cases ℓ with
  | zero => exact bU.ext fun i ↦ Fin.elim0 i
  | succ m =>
    have hkill : (T ^ (m + 1)) (bU ⟨0, Nat.zero_lt_succ m⟩) = 0 := by
      rw [end_pow_succ_apply_bb, pow_comp_id_jordanMapOfBases_zero bU bW m (Nat.lt_succ_self m)]
      change ((jordanMapOfBases bU bW).comp (bU.equiv bW (Equiv.refl _)).toLinearMap)
        (bU ⟨m, Nat.lt_succ_self m⟩) = 0
      rw [comp_id_jordanMapOfBases_apply]
      exact dite_eq_right (Nat.lt_irrefl (m + 1))
    refine bU.ext fun i ↦ ?_
    change (T ^ (m + 1)) (bU i) = 0
    rw [← pow_comp_id_jordanMapOfBases_zero bU bW (i : ℕ) i.2, ← end_pow_add_apply_bb,
      show m + 1 + (i : ℕ) = (i : ℕ) + (m + 1) by omega, end_pow_add_apply_bb, hkill, map_zero]

/-- Explicit bijection between `CyclicBalancedCore K U₁ W₁` and pairs of ordered bases indexed by
$\mathrm{Fin}\,\ell$ when $\dim_K U_1 = \ell$ and $\dim_K W_1 = \ell$, sending $(f_1, g_1, u_1)$
to the Krylov ordered bases $(u_1, T_1 u_1, \dots, T_1^{\ell-1} u_1)$ and
$(f_1 u_1, T_1' f_1 u_1, \dots, (T_1')^{\ell-1} f_1 u_1)$, and sending $(b_U, b_W)$ to the
identity matrix $I_\ell$ in $(b_U, b_W)$ and Jordan shift block $J_\ell$ in $(b_W, b_U)$. -/
noncomputable def cyclicBalancedCoreEquivFinBasisPair {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [FiniteDimensional K U₁]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    {ℓ : ℕ} (hU₁ : Module.finrank K U₁ = ℓ) (hW₁ : Module.finrank K W₁ = ℓ) :
    CyclicBalancedCore K U₁ W₁ ≃ (Module.Basis (Fin ℓ) K U₁ × Module.Basis (Fin ℓ) K W₁) where
  toFun q :=
    have hnil : IsNilpotent (q.1.2.1.comp q.1.1) := (isNilpotentPair_def q.1.1 q.1.2.1).mp q.2.1
    have hlen : nilpotencyLength (q.1.2.1.comp q.1.1) q.1.2.2 = ℓ := by
      rw [← finrank_cyclicSubspace hnil q.1.2.2, q.2.2.1, finrank_top, hU₁]
    let bU : Module.Basis (Fin ℓ) K U₁ :=
      ((cyclicBasis (q.1.2.1.comp q.1.1) hnil q.1.2.2).map
        ((LinearEquiv.ofEq _ ⊤ q.2.2.1).trans Submodule.topEquiv)).reindex (finCongr hlen)
    let bW : Module.Basis (Fin ℓ) K W₁ := bU.map (LinearEquiv.ofBijective q.1.1 q.2.2.2)
    (bU, bW)
  invFun b :=
    let u₁ : U₁ := if h : 0 < ℓ then b.1 ⟨0, h⟩ else 0
    let f₁ : U₁ →ₗ[K] W₁ := (b.1.equiv b.2 (Equiv.refl (Fin ℓ))).toLinearMap
    let g₁ : W₁ →ₗ[K] U₁ := jordanMapOfBases b.1 b.2
    ⟨(f₁, g₁, u₁),
      ⟨(isNilpotentPair_def f₁ g₁).mpr ⟨ℓ, pow_comp_id_jordanMapOfBases_eq_zero b.1 b.2⟩,
        by
          cases ℓ with
          | zero =>
            have : Subsingleton U₁ := Module.finrank_zero_iff.mp hU₁
            exact Subsingleton.elim _ _
          | succ m =>
            have hu₁ : u₁ = b.1 ⟨0, Nat.zero_lt_succ m⟩ := dite_eq_left (Nat.zero_lt_succ m)
            rw [hu₁, eq_top_iff, ← b.1.span_eq, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            rw [← pow_comp_id_jordanMapOfBases_zero b.1 b.2 (i : ℕ) i.2]
            exact pow_apply_mem_cyclicSubspace _ _ i,
        (b.1.equiv b.2 (Equiv.refl (Fin ℓ))).bijective⟩⟩
  left_inv q := by
    rcases q with ⟨⟨f₁, g₁, u₁⟩, ⟨hnil, htop, hbij⟩⟩
    have hnil' : IsNilpotent (g₁.comp f₁) := (isNilpotentPair_def f₁ g₁).mp hnil
    have hlen : nilpotencyLength (g₁.comp f₁) u₁ = ℓ := by
      rw [← finrank_cyclicSubspace hnil' u₁, htop, finrank_top, hU₁]
    cases ℓ with
    | zero =>
      have : Subsingleton U₁ := Module.finrank_zero_iff.mp hU₁
      have : Subsingleton W₁ := Module.finrank_zero_iff.mp hW₁
      ext <;> exact Subsingleton.elim _ _
    | succ m =>
      let bU : Module.Basis (Fin (m + 1)) K U₁ :=
        ((cyclicBasis (g₁.comp f₁) hnil' u₁).map
          ((LinearEquiv.ofEq _ ⊤ htop).trans Submodule.topEquiv)).reindex (finCongr hlen)
      let bW : Module.Basis (Fin (m + 1)) K W₁ := bU.map (LinearEquiv.ofBijective f₁ hbij)
      have hbU : ∀ j : Fin (m + 1), bU j = ((g₁.comp f₁) ^ (j : ℕ)) u₁ := fun j ↦ by simp [bU]
      have hbW : ∀ j : Fin (m + 1), bW j = f₁ (bU j) := fun j ↦ by simp [bW]
      refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      · refine bU.ext fun j ↦ ?_
        change (bU.equiv bW (Equiv.refl (Fin (m + 1)))) (bU j) = f₁ (bU j)
        rw [Module.Basis.equiv_apply, Equiv.refl_apply, hbW j]
      · refine bW.ext fun j ↦ ?_
        change jordanMapOfBases bU bW (bW j) = g₁ (bW j)
        rw [jordanMapOfBases_apply, hbW j, hbU j]
        change (if h : (j : ℕ) + 1 < m + 1 then bU ⟨(j : ℕ) + 1, h⟩ else 0) =
          (g₁.comp f₁) (((g₁.comp f₁) ^ (j : ℕ)) u₁)
        rw [← end_pow_succ_apply_bb]
        split_ifs with hj
        · exact hbU ⟨(j : ℕ) + 1, hj⟩
        · have hjm : (j : ℕ) + 1 = nilpotencyLength (g₁.comp f₁) u₁ := by omega
          rw [hjm, pow_nilpotencyLength_apply hnil' u₁]
      · change (if h : 0 < m + 1 then bU ⟨0, h⟩ else 0) = u₁
        rw [dite_eq_left (Nat.zero_lt_succ m), hbU ⟨0, Nat.zero_lt_succ m⟩]
        rfl
  right_inv := fun ⟨bU, bW⟩ ↦ by
    cases ℓ with
    | zero =>
      exact Prod.ext (by ext i; exact Fin.elim0 i) (by ext i; exact Fin.elim0 i)
    | succ m =>
      have hu : (if h : 0 < m + 1 then bU ⟨0, h⟩ else 0) = bU ⟨0, Nat.zero_lt_succ m⟩ :=
        dite_eq_left (Nat.zero_lt_succ m)
      have hbU' : ∀ i : Fin (m + 1),
          (((jordanMapOfBases bU bW).comp
            (bU.equiv bW (Equiv.refl (Fin (m + 1)))).toLinearMap) ^ (i : ℕ))
            (if h : 0 < m + 1 then bU ⟨0, h⟩ else 0) = bU i := fun i ↦ by
        rw [hu]
        exact pow_comp_id_jordanMapOfBases_zero bU bW (i : ℕ) i.2
      refine Prod.ext ?_ ?_
      · ext i
        dsimp only
        simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.trans_apply,
          Submodule.topEquiv_apply, LinearEquiv.coe_ofEq_apply, coe_cyclicBasis_apply,
          finCongr_symm_apply, Fin.val_cast]
        exact hbU' i
      · ext i
        dsimp only
        simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, LinearEquiv.trans_apply,
          Submodule.topEquiv_apply, LinearEquiv.coe_ofEq_apply, coe_cyclicBasis_apply,
          finCongr_symm_apply, Fin.val_cast, LinearEquiv.ofBijective_apply]
        rw [hbU' i]
        simp

/-- Krylov evaluation formula for both bases produced by `cyclicBalancedCoreEquivFinBasisPair`. -/
theorem cyclicBalancedCoreEquivFinBasisPair_apply {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [FiniteDimensional K U₁]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    {ℓ : ℕ} (hU₁ : Module.finrank K U₁ = ℓ) (hW₁ : Module.finrank K W₁ = ℓ)
    (q : CyclicBalancedCore K U₁ W₁) (i : Fin ℓ) :
    (cyclicBalancedCoreEquivFinBasisPair hU₁ hW₁ q).1 i =
        ((q.1.2.1.comp q.1.1) ^ (i : ℕ)) q.1.2.2 ∧
      (cyclicBalancedCoreEquivFinBasisPair hU₁ hW₁ q).2 i =
        ((q.1.1.comp q.1.2.1) ^ (i : ℕ)) (q.1.1 q.1.2.2) := by
  have h1 : (cyclicBalancedCoreEquivFinBasisPair hU₁ hW₁ q).1 i =
      ((q.1.2.1.comp q.1.1) ^ (i : ℕ)) q.1.2.2 := by
    simp [cyclicBalancedCoreEquivFinBasisPair]
  refine ⟨h1, ?_⟩
  have h2 : (cyclicBalancedCoreEquivFinBasisPair hU₁ hW₁ q).2 i =
      q.1.1 ((cyclicBalancedCoreEquivFinBasisPair hU₁ hW₁ q).1 i) := by
    simp [cyclicBalancedCoreEquivFinBasisPair]
  rw [h2, h1]
  exact LinearMap.congr_fun (comp_pow_comp q.1.1 q.1.2.1 (i : ℕ)) q.1.2.2

/-- Specialization of `cyclicBalancedCoreEquivFinBasisPair` to `Fin (Module.finrank K U₁)` and
`Fin (Module.finrank K W₁)` when `Module.finrank K U₁ = Module.finrank K W₁`. -/
noncomputable def cyclicBalancedCoreEquivBasisPair {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [FiniteDimensional K U₁]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    (hdim : Module.finrank K U₁ = Module.finrank K W₁) :
    CyclicBalancedCore K U₁ W₁ ≃
      (Module.Basis (Fin (Module.finrank K U₁)) K U₁ ×
        Module.Basis (Fin (Module.finrank K W₁)) K W₁) :=
  (cyclicBalancedCoreEquivFinBasisPair rfl hdim.symm).trans
    (Equiv.prodCongr (Equiv.refl _)
      { toFun := fun b ↦ b.reindex (finCongr hdim)
        invFun := fun b ↦ b.reindex (finCongr hdim.symm)
        left_inv := fun b ↦ by ext i; simp
        right_inv := fun b ↦ by ext i; simp })

/-- **Step 3 of the Balanced Bijection**: when $\dim_K U_1 = \dim_K W_1$, cyclic balanced triples
$(f_1, g_1, u_1)$ on $(U_1, W_1)$ correspond bijectively via ordered bases to pairs of linear
isomorphisms $(S_1 : U_1 \simeq_K W_1, S_2 : W_1 \simeq_K U_1)$. -/
noncomputable def cyclicBalancedCoreEquivLinearEquivPair {K U₁ W₁ : Type*} [Field K]
    [AddCommGroup U₁] [Module K U₁] [FiniteDimensional K U₁]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    (hdim : Module.finrank K U₁ = Module.finrank K W₁) :
    CyclicBalancedCore K U₁ W₁ ≃ ((U₁ ≃ₗ[K] W₁) × (W₁ ≃ₗ[K] U₁)) :=
  (cyclicBalancedCoreEquivBasisPair hdim).trans (basisPairEquivLinearEquivPair hdim)

end Step3OrderedBases

/-! ### Step 4: Complement Transport, Nilpotent Conjugation, and Two-Space Bijection -/

section Step4ComplementAndBijection

/-- Post-composition by a linear equivalence $S : Y \simeq_K Z$ defines a bijection
$(X \to_K Y) \simeq (X \to_K Z)$. -/
def postCompLinearEquiv {K X Y Z : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    [AddCommMonoid Y] [Module K Y] [AddCommMonoid Z] [Module K Z] (S : Y ≃ₗ[K] Z) :
    (X →ₗ[K] Y) ≃ (X →ₗ[K] Z) where
  toFun A := S.toLinearMap.comp A
  invFun φ := S.symm.toLinearMap.comp φ
  left_inv A := by ext x; simp
  right_inv φ := by ext x; simp

@[simp, grind =]
theorem postCompLinearEquiv_apply {K X Y Z : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    [AddCommMonoid Y] [Module K Y] [AddCommMonoid Z] [Module K Z]
    (S : Y ≃ₗ[K] Z) (A : X →ₗ[K] Y) :
    postCompLinearEquiv S A = S.toLinearMap.comp A := by rfl

private lemma isNilpotentPair_arrowCongr_iff {K X₁ X₂ Y₁ Y₂ : Type*} [CommRing K]
    [AddCommGroup X₁] [Module K X₁] [AddCommGroup X₂] [Module K X₂]
    [AddCommGroup Y₁] [Module K Y₁] [AddCommGroup Y₂] [Module K Y₂]
    (e₁ : X₁ ≃ₗ[K] Y₁) (e₂ : X₂ ≃ₗ[K] Y₂)
    (N₁ : X₁ →ₗ[K] X₂) (N₂ : X₂ →ₗ[K] X₁) :
    IsNilpotentPair (e₁.arrowCongr e₂ N₁) (e₂.arrowCongr e₁ N₂) ↔ IsNilpotentPair N₁ N₂ := by
  rw [isNilpotentPair_def, isNilpotentPair_def]
  have hconj : (e₂.arrowCongr e₁ N₂).comp (e₁.arrowCongr e₂ N₁) = e₁.conj (N₂.comp N₁) := by
    ext y
    simp [LinearEquiv.arrowCongr, LinearEquiv.conj_apply]
  let T : Module.End K X₁ := N₂.comp N₁
  have hpow : ∀ k : ℕ, (e₁.conj T) ^ k = e₁.conj (T ^ k) := fun k ↦ by
    induction k with
    | zero => ext y; simp [LinearEquiv.conj_apply]
    | succ k ih =>
      ext y
      rw [end_pow_succ_apply_bb, ih, LinearEquiv.conj_apply, LinearEquiv.conj_apply,
        LinearEquiv.conj_apply]
      simp [end_pow_succ_apply_bb]
  rw [hconj]
  change IsNilpotent (e₁.conj T) ↔ IsNilpotent T
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow k, hk, map_zero]⟩⟩
  ext x
  have h1 := LinearMap.congr_fun (hpow k ▸ hk) (e₁ x)
  simpa [LinearEquiv.conj_apply] using e₁.injective (h1.trans e₁.map_zero.symm)

private noncomputable def complGraphEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂) (φ : U₂ →ₗ[K] U₁)
    (C : {C : Submodule K V // IsCompl U₁ C}) (hφC : homEquivInternalComplements hV φ = C) :
    U₂ ≃ₗ[K] C.1 :=
  (internalGraphLinearEquiv hV φ).trans
    (LinearEquiv.ofEq _ _ ((coe_homEquivInternalComplements_apply hV φ).symm.trans
      (congrArg Subtype.val hφC)))

private lemma complGraphEquiv_coe_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂) (φ : U₂ →ₗ[K] U₁)
    (C : {C : Submodule K V // IsCompl U₁ C}) (hφC : homEquivInternalComplements hV φ = C)
    (x : U₂) :
    ((complGraphEquiv hV φ C hφC x : C.1) : V) = (x : V) + (φ x : V) := by
  simp [complGraphEquiv]

private lemma arrowCongr_symm_arrowCongr_eq {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₂ CV : Submodule K V} {W₂ CW : Submodule K W}
    (eV₁ eV₂ : U₂ ≃ₗ[K] CV) (eW₁ eW₂ : W₂ ≃ₗ[K] CW)
    (heV : ∀ x : U₂, (eV₁ x : V) = (eV₂ x : V))
    (heW : ∀ y : W₂, (eW₁ y : W) = (eW₂ y : W))
    (N₁ : U₂ →ₗ[K] W₂) :
    eV₁.symm.arrowCongr eW₁.symm (eV₂.arrowCongr eW₂ N₁) = N₁ := by
  have h1 : eV₁ = eV₂ := LinearEquiv.ext fun x ↦ Subtype.ext (heV x)
  have h2 : eW₁ = eW₂ := LinearEquiv.ext fun y ↦ Subtype.ext (heW y)
  subst h1; subst h2
  ext x
  simp [LinearEquiv.arrowCongr]

private lemma arrowCongr_arrowCongr_symm_coe_eq {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₂ CV₁ CV₂ : Submodule K V} {W₂ CW₁ CW₂ : Submodule K W}
    (hCV : CV₁ = CV₂) (hCW : CW₁ = CW₂)
    (eV₁ : U₂ ≃ₗ[K] CV₁) (eV₂ : U₂ ≃ₗ[K] CV₂)
    (eW₁ : W₂ ≃ₗ[K] CW₁) (eW₂ : W₂ ≃ₗ[K] CW₂)
    (heV : ∀ x : U₂, (eV₁ x : V) = (eV₂ x : V))
    (heW : ∀ y : W₂, (eW₁ y : W) = (eW₂ y : W))
    (N₁' : CV₂ →ₗ[K] CW₂) (z : CV₂) :
    ((eV₁.arrowCongr eW₁ (eV₂.symm.arrowCongr eW₂.symm N₁')
      ((LinearEquiv.ofEq CV₂ CV₁ hCV.symm) z) : CW₁) : W) = (N₁' z : W) := by
  subst hCV; subst hCW
  have h1 : eV₁ = eV₂ := LinearEquiv.ext fun x ↦ Subtype.ext (heV x)
  have h2 : eW₁ = eW₂ := LinearEquiv.ext fun y ↦ Subtype.ext (heW y)
  subst h1; subst h2
  simp [LinearEquiv.arrowCongr]

private lemma complNilpotentPair_sigma_ext {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ : Submodule K V} {W₁ : Submodule K W}
    {CV₁ CV₂ : {C : Submodule K V // IsCompl U₁ C}}
    {CW₁ CW₂ : {C : Submodule K W // IsCompl W₁ C}}
    {N₁ : NilpotentPair K CV₁.1 CW₁.1} {N₂ : NilpotentPair K CV₂.1 CW₂.1}
    (hCV : CV₁ = CV₂) (hCW : CW₁ = CW₂)
    (hf : ∀ x : CV₂.1,
      ((N₁.1.1 ((LinearEquiv.ofEq CV₂.1 CV₁.1 (congrArg Subtype.val hCV.symm)) x) : CW₁.1) : W) =
        (N₂.1.1 x : W))
    (hg : ∀ y : CW₂.1,
      ((N₁.1.2 ((LinearEquiv.ofEq CW₂.1 CW₁.1 (congrArg Subtype.val hCW.symm)) y) : CV₁.1) : V) =
        (N₂.1.2 y : V)) :
    (⟨CV₁, CW₁, N₁⟩ :
      Σ (CV : {C : Submodule K V // IsCompl U₁ C}) (CW : {C : Submodule K W // IsCompl W₁ C}),
        NilpotentPair K CV.1 CW.1) = ⟨CV₂, CW₂, N₂⟩ := by
  subst hCV; subst hCW
  have hN : N₁ = N₂ := Subtype.ext (Prod.ext
    (by ext x; simpa using hf x) (by ext y; simpa using hg y))
  rw [hN]

private noncomputable def internalComplNilpotentPairEquiv {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂) :
    ((U₂ →ₗ[K] U₁) × (W₂ →ₗ[K] W₁) × NilpotentPair K U₂ W₂) ≃
      Σ (CV : {C : Submodule K V // IsCompl U₁ C}) (CW : {C : Submodule K W // IsCompl W₁ C}),
        NilpotentPair K CV.1 CW.1 where
  toFun p :=
    let eV := complGraphEquiv hV p.1 (homEquivInternalComplements hV p.1) rfl
    let eW := complGraphEquiv hW p.2.1 (homEquivInternalComplements hW p.2.1) rfl
    ⟨homEquivInternalComplements hV p.1, homEquivInternalComplements hW p.2.1,
      ⟨(eV.arrowCongr eW p.2.2.1.1, eW.arrowCongr eV p.2.2.1.2),
        (isNilpotentPair_arrowCongr_iff eV eW p.2.2.1.1 p.2.2.1.2).mpr p.2.2.2⟩⟩
  invFun s :=
    let φV := (homEquivInternalComplements hV).symm s.1
    let φW := (homEquivInternalComplements hW).symm s.2.1
    let eV := complGraphEquiv hV φV s.1 ((homEquivInternalComplements hV).apply_symm_apply s.1)
    let eW := complGraphEquiv hW φW s.2.1
      ((homEquivInternalComplements hW).apply_symm_apply s.2.1)
    (φV, φW,
      ⟨(eV.symm.arrowCongr eW.symm s.2.2.1.1, eW.symm.arrowCongr eV.symm s.2.2.1.2),
        (isNilpotentPair_arrowCongr_iff eV.symm eW.symm s.2.2.1.1 s.2.2.1.2).mpr s.2.2.2⟩)
  left_inv := fun ⟨φV, φW, ⟨⟨N₁, N₂⟩, hN⟩⟩ ↦ by
    let CV := homEquivInternalComplements hV φV
    let CW := homEquivInternalComplements hW φW
    let φV' := (homEquivInternalComplements hV).symm CV
    let φW' := (homEquivInternalComplements hW).symm CW
    have hφV : φV' = φV := (homEquivInternalComplements hV).symm_apply_apply φV
    have hφW : φW' = φW := (homEquivInternalComplements hW).symm_apply_apply φW
    let eV₁ := complGraphEquiv hV φV' CV ((homEquivInternalComplements hV).apply_symm_apply CV)
    let eW₁ := complGraphEquiv hW φW' CW ((homEquivInternalComplements hW).apply_symm_apply CW)
    let eV₂ := complGraphEquiv hV φV CV rfl
    let eW₂ := complGraphEquiv hW φW CW rfl
    have heV : ∀ x : U₂, (eV₁ x : V) = (eV₂ x : V) := fun x ↦ by
      rw [complGraphEquiv_coe_apply, complGraphEquiv_coe_apply, hφV]
    have heW : ∀ y : W₂, (eW₁ y : W) = (eW₂ y : W) := fun y ↦ by
      rw [complGraphEquiv_coe_apply, complGraphEquiv_coe_apply, hφW]
    exact Prod.ext hφV (Prod.ext hφW (Subtype.ext (Prod.ext
      (arrowCongr_symm_arrowCongr_eq eV₁ eV₂ eW₁ eW₂ heV heW N₁)
      (arrowCongr_symm_arrowCongr_eq eW₁ eW₂ eV₁ eV₂ heW heV N₂))))
  right_inv := fun ⟨CV, CW, ⟨⟨N₁', N₂'⟩, hN'⟩⟩ ↦ by
    let φV := (homEquivInternalComplements hV).symm CV
    let φW := (homEquivInternalComplements hW).symm CW
    let CV' := homEquivInternalComplements hV φV
    let CW' := homEquivInternalComplements hW φW
    have hCV : CV' = CV := (homEquivInternalComplements hV).apply_symm_apply CV
    have hCW : CW' = CW := (homEquivInternalComplements hW).apply_symm_apply CW
    let eV₁ := complGraphEquiv hV φV CV' rfl
    let eW₁ := complGraphEquiv hW φW CW' rfl
    let eV₂ := complGraphEquiv hV φV CV hCV
    let eW₂ := complGraphEquiv hW φW CW hCW
    have heV : ∀ x : U₂, (eV₁ x : V) = (eV₂ x : V) := fun x ↦ by
      rw [complGraphEquiv_coe_apply, complGraphEquiv_coe_apply]
    have heW : ∀ y : W₂, (eW₁ y : W) = (eW₂ y : W) := fun y ↦ by
      rw [complGraphEquiv_coe_apply, complGraphEquiv_coe_apply]
    exact complNilpotentPair_sigma_ext hCV hCW
      (arrowCongr_arrowCongr_symm_coe_eq (congrArg Subtype.val hCV) (congrArg Subtype.val hCW)
        eV₁ eV₂ eW₁ eW₂ heV heW N₁')
      (arrowCongr_arrowCongr_symm_coe_eq (congrArg Subtype.val hCW) (congrArg Subtype.val hCV)
        eW₁ eW₂ eV₁ eV₂ heW heV N₂')

/-- **Step 4a of the Balanced Bijection**: given linear isomorphisms $S_1 : U_1 \simeq_K W_1$ and
$S_2 : W_1 \simeq_K U_1$, off-diagonal blocks $(A : U_2 \to W_1, B : W_2 \to U_1)$ and a nilpotent
pair $(N_1, N_2) \in \mathcal{N}(U_2, W_2)$ correspond via $(S_2 \circ A, S_1 \circ B)$ and
`homEquivInternalComplements` to complements $(C_V, C_W)$ of $(U_1, W_1)$ together with a
conjugated nilpotent pair in $\mathcal{N}(C_V, C_W)$. -/
noncomputable def complNilpotentPairEquiv {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K V} (hV : IsCompl U₁ U₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (S₁ : U₁ ≃ₗ[K] W₁) (S₂ : W₁ ≃ₗ[K] U₁) :
    ((U₂ →ₗ[K] W₁) × (W₂ →ₗ[K] U₁) × NilpotentPair K U₂ W₂) ≃
      Σ (CV : {C : Submodule K V // IsCompl U₁ C}) (CW : {C : Submodule K W // IsCompl W₁ C}),
        NilpotentPair K CV.1 CW.1 :=
  (Equiv.prodCongr (postCompLinearEquiv S₂)
    (Equiv.prodCongr (postCompLinearEquiv S₁) (Equiv.refl _))).trans
    (internalComplNilpotentPairEquiv hV hW)

private def sigmaEqualDimEquivPairFittingData (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    (Σ (UW : EqualDimSubspacePair K V W)
      (_S : (UW.1.1 ≃ₗ[K] UW.1.2) × (UW.1.2 ≃ₗ[K] UW.1.1))
      (CV : {C : Submodule K V // IsCompl UW.1.1 C})
      (CW : {C : Submodule K W // IsCompl UW.1.2 C}),
      NilpotentPair K CV.1 CW.1) ≃ PairFittingData K V W where
  toFun s :=
    ⟨⟨(s.1.1.1, s.2.2.1.1), s.2.2.1.2⟩,
      ⟨(s.1.1.2, s.2.2.2.1.1), s.2.2.2.1.2⟩,
      (s.2.1.1, s.2.1.2,
        ⟨s.2.2.2.2.1, (isNilpotentPair_def s.2.2.2.2.1.1 s.2.2.2.2.1.2).mp s.2.2.2.2.2⟩)⟩
  invFun d :=
    ⟨⟨(d.1.1.1, d.2.1.1.1), d.2.2.1.finrank_eq⟩,
      (d.2.2.1, d.2.2.2.1),
      ⟨d.1.1.2, d.1.2⟩,
      ⟨d.2.1.1.2, d.2.1.2⟩,
      ⟨d.2.2.2.2.1, (isNilpotentPair_def d.2.2.2.2.1.1 d.2.2.2.2.1.2).mpr d.2.2.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit two-space Leinster bijection parameterized by fixed subspace complement choices
`complV` on $V$ and `complW` on $W$. -/
noncomputable def balancedTripleEquivHomPairOfCompl {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (complV : ∀ U : Submodule K V, {U' : Submodule K V // IsCompl U U'})
    (complW : ∀ W₀ : Submodule K W, {W' : Submodule K W // IsCompl W₀ W'}) :
    BalancedTriple K V W ≃ ((V →ₗ[K] W) × (W →ₗ[K] V)) :=
  let fiberEquiv : ∀ UW : EqualDimSubspacePair K V W,
      BalancedSubspaceFiber UW.1.1 UW.1.2 ≃
        Σ (_S : (UW.1.1 ≃ₗ[K] UW.1.2) × (UW.1.2 ≃ₗ[K] UW.1.1))
          (CV : {C : Submodule K V // IsCompl UW.1.1 C})
          (CW : {C : Submodule K W // IsCompl UW.1.2 C}),
          NilpotentPair K CV.1 CW.1 := fun UW ↦
    ((balancedTripleStep2Equiv (complV UW.1.1).2 (complW UW.1.2).2).trans
      (Equiv.prodCongr (cyclicBalancedCoreEquivLinearEquivPair UW.2) (Equiv.refl _))).trans
      ((Equiv.sigmaEquivProd _ _).symm.trans
        (Equiv.sigmaCongrRight fun S ↦
          complNilpotentPairEquiv (complV UW.1.1).2 (complW UW.1.2).2 S.1 S.2))
  (balancedTripleStep1Equiv K V W).trans
    ((Equiv.sigmaCongrRight fiberEquiv).trans
      ((sigmaEqualDimEquivPairFittingData K V W).trans (pairFittingEquiv K V W).symm))

/-- **Two-Space Balanced Vector Bijection**: over any field $K$ and finite-dimensional $K$-vector
spaces $V$ and $W$, triples $(f, g, v)$ with $(f, g) \in \mathcal{N}(V, W)$ and $v \in V$ balanced
correspond bijectively to $\mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V)$. -/
noncomputable def balancedTripleEquivHomPair (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    BalancedTriple K V W ≃ ((V →ₗ[K] W) × (W →ₗ[K] V)) := by
  classical
  exact balancedTripleEquivHomPairOfCompl
    (fun U ↦ ⟨U.exists_isCompl.choose, U.exists_isCompl.choose_spec⟩)
    (fun W₀ ↦ ⟨W₀.exists_isCompl.choose, W₀.exists_isCompl.choose_spec⟩)

/-- `NilpotentPair`-uncurried formulation of `balancedTripleEquivHomPair`. -/
noncomputable def nilpotentPairBalancedEquivHomPair (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    {p : NilpotentPair K V W × V // IsBalanced p.1.1.1 p.1.1.2 p.2} ≃
      ((V →ₗ[K] W) × (W →ₗ[K] V)) :=
  (balancedTripleEquivNilpotentPairProd K V W).symm.trans (balancedTripleEquivHomPair K V W)

/-- Symmetric $W$-side two-space balanced vector bijection: triples $(f, g, w)$ with
$(f, g) \in \mathcal{N}(V, W)$ and $w \in W$ balanced for $(g, f)$ correspond bijectively to
$\mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V)$. -/
noncomputable def balancedTripleRightEquivHomPair (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    BalancedTripleRight K V W ≃ ((V →ₗ[K] W) × (W →ₗ[K] V)) :=
  (balancedTripleRightEquivSwap K V W).trans
    ((balancedTripleEquivHomPair K W V).trans (Equiv.prodComm _ _))

/-- `NilpotentPair`-uncurried formulation of `balancedTripleRightEquivHomPair`. -/
noncomputable def nilpotentPairBalancedRightEquivHomPair (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    {p : NilpotentPair K V W × W // IsBalanced p.1.1.2 p.1.1.1 p.2} ≃
      ((V →ₗ[K] W) × (W →ₗ[K] V)) :=
  (balancedTripleRightEquivNilpotentPairProd K V W).symm.trans
    (balancedTripleRightEquivHomPair K V W)

/-- Canonical bijection between $V$-balanced triples and $W$-balanced triples for finite-dimensional
spaces $V$ and $W$ over any field $K$. -/
noncomputable def balancedTripleEquivRight (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    BalancedTriple K V W ≃ BalancedTripleRight K V W :=
  (balancedTripleEquivHomPair K V W).trans (balancedTripleRightEquivHomPair K V W).symm

end Step4ComplementAndBijection

/-! ### Finite-Field Cardinalities and Equal Average of Balanced Vectors -/

section FiniteFieldAverages

private lemma natCard_linearMap_eq_pow_bb {K X Y : Type*} [Field K] [Fintype K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] :
    Nat.card (X →ₗ[K] Y) = Fintype.card K ^ (Module.finrank K X * Module.finrank K Y) := by
  let e : (X →ₗ[K] Y) ≃ₗ[K] Matrix (Fin (Module.finrank K Y)) (Fin (Module.finrank K X)) K :=
    LinearMap.toMatrix (Module.finBasis K X) (Module.finBasis K Y)
  let ec : Matrix (Fin (Module.finrank K Y)) (Fin (Module.finrank K X)) K ≃
      (Fin (Module.finrank K Y) × Fin (Module.finrank K X) → K) :=
    (Equiv.curry _ _ _).symm
  rw [Nat.card_congr (e.toEquiv.trans ec), Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_fin, Nat.card_fin, mul_comm]

private lemma natCard_hom_pair_eq_pow {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card ((V →ₗ[K] W) × (W →ₗ[K] V)) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) := by
  rw [Nat.card_prod, natCard_linearMap_eq_pow_bb, natCard_linearMap_eq_pow_bb, ← pow_add]
  exact congrArg (Fintype.card K ^ ·) (by ring)

/-- Over a finite field $K$, the number of nilpotent pairs in $\mathcal{N}(V, W)$ is strictly
positive. -/
theorem natCard_nilpotentPair_pos (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    0 < Nat.card (NilpotentPair K V W) := by
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
  have : Nonempty (NilpotentPair K V W) := nonempty_nilpotentPair K V W
  exact Nat.card_pos

/-- Over a finite field $K$, `Nat.card (NilpotentPair K V W) ≠ 0`. -/
theorem natCard_nilpotentPair_ne_zero (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (NilpotentPair K V W) ≠ 0 :=
  (natCard_nilpotentPair_pos K V W).ne'

/-- Over a finite field $K$ of cardinality $q = |K|$, there are exactly $q^{2 m n}$ balanced
triples $(f, g, v) \in \mathrm{BalancedTriple}(K, V, W)$, where $m = \dim_K V$ and
$n = \dim_K W$. -/
theorem natCard_balancedTriple_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (BalancedTriple K V W) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) := by
  rw [Nat.card_congr (balancedTripleEquivHomPair K V W), natCard_hom_pair_eq_pow]

/-- Over a finite field $K$ of cardinality $q = |K|$, there are exactly $q^{2 m n}$ right-balanced
triples $(f, g, w) \in \mathrm{BalancedTripleRight}(K, V, W)$. -/
theorem natCard_balancedTripleRight_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (BalancedTripleRight K V W) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) := by
  rw [Nat.card_congr (balancedTripleRightEquivHomPair K V W), natCard_hom_pair_eq_pow]

/-- For finite-dimensional spaces $V$ and $W$ over a field $K$, `Nat.card` of $V$-balanced triples
equals `Nat.card` of $W$-balanced triples. -/
theorem natCard_balancedTriple_eq_right (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (BalancedTriple K V W) = Nat.card (BalancedTripleRight K V W) :=
  Nat.card_congr (balancedTripleEquivRight K V W)

/-- Fiberwise sum decomposition of `Nat.card (BalancedTriple K V W)` over nilpotent pairs. -/
theorem natCard_balancedTriple_eq_finsum (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (BalancedTriple K V W) =
      ∑ᶠ p : NilpotentPair K V W, Nat.card {v : V // IsBalanced p.1.1 p.1.2 v} := by
  classical
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
  have : Finite V := Module.finite_of_finite K
  cases nonempty_fintype (NilpotentPair K V W)
  rw [finsum_eq_sum_of_fintype, Nat.card_congr (balancedTripleEquivSigma K V W), Nat.card_sigma]

/-- Fiberwise sum decomposition of `Nat.card (BalancedTripleRight K V W)` over nilpotent pairs. -/
theorem natCard_balancedTripleRight_eq_finsum (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (BalancedTripleRight K V W) =
      ∑ᶠ p : NilpotentPair K V W, Nat.card {w : W // IsBalanced p.1.2 p.1.1 w} := by
  classical
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
  have : Finite W := Module.finite_of_finite K
  cases nonempty_fintype (NilpotentPair K V W)
  rw [finsum_eq_sum_of_fintype, Nat.card_congr (balancedTripleRightEquivSigma K V W),
    Nat.card_sigma]

/-- Average number of balanced vectors in $V$ for a uniformly random nilpotent pair
$(f, g) \in \mathcal{N}(V, W)$. -/
noncomputable def avgBalancedVectorsLeft (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] : ℚ :=
  (∑ᶠ p : NilpotentPair K V W, (Nat.card {v : V // IsBalanced p.1.1 p.1.2 v} : ℚ)) /
    (Nat.card (NilpotentPair K V W) : ℚ)

/-- Average number of balanced vectors in $W$ for a uniformly random nilpotent pair
$(f, g) \in \mathcal{N}(V, W)$. -/
noncomputable def avgBalancedVectorsRight (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] : ℚ :=
  (∑ᶠ p : NilpotentPair K V W, (Nat.card {w : W // IsBalanced p.1.2 p.1.1 w} : ℚ)) /
    (Nat.card (NilpotentPair K V W) : ℚ)

/-- Definitional unfolding of `avgBalancedVectorsLeft`. -/
theorem avgBalancedVectorsLeft_def (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    avgBalancedVectorsLeft K V W =
      (∑ᶠ p : NilpotentPair K V W, (Nat.card {v : V // IsBalanced p.1.1 p.1.2 v} : ℚ)) /
        (Nat.card (NilpotentPair K V W) : ℚ) := by rfl

/-- Definitional unfolding of `avgBalancedVectorsRight`. -/
theorem avgBalancedVectorsRight_def (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    avgBalancedVectorsRight K V W =
      (∑ᶠ p : NilpotentPair K V W, (Nat.card {w : W // IsBalanced p.1.2 p.1.1 w} : ℚ)) /
        (Nat.card (NilpotentPair K V W) : ℚ) := by rfl

/-- Ratio characterization of `avgBalancedVectorsLeft` via `Nat.card (BalancedTriple K V W)`. -/
theorem avgBalancedVectorsLeft_eq_card_div (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    avgBalancedVectorsLeft K V W =
      (Nat.card (BalancedTriple K V W) : ℚ) / (Nat.card (NilpotentPair K V W) : ℚ) := by
  classical
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
  cases nonempty_fintype (NilpotentPair K V W)
  rw [avgBalancedVectorsLeft_def, natCard_balancedTriple_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Nat.cast_sum]

/-- Ratio characterization of `avgBalancedVectorsRight` via
`Nat.card (BalancedTripleRight K V W)`. -/
theorem avgBalancedVectorsRight_eq_card_div (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    avgBalancedVectorsRight K V W =
      (Nat.card (BalancedTripleRight K V W) : ℚ) / (Nat.card (NilpotentPair K V W) : ℚ) := by
  classical
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
  cases nonempty_fintype (NilpotentPair K V W)
  rw [avgBalancedVectorsRight_def, natCard_balancedTripleRight_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Nat.cast_sum]

/-- Explicit numerator formula $q^{2 m n} / |\mathcal{N}(V, W)|$ for `avgBalancedVectorsLeft`. -/
theorem avgBalancedVectorsLeft_eq_pow_div (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    avgBalancedVectorsLeft K V W =
      ((Fintype.card K : ℚ) ^ (2 * Module.finrank K V * Module.finrank K W)) /
        (Nat.card (NilpotentPair K V W) : ℚ) := by
  rw [avgBalancedVectorsLeft_eq_card_div, natCard_balancedTriple_eq, Nat.cast_pow]

/-- Symmetry identity `avgBalancedVectorsRight K V W = avgBalancedVectorsLeft K W V`. -/
theorem avgBalancedVectorsRight_eq_left_swap (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    avgBalancedVectorsRight K V W = avgBalancedVectorsLeft K W V := by
  rw [avgBalancedVectorsRight_eq_card_div, avgBalancedVectorsLeft_eq_card_div,
    Nat.card_congr (balancedTripleRightEquivSwap K V W),
    Nat.card_congr (nilpotentPairSwapEquiv K V W)]

/-- **Equal-Average Theorem for Balanced Vectors**: over any finite field $K$ and
finite-dimensional $K$-vector spaces $V$ and $W$, the average number of balanced vectors in $V$ for
a uniformly random nilpotent pair $(f, g) \in \mathcal{N}(V, W)$ equals the average number of
balanced vectors in $W$. -/
theorem avgBalancedVectors_eq (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    avgBalancedVectorsLeft K V W = avgBalancedVectorsRight K V W := by
  rw [avgBalancedVectorsLeft_eq_card_div, avgBalancedVectorsRight_eq_card_div,
    natCard_balancedTriple_eq_right]

/-! ### Non-Vacuity and Concrete Benchmark Verification ($m = 2, n = 1, q = 2$) -/

/-- Explicit positive-length balanced triple on $V = \mathbb{F}_2^2$, $W = \mathbb{F}_2^1$
witnessing a nonzero balanced vector of nilpotency length $1$. -/
def nontrivialBalancedTripleFinTwoFinOne :
    {t : BalancedTriple (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) //
      t.1.2.2 ≠ 0 ∧ nilpotencyLength (t.1.2.1.comp t.1.1) t.1.2.2 = 1} :=
  let f : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun v _ ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := 0
  let v : Fin 2 → ZMod 2 := Pi.single 0 1
  have hv0 : v ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v] using congrFun h (0 : Fin 2))
  have hfv0 : f v ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [f, v] using congrFun h (0 : Fin 1))
  have hnil : IsNilpotentPair f g := IsNilpotentPair.zero_right f
  have hlenV : nilpotencyLength (g.comp f) v = 1 := by
    rw [nilpotencyLength_eq_iff ((isNilpotentPair_def f g).mp hnil)]
    refine ⟨by simp [g], fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    simpa using hv0
  have hlenW : nilpotencyLength (f.comp g) (f v) = 1 := by
    rw [nilpotencyLength_eq_iff ((isNilpotentPair_def g f).mp (isNilpotentPair_comm.mp hnil))]
    refine ⟨by simp [g], fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    simpa using hfv0
  have hbal : IsBalanced f g v :=
    (isBalanced_iff_nilpotencyLength_eq hnil v).mpr (hlenV.trans hlenW.symm)
  ⟨⟨(f, g, v), ⟨hnil, hbal⟩⟩, ⟨hv0, hlenV⟩⟩

/-- On $V = \mathbb{F}_2^2$ and $W = \mathbb{F}_2^1$, there are $16$ balanced triples in $V$ and
$16$ right-balanced triples in $W$. -/
theorem natCard_balancedTriple_fin_two_fin_one_zmod_two :
    Nat.card (BalancedTriple (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2)) = 16 ∧
      Nat.card (BalancedTripleRight (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2)) = 16 := by
  rw [natCard_balancedTriple_eq, natCard_balancedTripleRight_eq, ZMod.card,
    Module.finrank_fin_fun, Module.finrank_fin_fun]
  exact ⟨rfl, rfl⟩

/-- On $V = \mathbb{F}_2^2$ and $W = \mathbb{F}_2^1$, there are exactly $10$ nilpotent pairs. -/
theorem natCard_nilpotentPair_fin_two_fin_one_zmod_two :
    Nat.card (NilpotentPair (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2)) = 10 := by
  rw [natCard_nilpotentPair_eq_sum_rankLinearMapCount]
  simp [ZMod.card, Finset.sum_range_succ, rankLinearMapCount_def, qBinom_succ_succ]

/-- Concrete evaluation on non-isomorphic spaces $V = \mathbb{F}_2^2$ ($m = 2$) and
$W = \mathbb{F}_2^1$ ($n = 1$): both $V$ and $W$ have average balanced-vector count $8 / 5$. -/
theorem avgBalancedVectors_fin_two_fin_one_zmod_two :
    avgBalancedVectorsLeft (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) = 8 / 5 ∧
      avgBalancedVectorsRight (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) = 8 / 5 := by
  have hL : avgBalancedVectorsLeft (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) = 8 / 5 := by
    rw [avgBalancedVectorsLeft_eq_card_div,
      natCard_balancedTriple_fin_two_fin_one_zmod_two.1,
      natCard_nilpotentPair_fin_two_fin_one_zmod_two]
    norm_num
  exact ⟨hL, (avgBalancedVectors_eq (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2)).symm.trans hL⟩

end FiniteFieldAverages

end Papers.arxiv_2512_03367
