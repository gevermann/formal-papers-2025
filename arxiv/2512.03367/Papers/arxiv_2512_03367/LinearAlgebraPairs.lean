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

public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import PaperLib.LinearAlgebra.Submodule.GraphComplement

import Mathlib.RingTheory.Artinian.Module
import TauCeti.LinearAlgebra.Submodule.Prod

/-!
# Linear Algebra of Pairs of Vector Spaces

This module formalizes Section 3.1 of `arXiv:2512.03367v1` under
standard Lean axioms:

- Canonical bijections between linear maps and complementary subspaces via graphs
  (`homEquivComplements`, `homEquivInternalComplements`).
- Bijectivity equivalence for reversed composites $g \circ f$ and $f \circ g$
  (`bijective_comp_iff_bijective_both`, `isUnit_comp_iff_bijective_both`,
  `linearEquivPairOfBijectiveComp`).
- Two-space Fitting decomposition and block-diagonal characterization equivalence
  (`fittingIsoSubspace`, `fittingNilSubspace`, `isCompl_fittingSubspaces`, `PairFittingData`,
  `pairFittingEquiv`).
- Bijections between ordered bases and linear isomorphisms (`basisEquivLinearEquivPi`,
  `basisFinrankEquivLinearEquivPi`, `basisPairEquivLinearEquivPair`,
  `basisFinPairEquivLinearEquivPair`).

## Main declarations

- `Papers.arxiv_2512_03367.homEquivComplements`,
  `Papers.arxiv_2512_03367.homEquivInternalComplements`
- `Papers.arxiv_2512_03367.bijective_comp_iff_bijective_both`,
  `Papers.arxiv_2512_03367.linearEquivPairOfBijectiveComp`
- `Papers.arxiv_2512_03367.fittingIsoSubspace`,
  `Papers.arxiv_2512_03367.fittingNilSubspace`,
  `Papers.arxiv_2512_03367.isCompl_fittingSubspaces`,
  `Papers.arxiv_2512_03367.PairFittingData`,
  `Papers.arxiv_2512_03367.pairFittingEquiv`
- `Papers.arxiv_2512_03367.basisEquivLinearEquivPi`,
  `Papers.arxiv_2512_03367.basisPairEquivLinearEquivPair`

## Source correspondence

Corresponds to Section 3.1 (`\label{subsection_lin_alg}`, lines 436--497) of
`arXiv:2512.03367v1` (`main.tex`):
- Lemma 3.1: `homEquivComplements`,
  `homEquivInternalComplements`.
- Lemma 3.2: `bijective_comp_iff_bijective_both`,
  `isUnit_comp_iff_bijective_both`, `linearEquivPairOfBijectiveComp`.
- Lemma 3.3: `fittingIsoSubspace`,
  `fittingNilSubspace`, `isCompl_fittingSubspaces`, `PairFittingData`, `pairFittingEquiv`.
- Lemma 3.4: `basisEquivLinearEquivPi`,
  `basisFinrankEquivLinearEquivPi`.
- Corollary 3.5: `basisPairEquivLinearEquivPair`,
  `basisFinPairEquivLinearEquivPair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

private lemma end_pow_succ_apply {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = T ((T ^ k) x) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma end_pow_succ'_apply {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = (T ^ k) (T x) := by
  rw [pow_succ, mul_apply_eq_comp]

private lemma end_pow_add_apply {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (a b : ℕ) (x : V) : (T ^ (a + b)) x = (T ^ a) ((T ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

/-! ### Complements and Graphs -/

section Complements

/-- Canonical bijection between $K$-linear maps $V \to W$ and submodules of $V \times W$
complementary to $0 \times W$ (`Submodule.snd K V W`), sending $h$ to `h.graph`. -/
noncomputable def homEquivComplements (K V W : Type*) [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :
    (V →ₗ[K] W) ≃ {C : Submodule K (V × W) // IsCompl C (Submodule.snd K V W)} :=
  Submodule.linearMapEquivIsComplSnd K V W

section
variable {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Definitional unfolding of `homEquivComplements`. -/
theorem homEquivComplements_def :
    homEquivComplements K V W = Submodule.linearMapEquivIsComplSnd K V W := by rfl

/-- The underlying submodule of `homEquivComplements K V W h` is `h.graph`. -/
@[simp, grind =]
theorem coe_homEquivComplements_apply (h : V →ₗ[K] W) :
    ((homEquivComplements K V W h :
      {C : Submodule K (V × W) // IsCompl C (Submodule.snd K V W)}) : Submodule K (V × W)) =
      h.graph :=
  Submodule.coe_linearMapEquivIsComplSnd_apply h

/-- Evaluating `(homEquivComplements K V W).symm` recovers `Submodule.linearMapOfIsComplSnd`. -/
@[simp, grind =]
theorem homEquivComplements_symm_apply
    (C : {C : Submodule K (V × W) // IsCompl C (Submodule.snd K V W)}) :
    (homEquivComplements K V W).symm C = C.1.linearMapOfIsComplSnd C.2 :=
  Submodule.linearMapEquivIsComplSnd_symm_apply C

/-- The graph of `(homEquivComplements K V W).symm C` equals `C.1`. -/
@[grind =]
theorem graph_homEquivComplements_symm
    (C : {C : Submodule K (V × W) // IsCompl C (Submodule.snd K V W)}) :
    ((homEquivComplements K V W).symm C).graph = C.1 := by
  rw [homEquivComplements_symm_apply]
  exact Submodule.graph_linearMapOfIsComplSnd C.2

/-- Given submodules $U, U' \le V$ and $\varphi : U' \to U$, the internal graph subspace
$\{(x : V) + (\varphi x : V) \mid x \in U'\} \le V$. -/
def internalGraphComplement (U U' : Submodule K V) (φ : U' →ₗ[K] U) : Submodule K V :=
  LinearMap.range (U'.subtype + U.subtype.comp φ)

/-- Definitional characterization of `internalGraphComplement`. -/
theorem internalGraphComplement_def (U U' : Submodule K V) (φ : U' →ₗ[K] U) :
    internalGraphComplement U U' φ = LinearMap.range (U'.subtype + U.subtype.comp φ) := by rfl

/-- Membership in `internalGraphComplement U U' φ`. -/
@[simp, grind =]
theorem mem_internalGraphComplement_iff {U U' : Submodule K V} {φ : U' →ₗ[K] U} {v : V} :
    v ∈ internalGraphComplement U U' φ ↔ ∃ x : U', (x : V) + (φ x : V) = v :=
  LinearMap.mem_range

private lemma map_prodEquivOfIsCompl_snd {U U' : Submodule K V} (hU : IsCompl U U') :
    (Submodule.snd K U' U).map (Submodule.prodEquivOfIsCompl U' U hU.symm : (U' × U) →ₗ[K] V) =
      U := by
  ext v
  simp only [Submodule.mem_map, Submodule.mem_snd_iff, Submodule.coe_prodEquivOfIsCompl,
    LinearMap.coprod_apply, Submodule.coe_subtype, Prod.exists]
  exact ⟨fun ⟨_, b, ha, hb⟩ ↦ by
    subst ha
    rw [ZeroMemClass.coe_zero, zero_add] at hb
    exact hb ▸ b.2,
    fun hv ↦ ⟨0, ⟨v, hv⟩, rfl, zero_add v⟩⟩

private lemma map_prodEquivOfIsCompl_graph {U U' : Submodule K V} (hU : IsCompl U U')
    (φ : U' →ₗ[K] U) :
    φ.graph.map (Submodule.prodEquivOfIsCompl U' U hU.symm : (U' × U) →ₗ[K] V) =
      internalGraphComplement U U' φ := by
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_graph_iff, Submodule.coe_prodEquivOfIsCompl,
    LinearMap.coprod_apply, Submodule.coe_subtype, Prod.exists, mem_internalGraphComplement_iff]
  exact ⟨fun ⟨x, _, hy, hv⟩ ↦ ⟨x, by subst hy; exact hv⟩, fun ⟨x, hv⟩ ↦ ⟨x, φ x, rfl, hv⟩⟩

/-- When $V = U \oplus U'$, `internalGraphComplement U U' φ` is complementary to $U$ in $V$. -/
theorem isCompl_internalGraphComplement {U U' : Submodule K V} (hU : IsCompl U U')
    (φ : U' →ₗ[K] U) :
    IsCompl U (internalGraphComplement U U' φ) := by
  let e : (U' × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U' U hU.symm
  let o : Submodule K (U' × U) ≃o Submodule K V := Submodule.orderIsoMapComap e
  have h1 : IsCompl (o φ.graph) (o (Submodule.snd K U' U)) :=
    (OrderIso.isCompl_iff (α := Submodule K (U' × U)) (β := Submodule K V) o).mp
      φ.isCompl_graph_snd
  have hL : o φ.graph = internalGraphComplement U U' φ := map_prodEquivOfIsCompl_graph hU φ
  have hR : o (Submodule.snd K U' U) = U := map_prodEquivOfIsCompl_snd hU
  rw [hL, hR] at h1
  exact h1.symm

/-- Canonical linear equivalence $U' \simeq_K \mathrm{internalGraphComplement}(U, U', \varphi)$
sending $x \mapsto x + \varphi(x)$ when $V = U \oplus U'$. -/
noncomputable def internalGraphLinearEquiv {U U' : Submodule K V} (hU : IsCompl U U')
    (φ : U' →ₗ[K] U) : U' ≃ₗ[K] internalGraphComplement U U' φ :=
  LinearEquiv.ofInjective (U'.subtype + U.subtype.comp φ) (by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_subtype, add_eq_zero_iff_eq_neg] at hx
    have hmem : (x : V) ∈ U ⊓ U' := ⟨hx ▸ neg_mem (φ x).2, x.2⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem)

/-- Coerced evaluation of `internalGraphLinearEquiv`. -/
@[simp, grind =]
theorem coe_internalGraphLinearEquiv_apply {U U' : Submodule K V} (hU : IsCompl U U')
    (φ : U' →ₗ[K] U) (x : U') :
    ((internalGraphLinearEquiv hU φ x : internalGraphComplement U U' φ) : V) =
      (x : V) + (φ x : V) := by rfl

/-- Given $V = U \oplus U'$, linear maps $U' \to U$ correspond bijectively to complements of $U$
in $V$. -/
noncomputable def homEquivInternalComplements {U U' : Submodule K V} (hU : IsCompl U U') :
    (U' →ₗ[K] U) ≃ {C : Submodule K V // IsCompl U C} :=
  let e : (U' × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl U' U hU.symm
  let o : Submodule K (U' × U) ≃o Submodule K V := Submodule.orderIsoMapComap e
  (Submodule.linearMapEquivIsComplSnd K U' U).trans
    { toFun := fun G ↦ ⟨o G.1, by
        have h : IsCompl (o G.1) (o (Submodule.snd K U' U)) :=
          (OrderIso.isCompl_iff (α := Submodule K (U' × U)) (β := Submodule K V) o).mp G.2
        have hsnd : o (Submodule.snd K U' U) = U := map_prodEquivOfIsCompl_snd hU
        rw [hsnd] at h
        exact h.symm⟩
      invFun := fun C ↦ ⟨o.symm C.1, by
        have hsnd : o (Submodule.snd K U' U) = U := map_prodEquivOfIsCompl_snd hU
        have h : IsCompl (o (o.symm C.1)) (o (Submodule.snd K U' U)) := by
          rw [o.apply_symm_apply, hsnd]
          exact C.2.symm
        exact (OrderIso.isCompl_iff (α := Submodule K (U' × U)) (β := Submodule K V) o).mpr h⟩
      left_inv := fun G ↦ Subtype.ext (o.symm_apply_apply G.1)
      right_inv := fun C ↦ Subtype.ext (o.apply_symm_apply C.1) }

/-- Underlying submodule of `homEquivInternalComplements hU φ`. -/
@[simp, grind =]
theorem coe_homEquivInternalComplements_apply {U U' : Submodule K V} (hU : IsCompl U U')
    (φ : U' →ₗ[K] U) :
    ((homEquivInternalComplements hU φ : {C : Submodule K V // IsCompl U C}) : Submodule K V) =
      internalGraphComplement U U' φ := by
  change (Submodule.orderIsoMapComap (Submodule.prodEquivOfIsCompl U' U hU.symm))
    ((Submodule.linearMapEquivIsComplSnd K U' U φ : Submodule K (U' × U))) =
      internalGraphComplement U U' φ
  rw [Submodule.coe_linearMapEquivIsComplSnd_apply]
  exact map_prodEquivOfIsCompl_graph hU φ

end

end Complements

/-! ### Bijective Composites -/

section BijectiveComposites

/-- For linear maps $f : V \to W$ and $g : W \to V$ over any semiring $K$, both composites
$g \circ f$ and $f \circ g$ are bijective if and only if both $f$ and $g$ are bijective. -/
theorem bijective_comp_iff_bijective_both {K V W : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    Function.Bijective (g.comp f) ∧ Function.Bijective (f.comp g) ↔
      Function.Bijective f ∧ Function.Bijective g :=
  ⟨fun ⟨hgf, hfg⟩ ↦ ⟨⟨Function.Injective.of_comp hgf.1, Function.Surjective.of_comp hfg.2⟩,
    ⟨Function.Injective.of_comp hfg.1, Function.Surjective.of_comp hgf.2⟩⟩,
    fun ⟨hf, hg⟩ ↦ ⟨hg.comp hf, hf.comp hg⟩⟩

/-- Unit formulation: $g \circ f \in \mathrm{End}_K(V)^\times$ and
$f \circ g \in \mathrm{End}_K(W)^\times$ iff both $f$ and $g$ are bijective. -/
theorem isUnit_comp_iff_bijective_both {K V W : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsUnit (g.comp f : Module.End K V) ∧ IsUnit (f.comp g : Module.End K W) ↔
      Function.Bijective f ∧ Function.Bijective g := by
  rw [Module.End.isUnit_iff, Module.End.isUnit_iff, bijective_comp_iff_bijective_both]

/-- Equivalence between pairs $(f, g)$ with bijective composites $g \circ f, f \circ g$ and pairs
of linear equivalences $(V \simeq_K W) \times (W \simeq_K V)$. -/
noncomputable def linearEquivPairOfBijectiveComp (K V W : Type*) [Semiring K] [AddCommMonoid V]
    [Module K V] [AddCommMonoid W] [Module K W] :
    {p : (V →ₗ[K] W) × (W →ₗ[K] V) //
      Function.Bijective (p.2.comp p.1) ∧ Function.Bijective (p.1.comp p.2)} ≃
      ((V ≃ₗ[K] W) × (W ≃ₗ[K] V)) where
  toFun p :=
    let h := (bijective_comp_iff_bijective_both p.1.1 p.1.2).mp p.2
    (LinearEquiv.ofBijective p.1.1 h.1, LinearEquiv.ofBijective p.1.2 h.2)
  invFun e :=
    ⟨(e.1.toLinearMap, e.2.toLinearMap),
      (bijective_comp_iff_bijective_both e.1.toLinearMap e.2.toLinearMap).mpr
        ⟨e.1.bijective, e.2.bijective⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

end BijectiveComposites

/-! ### Block Gluing and Two-Space Fitting Decomposition -/

section BlockGluingAndFitting

/-- Intertwining identity $f \circ (g \circ f)^k = (f \circ g)^k \circ f$ for all $k \in
\mathbb{N}$. -/
theorem comp_pow_comp {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) (k : ℕ) :
    f.comp ((g.comp f) ^ k) = ((f.comp g) ^ k).comp f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext v
    simpa [end_pow_succ'_apply] using LinearMap.congr_fun ih (g (f v))

/-- Shift factorization $(f \circ g)^{k+1} = f \circ (g \circ f)^k \circ g$. -/
theorem pow_succ_comp {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) (k : ℕ) :
    (f.comp g) ^ (k + 1) = f.comp (((g.comp f) ^ k).comp g) := by
  ext w
  simpa [end_pow_succ'_apply] using (LinearMap.congr_fun (comp_pow_comp f g k) (g w)).symm

/-- Nilpotency of $g \circ f$ is equivalent to nilpotency of $f \circ g$. -/
theorem isNilpotent_comp_comm {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsNilpotent (g.comp f) ↔ IsNilpotent (f.comp g) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [pow_succ_comp, hk, LinearMap.zero_comp, LinearMap.comp_zero]⟩,
    fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [pow_succ_comp g f, hk, LinearMap.zero_comp, LinearMap.comp_zero]⟩⟩

/-- Glues $f_1 : V_1 \to W_1$ and $f_2 : V_2 \to W_2$ into a block-diagonal linear map $V \to W$
along $V = V_1 \oplus V_2$ and $W = W_1 \oplus W_2$. -/
noncomputable def glueBlockDiag {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂) (f₁ : V₁ →ₗ[K] W₁) (f₂ : V₂ →ₗ[K] W₂) :
    V →ₗ[K] W :=
  (Submodule.prodEquivOfIsCompl W₁ W₂ hW).toLinearMap.comp
    ((f₁.prodMap f₂).comp (Submodule.prodEquivOfIsCompl V₁ V₂ hV).symm.toLinearMap)

/-- Evaluating `glueBlockDiag` on $V_1$ agrees with $f_1$. -/
@[simp, grind =]
theorem glueBlockDiag_apply_left {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂) (f₁ : V₁ →ₗ[K] W₁) (f₂ : V₂ →ₗ[K] W₂)
    (x : V₁) :
    glueBlockDiag hV hW f₁ f₂ (x : V) = (f₁ x : W) := by
  simp [glueBlockDiag]

/-- Evaluating `glueBlockDiag` on $V_2$ agrees with $f_2$. -/
@[simp, grind =]
theorem glueBlockDiag_apply_right {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂) (f₁ : V₁ →ₗ[K] W₁) (f₂ : V₂ →ₗ[K] W₂)
    (y : V₂) :
    glueBlockDiag hV hW f₁ f₂ (y : V) = (f₂ y : W) := by
  simp [glueBlockDiag]

private lemma linearMap_ext_of_isCompl {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {f f' : V →ₗ[K] W} (h₁ : ∀ x : V₁, f (x : V) = f' (x : V))
    (h₂ : ∀ y : V₂, f (y : V) = f' (y : V)) : f = f' := by
  ext v
  obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl V₁ V₂ hV).surjective v
  change f ((x : V) + (y : V)) = f' ((x : V) + (y : V))
  rw [map_add, map_add, h₁ x, h₂ y]

/-- Composing two compatible `glueBlockDiag` maps multiplies their diagonal blocks. -/
@[simp, grind =]
theorem glueBlockDiag_comp {K U V W : Type*} [Ring K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {W₁ W₂ : Submodule K W} (hW : IsCompl W₁ W₂)
    (g₁ : V₁ →ₗ[K] W₁) (g₂ : V₂ →ₗ[K] W₂) (f₁ : U₁ →ₗ[K] V₁) (f₂ : U₂ →ₗ[K] V₂) :
    (glueBlockDiag hV hW g₁ g₂).comp (glueBlockDiag hU hV f₁ f₂) =
      glueBlockDiag hU hW (g₁.comp f₁) (g₂.comp f₂) :=
  linearMap_ext_of_isCompl hU (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma glueBlockDiag_pow {K U : Type*} [Ring K] [AddCommGroup U] [Module K U]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂) (A : Module.End K U₁) (N : Module.End K U₂)
    (k : ℕ) :
    (glueBlockDiag hU hU A N) ^ k = glueBlockDiag hU hU (A ^ k) (N ^ k) := by
  induction k with
  | zero => exact linearMap_ext_of_isCompl hU (fun _ ↦ by simp) (fun _ ↦ by simp)
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp, ih, glueBlockDiag_comp, ← Module.End.mul_eq_comp,
      ← pow_succ, ← Module.End.mul_eq_comp, ← pow_succ]

private lemma linearEquiv_toLinearMap_pow {K X : Type*} [Ring K] [AddCommGroup X] [Module K X]
    (S : X ≃ₗ[K] X) (k : ℕ) : (S.toLinearMap : Module.End K X) ^ k = (S ^ k).toLinearMap := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ih]; rfl

private lemma iInf_range_pow_glueBlockDiag {K U : Type*} [Ring K] [AddCommGroup U] [Module K U]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂) (S : U₁ ≃ₗ[K] U₁) {N : Module.End K U₂}
    (hN : IsNilpotent N) :
    (⨅ k : ℕ, LinearMap.range ((glueBlockDiag hU hU S.toLinearMap N) ^ k)) = U₁ := by
  obtain ⟨m, hm⟩ := hN
  refine le_antisymm ((iInf_le _ m).trans ?_) (le_iInf fun k u hu ↦ ?_)
  · rintro _ ⟨u, rfl⟩
    rw [glueBlockDiag_pow, hm]
    obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl U₁ U₂ hU).surjective u
    change glueBlockDiag hU hU (S.toLinearMap ^ m) 0 ((x : U) + (y : U)) ∈ U₁
    rw [map_add, glueBlockDiag_apply_left, glueBlockDiag_apply_right, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, add_zero]
    exact ((S.toLinearMap ^ m) x).2
  · rw [glueBlockDiag_pow, linearEquiv_toLinearMap_pow]
    exact ⟨((S ^ k).symm ⟨u, hu⟩ : U), by simp⟩

private lemma iSup_ker_pow_glueBlockDiag {K U : Type*} [Ring K] [AddCommGroup U] [Module K U]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂) (S : U₁ ≃ₗ[K] U₁) {N : Module.End K U₂}
    (hN : IsNilpotent N) :
    (⨆ k : ℕ, LinearMap.ker ((glueBlockDiag hU hU S.toLinearMap N) ^ k)) = U₂ := by
  obtain ⟨m, hm⟩ := hN
  refine le_antisymm (iSup_le fun k u hu ↦ ?_) ?_
  · rw [LinearMap.mem_ker, glueBlockDiag_pow, linearEquiv_toLinearMap_pow] at hu
    obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl U₁ U₂ hU).surjective u
    change glueBlockDiag hU hU (S ^ k).toLinearMap (N ^ k) ((x : U) + (y : U)) = 0 at hu
    rw [map_add, glueBlockDiag_apply_left, glueBlockDiag_apply_right, add_eq_zero_iff_eq_neg] at hu
    have hmem : (((S ^ k) x : U₁) : U) ∈ U₁ ⊓ U₂ :=
      ⟨((S ^ k) x).2, hu ▸ neg_mem ((N ^ k) y).2⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
    have hx0 : x = 0 := (S ^ k).injective (Subtype.ext (by simpa using hmem))
    change (x : U) + (y : U) ∈ U₂
    rw [hx0, ZeroMemClass.coe_zero, zero_add]
    exact y.2
  · refine le_trans ?_ (le_iSup (fun k : ℕ ↦
      LinearMap.ker ((glueBlockDiag hU hU S.toLinearMap N) ^ k)) m)
    intro u hu
    rw [LinearMap.mem_ker, glueBlockDiag_pow, hm]
    simpa using glueBlockDiag_apply_right hU hU (S.toLinearMap ^ m) 0 ⟨u, hu⟩

/-- The Fitting isomorphism subspace $V_I = \bigcap_{i \ge 0} \mathrm{im}((g \circ f)^i)$ of $V$. -/
def fittingIsoSubspace {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) : Submodule K V :=
  ⨅ i : ℕ, LinearMap.range ((g.comp f) ^ i)

/-- The Fitting nilpotent subspace $V_N = \bigsqcup_{i \ge 0} \ker((g \circ f)^i)$ of $V$. -/
def fittingNilSubspace {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) : Submodule K V :=
  ⨆ i : ℕ, LinearMap.ker ((g.comp f) ^ i)

/-- Definitional unfolding of `fittingIsoSubspace`. -/
theorem fittingIsoSubspace_def {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingIsoSubspace f g = ⨅ i : ℕ, LinearMap.range ((g.comp f) ^ i) := by rfl

/-- Definitional unfolding of `fittingNilSubspace`. -/
theorem fittingNilSubspace_def {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingNilSubspace f g = ⨆ i : ℕ, LinearMap.ker ((g.comp f) ^ i) := by rfl

private lemma fittingIsoSubspace_eq_genEigenrange {K V W : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingIsoSubspace f g = Module.End.genEigenrange (g.comp f) 0 ⊤ := by
  rw [Module.End.genEigenrange_top]
  simp [fittingIsoSubspace]

private lemma fittingNilSubspace_eq_maxGenEigenspace {K V W : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingNilSubspace f g = Module.End.maxGenEigenspace (g.comp f) 0 := by
  rw [← Module.End.iSup_genEigenspace_eq]
  simp [fittingNilSubspace, Module.End.genEigenspace_nat]

/-- On a finite-dimensional vector space $V$ over a field $K$, $V = V_I \oplus V_N$. -/
theorem isCompl_fittingSubspaces {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsCompl (fittingIsoSubspace f g) (fittingNilSubspace f g) := by
  rw [fittingIsoSubspace_eq_genEigenrange, fittingNilSubspace_eq_maxGenEigenspace]
  exact (Module.End.isCompl_maxGenEigenspace_genEigenrange_top (g.comp f) 0).symm

/-- The map $f$ sends $V_I = \mathrm{fittingIsoSubspace}(f, g)$ into $W_I$. -/
theorem mapsTo_fittingIsoSubspace {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    {v : V} (hv : v ∈ fittingIsoSubspace f g) : f v ∈ fittingIsoSubspace g f := by
  rw [fittingIsoSubspace_def, Submodule.mem_iInf] at hv ⊢
  intro i
  obtain ⟨u, rfl⟩ := hv i
  exact ⟨f u, by simpa using LinearMap.congr_fun (comp_pow_comp f g i).symm u⟩

/-- The map $f$ sends $V_N = \mathrm{fittingNilSubspace}(f, g)$ into $W_N$. -/
theorem mapsTo_fittingNilSubspace {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    {v : V} (hv : v ∈ fittingNilSubspace f g) : f v ∈ fittingNilSubspace g f := by
  have hmap : (fittingNilSubspace f g).map f ≤ fittingNilSubspace g f := by
    rw [fittingNilSubspace_def, fittingNilSubspace_def, Submodule.map_iSup]
    refine iSup_le fun i ↦ le_trans ?_ (le_iSup (fun j : ℕ ↦ LinearMap.ker ((f.comp g) ^ j)) i)
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : ((g.comp f) ^ i) x = 0 := hx
    change ((f.comp g) ^ i) (f x) = 0
    have h := LinearMap.congr_fun (comp_pow_comp f g i) x
    simpa [hx0] using h.symm
  exact hmap (Submodule.mem_map_of_mem hv)

/-- Restriction of $f$ to the Fitting isomorphism subspaces $V_I \to W_I$. -/
def fittingIsoRestrict {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingIsoSubspace f g →ₗ[K] fittingIsoSubspace g f :=
  (f.comp (fittingIsoSubspace f g).subtype).codRestrict (fittingIsoSubspace g f) fun x ↦
    mapsTo_fittingIsoSubspace f g x.2

/-- Coerced evaluation of `fittingIsoRestrict`. -/
@[simp, grind =]
theorem coe_fittingIsoRestrict_apply {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (x : fittingIsoSubspace f g) :
    (fittingIsoRestrict f g x : W) = f (x : V) := by rfl

/-- Restriction of $f$ to the Fitting nilpotent subspaces $V_N \to W_N$. -/
def fittingNilRestrict {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingNilSubspace f g →ₗ[K] fittingNilSubspace g f :=
  (f.comp (fittingNilSubspace f g).subtype).codRestrict (fittingNilSubspace g f) fun x ↦
    mapsTo_fittingNilSubspace f g x.2

/-- Coerced evaluation of `fittingNilRestrict`. -/
@[simp, grind =]
theorem coe_fittingNilRestrict_apply {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (x : fittingNilSubspace f g) :
    (fittingNilRestrict f g x : W) = f (x : V) := by rfl

/-- On finite-dimensional $V$, $(g \circ f)|_{V_I}$ is bijective. -/
theorem bijective_comp_restrict_fittingIsoSubspace {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    Function.Bijective ((fittingIsoRestrict g f).comp (fittingIsoRestrict f g)) := by
  let T : Module.End K V := g.comp f
  have hbij := Module.End.bijective_restrict_sub_smul_genEigenrange_top T 0
  let e : fittingIsoSubspace f g ≃ₗ[K] T.genEigenrange 0 ⊤ :=
    LinearEquiv.ofEq _ _ (fittingIsoSubspace_eq_genEigenrange f g)
  have hcomp :
      e.symm ∘ (T - 0 • (1 : Module.End K V)).restrict (T.mapsTo_sub_smul_genEigenrange_top 0) ∘
        e = (fittingIsoRestrict g f).comp (fittingIsoRestrict f g) := by
    ext x
    simp [T, e]
  rw [← hcomp]
  exact e.symm.bijective.comp (hbij.comp e.bijective)

/-- For finite-dimensional $V$ and $W$, `fittingIsoRestrict f g` is bijective. -/
theorem bijective_fittingIsoRestrict {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    Function.Bijective (fittingIsoRestrict f g) :=
  ((bijective_comp_iff_bijective_both (fittingIsoRestrict f g) (fittingIsoRestrict g f)).mp
    ⟨bijective_comp_restrict_fittingIsoSubspace f g,
      bijective_comp_restrict_fittingIsoSubspace g f⟩).1

/-- Bundled linear equivalence $V_I \simeq_K W_I$ induced by $f$. -/
noncomputable def fittingIsoEquiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    fittingIsoSubspace f g ≃ₗ[K] fittingIsoSubspace g f :=
  LinearEquiv.ofBijective (fittingIsoRestrict f g) (bijective_fittingIsoRestrict f g)

/-- Coerced evaluation of `fittingIsoEquiv`. -/
@[simp, grind =]
theorem coe_fittingIsoEquiv_apply {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) (x : fittingIsoSubspace f g) :
    (fittingIsoEquiv f g x : W) = f (x : V) := by rfl

/-- The image of $V_I$ under $f$ equals $W_I$. -/
@[simp, grind =]
theorem map_fittingIsoSubspace_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    (fittingIsoSubspace f g).map f = fittingIsoSubspace g f := by
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mapsTo_fittingIsoSubspace f g hv
  · let x := (fittingIsoEquiv f g).symm ⟨w, hw⟩
    refine ⟨x.1, x.2, ?_⟩
    have hx := congrArg Subtype.val ((fittingIsoEquiv f g).apply_symm_apply ⟨w, hw⟩)
    exact (coe_fittingIsoEquiv_apply f g x).symm.trans hx

/-- On finite-dimensional $V$, $(g \circ f)|_{V_N}$ is nilpotent. -/
theorem isNilpotent_comp_restrict_fittingNilSubspace {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) :
    IsNilpotent ((fittingNilRestrict g f).comp (fittingNilRestrict f g)) := by
  let T : Module.End K V := g.comp f
  obtain ⟨n, -, -, hmax, -⟩ := T.exists_stable_genEigenspace_genEigenrange 0
  have hker : fittingNilSubspace f g = LinearMap.ker (T ^ n) := by
    rw [fittingNilSubspace_eq_maxGenEigenspace, show Module.End.maxGenEigenspace (g.comp f) 0 =
      T.maxGenEigenspace 0 from rfl, hmax, Module.End.genEigenspace_nat, zero_smul, sub_zero]
  refine ⟨n, ?_⟩
  ext ⟨x, hx⟩
  let A : Module.End K (fittingNilSubspace f g) :=
    (fittingNilRestrict g f).comp (fittingNilRestrict f g)
  have hpow : ∀ k : ℕ, ((A ^ k) ⟨x, hx⟩ : V) = (T ^ k) x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [end_pow_succ_apply, end_pow_succ_apply]
      change g (f ((A ^ k) ⟨x, hx⟩ : V)) = T ((T ^ k) x)
      rw [ih]
      rfl
  change ((A ^ n) ⟨x, hx⟩ : V) = 0
  rw [hpow]
  exact LinearMap.mem_ker.mp (hker ▸ hx)

/-- Single-space Fitting decomposition data on $U$: complementary subspaces $U = U_I \oplus U_N$
with a linear automorphism of $U_I$ and a nilpotent endomorphism of $U_N$. -/
abbrev EndFittingData (K U : Type*) [Field K] [AddCommGroup U] [Module K U] :=
  Σ (decomp : {P : Submodule K U × Submodule K U // IsCompl P.1 P.2}),
    (decomp.1.1 ≃ₗ[K] decomp.1.1) × {N : Module.End K decomp.1.2 // IsNilpotent N}

private lemma sigma1_ext {α : Type*} {β : α → Type*} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (ha : a₁ = a₂) (hb : ha ▸ b₁ = b₂) : (⟨a₁, b₁⟩ : Σ x, β x) = ⟨a₂, b₂⟩ := by
  subst ha; subst hb; rfl

private lemma transport_endFittingPayload {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {d₁ d₂ : {P : Submodule K U × Submodule K U // IsCompl P.1 P.2}} (hd : d₁ = d₂)
    (T : Module.End K U)
    (p₁ : (d₁.1.1 ≃ₗ[K] d₁.1.1) × {N : Module.End K d₁.1.2 // IsNilpotent N})
    (p₂ : (d₂.1.1 ≃ₗ[K] d₂.1.1) × {N : Module.End K d₂.1.2 // IsNilpotent N})
    (hS₁ : ∀ x : d₁.1.1, (p₁.1 x : U) = T (x : U))
    (hN₁ : ∀ y : d₁.1.2, (p₁.2.1 y : U) = T (y : U))
    (hS₂ : ∀ x : d₂.1.1, (p₂.1 x : U) = T (x : U))
    (hN₂ : ∀ y : d₂.1.2, (p₂.2.1 y : U) = T (y : U)) :
    hd ▸ p₁ = p₂ := by
  subst hd
  exact Prod.ext (LinearEquiv.ext fun x ↦ Subtype.ext ((hS₁ x).trans (hS₂ x).symm))
    (Subtype.ext (LinearMap.ext fun y ↦ Subtype.ext ((hN₁ y).trans (hN₂ y).symm)))

/-- Canonical Fitting decomposition bijection for endomorphisms of a finite-dimensional space
$U$. -/
noncomputable def endFittingEquiv (K U : Type*) [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] :
    Module.End K U ≃ EndFittingData K U where
  toFun T :=
    ⟨⟨(fittingIsoSubspace T (LinearMap.id : U →ₗ[K] U),
        fittingNilSubspace T (LinearMap.id : U →ₗ[K] U)),
      isCompl_fittingSubspaces T LinearMap.id⟩,
      ((fittingIsoEquiv T LinearMap.id).trans (fittingIsoEquiv LinearMap.id T),
        ⟨(fittingNilRestrict LinearMap.id T).comp (fittingNilRestrict T LinearMap.id),
          isNilpotent_comp_restrict_fittingNilSubspace T LinearMap.id⟩)⟩
  invFun d := glueBlockDiag d.1.2 d.1.2 d.2.1.toLinearMap d.2.2.1
  left_inv T :=
    linearMap_ext_of_isCompl (isCompl_fittingSubspaces T LinearMap.id) (fun _ ↦ by simp)
      (fun _ ↦ by simp)
  right_inv d := by
    rcases d with ⟨⟨⟨U₁, U₂⟩, hU⟩, ⟨S, ⟨N, hN⟩⟩⟩
    let T := glueBlockDiag hU hU S.toLinearMap N
    have hcomp : (LinearMap.id : U →ₗ[K] U).comp T = T := LinearMap.id_comp T
    have hIso : fittingIsoSubspace T LinearMap.id = U₁ := by
      rw [fittingIsoSubspace_def, hcomp]; exact iInf_range_pow_glueBlockDiag hU S hN
    have hNil : fittingNilSubspace T LinearMap.id = U₂ := by
      rw [fittingNilSubspace_def, hcomp]; exact iSup_ker_pow_glueBlockDiag hU S hN
    let d₁ : {P : Submodule K U × Submodule K U // IsCompl P.1 P.2} :=
      ⟨(fittingIsoSubspace T LinearMap.id, fittingNilSubspace T LinearMap.id),
        isCompl_fittingSubspaces T LinearMap.id⟩
    let d₂ : {P : Submodule K U × Submodule K U // IsCompl P.1 P.2} := ⟨(U₁, U₂), hU⟩
    have hd : d₁ = d₂ := Subtype.ext (Prod.ext hIso hNil)
    let p₁ : (d₁.1.1 ≃ₗ[K] d₁.1.1) × {N' : Module.End K d₁.1.2 // IsNilpotent N'} :=
      ((fittingIsoEquiv T LinearMap.id).trans (fittingIsoEquiv LinearMap.id T),
        ⟨(fittingNilRestrict LinearMap.id T).comp (fittingNilRestrict T LinearMap.id),
          isNilpotent_comp_restrict_fittingNilSubspace T LinearMap.id⟩)
    let p₂ : (d₂.1.1 ≃ₗ[K] d₂.1.1) × {N' : Module.End K d₂.1.2 // IsNilpotent N'} :=
      (S, ⟨N, hN⟩)
    exact sigma1_ext hd (transport_endFittingPayload hd T p₁ p₂
      (fun x ↦ by
        change ((fittingIsoEquiv LinearMap.id T (fittingIsoEquiv T LinearMap.id x) : U) = T x)
        rw [coe_fittingIsoEquiv_apply, coe_fittingIsoEquiv_apply]; rfl)
      (fun y ↦ by
        change ((fittingNilRestrict LinearMap.id T (fittingNilRestrict T LinearMap.id y) : U) =
          T y)
        rw [coe_fittingNilRestrict_apply, coe_fittingNilRestrict_apply]; rfl)
      (fun x ↦ (glueBlockDiag_apply_left hU hU S.toLinearMap N x).symm)
      (fun y ↦ (glueBlockDiag_apply_right hU hU S.toLinearMap N y).symm))

/-- Two-space Fitting decomposition data for pairs of linear maps between $V$ and $W$: internal
direct-sum decompositions $V = V_I \oplus V_N$ and $W = W_I \oplus W_N$, linear isomorphisms
$S_1 : V_I \simeq_K W_I$ and $S_2 : W_I \simeq_K V_I$, and a nilpotent restricted pair
$(B_1 : V_N \to W_N, B_2 : W_N \to V_N)$ satisfying `IsNilpotent (B₂.comp B₁)`. -/
abbrev PairFittingData (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :=
  Σ (decompV : {P : Submodule K V × Submodule K V // IsCompl P.1 P.2})
    (decompW : {Q : Submodule K W × Submodule K W // IsCompl Q.1 Q.2}),
    (decompV.1.1 ≃ₗ[K] decompW.1.1) × (decompW.1.1 ≃ₗ[K] decompV.1.1) ×
    {B : (decompV.1.2 →ₗ[K] decompW.1.2) × (decompW.1.2 →ₗ[K] decompV.1.2) //
      IsNilpotent (B.2.comp B.1)}

private lemma sigma2_ext {α β : Type*} {γ : α → β → Type*}
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ : γ a₁ b₁} {c₂ : γ a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : ha ▸ hb ▸ c₁ = c₂) :
    (⟨a₁, b₁, c₁⟩ : Σ x y, γ x y) = ⟨a₂, b₂, c₂⟩ := by
  subst ha; subst hb; subst hc; rfl

private lemma transport_pairFittingPayload {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {dV₁ dV₂ : {P : Submodule K V × Submodule K V // IsCompl P.1 P.2}}
    {dW₁ dW₂ : {Q : Submodule K W × Submodule K W // IsCompl Q.1 Q.2}}
    (hdV : dV₁ = dV₂) (hdW : dW₁ = dW₂) (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (p₁ : (dV₁.1.1 ≃ₗ[K] dW₁.1.1) × (dW₁.1.1 ≃ₗ[K] dV₁.1.1) ×
      {B : (dV₁.1.2 →ₗ[K] dW₁.1.2) × (dW₁.1.2 →ₗ[K] dV₁.1.2) // IsNilpotent (B.2.comp B.1)})
    (p₂ : (dV₂.1.1 ≃ₗ[K] dW₂.1.1) × (dW₂.1.1 ≃ₗ[K] dV₂.1.1) ×
      {B : (dV₂.1.2 →ₗ[K] dW₂.1.2) × (dW₂.1.2 →ₗ[K] dV₂.1.2) // IsNilpotent (B.2.comp B.1)})
    (hS1₁ : ∀ x : dV₁.1.1, (p₁.1 x : W) = f (x : V))
    (hS2₁ : ∀ y : dW₁.1.1, (p₁.2.1 y : V) = g (y : W))
    (hB1₁ : ∀ x : dV₁.1.2, (p₁.2.2.1.1 x : W) = f (x : V))
    (hB2₁ : ∀ y : dW₁.1.2, (p₁.2.2.1.2 y : V) = g (y : W))
    (hS1₂ : ∀ x : dV₂.1.1, (p₂.1 x : W) = f (x : V))
    (hS2₂ : ∀ y : dW₂.1.1, (p₂.2.1 y : V) = g (y : W))
    (hB1₂ : ∀ x : dV₂.1.2, (p₂.2.2.1.1 x : W) = f (x : V))
    (hB2₂ : ∀ y : dW₂.1.2, (p₂.2.2.1.2 y : V) = g (y : W)) :
    hdV ▸ hdW ▸ p₁ = p₂ := by
  subst hdV; subst hdW
  exact Prod.ext (LinearEquiv.ext fun x ↦ Subtype.ext ((hS1₁ x).trans (hS1₂ x).symm))
    (Prod.ext (LinearEquiv.ext fun y ↦ Subtype.ext ((hS2₁ y).trans (hS2₂ y).symm))
      (Subtype.ext (Prod.ext (LinearMap.ext fun x ↦ Subtype.ext ((hB1₁ x).trans (hB1₂ x).symm))
        (LinearMap.ext fun y ↦ Subtype.ext ((hB2₁ y).trans (hB2₂ y).symm)))))

/-- Canonical Fitting characterization bijection between pairs of linear maps
$(f, g) \in \mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V)$ and `PairFittingData K V W`. -/
noncomputable def pairFittingEquiv (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    ((V →ₗ[K] W) × (W →ₗ[K] V)) ≃ PairFittingData K V W where
  toFun p :=
    ⟨⟨(fittingIsoSubspace p.1 p.2, fittingNilSubspace p.1 p.2),
        isCompl_fittingSubspaces p.1 p.2⟩,
      ⟨(fittingIsoSubspace p.2 p.1, fittingNilSubspace p.2 p.1),
        isCompl_fittingSubspaces p.2 p.1⟩,
      (fittingIsoEquiv p.1 p.2, fittingIsoEquiv p.2 p.1,
        ⟨(fittingNilRestrict p.1 p.2, fittingNilRestrict p.2 p.1),
          isNilpotent_comp_restrict_fittingNilSubspace p.1 p.2⟩)⟩
  invFun d :=
    (glueBlockDiag d.1.2 d.2.1.2 d.2.2.1.toLinearMap d.2.2.2.2.1.1,
      glueBlockDiag d.2.1.2 d.1.2 d.2.2.2.1.toLinearMap d.2.2.2.2.1.2)
  left_inv p :=
    Prod.ext
      (linearMap_ext_of_isCompl (isCompl_fittingSubspaces p.1 p.2) (fun _ ↦ by simp)
        (fun _ ↦ by simp))
      (linearMap_ext_of_isCompl (isCompl_fittingSubspaces p.2 p.1) (fun _ ↦ by simp)
        (fun _ ↦ by simp))
  right_inv d := by
    rcases d with ⟨⟨⟨V_I, V_N⟩, hV⟩, ⟨⟨W_I, W_N⟩, hW⟩, ⟨S₁, S₂, ⟨⟨B₁, B₂⟩, hB⟩⟩⟩
    let f := glueBlockDiag hV hW S₁.toLinearMap B₁
    let g := glueBlockDiag hW hV S₂.toLinearMap B₂
    have hgf : g.comp f = glueBlockDiag hV hV (S₁.trans S₂).toLinearMap (B₂.comp B₁) :=
      glueBlockDiag_comp hV hW hV S₂.toLinearMap B₂ S₁.toLinearMap B₁
    have hfg : f.comp g = glueBlockDiag hW hW (S₂.trans S₁).toLinearMap (B₁.comp B₂) :=
      glueBlockDiag_comp hW hV hW S₁.toLinearMap B₁ S₂.toLinearMap B₂
    have hB' : IsNilpotent (B₁.comp B₂) := (isNilpotent_comp_comm B₁ B₂).mp hB
    have hVI : fittingIsoSubspace f g = V_I := by
      rw [fittingIsoSubspace_def, hgf]; exact iInf_range_pow_glueBlockDiag hV (S₁.trans S₂) hB
    have hVN : fittingNilSubspace f g = V_N := by
      rw [fittingNilSubspace_def, hgf]; exact iSup_ker_pow_glueBlockDiag hV (S₁.trans S₂) hB
    have hWI : fittingIsoSubspace g f = W_I := by
      rw [fittingIsoSubspace_def, hfg]; exact iInf_range_pow_glueBlockDiag hW (S₂.trans S₁) hB'
    have hWN : fittingNilSubspace g f = W_N := by
      rw [fittingNilSubspace_def, hfg]; exact iSup_ker_pow_glueBlockDiag hW (S₂.trans S₁) hB'
    let dV₁ : {P : Submodule K V × Submodule K V // IsCompl P.1 P.2} :=
      ⟨(fittingIsoSubspace f g, fittingNilSubspace f g), isCompl_fittingSubspaces f g⟩
    let dW₁ : {Q : Submodule K W × Submodule K W // IsCompl Q.1 Q.2} :=
      ⟨(fittingIsoSubspace g f, fittingNilSubspace g f), isCompl_fittingSubspaces g f⟩
    let dV₂ : {P : Submodule K V × Submodule K V // IsCompl P.1 P.2} := ⟨(V_I, V_N), hV⟩
    let dW₂ : {Q : Submodule K W × Submodule K W // IsCompl Q.1 Q.2} := ⟨(W_I, W_N), hW⟩
    have hdV : dV₁ = dV₂ := Subtype.ext (Prod.ext hVI hVN)
    have hdW : dW₁ = dW₂ := Subtype.ext (Prod.ext hWI hWN)
    let p₁ : (dV₁.1.1 ≃ₗ[K] dW₁.1.1) × (dW₁.1.1 ≃ₗ[K] dV₁.1.1) ×
        {B : (dV₁.1.2 →ₗ[K] dW₁.1.2) × (dW₁.1.2 →ₗ[K] dV₁.1.2) // IsNilpotent (B.2.comp B.1)} :=
      (fittingIsoEquiv f g, fittingIsoEquiv g f,
        ⟨(fittingNilRestrict f g, fittingNilRestrict g f),
          isNilpotent_comp_restrict_fittingNilSubspace f g⟩)
    let p₂ : (dV₂.1.1 ≃ₗ[K] dW₂.1.1) × (dW₂.1.1 ≃ₗ[K] dV₂.1.1) ×
        {B : (dV₂.1.2 →ₗ[K] dW₂.1.2) × (dW₂.1.2 →ₗ[K] dV₂.1.2) // IsNilpotent (B.2.comp B.1)} :=
      (S₁, S₂, ⟨(B₁, B₂), hB⟩)
    have hp := transport_pairFittingPayload hdV hdW f g p₁ p₂
      (fun x ↦ coe_fittingIsoEquiv_apply f g x) (fun y ↦ coe_fittingIsoEquiv_apply g f y)
      (fun x ↦ coe_fittingNilRestrict_apply f g x) (fun y ↦ coe_fittingNilRestrict_apply g f y)
      (fun x ↦ (glueBlockDiag_apply_left hV hW S₁.toLinearMap B₁ x).symm)
      (fun y ↦ (glueBlockDiag_apply_left hW hV S₂.toLinearMap B₂ y).symm)
      (fun x ↦ (glueBlockDiag_apply_right hV hW S₁.toLinearMap B₁ x).symm)
      (fun y ↦ (glueBlockDiag_apply_right hW hV S₂.toLinearMap B₂ y).symm)
    exact sigma2_ext (γ := fun dV dW ↦
      (dV.1.1 ≃ₗ[K] dW.1.1) × (dW.1.1 ≃ₗ[K] dV.1.1) ×
        {B : (dV.1.2 →ₗ[K] dW.1.2) × (dW.1.2 →ₗ[K] dV.1.2) // IsNilpotent (B.2.comp B.1)})
      hdV hdW hp

/-- Explicit evaluation of `(pairFittingEquiv K V W).symm` via `glueBlockDiag`. -/
theorem pairFittingEquiv_symm_apply {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (d : PairFittingData K V W) :
    (pairFittingEquiv K V W).symm d =
      (glueBlockDiag d.1.2 d.2.1.2 d.2.2.1.toLinearMap d.2.2.2.2.1.1,
        glueBlockDiag d.2.1.2 d.1.2 d.2.2.2.1.toLinearMap d.2.2.2.2.1.2) := by rfl

end BlockGluingAndFitting

/-! ### Ordered Bases and Linear Isomorphisms -/

section OrderedBases

/-- Natural bijection between ordered bases of $X$ indexed by $\mathrm{Fin}\,\ell$ and linear
isomorphisms $X \simeq_K K^\ell$. -/
noncomputable def basisEquivLinearEquivPi (K X : Type*) [Field K] [AddCommGroup X] [Module K X]
    (ℓ : ℕ) : Module.Basis (Fin ℓ) K X ≃ (X ≃ₗ[K] (Fin ℓ → K)) where
  toFun b := b.equivFun
  invFun e := (Pi.basisFun K (Fin ℓ)).map e.symm
  left_inv b := by
    ext i
    apply b.equivFun.injective
    ext j
    simp [Pi.basisFun_apply]
  right_inv e := by
    ext x i
    simp

/-- Applying `basisEquivLinearEquivPi` to `b` yields `b.equivFun`. -/
@[simp, grind =]
theorem basisEquivLinearEquivPi_apply {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) K X) :
    basisEquivLinearEquivPi K X ℓ b = b.equivFun := by rfl

/-- Applying `(basisEquivLinearEquivPi K X ℓ).symm` pulls back `Pi.basisFun`. -/
@[simp, grind =]
theorem basisEquivLinearEquivPi_symm_apply {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {ℓ : ℕ} (e : X ≃ₗ[K] (Fin ℓ → K)) :
    (basisEquivLinearEquivPi K X ℓ).symm e = (Pi.basisFun K (Fin ℓ)).map e.symm := by rfl

/-- Specialization of `basisEquivLinearEquivPi` to $\ell = \dim_K X$. -/
noncomputable def basisFinrankEquivLinearEquivPi (K X : Type*) [Field K] [AddCommGroup X]
    [Module K X] :
    Module.Basis (Fin (Module.finrank K X)) K X ≃
      (X ≃ₗ[K] (Fin (Module.finrank K X) → K)) :=
  basisEquivLinearEquivPi K X (Module.finrank K X)

/-- Bijection between pairs of ordered bases of finite-dimensional spaces $V, W$ of equal
dimension and pairs of linear isomorphisms $(V \simeq_K W) \times (W \simeq_K V)$. -/
noncomputable def basisPairEquivLinearEquivPair {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hdim : Module.finrank K V = Module.finrank K W) :
    (Module.Basis (Fin (Module.finrank K V)) K V × Module.Basis (Fin (Module.finrank K W)) K W) ≃
      ((V ≃ₗ[K] W) × (W ≃ₗ[K] V)) :=
  let eV := Module.finBasis K V
  let eW := Module.finBasis K W
  { toFun := fun b ↦
      (eV.equiv b.2 (finCongr hdim), eW.equiv b.1 (finCongr hdim.symm))
    invFun := fun S ↦
      ((eW.reindex (finCongr hdim.symm)).map S.2, (eV.reindex (finCongr hdim)).map S.1)
    left_inv := fun b ↦ by
      ext i <;> simp [eV, eW]
    right_inv := fun S ↦
      Prod.ext (LinearEquiv.toLinearMap_injective (eV.ext fun i ↦ by simp [eV]))
        (LinearEquiv.toLinearMap_injective (eW.ext fun j ↦ by simp [eW])) }

/-- Indexed-by-$\ell$ formulation of `basisPairEquivLinearEquivPair` when $\dim_K V = \ell$ and
$\dim_K W = \ell$. -/
noncomputable def basisFinPairEquivLinearEquivPair {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ℓ : ℕ} (hV : Module.finrank K V = ℓ) (hW : Module.finrank K W = ℓ) :
    (Module.Basis (Fin ℓ) K V × Module.Basis (Fin ℓ) K W) ≃ ((V ≃ₗ[K] W) × (W ≃ₗ[K] V)) :=
  let rV : Module.Basis (Fin ℓ) K V ≃ Module.Basis (Fin (Module.finrank K V)) K V :=
    { toFun := fun b ↦ b.reindex (finCongr hV.symm)
      invFun := fun b ↦ b.reindex (finCongr hV)
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; simp }
  let rW : Module.Basis (Fin ℓ) K W ≃ Module.Basis (Fin (Module.finrank K W)) K W :=
    { toFun := fun b ↦ b.reindex (finCongr hW.symm)
      invFun := fun b ↦ b.reindex (finCongr hW)
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun b ↦ by ext i; simp }
  (Equiv.prodCongr rV rW).trans (basisPairEquivLinearEquivPair (hV.trans hW.symm))

end OrderedBases

end Papers.arxiv_2512_03367
