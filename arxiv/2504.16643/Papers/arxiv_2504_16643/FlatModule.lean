module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2504_16643.TensorProduct

/-!
# Flat Multiple Rota–Baxter Modules and Self-Tensor Compatibility

This module formalizes short exact sequences of multiple Rota–Baxter modules, right exactness of
the multiple Rota–Baxter tensor product, flat right and left multiple Rota–Baxter modules, and the
counterexample and sharp repairs for the self-tensor isomorphism $M \otimes_{(R, P_\Omega)} R
\simeq M$ under standard Lean axioms over a commutative unital base ring $k$ and arbitrary (not
necessarily commutative) unital associative $k$-algebras $R$.

## Main declarations

- `IsShortExactLeftMRB`, `IsShortExactRightMRB`, `IsShortExactAddGroup`,
  `MRBTensor.map_id_left_surjective`, `MRBTensor.map_id_left_exact`,
  `MRBTensor.map_id_right_surjective`, `MRBTensor.map_id_right_exact`: short exact sequences and
  right exactness of $M \otimes_{(R, P_\Omega)} -$ and $- \otimes_{(R, P_\Omega)} N$.
- `IsFlatRightMRBModule`, `isFlatRightMRBModule_iff_preserves_injective`,
  `IsFlatLeftMRBModule`, `isFlatLeftMRBModule_iff_preserves_injective`,
  `RightMRBEquiv.isFlatRightMRBModule_iff`, `LeftMRBEquiv.isFlatLeftMRBModule_iff`: flat right and
  left $(R, P_\Omega)$-modules, monomorphism preservation characterizations, and isomorphism
  invariance.
- `errataFlatModOp`, `isMultipleRotaBaxterAlgebra_errataZero`, `isMRBBimodule_errataZero`,
  `isRightMRBModule_errataFlatMod`, `errataFlatTensorEquiv`, `isFlatRightMRBModule_errataFlatMod`,
  `not_nonempty_equiv_errataFlatTensorSelf`, `not_nonempty_addEquiv_errataFlatTensorSelf`,
  `not_nonempty_rightLinearEquiv_errataFlatTensorSelf`, `mrbTensorOperatorRingRightLinearEquiv`,
  `exists_addMonoidHom_tmul_eq_smul_iff`, `mrbTensorSelfRightAddEquiv`,
  `mrbTensorSelfRightLinearEquiv`: counterexample to the unguarded self-tensor isomorphism
  $M \otimes_{(R, P_\Omega)} R \simeq M$ together with the operator-ring right-unit $R$-module
  isomorphism $M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle \simeq_R M$ and
  the exact operator-compatibility criterion for $M \otimes_{(R, P_\Omega)} R \simeq M$.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 4.2, lines 1520–1563):
  - Right exactness & Definition 4.6 (lines 1521–1540): `MRBTensor.map_id_left_exact`,
    `MRBTensor.map_id_left_surjective`, `IsFlatRightMRBModule`,
    `isFlatRightMRBModule_iff_preserves_injective`, `IsFlatLeftMRBModule`,
    `isFlatLeftMRBModule_iff_preserves_injective`.
  - Theorem 4.7 (`\label{J}`, lines 1542–1563): `errataFlatModOp`,
    `isFlatRightMRBModule_errataFlatMod`, `not_nonempty_rightLinearEquiv_errataFlatTensorSelf`,
    `mrbTensorOperatorRingRightLinearEquiv`, `exists_addMonoidHom_tmul_eq_smul_iff`,
    `mrbTensorSelfRightAddEquiv`, `mrbTensorSelfRightLinearEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16643

/-! ### Short exact sequences, right exactness, and flat multiple Rota–Baxter modules -/

section ShortExactAndFlat

section ShortExactDefs

variable {k Ω R : Type*} [CommRing k] [Ring R]

/-- A pair of composable left $\Omega$-operated $R$-module homomorphisms
$S \xrightarrow{f} N \xrightarrow{g} T$ forms a short exact sequence if $f$ is injective, $g$ is
surjective, and $(f, g)$ is exact at $N$. -/
def IsShortExactLeftMRB {S N T : Type*}
    [AddCommGroup S] [Module k S] [Module R S]
    [AddCommGroup N] [Module k N] [Module R N]
    [AddCommGroup T] [Module k T] [Module R T]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (f : LeftMRBHom R sOp nOp) (g : LeftMRBHom R nOp tOp) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

lemma isShortExactLeftMRB_def {S N T : Type*}
    [AddCommGroup S] [Module k S] [Module R S]
    [AddCommGroup N] [Module k N] [Module R N]
    [AddCommGroup T] [Module k T] [Module R T]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (f : LeftMRBHom R sOp nOp) (g : LeftMRBHom R nOp tOp) :
    IsShortExactLeftMRB f g =
      (Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g) := rfl

@[simp, grind =]
lemma isShortExactLeftMRB_iff {S N T : Type*}
    [AddCommGroup S] [Module k S] [Module R S]
    [AddCommGroup N] [Module k N] [Module R N]
    [AddCommGroup T] [Module k T] [Module R T]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (f : LeftMRBHom R sOp nOp) (g : LeftMRBHom R nOp tOp) :
    IsShortExactLeftMRB f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := Iff.rfl

/-- A pair of composable right $\Omega$-operated $R$-module homomorphisms
$S \xrightarrow{f} N \xrightarrow{g} T$ forms a short exact sequence if $f$ is injective, $g$ is
surjective, and $(f, g)$ is exact at $N$. -/
def IsShortExactRightMRB {S N T : Type*}
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (f : RightMRBHom R sOp nOp) (g : RightMRBHom R nOp tOp) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

lemma isShortExactRightMRB_def {S N T : Type*}
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (f : RightMRBHom R sOp nOp) (g : RightMRBHom R nOp tOp) :
    IsShortExactRightMRB f g =
      (Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g) := rfl

@[simp, grind =]
lemma isShortExactRightMRB_iff {S N T : Type*}
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (f : RightMRBHom R sOp nOp) (g : RightMRBHom R nOp tOp) :
    IsShortExactRightMRB f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := Iff.rfl

/-- A pair of composable additive abelian group homomorphisms
$A \xrightarrow{\varphi} B \xrightarrow{\psi} C$ forms a short exact sequence if $\varphi$ is
injective, $\psi$ is surjective, and $(\varphi, \psi)$ is exact at $B$. -/
def IsShortExactAddGroup {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) (ψ : B →+ C) : Prop :=
  Function.Injective φ ∧ Function.Surjective ψ ∧ Function.Exact φ ψ

lemma isShortExactAddGroup_def {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) (ψ : B →+ C) :
    IsShortExactAddGroup φ ψ =
      (Function.Injective φ ∧ Function.Surjective ψ ∧ Function.Exact φ ψ) := rfl

@[simp, grind =]
lemma isShortExactAddGroup_iff {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (φ : A →+ B) (ψ : B →+ C) :
    IsShortExactAddGroup φ ψ ↔
      Function.Injective φ ∧ Function.Surjective ψ ∧ Function.Exact φ ψ := Iff.rfl

end ShortExactDefs

namespace MRBTensor

variable {k Ω R : Type*} [CommRing k] [Ring R]

/-- Tensoring on the left with $(M, m_{\mathrm{op}})$ preserves surjectivity of left
$\Omega$-operated $R$-module homomorphisms. -/
theorem map_id_left_surjective {M N T : Type*}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module R N]
    [AddCommGroup T] [Module k T] [Module R T]
    (mOp : Ω → M →ₗ[k] M) {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    {g : LeftMRBHom R nOp tOp} (hg : Function.Surjective g) :
    Function.Surjective (MRBTensor.map (RightMRBHom.id R mOp) g) := by
  intro z
  induction z using MRBTensor.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul m t =>
    obtain ⟨n, rfl⟩ := hg t
    exact ⟨tmul R mOp nOp m n, map_tmul _ _ m n⟩
  | add _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ u v⟩

/-- Right exactness at the middle term for $M \otimes_{(R, P_\Omega)} -$: if
$S \xrightarrow{f} N \xrightarrow{g} T$ is exact with $g$ surjective, then
$(\mathrm{id}_M \otimes f, \mathrm{id}_M \otimes g)$ is exact. -/
theorem map_id_left_exact {M S N T : Type*}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    [AddCommGroup S] [Module k S] [Module R S]
    [AddCommGroup N] [Module k N] [Module R N]
    [AddCommGroup T] [Module k T] [Module R T]
    (mOp : Ω → M →ₗ[k] M) {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    {f : LeftMRBHom R sOp nOp} {g : LeftMRBHom R nOp tOp}
    (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Exact (MRBTensor.map (RightMRBHom.id R mOp) f)
      (MRBTensor.map (RightMRBHom.id R mOp) g) := by
  let F := MRBTensor.map (RightMRBHom.id R mOp) f
  let G := MRBTensor.map (RightMRBHom.id R mOp) g
  let π := QuotientAddGroup.mk' F.range
  have hπ_eq : ∀ (m : M) {n₁ n₂ : N}, g n₁ = g n₂ →
      π (tmul R mOp nOp m n₁) = π (tmul R mOp nOp m n₂) := by
    intro m n₁ n₂ hgn
    have hker : g (n₁ - n₂) = 0 := by rw [map_sub, hgn, sub_self]
    obtain ⟨s, hs⟩ := (hfg (n₁ - n₂)).mp hker
    apply sub_eq_zero.mp
    rw [← map_sub, ← tmul_sub, ← hs]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨tmul R mOp sOp m s, map_tmul _ _ m s⟩
  let φ : M × T → MRBTensor R mOp nOp ⧸ F.range :=
    fun p ↦ π (tmul R mOp nOp p.1 (hg p.2).choose)
  have hφ_apply : ∀ (m : M) (n : N), φ (m, g n) = π (tmul R mOp nOp m n) :=
    fun m n ↦ hπ_eq m (hg (g n)).choose_spec
  have hφ : IsMRBBilinear R mOp tOp φ := by
    refine ⟨fun m₁ m₂ t ↦ ?_, fun m t₁ t₂ ↦ ?_, fun m t r ↦ ?_, fun ω m t ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := hg t
      rw [hφ_apply, hφ_apply, hφ_apply, add_tmul, map_add]
    · obtain ⟨n₁, rfl⟩ := hg t₁
      obtain ⟨n₂, rfl⟩ := hg t₂
      rw [← map_add g, hφ_apply, hφ_apply, hφ_apply, tmul_add, map_add]
    · obtain ⟨n, rfl⟩ := hg t
      rw [hφ_apply, ← map_smul g, hφ_apply, smul_tmul]
    · obtain ⟨n, rfl⟩ := hg t
      rw [hφ_apply, ← g.map_op, hφ_apply, op_tmul]
  let Ψ := MRBTensor.lift φ hφ
  have hΨG : Ψ.comp G = π := hom_ext fun m n ↦ by
    change Ψ (G (tmul R mOp nOp m n)) = π (tmul R mOp nOp m n)
    rw [map_tmul, RightMRBHom.id_apply, lift_tmul, hφ_apply]
  intro y
  constructor
  · intro hy
    have hπy : π y = 0 := by rw [← hΨG, AddMonoidHom.comp_apply, hy, map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mp hπy
  · rintro ⟨x, rfl⟩
    have hcomp : g.comp f = 0 := LeftMRBHom.ext fun s ↦ (hfg (f s)).mpr ⟨s, rfl⟩
    change (G.comp F) x = 0
    rw [← map_comp, RightMRBHom.id_comp, hcomp, map_zero_right, AddMonoidHom.zero_apply]

/-- Right exactness of $M \otimes_{(R, P_\Omega)} -$ on short exact sequences of left
$(R, P_\Omega)$-modules. -/
theorem rightExact_of_isShortExactLeftMRB {M S N T : Type*}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    [AddCommGroup S] [Module k S] [Module R S]
    [AddCommGroup N] [Module k N] [Module R N]
    [AddCommGroup T] [Module k T] [Module R T]
    (mOp : Ω → M →ₗ[k] M) {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    {f : LeftMRBHom R sOp nOp} {g : LeftMRBHom R nOp tOp}
    (h : IsShortExactLeftMRB f g) :
    Function.Surjective (MRBTensor.map (RightMRBHom.id R mOp) g) ∧
      Function.Exact (MRBTensor.map (RightMRBHom.id R mOp) f)
        (MRBTensor.map (RightMRBHom.id R mOp) g) :=
  ⟨map_id_left_surjective mOp h.2.1, map_id_left_exact mOp h.2.1 h.2.2⟩

/-- Tensoring on the right with $(M, m_{\mathrm{op}})$ preserves surjectivity of right
$\Omega$-operated $R$-module homomorphisms. -/
theorem map_id_right_surjective {N T M : Type*}
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    [AddCommGroup M] [Module k M] [Module R M]
    {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T} (mOp : Ω → M →ₗ[k] M)
    {g : RightMRBHom R nOp tOp} (hg : Function.Surjective g) :
    Function.Surjective (MRBTensor.map g (LeftMRBHom.id R mOp)) := by
  intro z
  induction z using MRBTensor.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul t m =>
    obtain ⟨n, rfl⟩ := hg t
    exact ⟨tmul R nOp mOp n m, map_tmul _ _ n m⟩
  | add _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ u v⟩

/-- Right exactness at the middle term for $- \otimes_{(R, P_\Omega)} M$: if
$S \xrightarrow{f} N \xrightarrow{g} T$ is exact with $g$ surjective, then
$(f \otimes \mathrm{id}_M, g \otimes \mathrm{id}_M)$ is exact. -/
theorem map_id_right_exact {S N T M : Type*}
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    [AddCommGroup M] [Module k M] [Module R M]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (mOp : Ω → M →ₗ[k] M) {f : RightMRBHom R sOp nOp} {g : RightMRBHom R nOp tOp}
    (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Exact (MRBTensor.map f (LeftMRBHom.id R mOp))
      (MRBTensor.map g (LeftMRBHom.id R mOp)) := by
  let F := MRBTensor.map f (LeftMRBHom.id R mOp)
  let G := MRBTensor.map g (LeftMRBHom.id R mOp)
  let π := QuotientAddGroup.mk' F.range
  have hπ_eq : ∀ {n₁ n₂ : N} (m : M), g n₁ = g n₂ →
      π (tmul R nOp mOp n₁ m) = π (tmul R nOp mOp n₂ m) := by
    intro n₁ n₂ m hgn
    have hker : g (n₁ - n₂) = 0 := by rw [map_sub, hgn, sub_self]
    obtain ⟨s, hs⟩ := (hfg (n₁ - n₂)).mp hker
    apply sub_eq_zero.mp
    rw [← map_sub, ← sub_tmul, ← hs]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨tmul R sOp mOp s m, map_tmul _ _ s m⟩
  let φ : T × M → MRBTensor R nOp mOp ⧸ F.range :=
    fun p ↦ π (tmul R nOp mOp (hg p.1).choose p.2)
  have hφ_apply : ∀ (n : N) (m : M), φ (g n, m) = π (tmul R nOp mOp n m) :=
    fun n m ↦ hπ_eq m (hg (g n)).choose_spec
  have hφ : IsMRBBilinear R tOp mOp φ := by
    refine ⟨fun t₁ t₂ m ↦ ?_, fun t m₁ m₂ ↦ ?_, fun t m r ↦ ?_, fun ω t m ↦ ?_⟩
    · obtain ⟨n₁, rfl⟩ := hg t₁
      obtain ⟨n₂, rfl⟩ := hg t₂
      rw [← map_add g, hφ_apply, hφ_apply, hφ_apply, add_tmul, map_add]
    · obtain ⟨n, rfl⟩ := hg t
      rw [hφ_apply, hφ_apply, hφ_apply, tmul_add, map_add]
    · obtain ⟨n, rfl⟩ := hg t
      rw [← map_smul g, hφ_apply, hφ_apply, smul_tmul]
    · obtain ⟨n, rfl⟩ := hg t
      rw [← g.map_op, hφ_apply, hφ_apply, op_tmul]
  let Ψ := MRBTensor.lift φ hφ
  have hΨG : Ψ.comp G = π := hom_ext fun n m ↦ by
    change Ψ (G (tmul R nOp mOp n m)) = π (tmul R nOp mOp n m)
    rw [map_tmul, LeftMRBHom.id_apply, lift_tmul, hφ_apply]
  intro y
  constructor
  · intro hy
    have hπy : π y = 0 := by rw [← hΨG, AddMonoidHom.comp_apply, hy, map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mp hπy
  · rintro ⟨x, rfl⟩
    have hcomp : g.comp f = 0 := RightMRBHom.ext fun s ↦ (hfg (f s)).mpr ⟨s, rfl⟩
    change (G.comp F) x = 0
    rw [← map_comp, LeftMRBHom.id_comp, hcomp, map_zero_left, AddMonoidHom.zero_apply]

/-- Right exactness of $- \otimes_{(R, P_\Omega)} M$ on short exact sequences of right
$(R, P_\Omega)$-modules. -/
theorem rightExact_of_isShortExactRightMRB {S N T M : Type*}
    [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S]
    [AddCommGroup N] [Module k N] [Module Rᵐᵒᵖ N]
    [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T]
    [AddCommGroup M] [Module k M] [Module R M]
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T}
    (mOp : Ω → M →ₗ[k] M) {f : RightMRBHom R sOp nOp} {g : RightMRBHom R nOp tOp}
    (h : IsShortExactRightMRB f g) :
    Function.Surjective (MRBTensor.map g (LeftMRBHom.id R mOp)) ∧
      Function.Exact (MRBTensor.map f (LeftMRBHom.id R mOp))
        (MRBTensor.map g (LeftMRBHom.id R mOp)) :=
  ⟨map_id_right_surjective mOp h.2.1, map_id_right_exact mOp h.2.1 h.2.2⟩

end MRBTensor

section FlatDefinitions

universe w u₁ u₂ u₃ u₄ u₅

variable {k : Type u₁} {Ω : Type u₂} {R : Type u₃} [CommRing k] [Ring R] [Algebra k R]

/-- A right $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$ is flat (with respect to test modules in
`Type w`) if it satisfies the right $(R, P_\Omega)$-module identity and the functor
$M \otimes_{(R, P_\Omega)} -$ preserves all short exact sequences of left $(R, P_\Omega)$-modules
in `Type w`. -/
def IsFlatRightMRBModule {M : Type u₄} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) : Prop :=
  IsRightMRBModule wt P mOp ∧
    ∀ {S N T : Type w}
      [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
      {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T},
      IsLeftMRBModule wt P sOp → IsLeftMRBModule wt P nOp → IsLeftMRBModule wt P tOp →
      ∀ (i : LeftMRBHom R sOp nOp) (j : LeftMRBHom R nOp tOp),
      IsShortExactLeftMRB i j →
      IsShortExactAddGroup (MRBTensor.map (RightMRBHom.id R mOp) i)
        (MRBTensor.map (RightMRBHom.id R mOp) j)

lemma isFlatRightMRBModule_def {M : Type u₄} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsFlatRightMRBModule.{w} wt P mOp =
      (IsRightMRBModule wt P mOp ∧
        ∀ {S N T : Type w}
          [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
          {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T},
          IsLeftMRBModule wt P sOp → IsLeftMRBModule wt P nOp → IsLeftMRBModule wt P tOp →
          ∀ (i : LeftMRBHom R sOp nOp) (j : LeftMRBHom R nOp tOp),
          IsShortExactLeftMRB i j →
          IsShortExactAddGroup (MRBTensor.map (RightMRBHom.id R mOp) i)
            (MRBTensor.map (RightMRBHom.id R mOp) j)) := rfl

@[simp, grind =]
lemma isFlatRightMRBModule_iff {M : Type u₄} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsFlatRightMRBModule.{w} wt P mOp ↔
      IsRightMRBModule wt P mOp ∧
        ∀ {S N T : Type w}
          [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          [AddCommGroup T] [Module k T] [Module R T] [IsScalarTower k R T]
          {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N} {tOp : Ω → T →ₗ[k] T},
          IsLeftMRBModule wt P sOp → IsLeftMRBModule wt P nOp → IsLeftMRBModule wt P tOp →
          ∀ (i : LeftMRBHom R sOp nOp) (j : LeftMRBHom R nOp tOp),
          IsShortExactLeftMRB i j →
          IsShortExactAddGroup (MRBTensor.map (RightMRBHom.id R mOp) i)
            (MRBTensor.map (RightMRBHom.id R mOp) j) := Iff.rfl

theorem IsFlatRightMRBModule.isRightMRBModule {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsFlatRightMRBModule.{w} wt P mOp) : IsRightMRBModule wt P mOp := hM.1

/-- Monomorphism criterion for flat right $(R, P_\Omega)$-modules: $(M, m_{\mathrm{op}})$ is flat
if and only if it is a right $(R, P_\Omega)$-module and $M \otimes_{(R, P_\Omega)} -$ preserves
injective homomorphisms of left $(R, P_\Omega)$-modules. -/
theorem isFlatRightMRBModule_iff_preserves_injective {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    IsFlatRightMRBModule.{w} wt P mOp ↔
      IsRightMRBModule wt P mOp ∧
        ∀ {S N : Type w}
          [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
          [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
          {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N},
          IsLeftMRBModule wt P sOp → IsLeftMRBModule wt P nOp →
          ∀ i : LeftMRBHom R sOp nOp, Function.Injective i →
          Function.Injective (MRBTensor.map (RightMRBHom.id R mOp) i) := by
  refine ⟨fun ⟨hM, hflat⟩ ↦ ⟨hM, fun {S N} _ _ _ _ _ _ _ _ {sOp nOp} hS hN i hi ↦ ?_⟩,
    fun ⟨hM, hinj⟩ ↦ ⟨hM, fun hS hN _ i j hij ↦
      ⟨hinj hS hN i hij.1, MRBTensor.map_id_left_surjective mOp hij.2.1,
        MRBTensor.map_id_left_exact mOp hij.2.1 hij.2.2⟩⟩⟩
  let π := quotientMkLeftMRBHom nOp i.range i.isLeftMRBSubmodule_range
  have hses : IsShortExactLeftMRB i π :=
    ⟨hi, Submodule.Quotient.mk_surjective i.range, fun n ↦ by
      change Submodule.Quotient.mk (p := i.range) n = 0 ↔ n ∈ Set.range i
      exact Submodule.Quotient.mk_eq_zero i.range⟩
  exact (hflat hS hN (hN.quotient i.isLeftMRBSubmodule_range) i π hses).1

theorem IsFlatRightMRBModule.map_injective {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    {S N : Type w} [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    {sOp : Ω → S →ₗ[k] S} {nOp : Ω → N →ₗ[k] N}
    (hM : IsFlatRightMRBModule.{w} wt P mOp)
    (hS : IsLeftMRBModule wt P sOp) (hN : IsLeftMRBModule wt P nOp)
    {i : LeftMRBHom R sOp nOp} (hi : Function.Injective i) :
    Function.Injective (MRBTensor.map (RightMRBHom.id R mOp) i) :=
  ((isFlatRightMRBModule_iff_preserves_injective wt P mOp).mp hM).2 hS hN i hi

/-- A left $(R, P_\Omega)$-module $(N, n_{\mathrm{op}})$ is flat (with respect to test modules in
`Type w`) if it satisfies the left $(R, P_\Omega)$-module identity and the functor
$- \otimes_{(R, P_\Omega)} N$ preserves all short exact sequences of right $(R, P_\Omega)$-modules
in `Type w`. -/
def IsFlatLeftMRBModule {N : Type u₄} [AddCommGroup N] [Module k N] [Module R N]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (nOp : Ω → N →ₗ[k] N) : Prop :=
  IsLeftMRBModule wt P nOp ∧
    ∀ {S M T : Type w}
      [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
      [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
      [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
      {sOp : Ω → S →ₗ[k] S} {mOp : Ω → M →ₗ[k] M} {tOp : Ω → T →ₗ[k] T},
      IsRightMRBModule wt P sOp → IsRightMRBModule wt P mOp → IsRightMRBModule wt P tOp →
      ∀ (i : RightMRBHom R sOp mOp) (j : RightMRBHom R mOp tOp),
      IsShortExactRightMRB i j →
      IsShortExactAddGroup (MRBTensor.map i (LeftMRBHom.id R nOp))
        (MRBTensor.map j (LeftMRBHom.id R nOp))

lemma isFlatLeftMRBModule_def {N : Type u₄} [AddCommGroup N] [Module k N] [Module R N]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (nOp : Ω → N →ₗ[k] N) :
    IsFlatLeftMRBModule.{w} wt P nOp =
      (IsLeftMRBModule wt P nOp ∧
        ∀ {S M T : Type w}
          [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
          [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
          [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
          {sOp : Ω → S →ₗ[k] S} {mOp : Ω → M →ₗ[k] M} {tOp : Ω → T →ₗ[k] T},
          IsRightMRBModule wt P sOp → IsRightMRBModule wt P mOp → IsRightMRBModule wt P tOp →
          ∀ (i : RightMRBHom R sOp mOp) (j : RightMRBHom R mOp tOp),
          IsShortExactRightMRB i j →
          IsShortExactAddGroup (MRBTensor.map i (LeftMRBHom.id R nOp))
            (MRBTensor.map j (LeftMRBHom.id R nOp))) := rfl

@[simp, grind =]
lemma isFlatLeftMRBModule_iff {N : Type u₄} [AddCommGroup N] [Module k N] [Module R N]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (nOp : Ω → N →ₗ[k] N) :
    IsFlatLeftMRBModule.{w} wt P nOp ↔
      IsLeftMRBModule wt P nOp ∧
        ∀ {S M T : Type w}
          [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
          [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
          [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T]
          {sOp : Ω → S →ₗ[k] S} {mOp : Ω → M →ₗ[k] M} {tOp : Ω → T →ₗ[k] T},
          IsRightMRBModule wt P sOp → IsRightMRBModule wt P mOp → IsRightMRBModule wt P tOp →
          ∀ (i : RightMRBHom R sOp mOp) (j : RightMRBHom R mOp tOp),
          IsShortExactRightMRB i j →
          IsShortExactAddGroup (MRBTensor.map i (LeftMRBHom.id R nOp))
            (MRBTensor.map j (LeftMRBHom.id R nOp)) := Iff.rfl

theorem IsFlatLeftMRBModule.isLeftMRBModule {N : Type u₄}
    [AddCommGroup N] [Module k N] [Module R N]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {nOp : Ω → N →ₗ[k] N}
    (hN : IsFlatLeftMRBModule.{w} wt P nOp) : IsLeftMRBModule wt P nOp := hN.1

/-- Monomorphism criterion for flat left $(R, P_\Omega)$-modules: $(N, n_{\mathrm{op}})$ is flat
if and only if it is a left $(R, P_\Omega)$-module and $- \otimes_{(R, P_\Omega)} N$ preserves
injective homomorphisms of right $(R, P_\Omega)$-modules. -/
theorem isFlatLeftMRBModule_iff_preserves_injective {N : Type u₄}
    [AddCommGroup N] [Module k N] [Module R N]
    (wt : Ω → k) (P : Ω → R →ₗ[k] R) (nOp : Ω → N →ₗ[k] N) :
    IsFlatLeftMRBModule.{w} wt P nOp ↔
      IsLeftMRBModule wt P nOp ∧
        ∀ {S M : Type w}
          [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
          [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
          {sOp : Ω → S →ₗ[k] S} {mOp : Ω → M →ₗ[k] M},
          IsRightMRBModule wt P sOp → IsRightMRBModule wt P mOp →
          ∀ i : RightMRBHom R sOp mOp, Function.Injective i →
          Function.Injective (MRBTensor.map i (LeftMRBHom.id R nOp)) := by
  refine ⟨fun ⟨hN, hflat⟩ ↦ ⟨hN, fun {S M} _ _ _ _ _ _ _ _ {sOp mOp} hS hM i hi ↦ ?_⟩,
    fun ⟨hN, hinj⟩ ↦ ⟨hN, fun hS hM _ i j hij ↦
      ⟨hinj hS hM i hij.1, MRBTensor.map_id_right_surjective nOp hij.2.1,
        MRBTensor.map_id_right_exact nOp hij.2.1 hij.2.2⟩⟩⟩
  let π := quotientMkRightMRBHom mOp i.range i.isRightMRBSubmodule_range
  have hses : IsShortExactRightMRB i π :=
    ⟨hi, Submodule.Quotient.mk_surjective i.range, fun m ↦ by
      change Submodule.Quotient.mk (p := i.range) m = 0 ↔ m ∈ Set.range i
      exact Submodule.Quotient.mk_eq_zero i.range⟩
  exact (hflat hS hM (hM.quotient i.isRightMRBSubmodule_range) i π hses).1

theorem IsFlatLeftMRBModule.map_injective {N : Type u₄}
    [AddCommGroup N] [Module k N] [Module R N]
    {S M : Type w} [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {nOp : Ω → N →ₗ[k] N}
    {sOp : Ω → S →ₗ[k] S} {mOp : Ω → M →ₗ[k] M}
    (hN : IsFlatLeftMRBModule.{w} wt P nOp)
    (hS : IsRightMRBModule wt P sOp) (hM : IsRightMRBModule wt P mOp)
    {i : RightMRBHom R sOp mOp} (hi : Function.Injective i) :
    Function.Injective (MRBTensor.map i (LeftMRBHom.id R nOp)) :=
  ((isFlatLeftMRBModule_iff_preserves_injective wt P nOp).mp hN).2 hS hM i hi

/-- Transport of `IsRightMRBModule` forward along a `RightMRBEquiv`. -/
theorem RightMRBEquiv.isRightMRBModule {M₁ : Type u₄} {M₂ : Type u₅}
    [AddCommGroup M₁] [Module k M₁] [Module Rᵐᵒᵖ M₁] [IsScalarTower k Rᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module k M₂] [Module Rᵐᵒᵖ M₂] [IsScalarTower k Rᵐᵒᵖ M₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp₁ : Ω → M₁ →ₗ[k] M₁} {mOp₂ : Ω → M₂ →ₗ[k] M₂}
    (e : RightMRBEquiv R mOp₁ mOp₂) (hM₁ : IsRightMRBModule wt P mOp₁) :
    IsRightMRBModule wt P mOp₂ := by
  intro α β x m₂
  obtain ⟨m₁, rfl⟩ := e.toLinearEquiv.surjective m₂
  have htower : ∀ (c : k) (u : M₁), c • e u = e (c • u) :=
    fun c u ↦ (e.toRightMRBHom.map_smul_of_tower c u).symm
  rw [e.toLinearEquiv_apply, ← e.map_op α m₁, ← e.map_op β m₁,
    ← map_smul e (MulOpposite.op (P α x)) m₁,
    ← map_smul e (MulOpposite.op x) (mOp₁ α m₁),
    ← map_smul e (MulOpposite.op (P α x)) (mOp₁ β m₁),
    ← map_smul e (MulOpposite.op x) (mOp₁ β m₁),
    ← e.map_op β, ← e.map_op β, htower, htower, ← map_add, ← map_add, ← map_add]
  exact congr_arg e (hM₁ α β x m₁)

/-- `IsRightMRBModule` is invariant under `RightMRBEquiv`. -/
theorem RightMRBEquiv.isRightMRBModule_iff {M₁ : Type u₄} {M₂ : Type u₅}
    [AddCommGroup M₁] [Module k M₁] [Module Rᵐᵒᵖ M₁] [IsScalarTower k Rᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module k M₂] [Module Rᵐᵒᵖ M₂] [IsScalarTower k Rᵐᵒᵖ M₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp₁ : Ω → M₁ →ₗ[k] M₁} {mOp₂ : Ω → M₂ →ₗ[k] M₂}
    (e : RightMRBEquiv R mOp₁ mOp₂) :
    IsRightMRBModule wt P mOp₁ ↔ IsRightMRBModule wt P mOp₂ :=
  ⟨e.isRightMRBModule, e.symm.isRightMRBModule⟩

/-- Transport of `IsFlatRightMRBModule` forward along a `RightMRBEquiv`. -/
theorem RightMRBEquiv.isFlatRightMRBModule {M₁ : Type u₄} {M₂ : Type u₅}
    [AddCommGroup M₁] [Module k M₁] [Module Rᵐᵒᵖ M₁] [IsScalarTower k Rᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module k M₂] [Module Rᵐᵒᵖ M₂] [IsScalarTower k Rᵐᵒᵖ M₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp₁ : Ω → M₁ →ₗ[k] M₁} {mOp₂ : Ω → M₂ →ₗ[k] M₂}
    (e : RightMRBEquiv R mOp₁ mOp₂) (hM₁ : IsFlatRightMRBModule.{w} wt P mOp₁) :
    IsFlatRightMRBModule.{w} wt P mOp₂ := by
  rw [isFlatRightMRBModule_iff_preserves_injective]
  refine ⟨e.isRightMRBModule hM₁.1, fun {S N} _ _ _ _ _ _ _ _ {sOp nOp} hS hN i hi ↦ ?_⟩
  let eS := MRBTensor.congr e.symm (LeftMRBEquiv.refl R sOp)
  let eN := MRBTensor.congr e (LeftMRBEquiv.refl R nOp)
  have hcomp : (eN.toAddMonoidHom.comp (MRBTensor.map (RightMRBHom.id R mOp₁) i)).comp
      eS.toAddMonoidHom = MRBTensor.map (RightMRBHom.id R mOp₂) i :=
    MRBTensor.hom_ext fun m₂ s ↦ by simp [eS, eN]
  rw [← hcomp]
  exact (eN.injective.comp (hM₁.map_injective hS hN hi)).comp eS.injective

/-- `IsFlatRightMRBModule` is invariant under `RightMRBEquiv`. -/
theorem RightMRBEquiv.isFlatRightMRBModule_iff {M₁ : Type u₄} {M₂ : Type u₅}
    [AddCommGroup M₁] [Module k M₁] [Module Rᵐᵒᵖ M₁] [IsScalarTower k Rᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module k M₂] [Module Rᵐᵒᵖ M₂] [IsScalarTower k Rᵐᵒᵖ M₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp₁ : Ω → M₁ →ₗ[k] M₁} {mOp₂ : Ω → M₂ →ₗ[k] M₂}
    (e : RightMRBEquiv R mOp₁ mOp₂) :
    IsFlatRightMRBModule.{w} wt P mOp₁ ↔ IsFlatRightMRBModule.{w} wt P mOp₂ :=
  ⟨e.isFlatRightMRBModule, e.symm.isFlatRightMRBModule⟩

/-- Transport of `IsFlatLeftMRBModule` forward along a `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isFlatLeftMRBModule {N₁ : Type u₄} {N₂ : Type u₅}
    [AddCommGroup N₁] [Module k N₁] [Module R N₁] [IsScalarTower k R N₁]
    [AddCommGroup N₂] [Module k N₂] [Module R N₂] [IsScalarTower k R N₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {nOp₁ : Ω → N₁ →ₗ[k] N₁} {nOp₂ : Ω → N₂ →ₗ[k] N₂}
    (e : LeftMRBEquiv R nOp₁ nOp₂) (hN₁ : IsFlatLeftMRBModule.{w} wt P nOp₁) :
    IsFlatLeftMRBModule.{w} wt P nOp₂ := by
  rw [isFlatLeftMRBModule_iff_preserves_injective]
  refine ⟨e.isLeftMRBModule hN₁.1, fun {S M} _ _ _ _ _ _ _ _ {sOp mOp} hS hM i hi ↦ ?_⟩
  let eS := MRBTensor.congr (RightMRBEquiv.refl R sOp) e.symm
  let eM := MRBTensor.congr (RightMRBEquiv.refl R mOp) e
  have hcomp : (eM.toAddMonoidHom.comp (MRBTensor.map i (LeftMRBHom.id R nOp₁))).comp
      eS.toAddMonoidHom = MRBTensor.map i (LeftMRBHom.id R nOp₂) :=
    MRBTensor.hom_ext fun s n₂ ↦ by simp [eS, eM]
  rw [← hcomp]
  exact (eM.injective.comp (hN₁.map_injective hS hM hi)).comp eS.injective

/-- `IsFlatLeftMRBModule` is invariant under `LeftMRBEquiv`. -/
theorem LeftMRBEquiv.isFlatLeftMRBModule_iff {N₁ : Type u₄} {N₂ : Type u₅}
    [AddCommGroup N₁] [Module k N₁] [Module R N₁] [IsScalarTower k R N₁]
    [AddCommGroup N₂] [Module k N₂] [Module R N₂] [IsScalarTower k R N₂]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {nOp₁ : Ω → N₁ →ₗ[k] N₁} {nOp₂ : Ω → N₂ →ₗ[k] N₂}
    (e : LeftMRBEquiv R nOp₁ nOp₂) :
    IsFlatLeftMRBModule.{w} wt P nOp₁ ↔ IsFlatLeftMRBModule.{w} wt P nOp₂ :=
  ⟨e.isFlatLeftMRBModule, e.symm.isFlatLeftMRBModule⟩

end FlatDefinitions

end ShortExactAndFlat

/-! ### Counterexample to unguarded $M \otimes_{(R, P_\Omega)} R \simeq M$ and sharp repairs -/

section SelfTensorAndOperatorUnit

section Counterexample

universe w

/-- Shift operator family $\mathfrak{m}_*(a, b) = (0, a)$ on $(\mathbb{Z}/2\mathbb{Z})^2$ over the
weight-$0$ multiple Rota–Baxter algebra $(\mathbb{Z}/2\mathbb{Z}, 0)$ indexed by `Unit`. -/
def errataFlatModOp : Unit → (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  fun _ ↦ (LinearMap.inr (ZMod 2) (ZMod 2) (ZMod 2)).comp
    (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))

@[simp, grind =]
lemma errataFlatModOp_apply (u : Unit) (p : ZMod 2 × ZMod 2) :
    errataFlatModOp u p = (0, p.1) := rfl

/-- $(\mathbb{Z}/2\mathbb{Z}, 0)$ is a weight-$0$ multiple Rota–Baxter algebra over
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem isMultipleRotaBaxterAlgebra_errataZero :
    IsMultipleRotaBaxterAlgebra (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) := by
  intro _ _ _ _; simp

/-- $(\mathbb{Z}/2\mathbb{Z}, 0, 0)$ is a multiple Rota–Baxter bimodule over itself. -/
theorem isMRBBimodule_errataZero :
    IsMRBBimodule (0 : Unit → ZMod 2)
      (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) where
  left := isMultipleRotaBaxterAlgebra_errataZero.isLeftMRBModule_self
  right := by intro _ _ _ _; simp
  rightOp_smul_left := by intro _ _ _; simp
  leftOp_smul_right := by intro _ _ _; simp
  op_comm := by intro _ _ _; simp

/-- `(ZMod 2 × ZMod 2, errataFlatModOp)` is a right $(\mathbb{Z}/2\mathbb{Z}, 0)$-module of weight
$0$. -/
theorem isRightMRBModule_errataFlatMod :
    IsRightMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2)
      errataFlatModOp := by
  intro _ _ _ _; simp

/-- In every left $(\mathbb{Z}/2\mathbb{Z}, 0)$-module $(S, s_{\mathrm{op}})$ of weight $0$, the
operator $s_{\mathrm{op}}(*)$ is square-zero: $s_{\mathrm{op}}(*)(s_{\mathrm{op}}(*)(s)) = 0$. -/
theorem errataZero_leftOp_sq_eq_zero {S : Type w} [AddCommGroup S] [Module (ZMod 2) S]
    {sOp : Unit → S →ₗ[ZMod 2] S}
    (hS : IsLeftMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) sOp)
    (s : S) : sOp () (sOp () s) = 0 := by
  have h := hS () () (1 : ZMod 2) s
  simp only [Pi.zero_apply, LinearMap.zero_apply, zero_smul, one_smul, map_zero, add_zero] at h
  exact h.symm

/-- Forward additive homomorphism
$((\mathbb{Z}/2\mathbb{Z})^2 \otimes_{(\mathbb{Z}/2\mathbb{Z}, 0)} S) \to+ S$ sending
$(a, b) \otimes s \mapsto a \cdot s + b \cdot s_{\mathrm{op}}(*)(s)$. -/
def errataFlatTensorHom {S : Type w} [AddCommGroup S] [Module (ZMod 2) S]
    {sOp : Unit → S →ₗ[ZMod 2] S}
    (hS : IsLeftMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) sOp) :
    MRBTensor (ZMod 2) errataFlatModOp sOp →+ S :=
  MRBTensor.lift (fun q ↦ q.1.1 • q.2 + q.1.2 • sOp () q.2)
    ⟨fun m₁ m₂ s ↦ by dsimp only; rw [Prod.fst_add, Prod.snd_add, add_smul, add_smul]; abel,
     fun m s₁ s₂ ↦ by dsimp only; rw [map_add, smul_add, smul_add]; abel,
     fun m s r ↦ by
       dsimp only
       have hop : ∀ x : ZMod 2, MulOpposite.op r • x = x * r :=
         fun x ↦ MulOpposite.smul_eq_mul_unop (MulOpposite.op r) x
       change (MulOpposite.op r • m.1) • s + (MulOpposite.op r • m.2) • sOp () s =
         m.1 • (r • s) + m.2 • sOp () (r • s)
       rw [hop, hop, map_smul, mul_smul, mul_smul],
     fun ω m s ↦ by
       cases ω
       dsimp only [errataFlatModOp_apply]
       rw [zero_smul, zero_add, errataZero_leftOp_sq_eq_zero hS s, smul_zero, add_zero]⟩

@[simp]
lemma errataFlatTensorHom_tmul {S : Type w} [AddCommGroup S] [Module (ZMod 2) S]
    {sOp : Unit → S →ₗ[ZMod 2] S}
    (hS : IsLeftMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) sOp)
    (m : ZMod 2 × ZMod 2) (s : S) :
    errataFlatTensorHom hS (MRBTensor.tmul (ZMod 2) errataFlatModOp sOp m s) =
      m.1 • s + m.2 • sOp () s :=
  MRBTensor.lift_tmul _ _ m s

/-- Natural additive isomorphism
$((\mathbb{Z}/2\mathbb{Z})^2 \otimes_{(\mathbb{Z}/2\mathbb{Z}, 0)} S) \simeq+ S$ sending
$(a, b) \otimes s \mapsto a \cdot s + b \cdot s_{\mathrm{op}}(*)(s)$ with inverse
$s \mapsto (1, 0) \otimes s$, valid for every left $(\mathbb{Z}/2\mathbb{Z}, 0)$-module
$(S, s_{\mathrm{op}})$. -/
def errataFlatTensorEquiv {S : Type w} [AddCommGroup S] [Module (ZMod 2) S]
    {sOp : Unit → S →ₗ[ZMod 2] S}
    (hS : IsLeftMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) sOp) :
    MRBTensor (ZMod 2) errataFlatModOp sOp ≃+ S where
  toFun := errataFlatTensorHom hS
  invFun s := MRBTensor.tmul (ZMod 2) errataFlatModOp sOp (1, 0) s
  left_inv x := by
    induction x using MRBTensor.induction_on with
    | zero => dsimp only; rw [map_zero, MRBTensor.tmul_zero]
    | tmul m s =>
      rcases m with ⟨a, b⟩
      dsimp only
      rw [errataFlatTensorHom_tmul, MRBTensor.tmul_add, ← MRBTensor.smul_tmul, ← map_smul (sOp ()),
        ← MRBTensor.op_tmul, errataFlatModOp_apply, ← MRBTensor.smul_tmul]
      have ha : MulOpposite.op a • ((1 : ZMod 2), (0 : ZMod 2)) = (a, 0) := by
        ext <;> simp [MulOpposite.smul_eq_mul_unop]
      have hb : MulOpposite.op b • ((0 : ZMod 2), (1 : ZMod 2)) = (0, b) := by
        ext <;> simp [MulOpposite.smul_eq_mul_unop]
      rw [ha, hb, ← MRBTensor.add_tmul]
      simp
    | add u v hu hv => dsimp only at hu hv ⊢; rw [map_add, MRBTensor.tmul_add, hu, hv]
  right_inv s := by
    dsimp only; rw [errataFlatTensorHom_tmul, one_smul, zero_smul, add_zero]
  map_add' := by exact map_add (errataFlatTensorHom hS)

@[simp, grind =]
lemma errataFlatTensorEquiv_tmul {S : Type w} [AddCommGroup S] [Module (ZMod 2) S]
    {sOp : Unit → S →ₗ[ZMod 2] S}
    (hS : IsLeftMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) sOp)
    (m : ZMod 2 × ZMod 2) (s : S) :
    errataFlatTensorEquiv hS (MRBTensor.tmul (ZMod 2) errataFlatModOp sOp m s) =
      m.1 • s + m.2 • sOp () s :=
  errataFlatTensorHom_tmul hS m s

@[simp, grind =]
lemma errataFlatTensorEquiv_symm_apply {S : Type w} [AddCommGroup S] [Module (ZMod 2) S]
    {sOp : Unit → S →ₗ[ZMod 2] S}
    (hS : IsLeftMRBModule (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) sOp)
    (s : S) :
    (errataFlatTensorEquiv hS).symm s =
      MRBTensor.tmul (ZMod 2) errataFlatModOp sOp (1, 0) s := rfl

/-- `(ZMod 2 × ZMod 2, errataFlatModOp)` is a flat right $(\mathbb{Z}/2\mathbb{Z}, 0)$-module
with respect to test modules in every universe `w`. -/
theorem isFlatRightMRBModule_errataFlatMod :
    IsFlatRightMRBModule.{w} (0 : Unit → ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2)
      errataFlatModOp := by
  rw [isFlatRightMRBModule_iff_preserves_injective]
  refine ⟨isRightMRBModule_errataFlatMod,
    fun {S N} _ instKS instRS instTS _ instKN instRN instTN {sOp nOp} hS hN i hi ↦ ?_⟩
  have hModS : instKS = instRS := Module.ext' instKS instRS fun c s ↦ by
    have h := instTS.smul_assoc c (1 : ZMod 2) s
    simpa only [smul_eq_mul, mul_one, @one_smul (ZMod 2) S _ instRS.toMulAction] using h.symm
  have hModN : instKN = instRN := Module.ext' instKN instRN fun c n ↦ by
    have h := instTN.smul_assoc c (1 : ZMod 2) n
    simpa only [smul_eq_mul, mul_one, @one_smul (ZMod 2) N _ instRN.toMulAction] using h.symm
  subst hModS hModN
  let eS := errataFlatTensorEquiv hS
  let eN := errataFlatTensorEquiv hN
  have hnat : eN.toAddMonoidHom.comp (MRBTensor.map (RightMRBHom.id _ _) i) =
      i.toLinearMap.toAddMonoidHom.comp eS.toAddMonoidHom :=
    MRBTensor.hom_ext fun m s ↦ by
      change eN (MRBTensor.map (RightMRBHom.id _ _) i (MRBTensor.tmul _ _ _ m s)) = i (eS _)
      rw [MRBTensor.map_tmul, RightMRBHom.id_apply, errataFlatTensorEquiv_tmul,
        errataFlatTensorEquiv_tmul, map_add, map_smul, map_smul, i.map_op]
  have hcomp : Function.Injective
      (eN.toAddMonoidHom.comp (MRBTensor.map (RightMRBHom.id _ _) i)) := by
    rw [hnat]; exact hi.comp eS.injective
  exact Function.Injective.of_comp (f := eN.toAddMonoidHom) hcomp

/-- Self-tensor evaluation on `errataFlatModOp` collapses
$(\mathbb{Z}/2\mathbb{Z})^2 \otimes_{(\mathbb{Z}/2\mathbb{Z}, 0)} \mathbb{Z}/2\mathbb{Z}$ to
$\mathbb{Z}/2\mathbb{Z}$ (cardinality $2$). -/
def errataFlatTensorSelfEquiv :
    MRBTensor (ZMod 2) errataFlatModOp (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) ≃+ ZMod 2 :=
  errataFlatTensorEquiv isMultipleRotaBaxterAlgebra_errataZero.isLeftMRBModule_self

/-- Counterexample to the unguarded self-tensor isomorphism: although `(ZMod 2 × ZMod 2,
errataFlatModOp)` is a flat right $(\mathbb{Z}/2\mathbb{Z}, 0)$-module, there is not even a set
bijection between $M \otimes_{(R, P_\Omega)} R$ (cardinality $2$) and $M$ (cardinality $4$). -/
theorem not_nonempty_equiv_errataFlatTensorSelf :
    ¬ Nonempty (MRBTensor (ZMod 2) errataFlatModOp (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) ≃
      (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  have hcard : Fintype.card (ZMod 2) = Fintype.card (ZMod 2 × ZMod 2) :=
    Fintype.card_congr (errataFlatTensorSelfEquiv.symm.toEquiv.trans e)
  have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by rw [Fintype.card_prod, h2]
  omega

/-- No additive group isomorphism exists between
$(\mathbb{Z}/2\mathbb{Z})^2 \otimes_{(\mathbb{Z}/2\mathbb{Z}, 0)} \mathbb{Z}/2\mathbb{Z}$ and
$(\mathbb{Z}/2\mathbb{Z})^2$. -/
theorem not_nonempty_addEquiv_errataFlatTensorSelf :
    ¬ Nonempty (MRBTensor (ZMod 2) errataFlatModOp (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) ≃+
      (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  exact not_nonempty_equiv_errataFlatTensorSelf ⟨e.toEquiv⟩

/-- No right $(\mathbb{Z}/2\mathbb{Z})$-module isomorphism exists between
$M \otimes_{(R, P_\Omega)} R$ (equipped with its canonical right $R$-module structure via
`TensorBimodRight`) and $M = (\mathbb{Z}/2\mathbb{Z})^2$. -/
theorem not_nonempty_rightLinearEquiv_errataFlatTensorSelf :
    ¬ Nonempty (TensorBimodRight (ZMod 2) (ZMod 2) errataFlatModOp
        (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2) (0 : Unit → ZMod 2 →ₗ[ZMod 2] ZMod 2)
        isMRBBimodule_errataZero ≃ₗ[(ZMod 2)ᵐᵒᵖ] (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  exact not_nonempty_equiv_errataFlatTensorSelf
    ⟨TensorBimodRight.toMRBTensorAddEquiv.symm.toEquiv.trans e.toEquiv⟩

end Counterexample

section OperatorRingRightUnitLinearEquiv

variable {k Ω R M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R}

/-- Additive endomorphism of $M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle$
implementing right $R$-multiplication $m \otimes a \mapsto m \otimes (a \cdot \mathrm{ofRing}(r))$.
-/
def mrbTensorOperatorRingRightSMulEnd (mOp : Ω → M →ₗ[k] M) (r' : Rᵐᵒᵖ) :
    MRBTensor R mOp (MRBOperatorRing.barOp wt P) →+
      MRBTensor R mOp (MRBOperatorRing.barOp wt P) :=
  MRBTensor.lift
    (fun p ↦ MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) p.1
      (p.2 * MRBOperatorRing.ofRing r'.unop))
    ⟨fun m₁ m₂ a ↦ by dsimp only; rw [MRBTensor.add_tmul],
     fun m a₁ a₂ ↦ by dsimp only; rw [add_mul, MRBTensor.tmul_add],
     fun m a s ↦ by
       dsimp only
       rw [MRBTensor.smul_tmul, MRBOperatorRing.ring_smul_def, MRBOperatorRing.ring_smul_def,
         mul_assoc],
     fun ω m a ↦ by
       dsimp only
       rw [MRBTensor.op_tmul, MRBOperatorRing.barOp_apply, MRBOperatorRing.barOp_apply, mul_assoc]⟩

@[simp, grind =]
lemma mrbTensorOperatorRingRightSMulEnd_tmul (mOp : Ω → M →ₗ[k] M) (r' : Rᵐᵒᵖ)
    (m : M) (a : MRBOperatorRing wt P) :
    mrbTensorOperatorRingRightSMulEnd (wt := wt) (P := P) mOp r'
        (MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m a) =
      MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m
        (a * MRBOperatorRing.ofRing r'.unop) :=
  MRBTensor.lift_tmul _ _ m a

/-- Ring homomorphism $R^{\mathrm{op}} \to \mathrm{End}_{\mathbb{Z}}(M \otimes_{(R, P_\Omega)}
R_{\mathrm{MRB}}\langle Q_\Omega\rangle)$ inducing the canonical right $R$-module structure. -/
def mrbTensorOperatorRingRightSMulRingHom (mOp : Ω → M →ₗ[k] M) :
    Rᵐᵒᵖ →+* AddMonoid.End (MRBTensor R mOp (MRBOperatorRing.barOp wt P)) :=
  MRBTensor.mkEndRingHom (mrbTensorOperatorRingRightSMulEnd (wt := wt) (P := P) mOp)
    (fun _ _ ↦ by simp)
    (fun r₁ r₂ m a ↦ by
      simp only [mrbTensorOperatorRingRightSMulEnd_tmul, MulOpposite.unop_mul, map_mul, mul_assoc])
    (fun _ _ ↦ by simp)
    (fun r₁ r₂ m a ↦ by
      simp only [mrbTensorOperatorRingRightSMulEnd_tmul, MulOpposite.unop_add, map_add, mul_add,
        MRBTensor.tmul_add])

/-- Canonical right $R$-module structure on
$M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ induced by right multiplication
$a \mapsto a \cdot \mathrm{ofRing}(r)$ on $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$. -/
instance instModuleOpMRBTensorOperatorRing (mOp : Ω → M →ₗ[k] M) :
    Module Rᵐᵒᵖ (MRBTensor R mOp (MRBOperatorRing.barOp wt P)) :=
  Module.compHom (MRBTensor R mOp (MRBOperatorRing.barOp wt P))
    (mrbTensorOperatorRingRightSMulRingHom (wt := wt) (P := P) mOp)

@[simp, grind =]
lemma op_smul_tmul_operatorRing (mOp : Ω → M →ₗ[k] M) (r : R)
    (m : M) (a : MRBOperatorRing wt P) :
    MulOpposite.op r • MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m a =
      MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m (a * MRBOperatorRing.ofRing r) :=
  mrbTensorOperatorRingRightSMulEnd_tmul mOp (MulOpposite.op r) m a

/-- Repaired operator-ring right-unit isomorphism: for every right $(R, P_\Omega)$-module
$(M, m_{\mathrm{op}})$, there is a canonical right $R$-module isomorphism
$M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle \simeq_{R^{\mathrm{op}}} M$
sending $m \otimes a \mapsto m \cdot a$ with inverse $m \mapsto m \otimes 1$. -/
def mrbTensorOperatorRingRightLinearEquiv [IsScalarTower k Rᵐᵒᵖ M]
    {mOp : Ω → M →ₗ[k] M} (hM : IsRightMRBModule wt P mOp) :
    MRBTensor R mOp (MRBOperatorRing.barOp wt P) ≃ₗ[Rᵐᵒᵖ] M where
  toFun := mrbTensorOperatorRingRightAddEquiv hM
  invFun := (mrbTensorOperatorRingRightAddEquiv hM).symm
  left_inv := (mrbTensorOperatorRingRightAddEquiv hM).left_inv
  right_inv := (mrbTensorOperatorRingRightAddEquiv hM).right_inv
  map_add' := map_add (mrbTensorOperatorRingRightAddEquiv hM)
  map_smul' r' x := by
    induction r' using MulOpposite.rec' with
    | h r =>
      simp only [RingHom.id_apply]
      induction x using MRBTensor.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | tmul m a =>
        let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
        rw [op_smul_tmul_operatorRing, mrbTensorOperatorRingRightAddEquiv_tmul,
          mrbTensorOperatorRingRightAddEquiv_tmul]
        change MulOpposite.op (a * MRBOperatorRing.ofRing r) • m =
          MulOpposite.op r • (MulOpposite.op a • m)
        rw [MulOpposite.op_mul, mul_smul, IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM]
      | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]

@[simp, grind =]
theorem mrbTensorOperatorRingRightLinearEquiv_tmul [IsScalarTower k Rᵐᵒᵖ M]
    {mOp : Ω → M →ₗ[k] M} (hM : IsRightMRBModule wt P mOp) (m : M) (a : MRBOperatorRing wt P) :
    mrbTensorOperatorRingRightLinearEquiv hM
        (MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m a) =
      @SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op a) m :=
  mrbTensorOperatorRingRightAddEquiv_tmul hM m a

@[simp, grind =]
theorem mrbTensorOperatorRingRightLinearEquiv_symm_apply [IsScalarTower k Rᵐᵒᵖ M]
    {mOp : Ω → M →ₗ[k] M} (hM : IsRightMRBModule wt P mOp) (m : M) :
    (mrbTensorOperatorRingRightLinearEquiv hM).symm m =
      MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m 1 := rfl

/-- Specialization of `mrbTensorOperatorRingRightLinearEquiv` to any flat right
$(R, P_\Omega)$-module. -/
def IsFlatRightMRBModule.tensorOperatorRingRightLinearEquiv.{v} [IsScalarTower k Rᵐᵒᵖ M]
    {mOp : Ω → M →ₗ[k] M} (hM : IsFlatRightMRBModule.{v} wt P mOp) :
    MRBTensor R mOp (MRBOperatorRing.barOp wt P) ≃ₗ[Rᵐᵒᵖ] M :=
  mrbTensorOperatorRingRightLinearEquiv hM.isRightMRBModule

end OperatorRingRightUnitLinearEquiv

section SelfTensorCompatibilityCriterion

variable {k Ω R M : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]

/-- Additive homomorphism $M \otimes_{(R, P_\Omega)} R \to+ M$ sending $m \otimes r \mapsto
m \cdot r$ when $m_{\mathrm{op},\omega}(m) \cdot r = m \cdot P_\omega(r)$. -/
def mrbTensorSelfRightHom {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m) :
    MRBTensor R mOp P →+ M :=
  MRBTensor.lift (fun p : M × R ↦ MulOpposite.op p.2 • p.1)
    ⟨fun m₁ m₂ r ↦ smul_add (MulOpposite.op r) m₁ m₂,
     fun m r₁ r₂ ↦ by dsimp only; rw [MulOpposite.op_add, add_smul],
     fun m r s ↦ by dsimp only; rw [← mul_smul, ← MulOpposite.op_mul, smul_eq_mul],
     fun ω m r ↦ hcompat ω m r⟩

@[simp]
lemma mrbTensorSelfRightHom_tmul {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m)
    (m : M) (r : R) :
    mrbTensorSelfRightHom hcompat (MRBTensor.tmul R mOp P m r) = MulOpposite.op r • m :=
  MRBTensor.lift_tmul _ _ m r

/-- Exact right-operator compatibility criterion for $M \otimes_{(R, P_\Omega)} R \to+ M$: an
additive homomorphism $\Phi : M \otimes_{(R, P_\Omega)} R \to+ M$ sending $m \otimes r \mapsto
m \cdot r$ exists if and only if $m_{\mathrm{op},\omega}(m) \cdot r = m \cdot P_\omega(r)$ for all
$\omega \in \Omega$, $m \in M$, and $r \in R$. -/
theorem exists_addMonoidHom_tmul_eq_smul_iff (P : Ω → R →ₗ[k] R) (mOp : Ω → M →ₗ[k] M) :
    (∃ Φ : MRBTensor R mOp P →+ M,
        ∀ (m : M) (r : R), Φ (MRBTensor.tmul R mOp P m r) = MulOpposite.op r • m) ↔
      ∀ (ω : Ω) (m : M) (r : R),
        MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m :=
  ⟨fun ⟨Φ, hΦ⟩ ω m r ↦ by rw [← hΦ (mOp ω m) r, MRBTensor.op_tmul, hΦ m (P ω r)],
   fun hcompat ↦ ⟨mrbTensorSelfRightHom hcompat, mrbTensorSelfRightHom_tmul hcompat⟩⟩

/-- Under the right-operator compatibility condition
$m_{\mathrm{op},\omega}(m) \cdot r = m \cdot P_\omega(r)$, $M \otimes_{(R, P_\Omega)} R$ is
canonically isomorphic as an additive group to $M$ via $m \otimes r \mapsto m \cdot r$ and
$m \mapsto m \otimes 1$. -/
def mrbTensorSelfRightAddEquiv {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m) :
    MRBTensor R mOp P ≃+ M where
  toFun := mrbTensorSelfRightHom hcompat
  invFun m := MRBTensor.tmul R mOp P m 1
  left_inv x := by
    induction x using MRBTensor.induction_on with
    | zero => dsimp only; rw [map_zero, MRBTensor.zero_tmul]
    | tmul m r =>
      dsimp only
      rw [mrbTensorSelfRightHom_tmul, MRBTensor.smul_tmul, smul_eq_mul, mul_one]
    | add u v hu hv => dsimp only at hu hv ⊢; rw [map_add, MRBTensor.add_tmul, hu, hv]
  right_inv m := by
    dsimp only; rw [mrbTensorSelfRightHom_tmul, MulOpposite.op_one, one_smul]
  map_add' := by exact map_add (mrbTensorSelfRightHom hcompat)

@[simp, grind =]
lemma mrbTensorSelfRightAddEquiv_tmul {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m)
    (m : M) (r : R) :
    mrbTensorSelfRightAddEquiv hcompat (MRBTensor.tmul R mOp P m r) = MulOpposite.op r • m :=
  mrbTensorSelfRightHom_tmul hcompat m r

@[simp, grind =]
lemma mrbTensorSelfRightAddEquiv_symm_apply {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m)
    (m : M) :
    (mrbTensorSelfRightAddEquiv hcompat).symm m = MRBTensor.tmul R mOp P m 1 := rfl

/-- When $(R, P_\Omega, r_{\mathrm{op}})$ is an $(R, P_\Omega)$-$(R, P_\Omega)$-bimodule and
$m_{\mathrm{op},\omega}(m) \cdot r = m \cdot P_\omega(r)$ holds on $M$, the self-tensor isomorphism
upgrades to a right $R$-module isomorphism
$M \otimes_{(R, P_\Omega)} R \simeq_{R^{\mathrm{op}}} M$ on `TensorBimodRight`. -/
def mrbTensorSelfRightLinearEquiv {wt : Ω → k} {P rOp : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hR : IsMRBBimodule wt P P P rOp)
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m) :
    TensorBimodRight R R mOp P rOp hR ≃ₗ[Rᵐᵒᵖ] M where
  toFun x := mrbTensorSelfRightAddEquiv hcompat x.toMRBTensor
  invFun m := TensorBimodRight.tmul m 1
  left_inv x := TensorBimodRight.ext ((mrbTensorSelfRightAddEquiv hcompat).left_inv x.toMRBTensor)
  right_inv m := (mrbTensorSelfRightAddEquiv hcompat).right_inv m
  map_add' x y := map_add (mrbTensorSelfRightAddEquiv hcompat) x.toMRBTensor y.toMRBTensor
  map_smul' r₂ x := by
    induction r₂ using MulOpposite.rec' with
    | h r₂ =>
      simp only [RingHom.id_apply]
      induction x using TensorBimodRight.induction_on with
      | zero => rw [smul_zero]; exact (smul_zero (MulOpposite.op r₂)).symm
      | tmul m r₁ =>
        rw [TensorBimodRight.smul_tmul, TensorBimodRight.toMRBTensor_tmul,
          TensorBimodRight.toMRBTensor_tmul, mrbTensorSelfRightAddEquiv_tmul,
          mrbTensorSelfRightAddEquiv_tmul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          MulOpposite.op_mul, mul_smul]
      | add u v hu hv =>
        change mrbTensorSelfRightAddEquiv hcompat (MulOpposite.op r₂ • (u + v)).toMRBTensor =
          MulOpposite.op r₂ • mrbTensorSelfRightAddEquiv hcompat (u.toMRBTensor + v.toMRBTensor)
        rw [smul_add]
        change mrbTensorSelfRightAddEquiv hcompat
            ((MulOpposite.op r₂ • u).toMRBTensor + (MulOpposite.op r₂ • v).toMRBTensor) = _
        rw [map_add, map_add, smul_add, hu, hv]

@[simp, grind =]
lemma mrbTensorSelfRightLinearEquiv_tmul {wt : Ω → k} {P rOp : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hR : IsMRBBimodule wt P P P rOp)
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m)
    (m : M) (r : R) :
    mrbTensorSelfRightLinearEquiv hR hcompat (TensorBimodRight.tmul m r) =
      MulOpposite.op r • m :=
  mrbTensorSelfRightAddEquiv_tmul hcompat m r

@[simp, grind =]
lemma mrbTensorSelfRightLinearEquiv_symm_apply {wt : Ω → k} {P rOp : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} (hR : IsMRBBimodule wt P P P rOp)
    (hcompat : ∀ (ω : Ω) (m : M) (r : R),
      MulOpposite.op r • mOp ω m = MulOpposite.op (P ω r) • m)
    (m : M) :
    (mrbTensorSelfRightLinearEquiv hR hcompat).symm m = TensorBimodRight.tmul m 1 := rfl

end SelfTensorCompatibilityCriterion

end SelfTensorAndOperatorUnit

end Papers.arxiv_2504_16643

end
