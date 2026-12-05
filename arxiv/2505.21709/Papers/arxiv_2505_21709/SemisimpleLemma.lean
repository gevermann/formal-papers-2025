module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, A. Petravchuk, "Module
   structure of the Lie algebra $W_n(K)$ over $sl_n(K)$", arXiv:2505.21709,
   https://arxiv.org/abs/2505.21709. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.Twist
public import TauCeti.Algebra.Lie.HighestWeight.Basic
public import TauCeti.Algebra.Lie.Prod

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Linear
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Existence
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.GeneralLinear.Restriction
import TauCeti.Algebra.Lie.GeneralLinear.Uniqueness
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.Reductive.CompleteReducibility

/-!
# Semisimple Representation Theory Lemmas and $\mathfrak{gl}_n / \mathfrak{sl}_n$ Bridges

This module formalizes Lemma 3 of the paper on finite-dimensional representations of semisimple
Lie algebras over an algebraically closed field of characteristic zero, together with
$\mathfrak{gl}_n(\mathbb{K}) / \mathfrak{sl}_n(\mathbb{K})$ bridge lemmas used to apply
highest-weight theory to the homogeneous components of $W_n(\mathbb{K})$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_21709.exists_maximal_vector_of_isKilling`: Lemma 3(1) — every nontrivial
  finite-dimensional module over a semisimple Lie algebra contains a maximal (highest-weight)
  vector.
- `Papers.arxiv_2505_21709.isIrreducible_of_unique_maximal_vector`: Lemma 3(2) — a
  finite-dimensional module over a semisimple Lie algebra with a unique maximal vector up to
  nonzero scalars is irreducible.
- `Papers.arxiv_2505_21709.eq_bot_or_eq_left_or_eq_right_of_isIrreducible_prod`: Lemma 3(3) —
  every proper submodule of the direct sum $U \oplus V$ of two non-isomorphic irreducible
  modules is $0$, $U$, or $V$.
- `Papers.arxiv_2505_21709.eq_bot_or_eq_or_eq_or_top_of_isCompl_isIrreducible`: internal
  direct-sum form of Lemma 3(3).
- `Papers.arxiv_2505_21709.isKilling_sl`: $\mathfrak{sl}_n(\mathbb{K})$ is Killing-semisimple
  in characteristic zero.
- `Papers.arxiv_2505_21709.isIrreducible_of_unique_glHighestWeightVector` and
  `Papers.arxiv_2505_21709.isIrreducible_sl_of_unique_glHighestWeightVector`: irreducibility
  over $\mathfrak{gl}_n(\mathbb{K})$ and $\mathfrak{sl}_n(\mathbb{K})$ from a scalar center
  action and a unique $\mathfrak{gl}_n$-highest-weight vector up to scalars.
- `Papers.arxiv_2505_21709.glTraceTwistSlEquiv`: canonical $\mathfrak{sl}_n(\mathbb{K})$-module
  isomorphism between a trace-twisted $\mathfrak{gl}_n(\mathbb{K})$-module and the untwisted
  module.
- `Papers.arxiv_2505_21709.nonempty_slEquiv_iff_exists_add_const_of_isGlHighestWeightVector`:
  two irreducible $\mathfrak{gl}_n(\mathbb{K})$-modules with highest weights $\mu_1, \mu_2$ are
  isomorphic over $\mathfrak{sl}_n(\mathbb{K})$ if and only if $\mu_2 - \mu_1$ is constant.

## Source correspondence

- `main.tex` (`arXiv:2505.21709`):
  - Lemma 3 (`lm:l3`, lines 165–177):
    - Part (1): `exists_maximal_vector_of_isKilling`.
    - Part (2): `isIrreducible_of_unique_maximal_vector`.
    - Part (3): `eq_bot_or_eq_left_or_eq_right_of_isIrreducible_prod` and
      `eq_bot_or_eq_or_eq_or_top_of_isCompl_isIrreducible`.
-/

namespace Papers.arxiv_2505_21709

public section

/-! ### Part A: Semisimple Lie Algebra Representation Lemmas -/

section Semisimple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {L : Type*} [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [FiniteDimensional K L]
variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
variable (b : (LieAlgebra.IsKilling.rootSystem H).Base)
variable {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- Every nontrivial finite-dimensional module over a semisimple Lie algebra over an algebraically
closed field of characteristic zero contains a maximal (highest-weight) vector. -/
theorem exists_maximal_vector_of_isKilling [FiniteDimensional K V] [Nontrivial V] :
    ∃ (lam : Module.Dual K H) (v : V), TauCeti.IsHighestWeightVector b lam v :=
  TauCeti.exists_isHighestWeightVector b

/-- A finite-dimensional module over a semisimple Lie algebra over an algebraically closed field
of characteristic zero having a unique maximal vector up to scalar multiples is irreducible. -/
theorem isIrreducible_of_unique_maximal_vector [FiniteDimensional K V]
    (huniq : ∃ (lam : Module.Dual K H) (v : V), TauCeti.IsHighestWeightVector b lam v ∧
      ∀ (mu : Module.Dual K H) (w : V),
        TauCeti.IsHighestWeightVector b mu w → ∃ c : K, w = c • v) :
    LieModule.IsIrreducible K L V := by
  obtain ⟨lam, v, hv, hunique⟩ := huniq
  have hnt : Nontrivial V := ⟨⟨v, 0, hv.ne_zero⟩⟩
  have hbot_ne_top : (⊥ : LieSubmodule K L V) ≠ ⊤ := by
    intro h
    have hvmem : v ∈ (⊥ : LieSubmodule K L V) := by
      rw [h]
      exact LieSubmodule.mem_top v
    exact hv.ne_zero ((LieSubmodule.mem_bot v).mp hvmem)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
      eq_bot_or_eq_top := fun N => ?_ }
  by_contra hN
  push Not at hN
  obtain ⟨hNbot, hNtop⟩ := hN
  obtain ⟨N', hcomp⟩ := TauCeti.exists_isCompl_of_isKilling (K := K) (L := L) (M := V) N
  have hN'bot : N' ≠ ⊥ := by
    intro h0
    apply hNtop
    have hsup := hcomp.sup_eq_top
    rwa [h0, sup_bot_eq] at hsup
  have hntN : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K L V).mpr hNbot
  have hntN' : Nontrivial N' := (LieSubmodule.nontrivial_iff_ne_bot K L V).mpr hN'bot
  obtain ⟨mu₁, w₁, hw₁⟩ := TauCeti.exists_isHighestWeightVector (M := N) b
  obtain ⟨mu₂, w₂, hw₂⟩ := TauCeti.exists_isHighestWeightVector (M := N') b
  obtain ⟨c₁, hc₁⟩ := hunique mu₁ (w₁ : V) (TauCeti.isHighestWeightVector_coe_iff.mpr hw₁)
  obtain ⟨c₂, hc₂⟩ := hunique mu₂ (w₂ : V) (TauCeti.isHighestWeightVector_coe_iff.mpr hw₂)
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    apply hw₁.ne_zero
    apply Subtype.ext
    simpa [h0] using hc₁
  have hc₂0 : c₂ ≠ 0 := by
    intro h0
    apply hw₂.ne_zero
    apply Subtype.ext
    simpa [h0] using hc₂
  have hvN : v ∈ N := by
    have hsmul : c₁⁻¹ • (w₁ : V) ∈ N := N.smul_mem c₁⁻¹ w₁.2
    rwa [hc₁, inv_smul_smul₀ hc₁0] at hsmul
  have hvN' : v ∈ N' := by
    have hsmul : c₂⁻¹ • (w₂ : V) ∈ N' := N'.smul_mem c₂⁻¹ w₂.2
    rwa [hc₂, inv_smul_smul₀ hc₂0] at hsmul
  have hvBot : v ∈ (⊥ : LieSubmodule K L V) := by
    rw [← hcomp.inf_eq_bot]
    exact ⟨hvN, hvN'⟩
  exact hv.ne_zero ((LieSubmodule.mem_bot v).mp hvBot)

end Semisimple

section ProdSubmodules

variable {K : Type*} [CommRing K]
variable {L : Type*} [LieRing L]

/-- Every proper submodule of the external direct sum `U × V` of two non-isomorphic irreducible
Lie modules is `⊥`, the image of `U`, or the image of `V`. -/
theorem eq_bot_or_eq_left_or_eq_right_of_isIrreducible_prod
    {U V : Type*} [AddCommGroup U] [Module K U] [LieRingModule L U]
    [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule.IsIrreducible K L U] [LieModule.IsIrreducible K L V]
    (hiso : IsEmpty (U ≃ₗ⁅K,L⁆ V))
    {N : LieSubmodule K L (U × V)} (hN : N ≠ ⊤) :
    N = ⊥ ∨
      N = LieSubmodule.map (TauCeti.LieModuleHom.inl K L U V) ⊤ ∨
      N = LieSubmodule.map (TauCeti.LieModuleHom.inr K L U V) ⊤ := by
  let N₁ : LieSubmodule K L U := N.comap (TauCeti.LieModuleHom.inl K L U V)
  let N₂ : LieSubmodule K L V := N.comap (TauCeti.LieModuleHom.inr K L U V)
  rcases IsSimpleOrder.eq_bot_or_eq_top N₁ with h1 | h1 <;>
    rcases IsSimpleOrder.eq_bot_or_eq_top N₂ with h2 | h2
  · left
    ext ⟨u, v⟩
    simp only [LieSubmodule.mem_bot, Prod.mk_eq_zero]
    constructor
    · intro huv
      by_contra hne
      have hu : u ≠ 0 := by
        intro hu0
        subst hu0
        have hv : v ≠ 0 := fun hv0 => hne ⟨rfl, hv0⟩
        have hv2 : v ∈ N₂ := by
          change TauCeti.LieModuleHom.inr K L U V v ∈ N
          simpa [TauCeti.LieModuleHom.inr_apply] using huv
        rw [h2, LieSubmodule.mem_bot] at hv2
        exact hv hv2
      have hv : v ≠ 0 := by
        intro hv0
        subst hv0
        have hu1 : u ∈ N₁ := by
          change TauCeti.LieModuleHom.inl K L U V u ∈ N
          simpa [TauCeti.LieModuleHom.inl_apply] using huv
        rw [h1, LieSubmodule.mem_bot] at hu1
        exact hu hu1
      have hsurj₁ : Function.Surjective N.prodFst :=
        N.prodFst_surjective_of_mem_of_ne_zero huv hu
      have hsurj₂ : Function.Surjective N.prodSnd :=
        N.prodSnd_surjective_of_mem_of_ne_zero huv hv
      have hinj₁ : Function.Injective N.prodFst := by
        intro p q hpq
        have hdiff : ((p : U × V) - (q : U × V)) ∈ N := N.sub_mem p.2 q.2
        have h1eq : ((p : U × V) - (q : U × V)).1 = 0 := sub_eq_zero.mpr (by simpa using hpq)
        have h2mem : ((p : U × V) - (q : U × V)).2 ∈ N₂ := by
          change TauCeti.LieModuleHom.inr K L U V ((p : U × V) - (q : U × V)).2 ∈ N
          rw [TauCeti.LieModuleHom.inr_apply]
          have hpair : (0, ((p : U × V) - (q : U × V)).2) = (p : U × V) - (q : U × V) :=
            Prod.ext h1eq.symm rfl
          rwa [hpair]
        rw [h2, LieSubmodule.mem_bot] at h2mem
        exact Subtype.ext (sub_eq_zero.mp (Prod.ext h1eq h2mem))
      have hinj₂ : Function.Injective N.prodSnd := by
        intro p q hpq
        have hdiff : ((p : U × V) - (q : U × V)) ∈ N := N.sub_mem p.2 q.2
        have h2eq : ((p : U × V) - (q : U × V)).2 = 0 := sub_eq_zero.mpr (by simpa using hpq)
        have h1mem : ((p : U × V) - (q : U × V)).1 ∈ N₁ := by
          change TauCeti.LieModuleHom.inl K L U V ((p : U × V) - (q : U × V)).1 ∈ N
          rw [TauCeti.LieModuleHom.inl_apply]
          have hpair : (((p : U × V) - (q : U × V)).1, 0) = (p : U × V) - (q : U × V) :=
            Prod.ext rfl h2eq.symm
          rwa [hpair]
        rw [h1, LieSubmodule.mem_bot] at h1mem
        exact Subtype.ext (sub_eq_zero.mp (Prod.ext h1mem h2eq))
      exact hiso.false ((TauCeti.LieModuleEquiv.ofBijective N.prodFst ⟨hinj₁, hsurj₁⟩).symm.trans
        (TauCeti.LieModuleEquiv.ofBijective N.prodSnd ⟨hinj₂, hsurj₂⟩))
    · rintro ⟨rfl, rfl⟩
      exact N.zero_mem
  · right; right
    ext ⟨u, v⟩
    constructor
    · intro huv
      have hv : (0, v) ∈ N := by
        have hv2 : v ∈ N₂ := by rw [h2]; exact LieSubmodule.mem_top v
        simpa [N₂, TauCeti.LieModuleHom.inr_apply] using hv2
      have hu0 : u = 0 := by
        have hu1 : u ∈ N₁ := by
          change TauCeti.LieModuleHom.inl K L U V u ∈ N
          rw [TauCeti.LieModuleHom.inl_apply]
          have hsub : (u, v) - (0, v) = (u, 0) := by simp
          rw [← hsub]
          exact N.sub_mem huv hv
        rw [h1, LieSubmodule.mem_bot] at hu1
        exact hu1
      subst hu0
      exact ⟨v, LieSubmodule.mem_top v, by simp [TauCeti.LieModuleHom.inr_apply]⟩
    · rintro ⟨w, -, hw⟩
      have hw2 : w ∈ N₂ := by rw [h2]; exact LieSubmodule.mem_top w
      have hmem : TauCeti.LieModuleHom.inr K L U V w ∈ N := hw2
      have hw' : TauCeti.LieModuleHom.inr K L U V w = (u, v) := hw
      rwa [hw'] at hmem
  · right; left
    ext ⟨u, v⟩
    constructor
    · intro huv
      have hu : (u, 0) ∈ N := by
        have hu1 : u ∈ N₁ := by rw [h1]; exact LieSubmodule.mem_top u
        simpa [N₁, TauCeti.LieModuleHom.inl_apply] using hu1
      have hv0 : v = 0 := by
        have hv2 : v ∈ N₂ := by
          change TauCeti.LieModuleHom.inr K L U V v ∈ N
          rw [TauCeti.LieModuleHom.inr_apply]
          have hsub : (u, v) - (u, 0) = (0, v) := by simp
          rw [← hsub]
          exact N.sub_mem huv hu
        rw [h2, LieSubmodule.mem_bot] at hv2
        exact hv2
      subst hv0
      exact ⟨u, LieSubmodule.mem_top u, by simp [TauCeti.LieModuleHom.inl_apply]⟩
    · rintro ⟨w, -, hw⟩
      have hw1 : w ∈ N₁ := by rw [h1]; exact LieSubmodule.mem_top w
      have hmem : TauCeti.LieModuleHom.inl K L U V w ∈ N := hw1
      have hw' : TauCeti.LieModuleHom.inl K L U V w = (u, v) := hw
      rwa [hw'] at hmem
  · exact absurd (TauCeti.eq_top_of_comap_inl_eq_top_of_comap_inr_eq_top h1 h2) hN

private noncomputable def prodEquivOfIsCompl
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W]
    {M N : LieSubmodule K L W} (hcomp : IsCompl M N) :
    (M × N) ≃ₗ⁅K,L⁆ W := by
  let f : (M × N) →ₗ⁅K,L⁆ W :=
    { toFun := fun p => (p.1 : W) + (p.2 : W)
      map_add' := fun p q => by
        change ((p.1 : W) + (q.1 : W)) + ((p.2 : W) + (q.2 : W)) =
          ((p.1 : W) + (p.2 : W)) + ((q.1 : W) + (q.2 : W))
        abel
      map_smul' := fun r p => by
        change r • (p.1 : W) + r • (p.2 : W) = r • ((p.1 : W) + (p.2 : W))
        rw [smul_add]
      map_lie' := fun {x} {p} => by
        change ⁅x, (p.1 : W)⁆ + ⁅x, (p.2 : W)⁆ = ⁅x, (p.1 : W) + (p.2 : W)⁆
        rw [lie_add] }
  refine TauCeti.LieModuleEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q hpq
    have hsum : ((p.1 : W) - (q.1 : W)) + ((p.2 : W) - (q.2 : W)) = 0 := by
      have h1 : ((p.1 : W) + (p.2 : W)) - ((q.1 : W) + (q.2 : W)) = 0 := sub_eq_zero.mpr hpq
      simpa only [add_sub_add_comm] using h1
    have hmemM : (p.1 : W) - (q.1 : W) ∈ M := M.sub_mem p.1.2 q.1.2
    have hmemN : (p.1 : W) - (q.1 : W) ∈ N := by
      have heq : (p.1 : W) - (q.1 : W) = -((p.2 : W) - (q.2 : W)) := eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact N.neg_mem (N.sub_mem p.2.2 q.2.2)
    have hzero1 : (p.1 : W) - (q.1 : W) = 0 := by
      have hbot : (p.1 : W) - (q.1 : W) ∈ (⊥ : LieSubmodule K L W) := by
        rw [← hcomp.inf_eq_bot]
        exact ⟨hmemM, hmemN⟩
      exact (LieSubmodule.mem_bot _).mp hbot
    have hzero2 : (p.2 : W) - (q.2 : W) = 0 := by
      rw [hzero1, zero_add] at hsum
      exact hsum
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero1)) (Subtype.ext (sub_eq_zero.mp hzero2))
  · intro w
    have hw : w ∈ (M ⊔ N : LieSubmodule K L W).toSubmodule := by
      rw [hcomp.sup_eq_top]
      exact Submodule.mem_top
    rw [LieSubmodule.sup_toSubmodule] at hw
    obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp hw
    exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), hmn⟩

private theorem prodEquivOfIsCompl_apply
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W]
    {M N : LieSubmodule K L W} (hcomp : IsCompl M N) (p : M × N) :
    prodEquivOfIsCompl hcomp p = (p.1 : W) + (p.2 : W) :=
  TauCeti.LieModuleEquiv.ofBijective_apply _ _ p

/-- Internal direct-sum form of the submodule classification: if `W = M ⊕ N` with `M` and `N`
non-isomorphic irreducible Lie submodules, then the only Lie submodules of `W` are `⊥`, `M`, `N`,
and `⊤`. -/
theorem eq_bot_or_eq_or_eq_or_top_of_isCompl_isIrreducible
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W]
    {M N : LieSubmodule K L W} (hcomp : IsCompl M N)
    (hM : LieModule.IsIrreducible K L M) (hN : LieModule.IsIrreducible K L N)
    (hiso : IsEmpty (M ≃ₗ⁅K,L⁆ N)) (P : LieSubmodule K L W) :
    P = ⊥ ∨ P = M ∨ P = N ∨ P = ⊤ := by
  classical
  let e : (M × N) ≃ₗ⁅K,L⁆ W := prodEquivOfIsCompl hcomp
  have he_apply : ∀ p : M × N, e p = (p.1 : W) + (p.2 : W) := prodEquivOfIsCompl_apply hcomp
  let Q : LieSubmodule K L (M × N) := P.comap (e : (M × N) →ₗ⁅K,L⁆ W)
  by_cases hQ : Q = ⊤
  · right; right; right
    ext w
    simp only [LieSubmodule.mem_top, iff_true]
    have hw : e.symm w ∈ Q := by rw [hQ]; exact LieSubmodule.mem_top _
    change e (e.symm w) ∈ P at hw
    simpa using hw
  · rcases eq_bot_or_eq_left_or_eq_right_of_isIrreducible_prod hiso hQ with hQbot | hQl | hQr
    · left
      ext w
      simp only [LieSubmodule.mem_bot]
      constructor
      · intro hw
        have hmem : e.symm w ∈ Q := by
          change e (e.symm w) ∈ P
          simpa using hw
        rw [hQbot, LieSubmodule.mem_bot] at hmem
        simpa using congrArg e hmem
      · rintro rfl
        exact P.zero_mem
    · right; left
      ext w
      constructor
      · intro hw
        have hmem : e.symm w ∈ Q := by
          change e (e.symm w) ∈ P
          simpa using hw
        rw [hQl] at hmem
        obtain ⟨m, -, hm⟩ := hmem
        have hw' : w = (m : W) := by
          have h1 := congrArg e hm.symm
          rw [e.apply_symm_apply] at h1
          simpa [he_apply, TauCeti.LieModuleHom.inl_apply] using h1
        rw [hw']
        exact m.2
      · intro hw
        have hmem : (⟨w, hw⟩, (0 : N)) ∈ Q := by
          rw [hQl]
          exact ⟨⟨w, hw⟩, LieSubmodule.mem_top _, by simp [TauCeti.LieModuleHom.inl_apply]⟩
        change e (⟨w, hw⟩, (0 : N)) ∈ P at hmem
        simpa [he_apply] using hmem
    · right; right; left
      ext w
      constructor
      · intro hw
        have hmem : e.symm w ∈ Q := by
          change e (e.symm w) ∈ P
          simpa using hw
        rw [hQr] at hmem
        obtain ⟨n, -, hn⟩ := hmem
        have hw' : w = (n : W) := by
          have h1 := congrArg e hn.symm
          rw [e.apply_symm_apply] at h1
          simpa [he_apply, TauCeti.LieModuleHom.inr_apply] using h1
        rw [hw']
        exact n.2
      · intro hw
        have hmem : ((0 : M), ⟨w, hw⟩) ∈ Q := by
          rw [hQr]
          exact ⟨⟨w, hw⟩, LieSubmodule.mem_top _, by simp [TauCeti.LieModuleHom.inr_apply]⟩
        change e ((0 : M), ⟨w, hw⟩) ∈ P at hmem
        simpa [he_apply] using hmem

end ProdSubmodules

/-! ### Part B: $\mathfrak{gl}_n$ / $\mathfrak{sl}_n$ Bridge Lemmas -/

section GlSlBridge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The special linear Lie algebra `sl (Fin n) K` is Killing-semisimple over any field of
characteristic zero. -/
theorem isKilling_sl (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin n) K) :=
  (LieAlgebra.hasTrivialRadical_iff_isKilling K (LieAlgebra.SpecialLinear.sl (Fin n) K)).mp
    (TauCeti.instHasTrivialRadicalSl K (Fin n))

/-- A finite-dimensional `gl_n`-module over an algebraically closed field of characteristic zero
on which the identity matrix acts as a scalar and which admits a unique `gl_n`-highest-weight
vector up to scalars is irreducible over `gl_n`. -/
theorem isIrreducible_of_unique_glHighestWeightVector
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] [FiniteDimensional K M]
    (hcent : ∃ c : K, ∀ m : M, ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m)
    (huniq : ∃ (mu : Fin n → K) (v : M), TauCeti.IsGlHighestWeightVector mu v ∧
      ∀ (nu : Fin n → K) (w : M),
        TauCeti.IsGlHighestWeightVector nu w → ∃ a : K, w = a • v) :
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M := by
  obtain ⟨c, hc⟩ := hcent
  obtain ⟨mu, v, hv, hunique⟩ := huniq
  have hbot_ne_top : (⊥ : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) ≠ ⊤ := by
    intro h
    have hvmem : v ∈ (⊥ : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) := by
      rw [h]
      exact LieSubmodule.mem_top v
    exact hv.ne_zero ((LieSubmodule.mem_bot v).mp hvmem)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
      eq_bot_or_eq_top := fun N => ?_ }
  by_contra hN
  push Not at hN
  obtain ⟨hNbot, hNtop⟩ := hN
  have hZ : ∀ z ∈ LieAlgebra.center K (Matrix (Fin n) (Fin n) K),
      ∃ r : K, ∀ m : M, ⁅z, m⁆ = r • m := by
    intro z hz
    obtain ⟨t, rfl⟩ := TauCeti.mem_center_matrix_iff.mp hz
    exact ⟨t * c, fun m => by rw [smul_lie, hc, smul_smul]⟩
  obtain ⟨N', hcomp⟩ := TauCeti.exists_isCompl_of_forall_center_lie_eq_smul hZ N
  have hN'bot : N' ≠ ⊥ := by
    intro h0
    apply hNtop
    have hsup := hcomp.sup_eq_top
    rwa [h0, sup_bot_eq] at hsup
  have hntN : Nontrivial N :=
    (LieSubmodule.nontrivial_iff_ne_bot K (Matrix (Fin n) (Fin n) K) M).mpr hNbot
  have hntN' : Nontrivial N' :=
    (LieSubmodule.nontrivial_iff_ne_bot K (Matrix (Fin n) (Fin n) K) M).mpr hN'bot
  obtain ⟨mu₁, w₁, hw₁⟩ := TauCeti.exists_isGlHighestWeightVector (K := K) (n := Fin n) (M := N)
  obtain ⟨mu₂, w₂, hw₂⟩ := TauCeti.exists_isGlHighestWeightVector (K := K) (n := Fin n) (M := N')
  obtain ⟨a₁, ha₁⟩ := hunique mu₁ (w₁ : M) (TauCeti.isGlHighestWeightVector_coe_iff.mpr hw₁)
  obtain ⟨a₂, ha₂⟩ := hunique mu₂ (w₂ : M) (TauCeti.isGlHighestWeightVector_coe_iff.mpr hw₂)
  have ha₁0 : a₁ ≠ 0 := by
    intro h0
    apply hw₁.ne_zero
    apply Subtype.ext
    simpa [h0] using ha₁
  have ha₂0 : a₂ ≠ 0 := by
    intro h0
    apply hw₂.ne_zero
    apply Subtype.ext
    simpa [h0] using ha₂
  have hvN : v ∈ N := by
    have hsmul : a₁⁻¹ • (w₁ : M) ∈ N := N.smul_mem a₁⁻¹ w₁.2
    rwa [ha₁, inv_smul_smul₀ ha₁0] at hsmul
  have hvN' : v ∈ N' := by
    have hsmul : a₂⁻¹ • (w₂ : M) ∈ N' := N'.smul_mem a₂⁻¹ w₂.2
    rwa [ha₂, inv_smul_smul₀ ha₂0] at hsmul
  have hvBot : v ∈ (⊥ : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) := by
    rw [← hcomp.inf_eq_bot]
    exact ⟨hvN, hvN'⟩
  exact hv.ne_zero ((LieSubmodule.mem_bot v).mp hvBot)

/-- A finite-dimensional `gl_n`-module over an algebraically closed field of characteristic zero
on which the identity matrix acts as a scalar and which admits a unique `gl_n`-highest-weight
vector up to scalars is irreducible upon restriction to `sl_n`. -/
theorem isIrreducible_sl_of_unique_glHighestWeightVector
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] [FiniteDimensional K M]
    (hcent : ∃ c : K, ∀ m : M, ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m)
    (huniq : ∃ (mu : Fin n → K) (v : M), TauCeti.IsGlHighestWeightVector mu v ∧
      ∀ (nu : Fin n → K) (w : M),
        TauCeti.IsGlHighestWeightVector nu w → ∃ a : K, w = a • v) :
    LieModule.IsIrreducible K (LieAlgebra.SpecialLinear.sl (Fin n) K) M := by
  have hirr := isIrreducible_of_unique_glHighestWeightVector hcent huniq
  obtain ⟨c, hc⟩ := hcent
  exact TauCeti.isIrreducible_restrict_sl_of_forall_one_lie_eq_smul
    (fun hn => Nat.cast_ne_zero.mpr hn) hc

/-- The canonical `sl_n`-module equivalence between a trace-twisted `gl_n`-module
`TauCeti.GlTraceTwist (Fin n) c M` and `M`: every matrix in `sl_n` has zero trace, so the twist
term vanishes on `sl_n`. -/
def glTraceTwistSlEquiv {K : Type*} [CommRing K] {n : ℕ} (c : K) (M : Type*)
    [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] :
    TauCeti.GlTraceTwist (Fin n) c M ≃ₗ⁅K,LieAlgebra.SpecialLinear.sl (Fin n) K⁆ M :=
  { toFun := TauCeti.GlTraceTwist.ofTwist
    invFun := TauCeti.GlTraceTwist.toTwist (Fin n) c
    left_inv := TauCeti.GlTraceTwist.toTwist_ofTwist
    right_inv := TauCeti.GlTraceTwist.ofTwist_toTwist
    map_add' := TauCeti.GlTraceTwist.ofTwist_add
    map_smul' := fun r m => TauCeti.GlTraceTwist.ofTwist_smul r m
    map_lie' := fun {A} {m} => by
      change TauCeti.GlTraceTwist.ofTwist ⁅(A : Matrix (Fin n) (Fin n) K), m⁆ =
        ⁅(A : Matrix (Fin n) (Fin n) K), TauCeti.GlTraceTwist.ofTwist m⁆
      have htr : (A : Matrix (Fin n) (Fin n) K).trace = 0 := A.property
      rw [TauCeti.GlTraceTwist.ofTwist_lie, htr, mul_zero, zero_smul, add_zero] }

@[simp]
theorem glTraceTwistSlEquiv_apply {K : Type*} [CommRing K] {n : ℕ} (c : K) (M : Type*)
    [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] (m : TauCeti.GlTraceTwist (Fin n) c M) :
    glTraceTwistSlEquiv c M m = TauCeti.GlTraceTwist.ofTwist m := by
  rfl

@[simp]
theorem glTraceTwistSlEquiv_symm_apply {K : Type*} [CommRing K] {n : ℕ} (c : K) (M : Type*)
    [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] (m : M) :
    (glTraceTwistSlEquiv c M).symm m = TauCeti.GlTraceTwist.toTwist (Fin n) c m := by
  rfl

private theorem isIrreducible_glTraceTwist {K : Type*} [CommRing K] {n : ℕ} (c : K) {M : Type*}
    [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M] :
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (TauCeti.GlTraceTwist (Fin n) c M) := by
  have hntM : Nontrivial M := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    apply (bot_ne_top : (⊥ : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) ≠ ⊤)
    ext x
    simp [Subsingleton.elim x 0]
  have hnt : Nontrivial (TauCeti.GlTraceTwist (Fin n) c M) := inferInstance
  have hbot_ne_top :
      (⊥ : LieSubmodule K (Matrix (Fin n) (Fin n) K) (TauCeti.GlTraceTwist (Fin n) c M)) ≠ ⊤ := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : TauCeti.GlTraceTwist (Fin n) c M)
    have hmem : x ∈ (⊥ : LieSubmodule K (Matrix (Fin n) (Fin n) K)
        (TauCeti.GlTraceTwist (Fin n) c M)) := by
      rw [h]
      exact LieSubmodule.mem_top x
    exact hx ((LieSubmodule.mem_bot x).mp hmem)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
      eq_bot_or_eq_top := fun N => ?_ }
  let N' : LieSubmodule K (Matrix (Fin n) (Fin n) K) M :=
    { carrier := {m : M | TauCeti.GlTraceTwist.toTwist (Fin n) c m ∈ N}
      zero_mem' := by
        change TauCeti.GlTraceTwist.toTwist (Fin n) c (0 : M) ∈ N
        have h0 : TauCeti.GlTraceTwist.toTwist (Fin n) c (0 : M) = 0 :=
          TauCeti.GlTraceTwist.ofTwist_injective
            (by rw [TauCeti.GlTraceTwist.ofTwist_toTwist, TauCeti.GlTraceTwist.ofTwist_zero])
        rw [h0]
        exact N.zero_mem
      add_mem' := fun {a} {b} ha hb => by
        change TauCeti.GlTraceTwist.toTwist (Fin n) c (a + b) ∈ N
        have hadd : TauCeti.GlTraceTwist.toTwist (Fin n) c (a + b) =
            TauCeti.GlTraceTwist.toTwist (Fin n) c a +
            TauCeti.GlTraceTwist.toTwist (Fin n) c b :=
          TauCeti.GlTraceTwist.ofTwist_injective
            (by rw [TauCeti.GlTraceTwist.ofTwist_add, TauCeti.GlTraceTwist.ofTwist_toTwist,
              TauCeti.GlTraceTwist.ofTwist_toTwist, TauCeti.GlTraceTwist.ofTwist_toTwist])
        rw [hadd]
        exact N.add_mem ha hb
      smul_mem' := fun r {a} ha => by
        change TauCeti.GlTraceTwist.toTwist (Fin n) c (r • a) ∈ N
        have hsmul : TauCeti.GlTraceTwist.toTwist (Fin n) c (r • a) =
            r • TauCeti.GlTraceTwist.toTwist (Fin n) c a :=
          TauCeti.GlTraceTwist.ofTwist_injective
            (by rw [TauCeti.GlTraceTwist.ofTwist_smul, TauCeti.GlTraceTwist.ofTwist_toTwist,
              TauCeti.GlTraceTwist.ofTwist_toTwist])
        rw [hsmul]
        exact N.smul_mem r ha
      lie_mem := fun {A} {m} hm => by
        change TauCeti.GlTraceTwist.toTwist (Fin n) c ⁅A, m⁆ ∈ N
        have hofSub : ∀ x y : TauCeti.GlTraceTwist (Fin n) c M,
            TauCeti.GlTraceTwist.ofTwist (x - y) =
              TauCeti.GlTraceTwist.ofTwist x - TauCeti.GlTraceTwist.ofTwist y := fun x y =>
          eq_sub_of_add_eq (by rw [← TauCeti.GlTraceTwist.ofTwist_add, sub_add_cancel])
        have hlie : TauCeti.GlTraceTwist.toTwist (Fin n) c ⁅A, m⁆ =
            ⁅A, TauCeti.GlTraceTwist.toTwist (Fin n) c m⁆ -
            (c * A.trace) • TauCeti.GlTraceTwist.toTwist (Fin n) c m := by
          apply TauCeti.GlTraceTwist.ofTwist_injective
          rw [TauCeti.GlTraceTwist.ofTwist_toTwist, hofSub,
            TauCeti.GlTraceTwist.ofTwist_lie, TauCeti.GlTraceTwist.ofTwist_smul,
            TauCeti.GlTraceTwist.ofTwist_toTwist, add_sub_cancel_right]
        rw [hlie]
        exact N.sub_mem (N.lie_mem hm) (N.smul_mem (c * A.trace) hm) }
  rcases IsSimpleOrder.eq_bot_or_eq_top N' with hbot | htop
  · left
    ext x
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hx
      have hmem : TauCeti.GlTraceTwist.ofTwist x ∈ N' := by
        change TauCeti.GlTraceTwist.toTwist (Fin n) c (TauCeti.GlTraceTwist.ofTwist x) ∈ N
        rwa [TauCeti.GlTraceTwist.toTwist_ofTwist]
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact TauCeti.GlTraceTwist.ofTwist_injective
        (hmem.trans TauCeti.GlTraceTwist.ofTwist_zero.symm)
    · rintro rfl
      exact N.zero_mem
  · right
    ext x
    simp only [LieSubmodule.mem_top, iff_true]
    have hmem : TauCeti.GlTraceTwist.ofTwist x ∈ N' := by
      rw [htop]
      exact LieSubmodule.mem_top _
    change TauCeti.GlTraceTwist.toTwist (Fin n) c (TauCeti.GlTraceTwist.ofTwist x) ∈ N at hmem
    rwa [TauCeti.GlTraceTwist.toTwist_ofTwist] at hmem

private def restrictSlEquiv {K : Type*} [CommRing K] {n : ℕ} {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₁]
    [AddCommGroup M₂] [Module K M₂]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₂]
    (e : M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂) :
    M₁ ≃ₗ⁅K,LieAlgebra.SpecialLinear.sl (Fin n) K⁆ M₂ :=
  { e.toLinearEquiv with
    map_lie' := fun {A} {m} => by
      change e ⁅(A : Matrix (Fin n) (Fin n) K), m⁆ =
        ⁅(A : Matrix (Fin n) (Fin n) K), e m⁆
      exact e.map_lie (A : Matrix (Fin n) (Fin n) K) m }

private def upgradeGlEquivOfCentralScalar {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₁]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₁]
    [AddCommGroup M₂] [Module K M₂]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₂]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₂]
    (c : K)
    (hM₁ : ∀ m : M₁, ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m)
    (hM₂ : ∀ m : M₂, ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = c • m)
    (e : M₁ ≃ₗ⁅K,LieAlgebra.SpecialLinear.sl (Fin n) K⁆ M₂) :
    M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂ :=
  { e.toLinearEquiv with
    map_lie' := fun {A} {m} => by
      change e ⁅A, m⁆ = ⁅A, e m⁆
      obtain ⟨X, r, hA⟩ := TauCeti.exists_sl_add_smul_one_eq (n := Fin n)
        (fun _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) A
      have hX : e ⁅(X : Matrix (Fin n) (Fin n) K), m⁆ =
          ⁅(X : Matrix (Fin n) (Fin n) K), e m⁆ := by
        simpa only [LieSubalgebra.coe_bracket_of_module, LieModuleEquiv.coe_toLieModuleHom]
          using e.map_lie X m
      simp only [← hA, add_lie, map_add, hX, smul_lie, hM₁, hM₂, map_smul] }

/-- Two irreducible `gl_n`-modules carrying highest-weight vectors of weights `mu₁` and `mu₂`
are isomorphic as `sl_n`-modules if and only if `mu₂ - mu₁` is a constant function on `Fin n`. -/
theorem nonempty_slEquiv_iff_exists_add_const_of_isGlHighestWeightVector
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₁]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₁]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M₁]
    [AddCommGroup M₂] [Module K M₂]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M₂]
    [LieModule K (Matrix (Fin n) (Fin n) K) M₂]
    [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M₂]
    {mu₁ mu₂ : Fin n → K} {v₁ : M₁} {v₂ : M₂}
    (hv₁ : TauCeti.IsGlHighestWeightVector mu₁ v₁)
    (hv₂ : TauCeti.IsGlHighestWeightVector mu₂ v₂) :
    Nonempty (M₁ ≃ₗ⁅K,LieAlgebra.SpecialLinear.sl (Fin n) K⁆ M₂) ↔
      ∃ c : K, ∀ i : Fin n, mu₁ i + c = mu₂ i := by
  constructor
  · rintro ⟨e⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, fun i => Fin.elim0 i⟩
    · have hM₁ := TauCeti.forall_one_lie_eq_sum_smul_of_isGlHighestWeightVector hv₁
      have hM₂ := TauCeti.forall_one_lie_eq_sum_smul_of_isGlHighestWeightVector hv₂
      let c : K := (∑ i : Fin n, mu₂ i - ∑ i : Fin n, mu₁ i) / (n : K)
      have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have htwist : ∀ m : TauCeti.GlTraceTwist (Fin n) c M₁,
          ⁅(1 : Matrix (Fin n) (Fin n) K), m⁆ = (∑ i : Fin n, mu₂ i) • m := by
        intro m
        apply TauCeti.GlTraceTwist.ofTwist_injective
        rw [TauCeti.GlTraceTwist.ofTwist_lie, TauCeti.GlTraceTwist.ofTwist_smul, hM₁,
          Matrix.trace_one, Fintype.card_fin, ← add_smul]
        congr 1
        dsimp [c]
        rw [div_mul_cancel₀ _ hnK, add_sub_cancel]
      let eSl : TauCeti.GlTraceTwist (Fin n) c M₁ ≃ₗ⁅K,LieAlgebra.SpecialLinear.sl (Fin n) K⁆ M₂ :=
        (glTraceTwistSlEquiv c M₁).trans e
      let eGl : TauCeti.GlTraceTwist (Fin n) c M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂ :=
        upgradeGlEquivOfCentralScalar (∑ i : Fin n, mu₂ i) htwist hM₂ eSl
      have hv₁' : TauCeti.IsGlHighestWeightVector (fun i => mu₁ i + c)
          (eGl (TauCeti.GlTraceTwist.toTwist (Fin n) c v₁)) :=
        (TauCeti.isGlHighestWeightVector_toTwist hv₁).congr eGl
      have hweq : (fun i => mu₁ i + c) = mu₂ := hv₂.weight_eq_of_isIrreducible hv₁'
      exact ⟨c, fun i => congrFun hweq i⟩
  · rintro ⟨c, hc⟩
    have hirr : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
        (TauCeti.GlTraceTwist (Fin n) c M₁) := isIrreducible_glTraceTwist c
    have hv₁' : TauCeti.IsGlHighestWeightVector mu₂
        (TauCeti.GlTraceTwist.toTwist (Fin n) c v₁) := by
      have hfun : (fun i => mu₁ i + c) = mu₂ := funext hc
      rw [← hfun]
      exact TauCeti.isGlHighestWeightVector_toTwist hv₁
    let eGl : TauCeti.GlTraceTwist (Fin n) c M₁ ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆ M₂ :=
      TauCeti.lieModuleEquivOfIsGlHighestWeightVector hv₁' hv₂
    exact ⟨(glTraceTwistSlEquiv c M₁).symm.trans (restrictSlEquiv eGl)⟩

end GlSlBridge

end

end Papers.arxiv_2505_21709
