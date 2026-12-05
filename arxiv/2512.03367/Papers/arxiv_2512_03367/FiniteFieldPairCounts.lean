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

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2512_03367.NilpotentPairsAndBalance

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Submodule.Prod

/-!
# Finite-Field Enumeration of Nilpotent Endomorphisms, Rank-$r$ Maps, and Nilpotent Pairs

This module formalizes the single-space Leinster bijection, the Fine--Herstein count of nilpotent
endomorphisms, Gaussian $q$-binomial product formulas, enumeration of rank-$r$ linear maps, and the
rank-stratified and operator-sum formulas for nilpotent pairs over finite fields from Section 3.3
of `arXiv:2512.03367v1` under standard Lean axioms:

- **Single-space Leinster bijection & Fine--Herstein theorem**: `leinsterEndEquiv`,
  `natCard_isNilpotent_end`, `natCard_isNilpotent_matrix`.
- **Gaussian $q$-binomials & rank-$r$ linear map count**: `qBinom_eq_prod_div`,
  `qBinom_rat_eq_prod_div`, `natCard_subspace_finrank_eq_qBinom`, `rankLinearMapCount`,
  `natCard_linearMap_finrank_range_eq`.
- **Nilpotent pair enumeration over $\mathbb{F}_q$**: `natCard_nilpotentPair_fiber_left`,
  `natCard_nilpotentPair_eq_sum_rankLinearMapCount`,
  `natCard_nilpotentPair_eq_sum_pow_sub_finrank_range`, together with the concrete
  $V = W = \mathbb{F}_2^1$ witness `rankLinearMapCount_ne_sum_pow_sub_finrank_range_witness` for
  the typographical subscript `;r` on the left-hand side of the operator-sum display.

## Main declarations

- `Papers.arxiv_2512_03367.leinsterEndEquiv`,
  `Papers.arxiv_2512_03367.natCard_isNilpotent_end`,
  `Papers.arxiv_2512_03367.natCard_isNilpotent_matrix`
- `Papers.arxiv_2512_03367.qBinom_eq_prod_div`,
  `Papers.arxiv_2512_03367.qBinom_rat_eq_prod_div`,
  `Papers.arxiv_2512_03367.natCard_subspace_finrank_eq_qBinom`
- `Papers.arxiv_2512_03367.rankLinearMapCount`,
  `Papers.arxiv_2512_03367.natCard_linearMap_finrank_range_eq`,
  `Papers.arxiv_2512_03367.natCard_linearMap_finrank_range_eq_qBinom`
- `Papers.arxiv_2512_03367.natCard_nilpotentPair_fiber_left`,
  `Papers.arxiv_2512_03367.natCard_nilpotentPair_eq_sum_rankLinearMapCount`,
  `Papers.arxiv_2512_03367.natCard_nilpotentPair_eq_sum_pow_sub_finrank_range`,
  `Papers.arxiv_2512_03367.natCard_nilpotentPair_eq_sum_qBinom`,
  `Papers.arxiv_2512_03367.rankLinearMapCount_ne_sum_pow_sub_finrank_range_witness`

## Source correspondence

Corresponds to Section 3.3 (`\label{subsection_nilp_pairs_bal_finite_field}`, lines 596--682) of
`arXiv:2512.03367v1` (`main.tex`):
- Equation (2): `qBinom_eq_prod_div`, `qBinom_rat_eq_prod_div`,
  `natCard_subspace_finrank_eq_qBinom`.
- Lemma 3.8 (`\label{lemma_no_rank_r_linear_maps}`, Equation (3) `\label{eq_Nmnr}`):
  `rankLinearMapCount`, `natCard_linearMap_finrank_range_eq`.
- Theorem 3.9 (`\label{thm_nilpotent_pairs_fin_field}`, Equation (4)
  `\label{eqn_nilpotent_pairs_Fq}`): `leinsterEndEquiv`, `natCard_isNilpotent_end`,
  `natCard_nilpotentPair_fiber_left`, `natCard_nilpotentPair_eq_sum_rankLinearMapCount`.
- Proposition 3.10 (lines 671--681): `natCard_nilpotentPair_eq_sum_pow_sub_finrank_range`,
  `rankLinearMapCount_ne_sum_pow_sub_finrank_range_witness`.

## Formalization Notes

- In Proposition 3.10 of `arXiv:2512.03367v1` (`main.tex` line 674), the left-hand side of the
  displayed equation is printed as $\mathcal{N}_{m,n;r}$ (the count of rank-$r$ linear maps) in
  place of $\mathcal{N}_{m,n}$ (the count of nilpotent pairs), as confirmed by the prose ("Equation
  (4) can also be written as ...") and its proof (lines 678--681). We prove the intended identity
  for $\mathcal{N}_{m,n}$ in `natCard_nilpotentPair_eq_sum_pow_sub_finrank_range` and verify in
  `rankLinearMapCount_ne_sum_pow_sub_finrank_range_witness` that for $V = W = \mathbb{F}_2^1$
  ($q = 2$, $m = n = 1$) the literal left-hand side $\mathcal{N}_{1,1;r}$ disagrees with the
  right-hand side $3$ for every $r \in \mathbb{N}$ (including $r = 0$ and $r = 1$).
-/

public section

namespace Papers.arxiv_2512_03367

private lemma end_pow_succ_apply'' {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = T ((T ^ k) x) := by
  rw [pow_succ', mul_apply_eq_comp]

private lemma end_pow_succ'_apply'' {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (k : ℕ) (x : V) : (T ^ (k + 1)) x = (T ^ k) (T x) := by
  rw [pow_succ, mul_apply_eq_comp]

private lemma end_pow_add_apply'' {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (T : Module.End K V) (a b : ℕ) (x : V) : (T ^ (a + b)) x = (T ^ a) ((T ^ b) x) := by
  rw [pow_add, mul_apply_eq_comp]

private lemma linearMap_ext_of_isCompl' {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {V₁ V₂ : Submodule K V} (hV : IsCompl V₁ V₂)
    {f f' : V →ₗ[K] W} (h₁ : ∀ x : V₁, f (x : V) = f' (x : V))
    (h₂ : ∀ y : V₂, f (y : V) = f' (y : V)) : f = f' := by
  ext v
  obtain ⟨⟨x, y⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl V₁ V₂ hV).surjective v
  change f ((x : V) + (y : V)) = f' ((x : V) + (y : V))
  rw [map_add, map_add, h₁ x, h₂ y]

private lemma sigma1_ext' {α : Type*} {β : α → Type*} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (ha : a₁ = a₂) (hb : ha ▸ b₁ = b₂) : (⟨a₁, b₁⟩ : Σ x, β x) = ⟨a₂, b₂⟩ := by
  subst ha; subst hb; rfl

/-! ### Single-Space Leinster Bijection and Fine--Herstein Nilpotent Count -/

section LeinsterAndFineHerstein

private noncomputable def shiftEndOfBasis {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) K X) : Module.End K X :=
  b.constr K fun i : Fin ℓ ↦ if h : (i : ℕ) + 1 < ℓ then b ⟨(i : ℕ) + 1, h⟩ else 0

private lemma shiftEndOfBasis_apply {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) K X) (i : Fin ℓ) :
    shiftEndOfBasis b (b i) = if h : (i : ℕ) + 1 < ℓ then b ⟨(i : ℕ) + 1, h⟩ else 0 :=
  b.constr_basis K _ i

private lemma shiftEndOfBasis_pow_zero_elem {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {m : ℕ} (b : Module.Basis (Fin (m + 1)) K X) (j : ℕ) (hj : j < m + 1) :
    ((shiftEndOfBasis b) ^ j) (b ⟨0, Nat.zero_lt_succ m⟩) = b ⟨j, hj⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [end_pow_succ_apply'', ih (Nat.lt_of_succ_lt hj), shiftEndOfBasis_apply]
    exact dite_eq_left hj

private lemma shiftEndOfBasis_pow_eq_zero {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) K X) : (shiftEndOfBasis b) ^ ℓ = 0 := by
  cases ℓ with
  | zero => exact b.ext fun i ↦ Fin.elim0 i
  | succ m =>
    have hkill : ((shiftEndOfBasis b) ^ (m + 1)) (b ⟨0, Nat.zero_lt_succ m⟩) = 0 := by
      rw [end_pow_succ_apply'', shiftEndOfBasis_pow_zero_elem b m (Nat.lt_succ_self m),
        shiftEndOfBasis_apply]
      exact dite_eq_right (Nat.lt_irrefl (m + 1))
    refine b.ext fun i ↦ ?_
    rw [← shiftEndOfBasis_pow_zero_elem b (i : ℕ) i.2, ← end_pow_add_apply'',
      show m + 1 + (i : ℕ) = (i : ℕ) + (m + 1) by omega, end_pow_add_apply'', hkill, map_zero,
      LinearMap.zero_apply]

private noncomputable def cyclicNilpotentEndEquivBasisAux (K X : Type*) [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] (ℓ : ℕ) (hℓ : Module.finrank K X = ℓ) :
    {p : Module.End K X × X // IsNilpotent p.1 ∧ cyclicSubspace p.1 p.2 = ⊤} ≃
      Module.Basis (Fin ℓ) K X where
  toFun p :=
    have hlen : nilpotencyLength p.1.1 p.1.2 = ℓ := by
      rw [← finrank_cyclicSubspace p.2.1 p.1.2, p.2.2, finrank_top, hℓ]
    ((cyclicBasis p.1.1 p.2.1 p.1.2).map
      ((LinearEquiv.ofEq _ ⊤ p.2.2).trans Submodule.topEquiv)).reindex (finCongr hlen)
  invFun b :=
    match ℓ, hℓ, b with
    | 0, hℓ0, _ =>
      have : Subsingleton X := Module.finrank_zero_iff.mp hℓ0
      ⟨(0, 0), ⟨IsNilpotent.zero, Subsingleton.elim _ _⟩⟩
    | m + 1, _, b =>
      ⟨(shiftEndOfBasis b, b ⟨0, Nat.zero_lt_succ m⟩),
        ⟨⟨m + 1, shiftEndOfBasis_pow_eq_zero b⟩, by
          rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          rw [← shiftEndOfBasis_pow_zero_elem b (i : ℕ) i.2]
          exact pow_apply_mem_cyclicSubspace _ _ i⟩⟩
  left_inv p := by
    rcases p with ⟨⟨T, x⟩, ⟨hT, htop⟩⟩
    have hlen : nilpotencyLength T x = ℓ := by
      rw [← finrank_cyclicSubspace hT x, htop, finrank_top, hℓ]
    cases ℓ with
    | zero =>
      have : Subsingleton X := Module.finrank_zero_iff.mp hℓ
      ext <;> exact Subsingleton.elim _ _
    | succ m =>
      let b : Module.Basis (Fin (m + 1)) K X :=
        ((cyclicBasis T hT x).map
          ((LinearEquiv.ofEq _ ⊤ htop).trans Submodule.topEquiv)).reindex (finCongr hlen)
      have hb : ∀ j : Fin (m + 1), b j = (T ^ (j : ℕ)) x := fun j ↦ by simp [b]
      refine Subtype.ext (Prod.ext (b.ext fun j ↦ ?_) (by simp))
      change shiftEndOfBasis b (b j) = T (b j)
      rw [shiftEndOfBasis_apply]
      split_ifs with hj
      · rw [hb ⟨(j : ℕ) + 1, hj⟩, hb j, end_pow_succ_apply'']
      · have hjm : (j : ℕ) + 1 = nilpotencyLength T x := by omega
        rw [hb j, ← end_pow_succ_apply'', hjm, pow_nilpotencyLength_apply hT x]
  right_inv b := by
    cases ℓ with
    | zero => ext i; exact Fin.elim0 i
    | succ m =>
      ext i
      dsimp only
      simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.trans_apply,
        Submodule.topEquiv_apply, LinearEquiv.coe_ofEq_apply, coe_cyclicBasis_apply,
        finCongr_symm_apply, Fin.val_cast]
      exact shiftEndOfBasis_pow_zero_elem b (i : ℕ) i.2

private noncomputable def cyclicNilpotentEndEquivBasis (K X : Type*) [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] :
    {p : Module.End K X × X // IsNilpotent p.1 ∧ cyclicSubspace p.1 p.2 = ⊤} ≃
      Module.Basis (Fin (Module.finrank K X)) K X :=
  cyclicNilpotentEndEquivBasisAux K X (Module.finrank K X) rfl

private noncomputable def glueUpperTriangularEnd {K U : Type*} [Ring K] [AddCommGroup U]
    [Module K U] {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    (T₁ : Module.End K U₁) (B : U₂ →ₗ[K] U₁) (N : Module.End K U₂) : Module.End K U :=
  (Submodule.prodEquivOfIsCompl U₁ U₂ hU).toLinearMap.comp
    (((T₁.comp (LinearMap.fst K U₁ U₂) + B.comp (LinearMap.snd K U₁ U₂)).prod
      (N.comp (LinearMap.snd K U₁ U₂))).comp
      (Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm.toLinearMap)

private lemma glueUpperTriangularEnd_apply_left {K U : Type*} [Ring K] [AddCommGroup U]
    [Module K U] {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    (T₁ : Module.End K U₁) (B : U₂ →ₗ[K] U₁) (N : Module.End K U₂) (x : U₁) :
    glueUpperTriangularEnd hU T₁ B N (x : U) = (T₁ x : U) := by
  simp [glueUpperTriangularEnd]

private lemma glueUpperTriangularEnd_apply_right {K U : Type*} [Ring K] [AddCommGroup U]
    [Module K U] {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    (T₁ : Module.End K U₁) (B : U₂ →ₗ[K] U₁) (N : Module.End K U₂) (y : U₂) :
    glueUpperTriangularEnd hU T₁ B N (y : U) = (B y : U) + (N y : U) := by
  simp [glueUpperTriangularEnd]

private lemma pow_glueUpperTriangularEnd_apply_left {K U : Type*} [Ring K] [AddCommGroup U]
    [Module K U] {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    (T₁ : Module.End K U₁) (B : U₂ →ₗ[K] U₁) (N : Module.End K U₂) (k : ℕ) (x : U₁) :
    ((glueUpperTriangularEnd hU T₁ B N) ^ k) (x : U) = ((T₁ ^ k) x : U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [end_pow_succ_apply'', ih, glueUpperTriangularEnd_apply_left, end_pow_succ_apply'']

private lemma snd_pow_glueUpperTriangularEnd {K U : Type*} [Ring K] [AddCommGroup U] [Module K U]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    (T₁ : Module.End K U₁) (B : U₂ →ₗ[K] U₁) (N : Module.End K U₂) (k : ℕ) (u : U) :
    ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm
      (((glueUpperTriangularEnd hU T₁ B N) ^ k) u)).2 =
      (N ^ k) (((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm u).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let v := ((glueUpperTriangularEnd hU T₁ B N) ^ k) u
    obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.prodEquivOfIsCompl U₁ U₂ hU).surjective v
    have hsymm : (Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm v = (x, y) :=
      (Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm_apply_eq.mpr hxy.symm
    have hy : y = (N ^ k) (((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm u).2) := by
      have h1 := ih
      change ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm v).2 = _ at h1
      rwa [hsymm] at h1
    have hTv : glueUpperTriangularEnd hU T₁ B N v =
        Submodule.prodEquivOfIsCompl U₁ U₂ hU (T₁ x + B y, N y) := by
      rw [← hxy]
      change glueUpperTriangularEnd hU T₁ B N ((x : U) + (y : U)) =
        ((T₁ x + B y : U₁) : U) + (N y : U)
      rw [map_add, glueUpperTriangularEnd_apply_left, glueUpperTriangularEnd_apply_right,
        Submodule.coe_add, add_assoc]
    rw [end_pow_succ_apply'']
    change ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm (glueUpperTriangularEnd hU T₁ B N v)).2 =
      (N ^ (k + 1)) (((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm u).2)
    rw [hTv, LinearEquiv.symm_apply_apply, hy, end_pow_succ_apply'']

private lemma isNilpotent_glueUpperTriangularEnd_iff {K U : Type*} [Ring K] [AddCommGroup U]
    [Module K U] {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂)
    (T₁ : Module.End K U₁) (B : U₂ →ₗ[K] U₁) (N : Module.End K U₂) :
    IsNilpotent (glueUpperTriangularEnd hU T₁ B N) ↔ IsNilpotent T₁ ∧ IsNilpotent N := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
    · ext x; simpa [hk] using (pow_glueUpperTriangularEnd_apply_left hU T₁ B N k x).symm
    · ext y
      simpa [hk, Submodule.prodEquivOfIsCompl_symm_apply_right] using
        (snd_pow_glueUpperTriangularEnd hU T₁ B N k (y : U)).symm
  · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨k₁ + k₂, ?_⟩
    ext u
    have hsnd : ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm
        (((glueUpperTriangularEnd hU T₁ B N) ^ k₂) u)).2 = 0 := by
      rw [snd_pow_glueUpperTriangularEnd, hk₂, LinearMap.zero_apply]
    have hmem : ((glueUpperTriangularEnd hU T₁ B N) ^ k₂) u ∈ U₁ :=
      (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U₁ U₂ hU).mp hsnd
    rw [end_pow_add_apply'']
    simpa [hk₁] using pow_glueUpperTriangularEnd_apply_left hU T₁ B N k₁ ⟨_, hmem⟩

private noncomputable def invtEndEquivBlocks {K U : Type*} [Ring K] [AddCommGroup U] [Module K U]
    {U₁ U₂ : Submodule K U} (hU : IsCompl U₁ U₂) :
    {T : Module.End K U // ∀ x ∈ U₁, T x ∈ U₁} ≃
      (Module.End K U₁ × (U₂ →ₗ[K] U₁) × Module.End K U₂) where
  toFun T :=
    (T.1.restrict T.2,
      (LinearMap.fst K U₁ U₂).comp
        ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm.toLinearMap.comp (T.1.comp U₂.subtype)),
      (LinearMap.snd K U₁ U₂).comp
        ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm.toLinearMap.comp (T.1.comp U₂.subtype)))
  invFun b :=
    ⟨glueUpperTriangularEnd hU b.1 b.2.1 b.2.2, fun x hx ↦ by
      rw [glueUpperTriangularEnd_apply_left hU b.1 b.2.1 b.2.2 ⟨x, hx⟩]
      exact (b.1 ⟨x, hx⟩).2⟩
  left_inv T := by
    refine Subtype.ext (linearMap_ext_of_isCompl' hU (fun x ↦ ?_) (fun y ↦ ?_))
    · simp [glueUpperTriangularEnd_apply_left]
    · rw [glueUpperTriangularEnd_apply_right]
      exact (Submodule.prodEquivOfIsCompl U₁ U₂ hU).apply_symm_apply (T.1 (y : U))
  right_inv b := by
    rcases b with ⟨T₁, B, N⟩
    refine Prod.ext (LinearMap.ext fun x ↦ Subtype.ext
      (glueUpperTriangularEnd_apply_left hU T₁ B N x))
      (Prod.ext (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun y ↦ ?_))
    · have hval : glueUpperTriangularEnd hU T₁ B N (y : U) =
          Submodule.prodEquivOfIsCompl U₁ U₂ hU (B y, N y) :=
        glueUpperTriangularEnd_apply_right hU T₁ B N y
      change ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm
        (glueUpperTriangularEnd hU T₁ B N (y : U))).1 = B y
      rw [hval, LinearEquiv.symm_apply_apply]
    · have hval : glueUpperTriangularEnd hU T₁ B N (y : U) =
          Submodule.prodEquivOfIsCompl U₁ U₂ hU (B y, N y) :=
        glueUpperTriangularEnd_apply_right hU T₁ B N y
      change ((Submodule.prodEquivOfIsCompl U₁ U₂ hU).symm
        (glueUpperTriangularEnd hU T₁ B N (y : U))).2 = N y
      rw [hval, LinearEquiv.symm_apply_apply]

private lemma isNilpotent_conj_iff {K X Y : Type*} [CommRing K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e : X ≃ₗ[K] Y) (N : Module.End K X) :
    IsNilpotent (e.conj N) ↔ IsNilpotent N := by
  have hpow : ∀ k : ℕ, (e.conj N) ^ k = e.conj (N ^ k) := fun k ↦ by
    induction k with
    | zero => ext y; simp [LinearEquiv.conj_apply]
    | succ k ih =>
      ext y
      rw [end_pow_succ_apply'', ih, LinearEquiv.conj_apply, LinearEquiv.conj_apply,
        LinearEquiv.conj_apply]
      simp [end_pow_succ_apply'']
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow k, hk, map_zero]⟩⟩
  ext x
  have h1 := LinearMap.congr_fun (hpow k ▸ hk) (e x)
  simpa [LinearEquiv.conj_apply] using e.injective (h1.trans e.map_zero.symm)

private lemma complNilpotent_sigma_ext {K U : Type*} [Ring K] [AddCommGroup U] [Module K U]
    {U₁ : Submodule K U} {C₁ C₂ : {C : Submodule K U // IsCompl U₁ C}}
    {N₁ : {N : Module.End K C₁.1 // IsNilpotent N}}
    {N₂ : {N : Module.End K C₂.1 // IsNilpotent N}} (hC : C₁ = C₂)
    (hN : ∀ z : C₂.1,
      ((N₁.1 ((LinearEquiv.ofEq C₂.1 C₁.1 (congrArg Subtype.val hC.symm)) z) : C₁.1) : U) =
        (N₂.1 z : U)) :
    (⟨C₁, N₁⟩ : Σ C : {C : Submodule K U // IsCompl U₁ C},
      {N : Module.End K C.1 // IsNilpotent N}) = ⟨C₂, N₂⟩ := by
  subst hC
  congr 1
  ext z
  have hz := hN z
  simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply] at hz
  exact hz

private noncomputable def complMkEquiv {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {U₁ W : Submodule K U} (hW : IsCompl U₁ W) (B : W →ₗ[K] U₁)
    (C : {C : Submodule K U // IsCompl U₁ C}) (hBC : homEquivInternalComplements hW B = C) :
    W ≃ₗ[K] C.1 :=
  (internalGraphLinearEquiv hW B).trans
    (LinearEquiv.ofEq _ _ ((coe_homEquivInternalComplements_apply hW B).symm.trans
      (congrArg Subtype.val hBC)))

private lemma complMkEquiv_coe_apply {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {U₁ W : Submodule K U} (hW : IsCompl U₁ W) (B : W →ₗ[K] U₁)
    (C : {C : Submodule K U // IsCompl U₁ C}) (hBC : homEquivInternalComplements hW B = C)
    (w : W) :
    ((complMkEquiv hW B C hBC w : C.1) : U) = (w : U) + (B w : U) := by
  simp [complMkEquiv]

private lemma conj_symm_conj_eq_of_coe_eq {K U : Type*} [CommRing K] [AddCommGroup U]
    [Module K U] {W D : Submodule K U} (e₁ e₂ : W ≃ₗ[K] D)
    (he : ∀ w : W, (e₁ w : U) = (e₂ w : U)) (N : Module.End K W) :
    e₁.symm.conj (e₂.conj N) = N := by
  have h12 : e₁ = e₂ := LinearEquiv.ext fun w ↦ Subtype.ext (he w)
  rw [h12]
  ext y
  simp [LinearEquiv.conj_apply]

private lemma conj_conj_symm_coe_eq {K U : Type*} [CommRing K] [AddCommGroup U] [Module K U]
    {W D₁ D₂ : Submodule K U} (hD : D₁ = D₂) (e₁ : W ≃ₗ[K] D₁) (e₂ : W ≃ₗ[K] D₂)
    (he : ∀ w : W, (e₁ w : U) = (e₂ w : U)) (N' : Module.End K D₂) (z : D₂) :
    ((e₁.conj (e₂.symm.conj N')
      ((LinearEquiv.ofEq D₂ D₁ hD.symm) z) : D₁) : U) = (N' z : U) := by
  subst hD
  have h12 : e₁ = e₂ := LinearEquiv.ext fun w ↦ Subtype.ext (he w)
  rw [h12]
  simp [LinearEquiv.conj_apply]

private noncomputable def complNilpotentEquiv {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {U₁ W : Submodule K U} (hW : IsCompl U₁ W) :
    ((W →ₗ[K] U₁) × {N : Module.End K W // IsNilpotent N}) ≃
      Σ C : {C : Submodule K U // IsCompl U₁ C}, {N' : Module.End K C.1 // IsNilpotent N'} where
  toFun p :=
    let eC := homEquivInternalComplements hW
    let eWC := complMkEquiv hW p.1 (eC p.1) rfl
    ⟨eC p.1, ⟨eWC.conj p.2.1, (isNilpotent_conj_iff eWC p.2.1).mpr p.2.2⟩⟩
  invFun s :=
    let eC := homEquivInternalComplements hW
    let B := eC.symm s.1
    let eWC := complMkEquiv hW B s.1 (eC.apply_symm_apply s.1)
    (B, ⟨eWC.symm.conj s.2.1, (isNilpotent_conj_iff eWC.symm s.2.1).mpr s.2.2⟩)
  left_inv := fun ⟨B, ⟨N, hN⟩⟩ ↦ by
    have hB : (homEquivInternalComplements hW).symm (homEquivInternalComplements hW B) = B :=
      (homEquivInternalComplements hW).symm_apply_apply B
    refine Prod.ext hB (Subtype.ext ?_)
    exact conj_symm_conj_eq_of_coe_eq _ _ (fun w ↦ by
      rw [complMkEquiv_coe_apply, complMkEquiv_coe_apply, hB]) N
  right_inv := fun ⟨C, ⟨N', hN'⟩⟩ ↦ by
    have hC : (homEquivInternalComplements hW) ((homEquivInternalComplements hW).symm C) = C :=
      (homEquivInternalComplements hW).apply_symm_apply C
    refine complNilpotent_sigma_ext hC fun z ↦ ?_
    exact conj_conj_symm_coe_eq (congrArg Subtype.val hC) _ _ (fun w ↦ by
      rw [complMkEquiv_coe_apply, complMkEquiv_coe_apply]) N' z

private lemma cyclicSubspace_restrict_top {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    (T : Module.End K U) (u : U) (hinv : ∀ x ∈ cyclicSubspace T u, T x ∈ cyclicSubspace T u) :
    cyclicSubspace (T.restrict hinv) ⟨u, mem_cyclicSubspace_self T u⟩ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hpow : ∀ m : ℕ, (((T.restrict hinv) ^ m)
      ⟨u, mem_cyclicSubspace_self T u⟩ : U) = (T ^ m) u := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [end_pow_succ_apply'', end_pow_succ_apply'']; exact congrArg T ih
  let U₁ := cyclicSubspace T u
  have hle : U₁ ≤
      (cyclicSubspace (T.restrict hinv) ⟨u, mem_cyclicSubspace_self T u⟩).map U₁.subtype := by
    nth_rw 1 [show U₁ = Submodule.span K (Set.range fun k : ℕ ↦ (T ^ k) u) from
      cyclicSubspace_def T u]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨((T.restrict hinv) ^ k) ⟨u, mem_cyclicSubspace_self T u⟩,
      pow_apply_mem_cyclicSubspace _ _ k, hpow k⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

private lemma cyclicSubspace_eq_of_restrict_top {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] (U₁ : Submodule K U) (T : Module.End K U) (hinv : ∀ x ∈ U₁, T x ∈ U₁)
    (u₁ : U₁) (htop : cyclicSubspace (T.restrict hinv) u₁ = ⊤) :
    cyclicSubspace T (u₁ : U) = U₁ := by
  refine le_antisymm ((cyclicSubspace_le_iff hinv).mpr u₁.2) fun x hx ↦ ?_
  have hpow : ∀ m : ℕ, (((T.restrict hinv) ^ m) u₁ : U) = (T ^ m) (u₁ : U) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [end_pow_succ_apply'', end_pow_succ_apply'']; exact congrArg T ih
  have hmap : (cyclicSubspace (T.restrict hinv) u₁).map U₁.subtype ≤ cyclicSubspace T (u₁ : U) := by
    rw [cyclicSubspace_def, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, ⟨k, rfl⟩, rfl⟩
    change (((T.restrict hinv) ^ k) u₁ : U) ∈ cyclicSubspace T (u₁ : U)
    rw [hpow k]
    exact pow_apply_mem_cyclicSubspace T (u₁ : U) k
  exact hmap ⟨⟨x, hx⟩, htop ▸ trivial, rfl⟩

private noncomputable def leinsterStep1 (K U : Type*) [Field K] [AddCommGroup U] [Module K U] :
    ({T : Module.End K U // IsNilpotent T} × U) ≃
      Σ U₁ : Submodule K U,
        {p : {T : Module.End K U // ∀ x ∈ U₁, T x ∈ U₁} × U₁ //
          IsNilpotent p.1.1 ∧ cyclicSubspace (p.1.1.restrict p.1.2) p.2 = ⊤} where
  toFun p :=
    let U₁ := cyclicSubspace p.1.1 p.2
    have hinv : ∀ x ∈ U₁, p.1.1 x ∈ U₁ := fun _ hx ↦ apply_mem_cyclicSubspace hx
    ⟨U₁, ⟨(⟨p.1.1, hinv⟩, ⟨p.2, mem_cyclicSubspace_self p.1.1 p.2⟩),
      ⟨p.1.2, cyclicSubspace_restrict_top p.1.1 p.2 hinv⟩⟩⟩
  invFun s := (⟨s.2.1.1.1, s.2.2.1⟩, (s.2.1.2 : U))
  left_inv _ := by ext <;> rfl
  right_inv := fun ⟨U₁, ⟨⟨⟨T, hinv⟩, u₁⟩, ⟨hT, htop⟩⟩⟩ ↦ by
    have hU₁ : cyclicSubspace T (u₁ : U) = U₁ :=
      cyclicSubspace_eq_of_restrict_top U₁ T hinv u₁ htop
    refine sigma1_ext' hU₁ ?_
    have hcast : ∀ (U₀ : Submodule K U) (h : U₀ = U₁)
        (q : {p : {T' : Module.End K U // ∀ x ∈ U₀, T' x ∈ U₀} × U₀ //
          IsNilpotent p.1.1 ∧ cyclicSubspace (p.1.1.restrict p.1.2) p.2 = ⊤}),
        q.1.1.1 = T → (q.1.2 : U) = (u₁ : U) →
        h ▸ q = ⟨(⟨T, hinv⟩, u₁), ⟨hT, htop⟩⟩ := by
      rintro U₀ rfl ⟨⟨⟨T', hinv'⟩, u₀⟩, hq⟩ rfl hu₀
      exact Subtype.ext (Prod.ext rfl (Subtype.ext hu₀))
    exact hcast (cyclicSubspace T (u₁ : U)) hU₁ _ rfl rfl

private noncomputable def leinsterStep2 (K U : Type*) [Field K] [AddCommGroup U] [Module K U]
    (U₁ W : Submodule K U) (hW : IsCompl U₁ W) :
    {p : {T : Module.End K U // ∀ x ∈ U₁, T x ∈ U₁} × U₁ //
      IsNilpotent p.1.1 ∧ cyclicSubspace (p.1.1.restrict p.1.2) p.2 = ⊤} ≃
    {q : Module.End K U₁ × U₁ // IsNilpotent q.1 ∧ cyclicSubspace q.1 q.2 = ⊤} ×
      (W →ₗ[K] U₁) × {N : Module.End K W // IsNilpotent N} :=
  let eb := invtEndEquivBlocks hW
  { toFun := fun p ↦
      let b := eb p.1.1
      have hnil : IsNilpotent b.1 ∧ IsNilpotent b.2.2 := by
        have h2 : IsNilpotent (eb.symm b).1 :=
          (congrArg Subtype.val (eb.symm_apply_apply p.1.1)).symm ▸ p.2.1
        exact (isNilpotent_glueUpperTriangularEnd_iff hW b.1 b.2.1 b.2.2).mp h2
      (⟨(b.1, p.1.2), ⟨hnil.1, p.2.2⟩⟩, b.2.1, ⟨b.2.2, hnil.2⟩)
    invFun r :=
      let b := (r.1.1.1, r.2.1, r.2.2.1)
      have hnil : IsNilpotent (eb.symm b).1 :=
        (isNilpotent_glueUpperTriangularEnd_iff hW r.1.1.1 r.2.1 r.2.2.1).mpr
          ⟨r.1.2.1, r.2.2.2⟩
      have hrest : (eb.symm b).1.restrict (eb.symm b).2 = r.1.1.1 :=
        congrArg Prod.fst (eb.apply_symm_apply b)
      ⟨(eb.symm b, r.1.1.2), ⟨hnil, hrest.symm ▸ r.1.2.2⟩⟩
    left_inv := fun p ↦ Subtype.ext (Prod.ext (eb.symm_apply_apply p.1.1) rfl)
    right_inv := fun ⟨⟨⟨T₁, u₁⟩, hq⟩, B, ⟨N, hN⟩⟩ ↦ by
      have hb := eb.apply_symm_apply (T₁, B, N)
      have h1 : (eb (eb.symm (T₁, B, N))).1 = T₁ := congrArg Prod.fst hb
      have h2 : (eb (eb.symm (T₁, B, N))).2.1 = B := congrArg (fun z ↦ z.2.1) hb
      have h3 : (eb (eb.symm (T₁, B, N))).2.2 = N := congrArg (fun z ↦ z.2.2) hb
      refine Prod.ext (Subtype.ext (Prod.ext h1 rfl)) (Prod.ext h2 (Subtype.ext h3)) }

/-- **Leinster's Bijection**: for any finite-dimensional vector space $U$ over a field $K$, pairs
$(T, u)$ with $T \in \mathcal{N}(U)$ and $u \in U$ correspond bijectively to $\mathrm{End}_K(U)$.
-/
noncomputable def leinsterEndEquiv (K U : Type*) [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] :
    ({T : Module.End K U // IsNilpotent T} × U) ≃ Module.End K U := by
  classical
  let complChoice : ∀ W : Submodule K U, {W' : Submodule K U // IsCompl W W'} :=
    fun W ↦ ⟨(W.exists_isCompl).choose, (W.exists_isCompl).choose_spec⟩
  let step3 : ∀ U₁ : Submodule K U,
      {q : Module.End K U₁ × U₁ // IsNilpotent q.1 ∧ cyclicSubspace q.1 q.2 = ⊤} ×
        ((complChoice U₁).1 →ₗ[K] U₁) ×
        {N : Module.End K (complChoice U₁).1 // IsNilpotent N} ≃
      Σ C : {C : Submodule K U // IsCompl U₁ C},
        (U₁ ≃ₗ[K] U₁) × {N' : Module.End K C.1 // IsNilpotent N'} := fun U₁ ↦
    let eAut : {q : Module.End K U₁ × U₁ // IsNilpotent q.1 ∧ cyclicSubspace q.1 q.2 = ⊤} ≃
        (U₁ ≃ₗ[K] U₁) :=
      (cyclicNilpotentEndEquivBasis K U₁).trans
        { toFun := fun b ↦ (Module.finBasis K U₁).equiv b (Equiv.refl _)
          invFun := fun S ↦ (Module.finBasis K U₁).map S
          left_inv := fun b ↦ by ext i; simp
          right_inv := fun S ↦ LinearEquiv.toLinearMap_injective
            ((Module.finBasis K U₁).ext fun i ↦ by simp) }
    (Equiv.prodCongr eAut (complNilpotentEquiv (complChoice U₁).2)).trans
      { toFun := fun p ↦ ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun q ↦ (q.2.1, ⟨q.1, q.2.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let step4 : (Σ (U₁ : Submodule K U) (C : {C : Submodule K U // IsCompl U₁ C}),
      (U₁ ≃ₗ[K] U₁) × {N' : Module.End K C.1 // IsNilpotent N'}) ≃ EndFittingData K U :=
    { toFun := fun s ↦ ⟨⟨(s.1, s.2.1.1), s.2.1.2⟩, s.2.2⟩
      invFun := fun d ↦ ⟨d.1.1.1, ⟨⟨d.1.1.2, d.1.2⟩, d.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (leinsterStep1 K U).trans
    ((Equiv.sigmaCongrRight fun U₁ ↦
      (leinsterStep2 K U U₁ (complChoice U₁).1 (complChoice U₁).2).trans (step3 U₁)).trans
      (step4.trans (endFittingEquiv K U).symm))

private lemma natCard_space_eq_pow {K U : Type*} [Field K] [Fintype K] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] :
    Nat.card U = Fintype.card K ^ Module.finrank K U := by
  rw [Nat.card_congr (Module.finBasis K U).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_fin]

private lemma natCard_linearMap_eq_pow {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (V →ₗ[K] W) = Fintype.card K ^ (Module.finrank K V * Module.finrank K W) := by
  let e : (V →ₗ[K] W) ≃ₗ[K] Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K V)) K :=
    LinearMap.toMatrix (Module.finBasis K V) (Module.finBasis K W)
  let ec : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K V)) K ≃
      (Fin (Module.finrank K W) × Fin (Module.finrank K V) → K) :=
    (Equiv.curry _ _ _).symm
  rw [Nat.card_congr (e.toEquiv.trans ec), Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_fin, Nat.card_fin, mul_comm]

/-- **Fine--Herstein Theorem**: over a finite field $K$ of cardinality $q = |K|$, a
finite-dimensional vector space $U$ of dimension $r = \dim_K U$ admits exactly $q^{r(r-1)}$
nilpotent linear endomorphisms. -/
theorem natCard_isNilpotent_end (K U : Type*) [Field K] [Fintype K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] :
    Nat.card {T : Module.End K U // IsNilpotent T} =
      Fintype.card K ^ (Module.finrank K U * (Module.finrank K U - 1)) := by
  let q := Fintype.card K
  let r := Module.finrank K U
  have hcard := Nat.card_congr (leinsterEndEquiv K U)
  rw [Nat.card_prod, natCard_space_eq_pow (K := K) (U := U),
    natCard_linearMap_eq_pow (K := K) (V := U) (W := U)] at hcard
  have hexp : r * (r - 1) + r = r * r := by
    cases r with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hrhs : q ^ (r * r) = q ^ (r * (r - 1)) * q ^ r := by rw [← pow_add, hexp]
  change Nat.card {T : Module.End K U // IsNilpotent T} * q ^ r = q ^ (r * r) at hcard
  rw [hrhs] at hcard
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Fintype.card_pos) hcard

/-- Matrix formulation of the Fine--Herstein theorem: there are $q^{r(r-1)}$ nilpotent
$r \times r$ matrices over a finite field $K$ of cardinality $q = |K|$. -/
theorem natCard_isNilpotent_matrix (K : Type*) [Field K] [Fintype K] (r : ℕ) :
    Nat.card {A : Matrix (Fin r) (Fin r) K // IsNilpotent A} =
      Fintype.card K ^ (r * (r - 1)) := by
  let e : Matrix (Fin r) (Fin r) K ≃ₐ[K] Module.End K (Fin r → K) :=
    Matrix.toLinAlgEquiv (Pi.basisFun K (Fin r))
  let esub : {A : Matrix (Fin r) (Fin r) K // IsNilpotent A} ≃
      {T : Module.End K (Fin r → K) // IsNilpotent T} :=
    { toFun := fun A ↦ ⟨e A.1, A.2.map e⟩
      invFun := fun T ↦ ⟨e.symm T.1, T.2.map e.symm⟩
      left_inv := fun A ↦ Subtype.ext (e.symm_apply_apply A.1)
      right_inv := fun T ↦ Subtype.ext (e.apply_symm_apply T.1) }
  rw [Nat.card_congr esub, natCard_isNilpotent_end, Module.finrank_fin_fun]

end LeinsterAndFineHerstein

/-! ### Finite-Field Rank Counts, Nilpotent-Pair Sum, and Erratum Witness -/

section FiniteFieldCounts

/-- Natural-number quotient formula for the Gaussian $q$-binomial coefficient when $q \ge 2$:
$\binom{m}{r}_q = \bigl(\prod_{i=0}^{r-1} (q^m - q^i)\bigr) / \bigl(\prod_{i=0}^{r-1} (q^r -
q^i)\bigr)$. -/
theorem qBinom_eq_prod_div {q : ℕ} (hq : 2 ≤ q) (m r : ℕ) :
    qBinom q m r =
      (∏ i ∈ Finset.range r, (q ^ m - q ^ i)) / (∏ i ∈ Finset.range r, (q ^ r - q ^ i)) := by
  rw [← Matrix.cardGL_def, ← Matrix.qBinom_mul_cardGL,
    Nat.mul_div_cancel _ (Matrix.cardGL_pos hq r)]

/-- Rational quotient formula for the Gaussian $q$-binomial coefficient when $q \ge 2$. -/
theorem qBinom_rat_eq_prod_div {q : ℕ} (hq : 2 ≤ q) (m r : ℕ) :
    ((qBinom q m r : ℕ) : ℚ) =
      (∏ i ∈ Finset.range r, ((q : ℚ) ^ m - (q : ℚ) ^ i)) /
        (∏ i ∈ Finset.range r, ((q : ℚ) ^ r - (q : ℚ) ^ i)) := by
  have hden_ne : (∏ i ∈ Finset.range r, ((q : ℚ) ^ r - (q : ℚ) ^ i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
    exact sub_ne_zero.mpr (pow_lt_pow_right₀ hq1 (Finset.mem_range.mp hi)).ne'
  rcases lt_or_ge m r with hlt | hle
  · rw [qBinom_eq_zero_of_lt q hlt, Nat.cast_zero, eq_comm, div_eq_zero_iff]
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _))
  · have hmul := congrArg (Nat.cast : ℕ → ℚ) (Matrix.qBinom_mul_cardGL q m r)
    have hcast : ∀ k : ℕ, r ≤ k →
        ((∏ i ∈ Finset.range r, (q ^ k - q ^ i) : ℕ) : ℚ) =
          ∏ i ∈ Finset.range r, ((q : ℚ) ^ k - (q : ℚ) ^ i) := fun k hk ↦ by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega : 1 ≤ q)
        ((Finset.mem_range.mp hi).le.trans hk)), Nat.cast_pow, Nat.cast_pow]
    rw [Nat.cast_mul, Matrix.cardGL_def, hcast r le_rfl, hcast m hle] at hmul
    exact (eq_div_iff hden_ne).mpr hmul

/-- Over a finite field $K$ of cardinality $q = |K|$, the number of $r$-dimensional subspaces of
$V$ equals `qBinom q (Module.finrank K V) r`. -/
theorem natCard_subspace_finrank_eq_qBinom {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (r : ℕ) :
    Nat.card {U : Submodule K V // Module.finrank K U = r} =
      qBinom (Fintype.card K) (Module.finrank K V) r := by
  rw [Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card]

/-- Count $\mathcal{N}_{m,n;r}$ of rank-$r$ linear maps between spaces of dimensions $m$ and $n$
over $\mathbb{F}_q$. -/
def rankLinearMapCount (q m n r : ℕ) : ℕ :=
  qBinom q m r * qBinom q n r * ∏ i ∈ Finset.range r, (q ^ r - q ^ i)

/-- Definitional unfolding of `rankLinearMapCount`. -/
theorem rankLinearMapCount_def (q m n r : ℕ) :
    rankLinearMapCount q m n r =
      qBinom q m r * qBinom q n r * ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := by rfl

/-- `rankLinearMapCount` coincides with `Matrix.rankCount`. -/
theorem rankLinearMapCount_eq_rankCount (q m n r : ℕ) :
    rankLinearMapCount q m n r = Matrix.rankCount q m n r := by rfl

/-- Over a finite field $K$ of cardinality $q = |K|$, the number of rank-$r$ linear maps $V \to W$
equals `rankLinearMapCount q (Module.finrank K V) (Module.finrank K W) r`. -/
theorem natCard_linearMap_finrank_range_eq {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (r : ℕ) :
    Nat.card {f : V →ₗ[K] W // Module.finrank K (LinearMap.range f) = r} =
      rankLinearMapCount (Fintype.card K) (Module.finrank K V) (Module.finrank K W) r := by
  let bV := Module.finBasis K V
  let bW := Module.finBasis K W
  let eM : (V →ₗ[K] W) ≃ₗ[K] Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K V)) K :=
    LinearMap.toMatrix bV bW
  let esub : {f : V →ₗ[K] W // Module.finrank K (LinearMap.range f) = r} ≃
      {X : Matrix (Fin (Module.finrank K W)) (Fin (Module.finrank K V)) K // X.rank = r} :=
    { toFun := fun f ↦ ⟨eM f.1, (LinearMap.rank_toMatrix f.1 bV bW).trans f.2⟩
      invFun := fun X ↦
        ⟨eM.symm X.1, by
          rw [← LinearMap.rank_toMatrix (eM.symm X.1) bV bW]
          have h : eM (eM.symm X.1) = X.1 := eM.apply_symm_apply X.1
          exact (congrArg Matrix.rank h).trans X.2⟩
      left_inv := fun f ↦ Subtype.ext (eM.symm_apply_apply f.1)
      right_inv := fun X ↦ Subtype.ext (eM.apply_symm_apply X.1) }
  rw [Nat.card_congr esub, Matrix.natCard_fin_rank_eq, Matrix.rankCount_comm,
    ← rankLinearMapCount_eq_rankCount]

/-- Expanded $q$-binomial product formula for the number of rank-$r$ linear maps $V \to W$. -/
theorem natCard_linearMap_finrank_range_eq_qBinom {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (r : ℕ) :
    Nat.card {f : V →ₗ[K] W // Module.finrank K (LinearMap.range f) = r} =
      qBinom (Fintype.card K) (Module.finrank K V) r *
        qBinom (Fintype.card K) (Module.finrank K W) r *
        ∏ i ∈ Finset.range r, (Fintype.card K ^ r - Fintype.card K ^ i) := by
  rw [natCard_linearMap_finrank_range_eq, rankLinearMapCount_def]

private lemma nilpotent_fiber_exp {m n r : ℕ} (hm : r ≤ m) (hn : r ≤ n) :
    r * (r - 1) + (r * (m - r) + (n - r) * m) = m * n - r := by
  cases r with
  | zero => simp [Nat.mul_comm]
  | succ k =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
    have h1 : (k + 1 + a) * (k + 1 + b) =
        ((k + 1) * k + ((k + 1) * a + b * (k + 1 + a))) + (k + 1) := by ring
    omega

/-- Fiber count of nilpotent pairs over a fixed linear map $f : V \to W$: over a finite field $K$
of cardinality $q = |K|$, there are $q^{m n - \mathrm{rank}(f)}$ linear maps $g : W \to V$ such
that $(f, g)$ is nilpotent. -/
theorem natCard_nilpotentPair_fiber_left {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) :
    Nat.card {g : W →ₗ[K] V // IsNilpotentPair f g} =
      Fintype.card K ^
        (Module.finrank K V * Module.finrank K W - Module.finrank K (LinearMap.range f)) := by
  classical
  let q := Fintype.card K
  let m := Module.finrank K V
  let n := Module.finrank K W
  let W₁ : Submodule K W := LinearMap.range f
  let r := Module.finrank K W₁
  let K_f : Submodule K V := LinearMap.ker f
  obtain ⟨W₂, hW⟩ := W₁.exists_isCompl
  obtain ⟨V₁, hV⟩ := K_f.exists_isCompl
  have hef_bij : Function.Bijective (f.rangeRestrict.comp V₁.subtype) := by
    refine ⟨?_, fun ⟨_, ⟨v, rfl⟩⟩ ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hfx : f (x : V) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      have hmem : (x : V) ∈ K_f ⊓ V₁ := ⟨LinearMap.mem_ker.mpr hfx, x.2⟩
      rw [hV.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · obtain ⟨⟨v₀, v₁⟩, hv⟩ := (Submodule.prodEquivOfIsCompl K_f V₁ hV).surjective v
      refine ⟨v₁, Subtype.ext ?_⟩
      change f (v₁ : V) = f v
      rw [← hv]
      change f (v₁ : V) = f ((v₀ : V) + (v₁ : V))
      rw [map_add, LinearMap.mem_ker.mp v₀.2, zero_add]
  let ef : V₁ ≃ₗ[K] W₁ := LinearEquiv.ofBijective _ hef_bij
  let eV : V ≃ₗ[K] W₁ × K_f :=
    (Submodule.prodEquivOfIsCompl V₁ K_f hV.symm).symm.trans (ef.prodCongr (LinearEquiv.refl K K_f))
  have hfeV : ∀ v : V, f.rangeRestrict v = (eV v).1 := by
    intro v
    obtain ⟨⟨v₁, v₀⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl V₁ K_f hV.symm).surjective v
    have h1 : (eV (Submodule.prodEquivOfIsCompl V₁ K_f hV.symm (v₁, v₀))).1 = ef v₁ := by
      simp [eV]
    rw [h1]
    apply Subtype.ext
    change f ((v₁ : V) + (v₀ : V)) = f (v₁ : V)
    rw [map_add, LinearMap.mem_ker.mp v₀.2, add_zero]
  let eW : (W₁ × W₂) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl W₁ W₂ hW
  let eHom : (W →ₗ[K] V) ≃ Module.End K W₁ × (W₁ →ₗ[K] K_f) × (W₂ →ₗ[K] V) :=
    { toFun := fun g ↦
        let g₁ := eV.toLinearMap.comp (g.comp W₁.subtype)
        ((LinearMap.fst K W₁ K_f).comp g₁, (LinearMap.snd K W₁ K_f).comp g₁, g.comp W₂.subtype)
      invFun := fun p ↦
        ((eV.symm.toLinearMap.comp (p.1.prod p.2.1)).coprod p.2.2).comp eW.symm.toLinearMap
      left_inv := fun g ↦
        linearMap_ext_of_isCompl' hW
          (fun w₁ ↦ by
            simp only [eW, LinearMap.comp_apply, LinearEquiv.coe_coe,
              Submodule.prodEquivOfIsCompl_symm_apply_left, LinearMap.coprod_apply, map_zero,
              add_zero]
            exact eV.symm_apply_apply (g w₁))
          (fun w₂ ↦ by simp [eW])
      right_inv := fun ⟨A, C, D⟩ ↦
        Prod.ext (LinearMap.ext fun _ ↦ by simp [eW])
          (Prod.ext (LinearMap.ext fun _ ↦ by simp [eW]) (LinearMap.ext fun _ ↦ by simp [eW])) }
  have hnil_iff : ∀ g : W →ₗ[K] V, IsNilpotentPair f g ↔ IsNilpotent (eHom g).1 := by
    intro g
    rw [isNilpotentPair_comm, isNilpotentPair_def]
    have hA : ∀ w₁ : W₁, ((eHom g).1 w₁ : W) = (f.comp g) (w₁ : W) := fun w₁ ↦ by
      change ((eV (g (w₁ : W))).1 : W) = f (g (w₁ : W))
      rw [← hfeV (g (w₁ : W))]
      rfl
    have hpow : ∀ k : ℕ, ∀ w₁ : W₁, (((eHom g).1 ^ k) w₁ : W) = ((f.comp g) ^ k) (w₁ : W) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro w₁
        rw [end_pow_succ_apply'', end_pow_succ_apply'', hA (((eHom g).1 ^ k) w₁), ih w₁]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩⟩
    · ext w₁; simpa [hk] using hpow k w₁
    · ext w
      have hfgw : (f.comp g) w ∈ W₁ := ⟨g w, rfl⟩
      rw [end_pow_succ'_apply'']
      simpa [hk] using (hpow k ⟨(f.comp g) w, hfgw⟩).symm
  let eSub : {g : W →ₗ[K] V // IsNilpotentPair f g} ≃
      {A : Module.End K W₁ // IsNilpotent A} × (W₁ →ₗ[K] K_f) × (W₂ →ₗ[K] V) :=
    { toFun := fun g ↦ (⟨(eHom g.1).1, (hnil_iff g.1).mp g.2⟩, (eHom g.1).2)
      invFun := fun p ↦
        let g := eHom.symm (p.1.1, p.2)
        ⟨g, (hnil_iff g).mpr (by
          have h := congrArg Prod.fst (eHom.apply_symm_apply (p.1.1, p.2))
          exact h.symm ▸ p.1.2)⟩
      left_inv := fun g ↦ Subtype.ext (eHom.symm_apply_apply g.1)
      right_inv := fun ⟨⟨A, hA⟩, BC⟩ ↦ by
        have h := eHom.apply_symm_apply (A, BC)
        refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) ?_
        have h' := congrArg Prod.snd h
        convert h' using 2 }
  have hr_ker : r + Module.finrank K K_f = m := LinearMap.finrank_range_add_finrank_ker f
  have hr_le_m : r ≤ m := by omega
  have hr_le_n : r ≤ n := Submodule.finrank_le W₁
  have hKf : Module.finrank K K_f = m - r := by omega
  have hW₂ : Module.finrank K W₂ = n - r := by
    have h := LinearEquiv.finrank_eq (Submodule.prodEquivOfIsCompl W₁ W₂ hW)
    rw [Module.finrank_prod] at h
    change r + Module.finrank K W₂ = n at h
    omega
  rw [Nat.card_congr eSub, Nat.card_prod, Nat.card_prod, natCard_isNilpotent_end,
    natCard_linearMap_eq_pow, natCard_linearMap_eq_pow, hKf, hW₂]
  change q ^ (r * (r - 1)) * (q ^ (r * (m - r)) * q ^ ((n - r) * m)) = q ^ (m * n - r)
  rw [← pow_add, ← pow_add, nilpotent_fiber_exp hr_le_m hr_le_n]

/-- Sum-over-operators formula for the cardinality of nilpotent pairs over a finite field $K$ of
cardinality $q = |K|$:
$|\mathcal{N}(V, W)| = \sum_{T \in \mathrm{Hom}_K(V, W)} q^{m n - \mathrm{rank}(T)}$. -/
theorem natCard_nilpotentPair_eq_sum_pow_sub_finrank_range (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (NilpotentPair K V W) =
      ∑ᶠ T : (V →ₗ[K] W),
        Fintype.card K ^
          (Module.finrank K V * Module.finrank K W - Module.finrank K (LinearMap.range T)) := by
  classical
  let e : NilpotentPair K V W ≃ Σ T : (V →ₗ[K] W), {g : W →ₗ[K] V // IsNilpotentPair T g} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
  cases nonempty_fintype (V →ₗ[K] W)
  rw [finsum_eq_sum_of_fintype, Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun T _ ↦ natCard_nilpotentPair_fiber_left T

/-- Rank-stratified enumeration of nilpotent pairs over a finite field $K$ of cardinality $q = |K|$:
$|\mathcal{N}(V, W)| = \sum_{r=0}^{\min(m, n)} q^{m n - r} \, \mathcal{N}_{m, n; r}$. -/
theorem natCard_nilpotentPair_eq_sum_rankLinearMapCount (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (NilpotentPair K V W) =
      ∑ r ∈ Finset.range (min (Module.finrank K V) (Module.finrank K W) + 1),
        Fintype.card K ^ (Module.finrank K V * Module.finrank K W - r) *
          rankLinearMapCount (Fintype.card K) (Module.finrank K V) (Module.finrank K W) r := by
  classical
  have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  cases nonempty_fintype (V →ₗ[K] W)
  rw [natCard_nilpotentPair_eq_sum_pow_sub_finrank_range, finsum_eq_sum_of_fintype]
  let m := Module.finrank K V
  let n := Module.finrank K W
  let q := Fintype.card K
  have hmaps : ∀ T ∈ (Finset.univ : Finset (V →ₗ[K] W)),
      Module.finrank K (LinearMap.range T) ∈ Finset.range (min m n + 1) := fun T _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
    refine ⟨?_, Submodule.finrank_le (LinearMap.range T)⟩
    have h := LinearMap.finrank_range_add_finrank_ker T
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr : ∑ T ∈ Finset.univ.filter (fun T : V →ₗ[K] W ↦
      Module.finrank K (LinearMap.range T) = r),
      q ^ (m * n - Module.finrank K (LinearMap.range T)) =
      ∑ _T ∈ Finset.univ.filter (fun T : V →ₗ[K] W ↦
        Module.finrank K (LinearMap.range T) = r), q ^ (m * n - r) :=
    Finset.sum_congr rfl fun _ hT ↦ by rw [(Finset.mem_filter.mp hT).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, natCard_linearMap_finrank_range_eq]

/-- Expanded $q$-binomial formula for the number of nilpotent pairs over a finite field $K$. -/
theorem natCard_nilpotentPair_eq_sum_qBinom (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (NilpotentPair K V W) =
      ∑ r ∈ Finset.range (min (Module.finrank K V) (Module.finrank K W) + 1),
        qBinom (Fintype.card K) (Module.finrank K V) r *
          qBinom (Fintype.card K) (Module.finrank K W) r *
          Fintype.card K ^ (Module.finrank K V * Module.finrank K W - r) *
          ∏ i ∈ Finset.range r, (Fintype.card K ^ r - Fintype.card K ^ i) := by
  rw [natCard_nilpotentPair_eq_sum_rankLinearMapCount]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rankLinearMapCount_def]
  ring

/-- On $V = W = \mathbb{F}_2^1$ (`Fin 1 → ZMod 2`), there are exactly $3$ nilpotent pairs. -/
theorem natCard_nilpotentPair_fin_one_zmod_two :
    Nat.card (NilpotentPair (ZMod 2) (Fin 1 → ZMod 2) (Fin 1 → ZMod 2)) = 3 := by
  rw [natCard_nilpotentPair_eq_sum_rankLinearMapCount]
  simp [ZMod.card, Finset.sum_range_succ, rankLinearMapCount_def]

/-- For $q = 2$, $m = n = 1$, and $r = 0$, $\mathcal{N}_{1,1;0} = 1$. -/
theorem rankLinearMapCount_two_one_one_zero : rankLinearMapCount 2 1 1 0 = 1 := by
  simp [rankLinearMapCount_def]

/-- For $q = 2$, $m = n = 1$, and $r = 1$, $\mathcal{N}_{1,1;1} = 1$. -/
theorem rankLinearMapCount_two_one_one_one : rankLinearMapCount 2 1 1 1 = 1 := by
  simp [rankLinearMapCount_def]

/-- Concrete witness separating the fixed-rank map count $\mathcal{N}_{1,1;r}$ from the weighted
sum $\sum_{T \in \mathrm{Hom}(V, W)} q^{1 \cdot 1 - \mathrm{rank}(T)} = 3$ on
$V = W = \mathbb{F}_2^1$ ($q = 2$, $m = n = 1$) for every $r \in \mathbb{N}$. -/
theorem rankLinearMapCount_ne_sum_pow_sub_finrank_range_witness (r : ℕ) :
    rankLinearMapCount (Fintype.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin 1 → ZMod 2))
        (Module.finrank (ZMod 2) (Fin 1 → ZMod 2)) r ≠
      ∑ᶠ T : ((Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2)),
        Fintype.card (ZMod 2) ^
          (Module.finrank (ZMod 2) (Fin 1 → ZMod 2) *
            Module.finrank (ZMod 2) (Fin 1 → ZMod 2) -
            Module.finrank (ZMod 2) (LinearMap.range T)) := by
  rw [← natCard_nilpotentPair_eq_sum_pow_sub_finrank_range, natCard_nilpotentPair_fin_one_zmod_two,
    ZMod.card, Module.finrank_fin_fun]
  match r with
  | 0 => rw [rankLinearMapCount_two_one_one_zero]; omega
  | 1 => rw [rankLinearMapCount_two_one_one_one]; omega
  | r + 2 =>
    rw [rankLinearMapCount_eq_rankCount, Matrix.rankCount_eq_zero_of_lt_left (by omega)]
    omega

end FiniteFieldCounts

end Papers.arxiv_2512_03367
