module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "One generator
   algebras", arXiv:2512.20187 (v1), https://arxiv.org/abs/2512.20187. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Papers.arxiv_2512_20187.ProductClassification
public import Papers.arxiv_2512_20187.OneGeneratorStructure

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Isomorphism Classification of One-Generator Algebras

This module formalizes the isomorphism classification of finite-dimensional model algebras
$A_{\underline{n}_{m_1}, \dots, \underline{n}_{m_k}}(\mathbb{L}_1, \dots, \mathbb{L}_k)$ over a
field `K` in Section 3.1 of Mohamad Maassarani's *One generator algebras over perfect fields*
(`arXiv:2512.20187v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20187.isTwoIdempotentRing_adjoinRoot_X_pow`: for `0 < n`, `L[X] / (X ^ n)`
  is a two-idempotent ring.
* `Papers.arxiv_2512_20187.oneGenModel_iso_iff_equiv`: isomorphism classification of
  `OneGenModel` algebras in terms of an equivalence `σ : Fin k' ≃ Fin k` matching extension
  isomorphism classes and multiplicity tuples.
* `Papers.arxiv_2512_20187.oneGenModel_iso_iff`: permutation form of the isomorphism
  classification (`k = k'` and `σ : Equiv.Perm (Fin k')`).

## Source correspondence

* `one_generator_algebras.tex`:
  * Section 3.1, remark before `\label{B}` (line 271):
    `isTwoIdempotentRing_adjoinRoot_X_pow`.
  * Section 3.1, Theorem (`\label{B}`, lines 271–275):
    `oneGenModel_iso_iff`, `oneGenModel_iso_iff_equiv`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_20187

@[expose] public section

open Polynomial

section TwoIdempotentTrunc

/-- For `0 < n`, the truncated polynomial ring `L[X] / (X ^ n)` is two-idempotent. -/
theorem isTwoIdempotentRing_adjoinRoot_X_pow {L : Type*} [Field L] {n : ℕ} (hn : 0 < n) :
    IsTwoIdempotentRing (AdjoinRoot ((X : L[X]) ^ n)) :=
  ⟨nontrivial_adjoinRoot_X_pow hn, isIdempotentElem_adjoinRoot_X_pow_eq_zero_or_one n⟩

end TwoIdempotentTrunc

section ModelClassification

/-- Active `(i, l)` indices of a `OneGenModel` where the multiplicity `n i l` is positive. -/
private abbrev ActiveIdx {k : ℕ} {m : Fin k → ℕ}
    (n : (i : Fin k) → Fin (m i) → ℕ) : Type :=
  {p : Σ i : Fin k, Fin (m i) // 0 < n p.1 p.2}

/-- The primary factor `L_i[X] / (X ^ (l + 1))` attached to an active index `p = ⟨⟨i, l⟩, _⟩`. -/
private abbrev ActiveFactor {k : ℕ} (L : Fin k → Type*) [∀ i, Field (L i)]
    {m : Fin k → ℕ} {n : (i : Fin k) → Fin (m i) → ℕ}
    (p : ActiveIdx n) : Type _ :=
  AdjoinRoot ((X : (L p.1.1)[X]) ^ ((p.1.2 : ℕ) + 1))

/-- Restricting a `OneGenModel` to its positive-multiplicity indices gives a canonical `K`-algebra
isomorphism. -/
private noncomputable def oneGenModelEquivActivePi {K : Type*} [Field K] {k : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ) :
    OneGenModel L n ≃ₐ[K]
      (∀ p : ActiveIdx n, Fin (n p.1.1 p.1.2) → ActiveFactor L p) where
  toFun x p r := x p.1.1 p.1.2 r
  invFun y i l r := y ⟨⟨i, l⟩, Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt⟩ r
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem activeFactor_pairwise {K : Type*} [Field K] {k : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    {m : Fin k → ℕ} (n : (i : Fin k) → Fin (m i) → ℕ) :
    Pairwise fun p₁ p₂ : ActiveIdx n ↦ IsEmpty (ActiveFactor L p₁ ≃ₐ[K] ActiveFactor L p₂) := by
  intro p₁ p₂ hne
  refine ⟨fun e ↦ hne ?_⟩
  obtain ⟨⟨eL⟩, hdeg⟩ :=
    (nonempty_algEquiv_adjoinRoot_X_pow_iff (K := K) (L := L p₁.1.1) (L' := L p₂.1.1)
      (Nat.succ_pos _) (Nat.succ_pos _)).mp ⟨e⟩
  have hi : p₁.1.1 = p₂.1.1 := by
    by_contra hne_i
    exact (hLpair hne_i).false eL
  apply Subtype.ext
  rcases p₁ with ⟨⟨i₁, l₁⟩, hp₁⟩
  rcases p₂ with ⟨⟨i₂, l₂⟩, hp₂⟩
  dsimp only at hi hdeg
  subst hi
  have hl : l₁ = l₂ := Fin.ext (by omega)
  subst hl
  rfl

private theorem dep_nat_eq_of_eq {k : ℕ} {m : Fin k → ℕ}
    (n : (i : Fin k) → Fin (m i) → ℕ)
    {i₁ i₂ : Fin k} (hi : i₁ = i₂)
    {l₁ : Fin (m i₁)} {l₂ : Fin (m i₂)} (hl : (l₁ : ℕ) = (l₂ : ℕ)) :
    n i₁ l₁ = n i₂ l₂ := by
  subst hi
  congr 1
  exact Fin.ext hl

private noncomputable def truncBlockAlgEquivOf {K L L' : Type*} [Field K]
    [Field L] [Algebra K L] [Field L'] [Algebra K L']
    {m m' : ℕ} {n : Fin m → ℕ} {n' : Fin m' → ℕ}
    (eL : L' ≃ₐ[K] L) (hm_eq : m' = m)
    (hnl : ∀ l : Fin m', n' l = n (Fin.cast hm_eq l)) :
    TruncBlock L' n' ≃ₐ[K] TruncBlock L n := by
  let τ : Fin m' ≃ Fin m := (Fin.castOrderIso hm_eq).toEquiv
  let pointEq : ∀ l : Fin m',
      (Fin (n' l) → AdjoinRoot ((X : L'[X]) ^ ((l : ℕ) + 1))) ≃ₐ[K]
      (Fin (n (τ l)) → AdjoinRoot ((X : L[X]) ^ ((τ l : ℕ) + 1))) := fun l ↦
    (AlgEquiv.piCongrRight fun _ ↦
      AdjoinRoot.mapAlgEquiv eL _ _ (by simp [τ])).trans
      (AlgEquiv.piCongrLeft K
        (fun _ : Fin (n (τ l)) ↦ AdjoinRoot ((X : L[X]) ^ ((τ l : ℕ) + 1)))
        (Fin.castOrderIso (hnl l)).toEquiv)
  exact (AlgEquiv.piCongrRight pointEq).trans
    (AlgEquiv.piCongrLeft K
      (fun t : Fin m ↦ Fin (n t) → AdjoinRoot ((X : L[X]) ^ ((t : ℕ) + 1))) τ)

/-- Isomorphism classification for `OneGenModel` algebras (equivalence form): two models with
pairwise non-isomorphic finite extensions `L_i`, `L'_j` and positive top multiplicities
`0 < n_i (m_i - 1)`, `0 < n'_j (m'_j - 1)` are `K`-algebra isomorphic if and only if there is an
equivalence `σ : Fin k' ≃ Fin k` matching field isomorphism classes and multiplicity tuples. -/
theorem oneGenModel_iso_iff_equiv {K : Type*} [Field K] {k k' : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    (L' : Fin k' → Type*) [∀ j, Field (L' j)] [∀ j, Algebra K (L' j)]
    [∀ j, FiniteDimensional K (L' j)]
    (hL'pair : Pairwise fun j₁ j₂ ↦ IsEmpty (L' j₁ ≃ₐ[K] L' j₂))
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (n : (i : Fin k) → Fin (m i) → ℕ)
    (hn : ∀ i, 0 < n i ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩)
    {m' : Fin k' → ℕ} (hm' : ∀ j, 0 < m' j)
    (n' : (j : Fin k') → Fin (m' j) → ℕ)
    (hn' : ∀ j, 0 < n' j ⟨m' j - 1, Nat.sub_lt (hm' j) Nat.one_pos⟩) :
    Nonempty (OneGenModel L n ≃ₐ[K] OneGenModel L' n') ↔
      ∃ σ : Fin k' ≃ Fin k,
        (∀ j : Fin k', Nonempty (L' j ≃ₐ[K] L (σ j))) ∧
        (∀ j : Fin k', ∃ hm_eq : m' j = m (σ j),
          ∀ l : Fin (m' j), n' j l = n (σ j) (Fin.cast hm_eq l)) := by
  classical
  constructor
  · rintro ⟨φ⟩
    let ψ : (∀ p : ActiveIdx n, Fin (n p.1.1 p.1.2) → ActiveFactor L p) ≃ₐ[K]
        (∀ q : ActiveIdx n', Fin (n' q.1.1 q.1.2) → ActiveFactor L' q) :=
      (oneGenModelEquivActivePi L n).symm.trans (φ.trans (oneGenModelEquivActivePi L' n'))
    obtain ⟨τ, hτ_iso, hτ_mult⟩ := pi_algEquiv_exists_equiv
      (ActiveFactor L) (fun p ↦ isTwoIdempotentRing_adjoinRoot_X_pow (Nat.succ_pos _))
      (activeFactor_pairwise L hLpair n)
      (ActiveFactor L') (fun q ↦ isTwoIdempotentRing_adjoinRoot_X_pow (Nat.succ_pos _))
      (activeFactor_pairwise L' hL'pair n')
      (fun p ↦ p.2) (fun q ↦ q.2) ψ
    have hτ_inv : ∀ q : ActiveIdx n',
        Nonempty (L' q.1.1 ≃ₐ[K] L (τ q).1.1) ∧ (q.1.2 : ℕ) = ((τ q).1.2 : ℕ) := by
      intro q
      obtain ⟨hL_eq, hdeg⟩ :=
        (nonempty_algEquiv_adjoinRoot_X_pow_iff (K := K)
          (L := L' q.1.1) (L' := L (τ q).1.1)
          (Nat.succ_pos _) (Nat.succ_pos _)).mp (hτ_iso q)
      exact ⟨hL_eq, by omega⟩
    have hτ_symm_inv : ∀ p : ActiveIdx n,
        Nonempty (L' (τ.symm p).1.1 ≃ₐ[K] L p.1.1) ∧ ((τ.symm p).1.2 : ℕ) = (p.1.2 : ℕ) := by
      intro p
      have h := hτ_inv (τ.symm p)
      rw [τ.apply_symm_apply] at h
      exact h
    let top (i : Fin k) : ActiveIdx n :=
      ⟨⟨i, ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩⟩, hn i⟩
    let top' (j : Fin k') : ActiveIdx n' :=
      ⟨⟨j, ⟨m' j - 1, Nat.sub_lt (hm' j) Nat.one_pos⟩⟩, hn' j⟩
    let σ : Fin k' ≃ Fin k :=
      { toFun := fun j ↦ (τ (top' j)).1.1
        invFun := fun i ↦ (τ.symm (top i)).1.1
        left_inv := fun j ↦ by
          obtain ⟨⟨e₁⟩, _⟩ := hτ_inv (top' j)
          obtain ⟨⟨e₂⟩, _⟩ := hτ_symm_inv (top (τ (top' j)).1.1)
          by_contra hne
          exact (hL'pair hne).false (e₂.trans e₁.symm)
        right_inv := fun i ↦ by
          obtain ⟨⟨e₁⟩, _⟩ := hτ_symm_inv (top i)
          obtain ⟨⟨e₂⟩, _⟩ := hτ_inv (top' (τ.symm (top i)).1.1)
          by_contra hne
          exact (hLpair hne).false (e₂.symm.trans e₁) }
    have hσ_iso : ∀ j : Fin k', Nonempty (L' j ≃ₐ[K] L (σ j)) := fun j ↦
      (hτ_inv (top' j)).1
    have hτ_fst : ∀ q : ActiveIdx n', (τ q).1.1 = σ q.1.1 := by
      intro q
      obtain ⟨⟨e₁⟩, _⟩ := hτ_inv q
      obtain ⟨e₂⟩ := hσ_iso q.1.1
      by_contra hne
      exact (hLpair hne).false (e₁.symm.trans e₂)
    have hτ_symm_fst : ∀ p : ActiveIdx n, (τ.symm p).1.1 = σ.symm p.1.1 := by
      intro p
      obtain ⟨⟨e₁⟩, _⟩ := hτ_symm_inv p
      obtain ⟨e₂⟩ := hσ_iso (σ.symm p.1.1)
      rw [σ.apply_symm_apply] at e₂
      by_contra hne
      exact (hL'pair hne).false (e₁.trans e₂.symm)
    refine ⟨σ, hσ_iso, fun j ↦ ?_⟩
    have hm_eq : m' j = m (σ j) := by
      have h1 : m' j ≤ m (σ j) := by
        have hlt : ((τ (top' j)).1.2 : ℕ) < m (σ j) := (τ (top' j)).1.2.isLt
        have hval : m' j - 1 = ((τ (top' j)).1.2 : ℕ) := (hτ_inv (top' j)).2
        have hmj := hm' j
        omega
      have h2 : m (σ j) ≤ m' j := by
        have hfst : (τ.symm (top (σ j))).1.1 = j :=
          (hτ_symm_fst (top (σ j))).trans (σ.symm_apply_apply j)
        have hlt : ((τ.symm (top (σ j))).1.2 : ℕ) < m' j :=
          lt_of_lt_of_eq (τ.symm (top (σ j))).1.2.isLt (congrArg m' hfst)
        have hval : ((τ.symm (top (σ j))).1.2 : ℕ) = m (σ j) - 1 :=
          (hτ_symm_inv (top (σ j))).2
        have hmsj := hm (σ j)
        omega
      exact Nat.le_antisymm h1 h2
    refine ⟨hm_eq, fun l ↦ ?_⟩
    by_cases hpos : 0 < n' j l
    · let q : ActiveIdx n' := ⟨⟨j, l⟩, hpos⟩
      have hmult := hτ_mult q
      have hfst := hτ_fst q
      have hval := (hτ_inv q).2
      have hdep := dep_nat_eq_of_eq n hfst
        (show ((τ q).1.2 : ℕ) = ((Fin.cast hm_eq l : Fin (m (σ j))) : ℕ) by
          simpa using hval.symm)
      exact hmult.trans hdep
    · have hzero : n' j l = 0 := Nat.eq_zero_of_not_pos hpos
      by_contra hne
      have hpos' : 0 < n (σ j) (Fin.cast hm_eq l) := by omega
      let p : ActiveIdx n := ⟨⟨σ j, Fin.cast hm_eq l⟩, hpos'⟩
      have hmult := hτ_mult (τ.symm p)
      rw [τ.apply_symm_apply] at hmult
      have hfst : (τ.symm p).1.1 = j := (hτ_symm_fst p).trans (σ.symm_apply_apply j)
      have hval : ((τ.symm p).1.2 : ℕ) = (l : ℕ) := by
        simpa [p] using (hτ_symm_inv p).2
      have hdep := dep_nat_eq_of_eq n' hfst hval
      rw [hdep] at hmult
      omega
  · rintro ⟨σ, hL_iso, hm_n_eq⟩
    let blockEq : ∀ j : Fin k', TruncBlock (L' j) (n' j) ≃ₐ[K] TruncBlock (L (σ j)) (n (σ j)) :=
      fun j ↦
        truncBlockAlgEquivOf (hL_iso j).some (hm_n_eq j).choose (hm_n_eq j).choose_spec
    let fullEq : OneGenModel L' n' ≃ₐ[K] OneGenModel L n :=
      (AlgEquiv.piCongrRight blockEq).trans
        (AlgEquiv.piCongrLeft K (fun i ↦ TruncBlock (L i) (n i)) σ)
    exact ⟨fullEq.symm⟩

/-- Isomorphism classification of model algebras `OneGenModel`: two models built from pairwise
non-isomorphic finite field extensions `L_i`, `L'_j` with positive top multiplicities
`0 < n_i (m_i - 1)`, `0 < n'_j (m'_j - 1)` are `K`-algebra isomorphic if and only if `k = k'` and
there exists a permutation `σ` of `Fin k'` matching isomorphism classes of extensions and
multiplicity tuples. -/
theorem oneGenModel_iso_iff {K : Type*} [Field K] {k k' : ℕ}
    (L : Fin k → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    [∀ i, FiniteDimensional K (L i)]
    (hLpair : Pairwise fun i₁ i₂ ↦ IsEmpty (L i₁ ≃ₐ[K] L i₂))
    (L' : Fin k' → Type*) [∀ j, Field (L' j)] [∀ j, Algebra K (L' j)]
    [∀ j, FiniteDimensional K (L' j)]
    (hL'pair : Pairwise fun j₁ j₂ ↦ IsEmpty (L' j₁ ≃ₐ[K] L' j₂))
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (n : (i : Fin k) → Fin (m i) → ℕ)
    (hn : ∀ i, 0 < n i ⟨m i - 1, Nat.sub_lt (hm i) Nat.one_pos⟩)
    {m' : Fin k' → ℕ} (hm' : ∀ j, 0 < m' j)
    (n' : (j : Fin k') → Fin (m' j) → ℕ)
    (hn' : ∀ j, 0 < n' j ⟨m' j - 1, Nat.sub_lt (hm' j) Nat.one_pos⟩) :
    Nonempty (OneGenModel L n ≃ₐ[K] OneGenModel L' n') ↔
      ∃ (h : k = k') (σ : Equiv.Perm (Fin k')),
        (∀ j : Fin k', Nonempty (L' j ≃ₐ[K] L (Fin.cast h.symm (σ j)))) ∧
        (∀ j : Fin k', ∃ hm_eq : m' j = m (Fin.cast h.symm (σ j)),
          ∀ l : Fin (m' j), n' j l = n (Fin.cast h.symm (σ j)) (Fin.cast hm_eq l)) := by
  rw [oneGenModel_iso_iff_equiv L hLpair L' hL'pair hm n hn hm' n' hn']
  constructor
  · rintro ⟨σ, hL_iso, hm_n_eq⟩
    have hk : k = k' := by simpa using Fintype.card_congr σ.symm
    let σ' : Equiv.Perm (Fin k') := σ.trans (Fin.castOrderIso hk).toEquiv
    have hcast : ∀ j : Fin k', Fin.cast hk.symm (σ' j) = σ j := fun j ↦ by
      ext; rfl
    refine ⟨hk, σ', fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [hcast j]
      exact hL_iso j
    · obtain ⟨hm_eq, hnl⟩ := hm_n_eq j
      have hm_eq' : m' j = m (Fin.cast hk.symm (σ' j)) := hm_eq.trans (congrArg m (hcast j).symm)
      refine ⟨hm_eq', fun l ↦ (hnl l).trans ?_⟩
      exact dep_nat_eq_of_eq n (hcast j).symm (by simp)
  · rintro ⟨hk, σ', hL_iso, hm_n_eq⟩
    let σ : Fin k' ≃ Fin k := σ'.trans (Fin.castOrderIso hk.symm).toEquiv
    exact ⟨σ, hL_iso, hm_n_eq⟩

end ModelClassification

section SanityChecks

private noncomputable def adjoinRootXPowOneEquiv (K : Type*) [Field K] :
    AdjoinRoot ((X : K[X]) ^ 1) ≃ₐ[K] K :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom ((X : K[X]) ^ 1) (AlgHom.id K K) 0 (by simp))
    (Algebra.ofId K (AdjoinRoot ((X : K[X]) ^ 1)))
    (AlgHom.ext fun x ↦ by simp)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply, map_zero]
      have hroot : AdjoinRoot.root ((X : K[X]) ^ 1) = 0 := by
        rw [AdjoinRoot.root, AdjoinRoot.mk_eq_zero, pow_one]
      rw [hroot]))

private noncomputable def ratProdSqEquivModel :
    (ℚ × AdjoinRoot ((X : ℚ[X]) ^ 2)) ≃ₐ[ℚ]
      OneGenModel (fun _ : Fin 1 ↦ ℚ) (fun _ ↦ ![1, 1]) where
  toFun p _ j _ :=
    match j with
    | ⟨0, _⟩ => algebraMap ℚ _ p.1
    | ⟨1, _⟩ => p.2
  invFun f := (adjoinRootXPowOneEquiv ℚ (f 0 0 ⟨0, by decide⟩), f 0 1 ⟨0, by decide⟩)
  left_inv p := by
    ext
    · change adjoinRootXPowOneEquiv ℚ (algebraMap ℚ _ p.1) = p.1
      rw [AlgEquiv.commutes]
      rfl
    · rfl
  right_inv f := by
    funext i j l
    fin_cases i
    fin_cases j <;> fin_cases l
    · change (adjoinRootXPowOneEquiv ℚ).symm
        (adjoinRootXPowOneEquiv ℚ (f 0 0 ⟨0, by decide⟩)) = f 0 0 ⟨0, by decide⟩
      exact (adjoinRootXPowOneEquiv ℚ).symm_apply_apply _
    · rfl
  map_mul' p q := by
    funext i j l
    fin_cases i
    fin_cases j <;> fin_cases l
    · change algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) (p.1 * q.1) =
        algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) p.1 *
          algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) q.1
      exact map_mul _ p.1 q.1
    · rfl
  map_add' p q := by
    funext i j l
    fin_cases i
    fin_cases j <;> fin_cases l
    · change algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) (p.1 + q.1) =
        algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) p.1 +
          algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) q.1
      exact map_add _ p.1 q.1
    · rfl
  commutes' q := by
    funext i j l
    fin_cases i
    fin_cases j <;> fin_cases l
    · change algebraMap ℚ _ ((algebraMap ℚ ℚ) q) = algebraMap ℚ _ q
      simp
    · rfl

private noncomputable def ratProdCubeEquivModel :
    (ℚ × AdjoinRoot ((X : ℚ[X]) ^ 3)) ≃ₐ[ℚ]
      OneGenModel (fun _ : Fin 1 ↦ ℚ) (fun _ ↦ ![1, 0, 1]) where
  toFun p _ j l :=
    match j with
    | ⟨0, _⟩ => algebraMap ℚ _ p.1
    | ⟨1, _⟩ => Fin.elim0 l
    | ⟨2, _⟩ => p.2
  invFun f := (adjoinRootXPowOneEquiv ℚ (f 0 0 ⟨0, by decide⟩), f 0 2 ⟨0, by decide⟩)
  left_inv p := by
    ext
    · change adjoinRootXPowOneEquiv ℚ (algebraMap ℚ _ p.1) = p.1
      rw [AlgEquiv.commutes]
      rfl
    · rfl
  right_inv f := by
    funext i j l
    fin_cases i
    fin_cases j
    · fin_cases l
      change (adjoinRootXPowOneEquiv ℚ).symm
        (adjoinRootXPowOneEquiv ℚ (f 0 0 ⟨0, by decide⟩)) = f 0 0 ⟨0, by decide⟩
      exact (adjoinRootXPowOneEquiv ℚ).symm_apply_apply _
    · exact Fin.elim0 l
    · fin_cases l; rfl
  map_mul' p q := by
    funext i j l
    fin_cases i
    fin_cases j
    · fin_cases l
      change algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) (p.1 * q.1) =
        algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) p.1 *
          algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) q.1
      exact map_mul _ p.1 q.1
    · exact Fin.elim0 l
    · fin_cases l; rfl
  map_add' p q := by
    funext i j l
    fin_cases i
    fin_cases j
    · fin_cases l
      change algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) (p.1 + q.1) =
        algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) p.1 +
          algebraMap ℚ (AdjoinRoot ((X : ℚ[X]) ^ 1)) q.1
      exact map_add _ p.1 q.1
    · exact Fin.elim0 l
    · fin_cases l; rfl
  commutes' q := by
    funext i j l
    fin_cases i
    fin_cases j
    · fin_cases l
      change algebraMap ℚ _ ((algebraMap ℚ ℚ) q) = algebraMap ℚ _ q
      simp
    · exact Fin.elim0 l
    · fin_cases l; rfl

/-- Non-vacuity benchmark: `ℚ × ℚ[X] / (X ^ 2)` and `ℚ × ℚ[X] / (X ^ 3)` are not isomorphic as
`ℚ`-algebras, deduced from `oneGenModel_iso_iff`. -/
theorem sanityCheck_rat_prod_sq_not_iso_cube :
    IsEmpty ((ℚ × AdjoinRoot ((X : ℚ[X]) ^ 2)) ≃ₐ[ℚ]
      (ℚ × AdjoinRoot ((X : ℚ[X]) ^ 3))) := by
  refine ⟨fun e ↦ ?_⟩
  have hne : Nonempty (OneGenModel (fun _ : Fin 1 ↦ ℚ) (fun _ ↦ ![1, 1]) ≃ₐ[ℚ]
      OneGenModel (fun _ : Fin 1 ↦ ℚ) (fun _ ↦ ![1, 0, 1])) :=
    ⟨ratProdSqEquivModel.symm.trans (e.trans ratProdCubeEquivModel)⟩
  have hpair : Pairwise fun i₁ i₂ : Fin 1 ↦ IsEmpty (ℚ ≃ₐ[ℚ] ℚ) :=
    fun i₁ i₂ hij ↦ absurd (Subsingleton.elim i₁ i₂) hij
  obtain ⟨h, σ, _, hm_n⟩ := (oneGenModel_iso_iff
    (fun _ : Fin 1 ↦ ℚ) hpair (fun _ : Fin 1 ↦ ℚ) hpair
    (fun _ ↦ by decide) (fun _ ↦ ![1, 1]) (fun _ ↦ by decide)
    (fun _ ↦ by decide) (fun _ ↦ ![1, 0, 1]) (fun _ ↦ by decide)).mp hne
  obtain ⟨hm_eq, _⟩ := hm_n 0
  simp at hm_eq

/-- Non-vacuity benchmark: `ℚ × ℚ[X] / (X ^ 2)` and `ℚ[X] / (X ^ 2) × ℚ` are isomorphic as
`ℚ`-algebras, deduced via `oneGenModel_iso_iff`. -/
theorem sanityCheck_rat_prod_sq_iso_comm :
    Nonempty ((ℚ × AdjoinRoot ((X : ℚ[X]) ^ 2)) ≃ₐ[ℚ]
      (AdjoinRoot ((X : ℚ[X]) ^ 2) × ℚ)) := by
  have hpair : Pairwise fun i₁ i₂ : Fin 1 ↦ IsEmpty (ℚ ≃ₐ[ℚ] ℚ) :=
    fun i₁ i₂ hij ↦ absurd (Subsingleton.elim i₁ i₂) hij
  have hmodel : Nonempty (OneGenModel (fun _ : Fin 1 ↦ ℚ) (fun _ ↦ ![1, 1]) ≃ₐ[ℚ]
      OneGenModel (fun _ : Fin 1 ↦ ℚ) (fun _ ↦ ![1, 1])) :=
    (oneGenModel_iso_iff
      (fun _ : Fin 1 ↦ ℚ) hpair (fun _ : Fin 1 ↦ ℚ) hpair
      (fun _ ↦ by decide) (fun _ ↦ ![1, 1]) (fun _ ↦ by decide)
      (fun _ ↦ by decide) (fun _ ↦ ![1, 1]) (fun _ ↦ by decide)).mpr
      ⟨rfl, Equiv.refl _, fun _ ↦ ⟨AlgEquiv.refl⟩, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  let prodSwap : (ℚ × AdjoinRoot ((X : ℚ[X]) ^ 2)) ≃ₐ[ℚ]
      (AdjoinRoot ((X : ℚ[X]) ^ 2) × ℚ) :=
    { toFun := Prod.swap
      invFun := Prod.swap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  obtain ⟨e⟩ := hmodel
  exact ⟨ratProdSqEquivModel.trans (e.trans (ratProdSqEquivModel.symm.trans prodSwap))⟩

private theorem irred_rat_sq_add_one : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ (fun x hx ↦ ?_)
  · have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    rw [hdeg]
    decide
  · simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]

/-- The quadratic extension `ℚ[X] / (X ^ 2 + 1)` used in the two-field sanity benchmark. -/
abbrev sanityRatAdjI : Type := AdjoinRoot (X ^ 2 + 1 : ℚ[X])

/-- Irreducibility witness for `X ^ 2 + 1` over `ℚ`, scoped to `Papers.arxiv_2512_20187`. -/
scoped instance instFactIrreducibleRatSqAddOne : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) :=
  ⟨irred_rat_sq_add_one⟩

/-- Two-field family `![ℚ, ℚ[X] / (X ^ 2 + 1)]` used in the sanity benchmark. -/
def sanityTwoFields : Fin 2 → Type
  | ⟨0, _⟩ => ℚ
  | ⟨1, _⟩ => sanityRatAdjI

/-- Field structure on each member of `sanityTwoFields`. -/
noncomputable instance instFieldSanityTwoFields : ∀ i : Fin 2, Field (sanityTwoFields i)
  | ⟨0, _⟩ => inferInstanceAs (Field ℚ)
  | ⟨1, _⟩ => inferInstanceAs (Field sanityRatAdjI)

/-- `ℚ`-algebra structure on each member of `sanityTwoFields`. -/
noncomputable instance instAlgebraSanityTwoFields : ∀ i : Fin 2, Algebra ℚ (sanityTwoFields i)
  | ⟨0, _⟩ => inferInstanceAs (Algebra ℚ ℚ)
  | ⟨1, _⟩ => inferInstanceAs (Algebra ℚ sanityRatAdjI)

/-- Finite-dimensionality over `ℚ` of each member of `sanityTwoFields`. -/
instance instFiniteDimensionalSanityTwoFields :
    ∀ i : Fin 2, FiniteDimensional ℚ (sanityTwoFields i)
  | ⟨0, _⟩ => inferInstanceAs (FiniteDimensional ℚ ℚ)
  | ⟨1, _⟩ => (AdjoinRoot.powerBasis irred_rat_sq_add_one.ne_zero).finite

/-- Reordered two-field family `![ℚ[X] / (X ^ 2 + 1), ℚ]` used in the sanity benchmark. -/
def sanityTwoFieldsSwap : Fin 2 → Type
  | ⟨0, _⟩ => sanityRatAdjI
  | ⟨1, _⟩ => ℚ

/-- Field structure on each member of `sanityTwoFieldsSwap`. -/
noncomputable instance instFieldSanityTwoFieldsSwap : ∀ j : Fin 2, Field (sanityTwoFieldsSwap j)
  | ⟨0, _⟩ => inferInstanceAs (Field sanityRatAdjI)
  | ⟨1, _⟩ => inferInstanceAs (Field ℚ)

/-- `ℚ`-algebra structure on each member of `sanityTwoFieldsSwap`. -/
noncomputable instance instAlgebraSanityTwoFieldsSwap :
    ∀ j : Fin 2, Algebra ℚ (sanityTwoFieldsSwap j)
  | ⟨0, _⟩ => inferInstanceAs (Algebra ℚ sanityRatAdjI)
  | ⟨1, _⟩ => inferInstanceAs (Algebra ℚ ℚ)

/-- Finite-dimensionality over `ℚ` of each member of `sanityTwoFieldsSwap`. -/
instance instFiniteDimensionalSanityTwoFieldsSwap :
    ∀ j : Fin 2, FiniteDimensional ℚ (sanityTwoFieldsSwap j)
  | ⟨0, _⟩ => (AdjoinRoot.powerBasis irred_rat_sq_add_one.ne_zero).finite
  | ⟨1, _⟩ => inferInstanceAs (FiniteDimensional ℚ ℚ)

/-- Non-vacuity benchmark with two distinct field extensions `ℚ` and `ℚ[X] / (X ^ 2 + 1)`
permuted by `Equiv.swap 0 1`. -/
theorem sanityCheck_two_fields_swap :
    Nonempty (OneGenModel sanityTwoFields
        (fun i ↦ if i = 0 then (fun _ : Fin 1 ↦ 2) else (fun _ : Fin 1 ↦ 1)) ≃ₐ[ℚ]
      OneGenModel sanityTwoFieldsSwap
        (fun j ↦ if j = 0 then (fun _ : Fin 1 ↦ 1) else (fun _ : Fin 1 ↦ 2))) := by
  have hdim : Module.finrank ℚ sanityRatAdjI = 2 := by
    rw [(AdjoinRoot.powerBasis irred_rat_sq_add_one.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hno : IsEmpty (ℚ ≃ₐ[ℚ] sanityRatAdjI) := ⟨fun e ↦ by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_self, hdim] at h
    omega⟩
  have hLpair : Pairwise fun i₁ i₂ : Fin 2 ↦
      IsEmpty (sanityTwoFields i₁ ≃ₐ[ℚ] sanityTwoFields i₂) := by
    intro i₁ i₂ hij
    fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hij
    · exact hno
    · exact ⟨fun e ↦ hno.false e.symm⟩
    · exact absurd rfl hij
  have hL'pair : Pairwise fun j₁ j₂ : Fin 2 ↦
      IsEmpty (sanityTwoFieldsSwap j₁ ≃ₐ[ℚ] sanityTwoFieldsSwap j₂) := by
    intro j₁ j₂ hij
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hij
    · exact ⟨fun e ↦ hno.false e.symm⟩
    · exact hno
    · exact absurd rfl hij
  refine (oneGenModel_iso_iff sanityTwoFields hLpair sanityTwoFieldsSwap hL'pair
    (fun _ ↦ by decide)
    (fun i ↦ if i = 0 then (fun _ : Fin 1 ↦ 2) else (fun _ : Fin 1 ↦ 1))
    (fun i ↦ by fin_cases i <;> decide)
    (fun _ ↦ by decide)
    (fun j ↦ if j = 0 then (fun _ : Fin 1 ↦ 1) else (fun _ : Fin 1 ↦ 2))
    (fun j ↦ by fin_cases j <;> decide)).mpr ?_
  refine ⟨rfl, Equiv.swap 0 1, ?_, ?_⟩
  · intro j
    fin_cases j <;> exact ⟨AlgEquiv.refl⟩
  · intro j
    fin_cases j <;> exact ⟨rfl, fun _ ↦ rfl⟩

end SanityChecks

end

end Papers.arxiv_2512_20187
