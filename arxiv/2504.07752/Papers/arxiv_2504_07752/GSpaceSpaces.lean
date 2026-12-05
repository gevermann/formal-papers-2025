module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.GMatrix

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_07752.Errata

/-!
# Skew-Symmetric $g$-Matrix Subspaces and Linear Difference Maps $T_{n,r}, S_{n,r}$

Formalization of the skew-symmetric $g$-matrix subspace $\mathfrak{G}_{n,r}$, the pointed
subspace $\mathfrak{G}^0_{n,r}$, their explicit quadrant coordinate equivalences and dimensions,
and the injective linear difference maps $T_{n,r}$ (`gToFDiffMap`) and $S_{n,r}$
(`gToFStarDiffMap`) from Section 1 (`thm:f-space-g-space`, `thm:f-space-g-space-pointed`,
`thm:fstar-space-gstar-space-pointed`) of Streltsova–Wagner (`arXiv:2504.07752v1`), proved under
standard Lean axioms.

## Main declarations

- `GMatSpace`, `GMatPointedSpace`: skew-symmetric $g$-matrix subspace $\mathfrak{G}_{n,r}$ and
  pointed zero-first-row subspace $\mathfrak{G}^0_{n,r}$.
- `gMatSpaceEquiv`, `gMatPointedSpaceEquiv`, `finrank_GMatSpace`, `finrank_GMatPointedSpace`:
  explicit linear equivalences to small $g$-matrices and dimension formulas
  $\lfloor(r+1)/2\rfloor\lfloor(n-r+1)/2\rfloor$ and $\lfloor(r-1)/2\rfloor\lfloor(n-r+1)/2\rfloor$.
- `gToFDiffMap`, `fMatReal_sub_eq_gToFDiffMap`, `gToFDiffMap_injOn_GMatSpace`,
  `injOn_GMatSpace_gToFDiffMap`: linear map $T_{n,r}$ and injectivity on $\mathfrak{G}_{n,r}$.
- `gToFStarDiffMap`, `fStarMatReal_sub_eq_gToFStarDiffMap`: linear map $S_{n,r}$ and
  $f^*$-difference identity.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 1.1 (`thm:f-g` part 2, L292–296; `rem:g-f+DS-g`, L300–304; `thm:f-space-g-space`,
  L312–330; `thm:f-space-g-space-pointed`, L332–343): `GMatSpace`, `GMatPointedSpace`,
  `gMatSpaceEquiv`, `gMatPointedSpaceEquiv`, `finrank_GMatSpace`, `finrank_GMatPointedSpace`,
  `gToFDiffMap`, `fMatReal_sub_eq_gToFDiffMap`, `gToFDiffMap_injOn_GMatSpace`, and
  `injOn_GMatSpace_gToFDiffMap`.
- Section 1.2 (`thm:f*-g*`, L385–393; `thm:fstar-space-gstar-space-pointed`, L395–406):
  `gToFStarDiffMap` and `fStarMatReal_sub_eq_gToFStarDiffMap` (with domain `GMatPointedSpace`).
- Section 3.1 (`lem:g-f`, L632–654): `coeff_gTerm_real`, `gToFDiffMap_injOn_GMatSpace`, and
  `injOn_GMatSpace_gToFDiffMap` (via `gCoeffs_eq_of_eq_mvPoly` in `Errata.lean`).

## Formalization notes

- `lem:g-f` (`eq:f-g-to-be-inverted`, L632–654) omits the factor `(x - 1)^{j - (t - k)}` in its
  unamended `[y^t]`-coefficient recovery formula (disproved in `Errata.lean`);
  `gToFDiffMap_injOn_GMatSpace` proves injectivity of $T_{n,r}$ directly from the bivariate
  polynomial identity via `gCoeffs_eq_of_eq_mvPoly` from `Errata.lean`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Skew-Symmetric $g$-Matrix Subspaces and Quadrant Equivalences -/

section SkewSubspaces

/-- Subspace $\mathfrak{G}_{n,r}$ of real `(r + 1) × (n - r + 1)` matrices satisfying the
skew-symmetries `g (Fin.rev j) k = -g j k` and `g j (Fin.rev k) = -g j k`. -/
def GMatSpace (n r : ℕ) : Submodule ℝ (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) where
  carrier := {g | (∀ j k, g (Fin.rev j) k = -g j k) ∧ (∀ j k, g j (Fin.rev k) = -g j k)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨fun j k ↦ by simp [ha.1 j k, hb.1 j k]; ring,
    fun j k ↦ by simp [ha.2 j k, hb.2 j k]; ring⟩
  smul_mem' c g hg := ⟨fun j k ↦ by simp [hg.1 j k], fun j k ↦ by simp [hg.2 j k]⟩

@[simp]
lemma mem_GMatSpace_iff (n r : ℕ) (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) :
    g ∈ GMatSpace n r ↔
      (∀ j k, g (Fin.rev j) k = -g j k) ∧ (∀ j k, g j (Fin.rev k) = -g j k) := by
  rfl

lemma GMatSpace.rev_left {n r : ℕ} {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ}
    (hg : g ∈ GMatSpace n r) (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    g (Fin.rev j) k = -g j k :=
  hg.1 j k

lemma GMatSpace.rev_right {n r : ℕ} {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ}
    (hg : g ∈ GMatSpace n r) (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    g j (Fin.rev k) = -g j k :=
  hg.2 j k

lemma GMatSpace.rev_rev {n r : ℕ} {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ}
    (hg : g ∈ GMatSpace n r) (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    g (Fin.rev j) (Fin.rev k) = g j k := by
  rw [GMatSpace.rev_left hg, GMatSpace.rev_right hg, neg_neg]

lemma mem_GMatSpace_iff_all_symm (n r : ℕ) (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) :
    g ∈ GMatSpace n r ↔
      (∀ j k, g (Fin.rev j) k = -g j k) ∧ (∀ j k, g j (Fin.rev k) = -g j k) ∧
        (∀ j k, g (Fin.rev j) (Fin.rev k) = g j k) :=
  ⟨fun hg ↦ ⟨hg.1, hg.2, GMatSpace.rev_rev hg⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩

lemma GMatSpace.sum_col_eq_zero {n r : ℕ} {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ}
    (hg : g ∈ GMatSpace n r) (k : Fin (n - r + 1)) :
    ∑ j : Fin (r + 1), g j k = 0 := by
  have h : ∑ j : Fin (r + 1), g j k = ∑ j : Fin (r + 1), g (Fin.rev j) k :=
    (Equiv.sum_comp Fin.revPerm (fun j ↦ g j k)).symm
  simp only [GMatSpace.rev_left hg, Finset.sum_neg_distrib] at h
  linarith

lemma GMatSpace.sum_row_eq_zero {n r : ℕ} {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ}
    (hg : g ∈ GMatSpace n r) (j : Fin (r + 1)) :
    ∑ k : Fin (n - r + 1), g j k = 0 := by
  have h : ∑ k : Fin (n - r + 1), g j k = ∑ k : Fin (n - r + 1), g j (Fin.rev k) :=
    (Equiv.sum_comp Fin.revPerm (fun k ↦ g j k)).symm
  simp only [GMatSpace.rev_right hg, Finset.sum_neg_distrib] at h
  linarith

/-- Pointed skew-symmetric subspace $\mathfrak{G}^0_{n,r} = \{g \in \mathfrak{G}_{n,r} \mid
\forall k, g_{0,k} = 0\}$. -/
def GMatPointedSpace (n r : ℕ) : Submodule ℝ (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) where
  carrier := {g | g ∈ GMatSpace n r ∧ ∀ k, g 0 k = 0}
  zero_mem' := ⟨(GMatSpace n r).zero_mem, fun _ ↦ rfl⟩
  add_mem' ha hb := ⟨(GMatSpace n r).add_mem ha.1 hb.1, fun k ↦ by simp [ha.2 k, hb.2 k]⟩
  smul_mem' c g hg := ⟨(GMatSpace n r).smul_mem c hg.1, fun k ↦ by simp [hg.2 k]⟩

@[simp]
lemma mem_GMatPointedSpace_iff (n r : ℕ) (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) :
    g ∈ GMatPointedSpace n r ↔ g ∈ GMatSpace n r ∧ ∀ k, g 0 k = 0 := by
  rfl

lemma GMatPointedSpace.le_GMatSpace (n r : ℕ) : GMatPointedSpace n r ≤ GMatSpace n r :=
  fun _ hg ↦ hg.1

lemma GMatPointedSpace.last_row_eq_zero {n r : ℕ}
    {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ} (hg : g ∈ GMatPointedSpace n r)
    (k : Fin (n - r + 1)) :
    g ⟨r, Nat.lt_succ_self r⟩ k = 0 := by
  have hrev : Fin.rev (0 : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := by ext; simp
  rw [← hrev, GMatSpace.rev_left hg.1, hg.2 k, neg_zero]

private def foldSkew {m : ℕ} (f : Fin ((m + 1) / 2) → ℝ) (j : Fin (m + 1)) : ℝ :=
  if hj : j.1 < (m + 1) / 2 then f ⟨j.1, hj⟩
  else if hj' : (Fin.rev j).1 < (m + 1) / 2 then -f ⟨(Fin.rev j).1, hj'⟩
  else 0

private lemma foldSkew_rev {m : ℕ} (f : Fin ((m + 1) / 2) → ℝ) (j : Fin (m + 1)) :
    foldSkew f (Fin.rev j) = -foldSkew f j := by
  have hval : (Fin.rev j).1 = m - j.1 := by simp [Fin.val_rev]
  have hjle : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
  dsimp only [foldSkew]
  rw [Fin.rev_rev]
  by_cases h1 : (Fin.rev j).1 < (m + 1) / 2
  · have h2 : ¬ j.1 < (m + 1) / 2 := by omega
    rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1, neg_neg]
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 < (m + 1) / 2
    · rw [dite_eq_left h2, dite_eq_left h2]
    · rw [dite_eq_right h2, dite_eq_right h2, dite_eq_right h1, neg_zero]

private lemma foldSkew_neg {m : ℕ} (f : Fin ((m + 1) / 2) → ℝ) (j : Fin (m + 1)) :
    foldSkew (-f) j = -foldSkew f j := by
  dsimp only [foldSkew]
  split_ifs <;> simp

private lemma foldSkew_of_lt {m : ℕ} (f : Fin ((m + 1) / 2) → ℝ) (a : Fin ((m + 1) / 2)) :
    foldSkew f ⟨a.1, by omega⟩ = f a := by
  dsimp only [foldSkew]
  simp [a.2]

private lemma foldSkew_eq_self {m : ℕ} (g : Fin (m + 1) → ℝ)
    (hrev : ∀ j : Fin (m + 1), g (Fin.rev j) = -g j) (j : Fin (m + 1)) :
    foldSkew (fun a : Fin ((m + 1) / 2) ↦ g ⟨a.1, by omega⟩) j = g j := by
  dsimp only [foldSkew]
  have hval : (Fin.rev j).1 = m - j.1 := by simp [Fin.val_rev]
  have hjle : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
  by_cases hj : j.1 < (m + 1) / 2
  · simp [hj]
  · by_cases hj' : (Fin.rev j).1 < (m + 1) / 2
    · simp only [hj, ↓reduceDIte, hj', hrev j, neg_neg]
    · simp only [hj, ↓reduceDIte, hj']
      have hmid : Fin.rev j = j := by ext; omega
      have h0 : g j = -g j := by conv_lhs => rw [← hmid, hrev j]
      linarith

/-- Explicit linear equivalence between $\mathfrak{G}_{n,r}$ and the small $g$-matrix space
`Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) → ℝ`. -/
def gMatSpaceEquiv (n r : ℕ) :
    GMatSpace n r ≃ₗ[ℝ] (Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) → ℝ) where
  toFun g p := g.1 ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩
  invFun c :=
    ⟨Matrix.of fun j k ↦ foldSkew (fun a ↦ foldSkew (fun b ↦ c (a, b)) k) j,
      ⟨fun j k ↦ by simp [foldSkew_rev],
       fun j k ↦ by
         simp only [Matrix.of_apply]
         have hfun : (fun a ↦ foldSkew (fun b ↦ c (a, b)) (Fin.rev k)) =
             -(fun a ↦ foldSkew (fun b ↦ c (a, b)) k) := by
           ext a; exact foldSkew_rev _ k
         rw [hfun, foldSkew_neg]⟩⟩
  left_inv g := by
    ext j k
    simp only [Matrix.of_apply]
    have hinner : (fun a : Fin ((r + 1) / 2) ↦
        foldSkew (fun b : Fin ((n - r + 1) / 2) ↦ g.1 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) k) =
        fun a : Fin ((r + 1) / 2) ↦ g.1 ⟨a.1, by omega⟩ k := by
      ext a
      exact foldSkew_eq_self (fun k' ↦ g.1 ⟨a.1, by omega⟩ k')
        (fun k' ↦ GMatSpace.rev_right g.2 _ k') k
    rw [hinner]
    exact foldSkew_eq_self (fun j' ↦ g.1 j' k) (fun j' ↦ GMatSpace.rev_left g.2 j' k) j
  right_inv c := by
    ext ⟨a, b⟩
    simp [foldSkew_of_lt]
  map_add' g₁ g₂ := by ext ⟨a, b⟩; rfl
  map_smul' c g := by ext ⟨a, b⟩; rfl

@[simp]
lemma gMatSpaceEquiv_apply (n r : ℕ) (g : GMatSpace n r)
    (p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2)) :
    gMatSpaceEquiv n r g p = g.1 ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩ := by
  rfl

/-- Dimension of $\mathfrak{G}_{n,r}$ (`thm:f-space-g-space`):
`Module.finrank ℝ (GMatSpace n r) = ((r + 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_GMatSpace (n r : ℕ) :
    Module.finrank ℝ (GMatSpace n r) = ((r + 1) / 2) * ((n - r + 1) / 2) := by
  rw [(gMatSpaceEquiv n r).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Explicit linear equivalence between $\mathfrak{G}^0_{n,r}$ (`1 ≤ r`) and
`Fin ((r - 1) / 2) × Fin ((n - r + 1) / 2) → ℝ`. -/
def gMatPointedSpaceEquiv {n r : ℕ} (hr : 1 ≤ r) :
    GMatPointedSpace n r ≃ₗ[ℝ] (Fin ((r - 1) / 2) × Fin ((n - r + 1) / 2) → ℝ) where
  toFun g p := g.1 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1, by omega⟩
  invFun c :=
    ⟨(gMatSpaceEquiv n r).symm
        (fun p ↦ if hp : p.1.1 = 0 then 0 else c (⟨p.1.1 - 1, by omega⟩, p.2)),
      ⟨((gMatSpaceEquiv n r).symm _).2, fun k ↦ by
        have hrow0 : ∀ b : Fin ((n - r + 1) / 2),
            ((gMatSpaceEquiv n r).symm (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
              if hp : p.1.1 = 0 then 0 else c (⟨p.1.1 - 1, by omega⟩, p.2))).1
              0 ⟨b.1, by omega⟩ = 0 := fun b ↦ by
          have h := congrFun ((gMatSpaceEquiv n r).apply_symm_apply
            (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
              if hp : p.1.1 = 0 then 0 else c (⟨p.1.1 - 1, by omega⟩, p.2)))
            (⟨0, by omega⟩, b)
          simpa [gMatSpaceEquiv] using h
        have hfold := foldSkew_eq_self
          (fun k' ↦ ((gMatSpaceEquiv n r).symm
            (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
              if hp : p.1.1 = 0 then 0 else c (⟨p.1.1 - 1, by omega⟩, p.2))).1 0 k')
          (fun k' ↦ GMatSpace.rev_right ((gMatSpaceEquiv n r).symm _).2 0 k') k
        rw [← hfold]
        have hz : (fun b : Fin ((n - r + 1) / 2) ↦ ((gMatSpaceEquiv n r).symm
            (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
              if hp : p.1.1 = 0 then 0 else c (⟨p.1.1 - 1, by omega⟩, p.2))).1
              0 ⟨b.1, by omega⟩) = 0 := funext hrow0
        rw [hz]
        dsimp only [foldSkew]
        split_ifs <;> simp⟩⟩
  left_inv g := by
    ext j k
    have hcoeff : (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
        if hp : p.1.1 = 0 then 0 else
          g.1 ⟨(p.1.1 - 1) + 1, by omega⟩ ⟨p.2.1, by omega⟩) =
        gMatSpaceEquiv n r ⟨g.1, g.2.1⟩ := by
      ext ⟨a, b⟩
      dsimp only [gMatSpaceEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with ha0
      · have ha : (⟨a.1, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext ha0
        rw [ha, g.2.2]
      · have ha : (⟨(a.1 - 1) + 1, by omega⟩ : Fin (r + 1)) = ⟨a.1, by omega⟩ :=
          Fin.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha0))
        rw [ha]
    have hsym := congrArg (fun x ↦ x.1 j k) ((gMatSpaceEquiv n r).symm_apply_apply ⟨g.1, g.2.1⟩)
    change ((gMatSpaceEquiv n r).symm (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
        if hp : p.1.1 = 0 then 0 else
          g.1 ⟨(p.1.1 - 1) + 1, by omega⟩ ⟨p.2.1, by omega⟩)).1 j k = g.1 j k
    rw [hcoeff]
    exact hsym
  right_inv c := by
    ext ⟨a, b⟩
    have h := congrFun ((gMatSpaceEquiv n r).apply_symm_apply
      (fun p : Fin ((r + 1) / 2) × Fin ((n - r + 1) / 2) ↦
        if hp : p.1.1 = 0 then 0 else c (⟨p.1.1 - 1, by omega⟩, p.2)))
      (⟨a.1 + 1, by omega⟩, b)
    simpa [gMatSpaceEquiv] using h
  map_add' g₁ g₂ := by ext ⟨a, b⟩; rfl
  map_smul' c g := by ext ⟨a, b⟩; rfl

@[simp]
lemma gMatPointedSpaceEquiv_apply {n r : ℕ} (hr : 1 ≤ r) (g : GMatPointedSpace n r)
    (p : Fin ((r - 1) / 2) × Fin ((n - r + 1) / 2)) :
    gMatPointedSpaceEquiv hr g p = g.1 ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1, by omega⟩ := by
  rfl

/-- Dimension of $\mathfrak{G}^0_{n,r}$ (`thm:f-space-g-space-pointed`, `1 ≤ r`):
`Module.finrank ℝ (GMatPointedSpace n r) = ((r - 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_GMatPointedSpace {n r : ℕ} (hr : 1 ≤ r) :
    Module.finrank ℝ (GMatPointedSpace n r) = ((r - 1) / 2) * ((n - r + 1) / 2) := by
  rw [(gMatPointedSpaceEquiv hr).finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

end SkewSubspaces

/-! ### 2. Linear Difference Transformations $T_{n,r}$ and $S_{n,r}$ and Injectivity -/

section LinearTransformations

/-- Linear transformation $T_{n,r}$ (`eq:f-g-coefficients`) sending `g` to the `f`-matrix
difference `f(W) - f(V)`. -/
def gToFDiffMap (n r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin (n + 1)) ℝ where
  toFun g s t :=
    ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
        ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
          ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * g j k
      else 0
  map_add' g₁ g₂ := by
    ext s t
    change (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
        ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
          ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * (g₁ j k + g₂ j k)
      else 0) =
      (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
          ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
            ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * g₁ j k
        else 0) +
      (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
          ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
            ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * g₂ j k
        else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  map_smul' c g := by
    ext s t
    change (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
        ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
          ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * (c * g j k)
      else 0) =
      c * (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
          ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
            ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * g j k
        else 0)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring

@[simp]
lemma gToFDiffMap_apply (n r : ℕ) (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ)
    (s : Fin r) (t : Fin (n + 1)) :
    gToFDiffMap n r g s t =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if k.1 ≤ t.1 ∧ j.1 + k.1 ≤ s.1 + t.1 then
          ((Nat.choose j.1 (t.1 - k.1) : ℕ) : ℝ) *
            ((Nat.choose (r - j.1) (s.1 + t.1 - j.1 - k.1) : ℕ) : ℝ) * g j k
        else 0 := by
  rfl

/-- Matrix form of `thm:f-g` part 2 (`1 ≤ r ≤ n`): `fMatReal W - fMatReal V = T_{n,r}(g(V → W))`.
-/
theorem fMatReal_sub_eq_gToFDiffMap {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    fMatReal W - fMatReal V = gToFDiffMap n r (gMatReal V W) := by
  ext s t
  simp only [Matrix.sub_apply, fMatReal_apply, gToFDiffMap_apply, gMatReal_apply]
  have hcast : ((fCount W s.1 t.1 : ℝ) - (fCount V s.1 t.1 : ℝ)) =
      (((fCount W s.1 t.1 : ℤ) - (fCount V s.1 t.1 : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hcast, fCount_sub_eq_gMat hr hrn hV hW s.1 t.1]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp

lemma fMatReal_eq_add_gToFDiffMap {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    fMatReal W = fMatReal V + gToFDiffMap n r (gMatReal V W) := by
  rw [← fMatReal_sub_eq_gToFDiffMap hr hrn hV hW, add_sub_cancel]

private lemma coeff_X0_pow_mul_X1_pow_real (a b s t : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b :
        MvPolynomial (Fin 2) ℝ)).coeff
      (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) =
      if a = s ∧ b = t then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have heq : Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b =
      Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t ↔ a = s ∧ b = t := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  simp [heq]

lemma coeff_gTerm_real (r j k s t : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ j *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ k).coeff
      (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) =
      if k ≤ t ∧ j + k ≤ s + t then
        ((Nat.choose j (t - k) : ℕ) : ℝ) *
          ((Nat.choose (r - j) (s + t - j - k) : ℕ) : ℝ)
      else 0 := by
  let μ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t
  have h1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℝ) ^ j =
      ∑ a ∈ Finset.range (j + 1), MvPolynomial.C ((Nat.choose j a : ℕ) : ℝ) *
        MvPolynomial.X (0 : Fin 2) ^ (j - a) * MvPolynomial.X (1 : Fin 2) ^ a := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← MvPolynomial.C_eq_natCast]; ring
  have h2 : (1 + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ (r - j) =
      ∑ b ∈ Finset.range (r - j + 1), MvPolynomial.C ((Nat.choose (r - j) b : ℕ) : ℝ) *
        MvPolynomial.X (0 : Fin 2) ^ b := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← MvPolynomial.C_eq_natCast]; simp [mul_comm]
  rw [h1, h2, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (r - j + 1),
      (MvPolynomial.C ((Nat.choose j a : ℕ) : ℝ) * MvPolynomial.X (0 : Fin 2) ^ (j - a) *
          MvPolynomial.X (1 : Fin 2) ^ a *
          (MvPolynomial.C ((Nat.choose (r - j) b : ℕ) : ℝ) * MvPolynomial.X (0 : Fin 2) ^ b) *
          MvPolynomial.X (1 : Fin 2) ^ k).coeff μ =
        if j - a + b = s ∧ a + k = t then
          ((Nat.choose j a : ℕ) : ℝ) * ((Nat.choose (r - j) b : ℕ) : ℝ) else 0 := by
    intro a _ b _
    have hmul :
        MvPolynomial.C ((Nat.choose j a : ℕ) : ℝ) * MvPolynomial.X (0 : Fin 2) ^ (j - a) *
            MvPolynomial.X (1 : Fin 2) ^ a *
            (MvPolynomial.C ((Nat.choose (r - j) b : ℕ) : ℝ) * MvPolynomial.X (0 : Fin 2) ^ b) *
            MvPolynomial.X (1 : Fin 2) ^ k =
          MvPolynomial.C (((Nat.choose j a : ℕ) : ℝ) * ((Nat.choose (r - j) b : ℕ) : ℝ)) *
            (MvPolynomial.X (0 : Fin 2) ^ (j - a + b) * MvPolynomial.X (1 : Fin 2) ^ (a + k)) := by
      rw [map_mul, pow_add, pow_add]; ring
    rw [hmul, MvPolynomial.coeff_C_mul, coeff_X0_pow_mul_X1_pow_real]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl (hterm a ha)]
  by_cases hcond : k ≤ t ∧ j + k ≤ s + t
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
    by_cases ha_le : t - k ≤ j
    · have ha_mem : t - k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (t - k)]
      · by_cases hb_le : s + t - j - k ≤ r - j
        · have hb_mem : s + t - j - k ∈ Finset.range (r - j + 1) :=
            Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (s + t - j - k)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, by omega⟩).elim)]
          · intro b _ hbne
            rw [ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ (hbne (by omega)).elim)]
          · intro hnot; exact (hnot hb_mem).elim
        · have hzero : Nat.choose (r - j) (s + t - j - k) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp only [hzero, Nat.cast_zero, mul_zero]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb' : b ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ (hb_le (by omega)).elim)]
      · intro a _ hane
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ (hane (by omega)).elim)]
      · intro hnot; exact (hnot ha_mem).elim
    · have hzero : Nat.choose j (t - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [hzero, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have ha' : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ (ha_le (by omega)).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have ha' : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ ↦ (hcond ⟨by omega, by omega⟩).elim)]

/-- Injectivity of $T_{n,r}$ on $\mathfrak{G}_{n,r}$ (`rem:g-f+DS-g` / `lem:g-f`): if
`g ∈ GMatSpace n r` and `gToFDiffMap n r g = 0`, then `g = 0`. -/
theorem gToFDiffMap_injOn_GMatSpace {n r : ℕ}
    {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ} (hg : g ∈ GMatSpace n r)
    (h0 : gToFDiffMap n r g = 0) : g = 0 := by
  rcases lt_or_ge n r with hnr | hrn
  · ext j k
    have hk0 : Fin.rev k = k := by ext; simp; omega
    have hskew : g j k = -g j k := by conv_lhs => rw [← hk0, GMatSpace.rev_right hg]
    simp only [Matrix.zero_apply]
    linarith
  · let P : MvPolynomial (Fin 2) ℝ :=
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (g j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) *
          MvPolynomial.X (1 : Fin 2) ^ k.1
    have hP0 : P = 0 := by
      ext μ
      have hμ : μ = Finsupp.single (0 : Fin 2) (μ 0) + Finsupp.single (1 : Fin 2) (μ 1) := by
        ext i; fin_cases i <;> simp
      rw [hμ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_sum, mul_assoc, MvPolynomial.coeff_C_mul, ← mul_assoc,
        coeff_gTerm_real]
      set s := μ 0
      set t := μ 1
      rcases lt_trichotomy s r with hsr | hsr | hsr
      · by_cases htn : t ≤ n
        · have hst := congrArg (fun M ↦ M ⟨s, hsr⟩ ⟨t, Nat.lt_succ_of_le htn⟩) h0
          simpa [gToFDiffMap_apply, mul_comm] using hst
        · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hc
          · have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
            have hknr : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
            by_cases htk : t - k.1 ≤ j.1
            · omega
            · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · simp
      · rw [hsr]
        by_cases htnr : t ≤ n - r
        · let kt : Fin (n - r + 1) := ⟨t, Nat.lt_succ_of_le htnr⟩
          have hcol : ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
              g j k * (if k.1 ≤ t ∧ j.1 + k.1 ≤ r + t then
                ((Nat.choose j.1 (t - k.1) : ℕ) : ℝ) *
                  ((Nat.choose (r - j.1) (r + t - j.1 - k.1) : ℕ) : ℝ)
              else 0) = ∑ j : Fin (r + 1), g j kt := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single kt]
            · have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
              have hsub : r + t - j.1 - t = r - j.1 := by omega
              simp only [kt, le_refl, true_and, show j.1 + t ≤ r + t by omega, ↓reduceIte,
                Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, hsub, Nat.choose_self, mul_one]
            · intro k _ hkne
              split_ifs with hc
              · have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
                have hne : k.1 ≠ t := fun h ↦ hkne (Fin.ext h)
                have hgt : r - j.1 < r + t - j.1 - k.1 := by omega
                rw [Nat.choose_eq_zero_of_lt hgt]; simp
              · simp
            · intro hnot; exact (hnot (Finset.mem_univ kt)).elim
          rw [hcol, GMatSpace.sum_col_eq_zero hg kt]
        · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hc
          · have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
            have hknr : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
            have hgt : r - j.1 < r + t - j.1 - k.1 := by omega
            rw [Nat.choose_eq_zero_of_lt hgt]; simp
          · simp
      · refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hc
        · have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
          have hgt : r - j.1 < s + t - j.1 - k.1 := by omega
          rw [Nat.choose_eq_zero_of_lt hgt]; simp
        · simp
    let g₁ : ℕ → ℕ → ℝ := fun j k ↦
      if hj : j ≤ r then
        if hk : k ≤ n - r then g ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩ else 0
      else 0
    have heq :
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
          MvPolynomial.C (g₁ j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k =
        ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
          MvPolynomial.C (0 : ℝ) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * (MvPolynomial.X (1 : Fin 2)) ^ k := by
      simp only [map_zero, zero_mul, Finset.sum_const_zero]
      rw [← hP0]
      dsimp only [P]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hj : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
      have hk : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
      simp only [g₁, dite_eq_left hj, dite_eq_left hk]
    have hres := gCoeffs_eq_of_eq_mvPoly g₁ (fun _ _ ↦ 0) heq
    ext j k
    have hj : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
    have hk : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
    have hjk := hres j.1 hj k.1 hk
    simp only [g₁, dite_eq_left hj, dite_eq_left hk] at hjk
    exact hjk

/-- Set-injectivity of the linear difference map $T_{n,r}$ (`gToFDiffMap n r`) on the
skew-symmetric $g$-matrix subspace $\mathfrak{G}_{n,r}$ (`GMatSpace n r`). -/
theorem injOn_GMatSpace_gToFDiffMap (n r : ℕ) :
    Set.InjOn (gToFDiffMap n r) (GMatSpace n r) := by
  intro g₁ hg₁ g₂ hg₂ heq
  have hsub : g₁ - g₂ ∈ GMatSpace n r := (GMatSpace n r).sub_mem hg₁ hg₂
  have h0 : gToFDiffMap n r (g₁ - g₂) = 0 := by rw [map_sub, heq, sub_self]
  exact sub_eq_zero.mp (gToFDiffMap_injOn_GMatSpace hsub h0)

/-- Linear transformation $S_{n,r}$ (`eq:f*-g*`) sending `g` to the `f^*`-matrix difference
`f^*(W) - f^*(V)`. -/
def gToFStarDiffMap (n r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ →ₗ[ℝ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun g s t :=
    ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
        -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
          ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) * g j k)
      else 0
  map_add' g₁ g₂ := by
    ext s t
    change (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
        -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
          ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) *
          (g₁ j k + g₂ j k))
      else 0) =
      (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
          -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
            ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) * g₁ j k)
        else 0) +
      (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
          -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
            ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) * g₂ j k)
        else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  map_smul' c g := by
    ext s t
    change (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
        -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
          ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) * (c * g j k))
      else 0) =
      c * (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
          -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
            ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) * g j k)
        else 0)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring

@[simp]
lemma gToFStarDiffMap_apply (n r : ℕ) (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ)
    (s t : Fin (n + 1)) :
    gToFStarDiffMap n r g s t =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if j.1 ≤ t.1 ∧ k.1 + j.1 ≤ (n - s.1) + t.1 then
          -(((Nat.choose k.1 (t.1 - j.1) : ℕ) : ℝ) *
            ((Nat.choose (n - r - k.1) ((n - s.1) + t.1 - k.1 - j.1) : ℕ) : ℝ) * g j k)
        else 0 := by
  rfl

private lemma coeff_fStarPoly_int {n r : ℕ} (V : Fin n → Fin r → ℝ) {s : ℕ} (hs : s ≤ n)
    (t : ℕ) :
    (fStarPoly V).coeff (Finsupp.single (0 : Fin 2) (n - s) + Finsupp.single (1 : Fin 2) t) =
      (fStarCount V s t : ℤ) := by
  classical
  rw [fStarPoly_def, MvPolynomial.coeff_sum]
  have hsum : ∑ F ∈ dependencyFinset V,
      (MvPolynomial.X (0 : Fin 2) ^ zeroCount F * MvPolynomial.X (1 : Fin 2) ^ negCount F).coeff
        (Finsupp.single (0 : Fin 2) (n - s) + Finsupp.single (1 : Fin 2) t) =
      ∑ F ∈ dependencyFinset V,
        if posCount F + negCount F = s ∧ negCount F = t then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    have htot := zeroCount_add_negCount_add_posCount F
    have heq : Finsupp.single (0 : Fin 2) (zeroCount F) +
        Finsupp.single (1 : Fin 2) (negCount F) =
        Finsupp.single (0 : Fin 2) (n - s) + Finsupp.single (1 : Fin 2) t ↔
        posCount F + negCount F = s ∧ negCount F = t := by
      constructor
      · intro h
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
        omega
      · rintro ⟨hpos, hneg⟩
        have hz : zeroCount F = n - s := by omega
        rw [hz, hneg]
    by_cases h : posCount F + negCount F = s ∧ negCount F = t
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' (heq.mpr h)).elim),
        ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim)]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h (heq.mp h')).elim),
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
  rw [hsum, Finset.sum_boole, fStarCount_def]

/-- Matrix form of `thm:f*-g*` (`1 ≤ r ≤ n`):
`fStarMatReal W - fStarMatReal V = S_{n,r}(g(V → W))`. -/
theorem fStarMatReal_sub_eq_gToFStarDiffMap {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    fStarMatReal W - fStarMatReal V = gToFStarDiffMap n r (gMatReal V W) := by
  ext s t
  simp only [Matrix.sub_apply, fStarMatReal_apply, gToFStarDiffMap_apply, gMatReal_apply]
  have hs : s.1 ≤ n := Nat.lt_succ_iff.mp s.2
  have hpoly := congrArg (MvPolynomial.map (Int.castRingHom ℝ))
    (fStarPoly_sub_eq_gPoly hr hrn hV hW)
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 2) ℝ ↦
    P.coeff (Finsupp.single (0 : Fin 2) (n - s.1) + Finsupp.single (1 : Fin 2) t.1)) hpoly
  rw [map_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    coeff_fStarPoly_int W hs t.1, coeff_fStarPoly_int V hs t.1] at hcoeff
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hcoeff
  rw [map_sum, MvPolynomial.coeff_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap : gMat W V j k = -gMat V W j k := by rw [gMat_swap hr hrn hV hW]; simp
  have hterm :
      MvPolynomial.map (Int.castRingHom ℝ)
          (MvPolynomial.C (gMat W V j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k.1 *
            (MvPolynomial.X (0 : Fin 2) + 1) ^ (n - r - k.1) *
            MvPolynomial.X (1 : Fin 2) ^ j.1) =
        MvPolynomial.C (-(gMat V W j k : ℝ)) *
          ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k.1 *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (n - r - k.1) *
            MvPolynomial.X (1 : Fin 2) ^ j.1) := by
    simp only [map_mul, map_pow, map_add, map_one, MvPolynomial.map_X,
      hswap, map_neg, map_intCast, eq_intCast]
    ring
  rw [hterm, MvPolynomial.coeff_C_mul, coeff_gTerm_real]
  split_ifs <;> ring

lemma fStarMatReal_eq_add_gToFStarDiffMap {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    fStarMatReal W = fStarMatReal V + gToFStarDiffMap n r (gMatReal V W) := by
  rw [← fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW, add_sub_cancel]

end LinearTransformations

end Papers.arxiv_2504_07752
