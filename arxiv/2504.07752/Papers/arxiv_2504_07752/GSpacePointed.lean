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

public import Papers.arxiv_2504_07752.GSpaceSpaces

import Papers.arxiv_2504_07752.AllMutationTypes
import Papers.arxiv_2504_07752.Errata
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear/Affine Spans and Pointed $g$-Space / $f$-Space / $f^*$-Space Equalities

Formalization of the linear spans $\mathfrak{G}_{n,r}^{\mathrm{span}}$ and $\mathfrak{G}^0_{n,r}$,
the affine spans $\mathfrak{F}_{n,r}$, $\mathfrak{F}^0_{n,r}$, $\mathfrak{F}^*_{n,r}$, and
$(\mathfrak{F}^*_{n,r})^0$, the pointed first-row vanishing lemma $g_{0,k}(V \to W) = 0$
(Section 4, L736–738), and the complete pointed space characterization
`GMatrixPointedSpan n r = GMatPointedSpace n r` together with its $f$- and $f^*$-space
consequences (`thm:f-space-g-space-pointed`, `thm:fstar-space-gstar-space-pointed`) from
Streltsova–Wagner (`arXiv:2504.07752v1`), proved under standard Lean axioms.

## Main declarations

- `gToFStarDiffMap_injective`, `gToFStarDiffMap_injOn_GMatSpace`: injectivity of $S_{n,r}$.
- `GMatrixSpan`, `GMatrixPointedSpan`, `FMatrixAffineSpan`, `FMatrixPointedAffineSpan`,
  `FStarMatrixAffineSpan`, `FStarMatrixPointedAffineSpan`: linear and affine spans.
- `direction_FMatrixAffineSpan`, `direction_FMatrixPointedAffineSpan`,
  `direction_FStarMatrixAffineSpan`, `direction_FStarMatrixPointedAffineSpan`: direction
  identifications via `gToFDiffMap` and `gToFStarDiffMap`.
- `gMat_zero_row_eq_zero_of_isPointed`, `gMat_last_row_eq_zero_of_isPointed`: vanishing of
  `gMat V W 0 k` and `gMat V W r k` for pointed configurations `V, W`.
- `GMatrixPointedSpan_eq_GMatPointedSpace`, `finrank_GMatrixPointedSpan`,
  `FMatrixPointedAffineSpan_eq_mk'`, `coe_FMatrixPointedAffineSpan_eq`,
  `FStarMatrixPointedAffineSpan_eq_mk'`, `coe_FStarMatrixPointedAffineSpan_eq`: pointed equality
  theorems (`thm:f-space-g-space-pointed`, `thm:fstar-space-gstar-space-pointed`).
- `exists_inGeneralPosition_isPointed`: non-vacuity witness for `1 ≤ r`.

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 1.1 (`thm:f-space-g-space`, `thm:f-space-g-space-pointed`, L312–343) and Section 1.2
  (`thm:fstar-space-gstar-space-pointed`, L395–406).
- Section 4 (`sec:g-space`, L735–754): pointed `g_{0,k} = 0` lemma and pointed equality
  `GMatrixPointedSpan n r = GMatPointedSpace n r` via `lem:all-mutations` and `lem:basis1`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-- Injectivity of $S_{n,r}$ (`r ≤ n`): `gToFStarDiffMap n r` is injective on the entire space
`Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ`. -/
theorem gToFStarDiffMap_injective {n r : ℕ} (hrn : r ≤ n) :
    Function.Injective (gToFStarDiffMap n r) := by
  rw [injective_iff_map_eq_zero]
  intro g h0
  let P : MvPolynomial (Fin 2) ℝ :=
    ∑ k : Fin (n - r + 1), ∑ j : Fin (r + 1),
      MvPolynomial.C (-g j k) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k.1 *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (n - r - k.1) *
        MvPolynomial.X (1 : Fin 2) ^ j.1
  have hP0 : P = 0 := by
    ext μ
    have hμ : μ = Finsupp.single (0 : Fin 2) (μ 0) + Finsupp.single (1 : Fin 2) (μ 1) := by
      ext i; fin_cases i <;> simp
    rw [hμ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    dsimp only [P]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, mul_assoc, MvPolynomial.coeff_C_mul, ← mul_assoc,
      coeff_gTerm_real]
    set s' := μ 0
    set t' := μ 1
    by_cases hs' : s' ≤ n - r
    · by_cases ht' : t' ≤ n
      · let s : Fin (n + 1) := ⟨n - s', Nat.lt_succ_of_le (Nat.sub_le n s')⟩
        let t : Fin (n + 1) := ⟨t', Nat.lt_succ_of_le ht'⟩
        have hns : n - s.1 = s' := by dsimp only [s]; omega
        have hst := congrArg (fun M ↦ M s t) h0
        simp only [gToFStarDiffMap_apply, Matrix.zero_apply] at hst
        rw [Finset.sum_comm]
        refine Eq.trans ?_ hst
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hns]
        split_ifs <;> ring
      · refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hc
        · have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
          have hknr : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
          by_cases htj : t' - j.1 ≤ k.1
          · omega
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · simp
    · refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hc
      · have hknr : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
        have hgt : n - r - k.1 < s' + t' - k.1 - j.1 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
      · simp
  let g₁ : ℕ → ℕ → ℝ := fun k j ↦
    if hk : k ≤ n - r then
      if hj : j ≤ r then -g ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    else 0
  have heq :
      ∑ k ∈ Finset.range (n - r + 1), ∑ j ∈ Finset.range (n - (n - r) + 1),
        MvPolynomial.C (g₁ k j) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (n - r - k) * (MvPolynomial.X (1 : Fin 2)) ^ j =
      ∑ k ∈ Finset.range (n - r + 1), ∑ j ∈ Finset.range (n - (n - r) + 1),
        MvPolynomial.C (0 : ℝ) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (n - r - k) * (MvPolynomial.X (1 : Fin 2)) ^ j := by
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
    rw [← hP0]
    dsimp only [P]
    have hnnr : n - (n - r) = r := by omega
    rw [hnnr, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
    have hj : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
    simp only [g₁, dite_eq_left hk, dite_eq_left hj]
  have hres := gCoeffs_eq_of_eq_mvPoly (n := n) (r := n - r) g₁ (fun _ _ ↦ 0) heq
  ext j k
  have hk : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
  have hj : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
  have hkj := hres k.1 hk j.1 (by omega)
  simp only [g₁, dite_eq_left hk, dite_eq_left hj] at hkj
  exact neg_eq_zero.mp hkj

/-- If `g ∈ GMatSpace n r` satisfies `gToFStarDiffMap n r g = 0`, then `g = 0`. -/
theorem gToFStarDiffMap_injOn_GMatSpace {n r : ℕ}
    {g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ} (hg : g ∈ GMatSpace n r)
    (h0 : gToFStarDiffMap n r g = 0) : g = 0 := by
  rcases lt_or_ge n r with hnr | hrn
  · ext j k
    have hk0 : Fin.rev k = k := by ext; simp; omega
    have hskew : g j k = -g j k := by conv_lhs => rw [← hk0, GMatSpace.rev_right hg]
    simp only [Matrix.zero_apply]
    linarith
  · exact gToFStarDiffMap_injective hrn (h0.trans (map_zero _).symm)

/-! ### 1. Linear and Affine Spans of $g$-, $f$-, and $f^*$-Matrices -/

section SpansAndDirections

/-- Linear subspace $\mathfrak{G}_{n,r}^{\mathrm{span}}$ spanned by all $g$-matrices
`gMatReal V W` of pairs `(V, W)` in general position. -/
def GMatrixSpan (n r : ℕ) : Submodule ℝ (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) :=
  Submodule.span ℝ {g | ∃ V W : Fin n → Fin r → ℝ,
    TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W ∧ g = gMatReal V W}

lemma gMatReal_mem_GMatrixSpan {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W) :
    gMatReal V W ∈ GMatrixSpan n r :=
  Submodule.subset_span ⟨V, W, hV, hW, rfl⟩

/-- Linear subspace $(\mathfrak{G}^0_{n,r})^{\mathrm{span}}$ spanned by all $g$-matrices
`gMatReal V W` of pointed pairs `(V, W)` in general position. -/
def GMatrixPointedSpan (n r : ℕ) : Submodule ℝ (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) :=
  Submodule.span ℝ {g | ∃ V W : Fin n → Fin r → ℝ,
    TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W ∧
      IsPointed V ∧ IsPointed W ∧ g = gMatReal V W}

/-- Affine subspace $\mathfrak{F}_{n,r} = \mathrm{aff}\{f(V) \mid V \in \mathcal{V}_{n,r}\}$. -/
def FMatrixAffineSpan (n r : ℕ) : AffineSubspace ℝ (Matrix (Fin r) (Fin (n + 1)) ℝ) :=
  affineSpan ℝ {M | ∃ V : Fin n → Fin r → ℝ, TauCeti.InGeneralPosition V ∧ M = fMatReal V}

/-- Affine subspace $\mathfrak{F}^0_{n,r} = \mathrm{aff}\{f(V) \mid V \in \mathcal{V}^0_{n,r}\}$.
-/
def FMatrixPointedAffineSpan (n r : ℕ) : AffineSubspace ℝ (Matrix (Fin r) (Fin (n + 1)) ℝ) :=
  affineSpan ℝ {M | ∃ V : Fin n → Fin r → ℝ,
    TauCeti.InGeneralPosition V ∧ IsPointed V ∧ M = fMatReal V}

/-- Affine subspace $\mathfrak{F}^*_{n,r} = \mathrm{aff}\{f^*(V) \mid V \in \mathcal{V}_{n,r}\}$.
-/
def FStarMatrixAffineSpan (n r : ℕ) :
    AffineSubspace ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  affineSpan ℝ {M | ∃ V : Fin n → Fin r → ℝ, TauCeti.InGeneralPosition V ∧ M = fStarMatReal V}

/-- Affine subspace
$(\mathfrak{F}^*_{n,r})^0 = \mathrm{aff}\{f^*(V) \mid V \in \mathcal{V}^0_{n,r}\}$. -/
def FStarMatrixPointedAffineSpan (n r : ℕ) :
    AffineSubspace ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  affineSpan ℝ {M | ∃ V : Fin n → Fin r → ℝ,
    TauCeti.InGeneralPosition V ∧ IsPointed V ∧ M = fStarMatReal V}

lemma mem_GMatSpace_gMatReal (n r : ℕ) (V W : Fin n → Fin r → ℝ) :
    gMatReal V W ∈ GMatSpace n r := by
  refine (mem_GMatSpace_iff n r _).mpr ⟨fun j k ↦ ?_, fun j k ↦ ?_⟩
  · simp [gMatReal_apply, gMat_rev_left]
  · simp [gMatReal_apply, gMat_rev_right]

/-- The linear span `GMatrixSpan n r` of `gMatReal` matrices is contained in `GMatSpace n r`. -/
theorem GMatrixSpan_le_GMatSpace (n r : ℕ) : GMatrixSpan n r ≤ GMatSpace n r := by
  rw [GMatrixSpan, Submodule.span_le]
  rintro g ⟨V, W, _, _, rfl⟩
  exact mem_GMatSpace_gMatReal n r V W

/-- The pointed $g$-matrix span `GMatrixPointedSpan n r` is contained in `GMatrixSpan n r`. -/
theorem GMatrixPointedSpan_le_GMatrixSpan (n r : ℕ) : GMatrixPointedSpan n r ≤ GMatrixSpan n r :=
  Submodule.span_mono fun _ ⟨V, W, hV, hW, _, _, hg⟩ ↦ ⟨V, W, hV, hW, hg⟩

/-- For `1 ≤ r ≤ n`, the direction of `FMatrixAffineSpan n r` is the image of `GMatrixSpan n r`
under `gToFDiffMap n r`. -/
theorem direction_FMatrixAffineSpan {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FMatrixAffineSpan n r).direction = Submodule.map (gToFDiffMap n r) (GMatrixSpan n r) := by
  rw [FMatrixAffineSpan, direction_affineSpan, vectorSpan_def, GMatrixSpan, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro D ⟨M₂, ⟨W, hW, rfl⟩, M₁, ⟨V, hV, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, fMatReal_sub_eq_gToFDiffMap hr hrn hV hW]
    exact Submodule.subset_span ⟨gMatReal V W, ⟨V, W, hV, hW, rfl⟩, rfl⟩
  · rintro D ⟨g, ⟨V, W, hV, hW, rfl⟩, rfl⟩
    rw [← fMatReal_sub_eq_gToFDiffMap hr hrn hV hW, ← vsub_eq_sub]
    exact Submodule.subset_span ⟨fMatReal W, ⟨W, hW, rfl⟩, fMatReal V, ⟨V, hV, rfl⟩, rfl⟩

/-- For `1 ≤ r ≤ n`, the direction of `FMatrixPointedAffineSpan n r` is the image of
`GMatrixPointedSpan n r` under `gToFDiffMap n r`. -/
theorem direction_FMatrixPointedAffineSpan {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FMatrixPointedAffineSpan n r).direction =
      Submodule.map (gToFDiffMap n r) (GMatrixPointedSpan n r) := by
  rw [FMatrixPointedAffineSpan, direction_affineSpan, vectorSpan_def, GMatrixPointedSpan,
    Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro D ⟨M₂, ⟨W, hW, hWp, rfl⟩, M₁, ⟨V, hV, hVp, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, fMatReal_sub_eq_gToFDiffMap hr hrn hV hW]
    exact Submodule.subset_span ⟨gMatReal V W, ⟨V, W, hV, hW, hVp, hWp, rfl⟩, rfl⟩
  · rintro D ⟨g, ⟨V, W, hV, hW, hVp, hWp, rfl⟩, rfl⟩
    rw [← fMatReal_sub_eq_gToFDiffMap hr hrn hV hW, ← vsub_eq_sub]
    exact Submodule.subset_span
      ⟨fMatReal W, ⟨W, hW, hWp, rfl⟩, fMatReal V, ⟨V, hV, hVp, rfl⟩, rfl⟩

/-- For `1 ≤ r ≤ n`, the direction of `FStarMatrixAffineSpan n r` is the image of
`GMatrixSpan n r` under `gToFStarDiffMap n r`. -/
theorem direction_FStarMatrixAffineSpan {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FStarMatrixAffineSpan n r).direction =
      Submodule.map (gToFStarDiffMap n r) (GMatrixSpan n r) := by
  rw [FStarMatrixAffineSpan, direction_affineSpan, vectorSpan_def, GMatrixSpan,
    Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro D ⟨M₂, ⟨W, hW, rfl⟩, M₁, ⟨V, hV, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW]
    exact Submodule.subset_span ⟨gMatReal V W, ⟨V, W, hV, hW, rfl⟩, rfl⟩
  · rintro D ⟨g, ⟨V, W, hV, hW, rfl⟩, rfl⟩
    rw [← fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW, ← vsub_eq_sub]
    exact Submodule.subset_span ⟨fStarMatReal W, ⟨W, hW, rfl⟩, fStarMatReal V, ⟨V, hV, rfl⟩, rfl⟩

/-- For `1 ≤ r ≤ n`, the direction of `FStarMatrixPointedAffineSpan n r` is the image of
`GMatrixPointedSpan n r` under `gToFStarDiffMap n r`. -/
theorem direction_FStarMatrixPointedAffineSpan {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FStarMatrixPointedAffineSpan n r).direction =
      Submodule.map (gToFStarDiffMap n r) (GMatrixPointedSpan n r) := by
  rw [FStarMatrixPointedAffineSpan, direction_affineSpan, vectorSpan_def, GMatrixPointedSpan,
    Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro D ⟨M₂, ⟨W, hW, hWp, rfl⟩, M₁, ⟨V, hV, hVp, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW]
    exact Submodule.subset_span ⟨gMatReal V W, ⟨V, W, hV, hW, hVp, hWp, rfl⟩, rfl⟩
  · rintro D ⟨g, ⟨V, W, hV, hW, hVp, hWp, rfl⟩, rfl⟩
    rw [← fStarMatReal_sub_eq_gToFStarDiffMap hr hrn hV hW, ← vsub_eq_sub]
    exact Submodule.subset_span
      ⟨fStarMatReal W, ⟨W, hW, hWp, rfl⟩, fStarMatReal V, ⟨V, hV, hVp, rfl⟩, rfl⟩

lemma finrank_map_gToFDiffMap_of_le {n r : ℕ} (S : Submodule ℝ _) (hS : S ≤ GMatSpace n r) :
    Module.finrank ℝ (Submodule.map (gToFDiffMap n r) S) = Module.finrank ℝ S := by
  let f : S →ₗ[ℝ] Submodule.map (gToFDiffMap n r) S :=
    (gToFDiffMap n r).restrict fun x hx ↦ Submodule.mem_map_of_mem hx
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext1
    exact gToFDiffMap_injOn_GMatSpace (hS x.2) (congrArg Subtype.val hx)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm.finrank_eq

lemma finrank_map_gToFStarDiffMap_of_le {n r : ℕ} (S : Submodule ℝ _) (hS : S ≤ GMatSpace n r) :
    Module.finrank ℝ (Submodule.map (gToFStarDiffMap n r) S) = Module.finrank ℝ S := by
  let f : S →ₗ[ℝ] Submodule.map (gToFStarDiffMap n r) S :=
    (gToFStarDiffMap n r).restrict fun x hx ↦ Submodule.mem_map_of_mem hx
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext1
    exact gToFStarDiffMap_injOn_GMatSpace (hS x.2) (congrArg Subtype.val hx)
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm.finrank_eq

/-- The image of `GMatSpace n r` under `gToFDiffMap n r` has dimension
`((r + 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_map_gToFDiffMap_GMatSpace (n r : ℕ) :
    Module.finrank ℝ (Submodule.map (gToFDiffMap n r) (GMatSpace n r)) =
      ((r + 1) / 2) * ((n - r + 1) / 2) := by
  rw [finrank_map_gToFDiffMap_of_le (GMatSpace n r) le_rfl, finrank_GMatSpace]

/-- The image of `GMatSpace n r` under `gToFStarDiffMap n r` has dimension
`((r + 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_map_gToFStarDiffMap_GMatSpace (n r : ℕ) :
    Module.finrank ℝ (Submodule.map (gToFStarDiffMap n r) (GMatSpace n r)) =
      ((r + 1) / 2) * ((n - r + 1) / 2) := by
  rw [finrank_map_gToFStarDiffMap_of_le (GMatSpace n r) le_rfl, finrank_GMatSpace]

/-- For `1 ≤ r ≤ n` and `V₀` in general position, `FMatrixAffineSpan n r` equals
`AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatrixSpan n r))`. -/
theorem FMatrixAffineSpan_eq_mk' {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    FMatrixAffineSpan n r =
      AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatrixSpan n r)) := by
  rw [← direction_FMatrixAffineSpan hr hrn]
  refine (AffineSubspace.mk'_eq (subset_affineSpan ℝ _ ?_)).symm
  exact ⟨V₀, hV₀, rfl⟩

/-- For `1 ≤ r ≤ n` and `V₀` in general position, `FStarMatrixAffineSpan n r` equals
`AffineSubspace.mk' (fStarMatReal V₀) (Submodule.map (gToFStarDiffMap n r) (GMatrixSpan n r))`. -/
theorem FStarMatrixAffineSpan_eq_mk' {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) :
    FStarMatrixAffineSpan n r =
      AffineSubspace.mk' (fStarMatReal V₀)
        (Submodule.map (gToFStarDiffMap n r) (GMatrixSpan n r)) := by
  rw [← direction_FStarMatrixAffineSpan hr hrn]
  refine (AffineSubspace.mk'_eq (subset_affineSpan ℝ _ ?_)).symm
  exact ⟨V₀, hV₀, rfl⟩

end SpansAndDirections

/-! ### 2. Pointed Vanishing Lemma (`g_{0,k} = 0`) and Pointed Space Equality -/

section PointedSpaces

private lemma dissectionPatterns_rank_one_isPointed {n : ℕ} (hn : 1 ≤ n)
    {V : Fin n → Fin 1 → ℝ} (hVp : IsPointed V) :
    dissectionPatterns V =
      {(fun _ : Fin n ↦ (1 : SignType)), (fun _ : Fin n ↦ (-1 : SignType))} := by
  obtain ⟨u, hu⟩ := (isPointed_def V).mp hVp
  let i₀ : Fin n := ⟨0, hn⟩
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have hpos := hu i₀
    rw [dotProduct, Fin.sum_univ_one, h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hu_ne : u ≠ 0 := fun h ↦ hu0 (congrFun h 0)
  have hdot_u : ∀ i : Fin n, 0 < u 0 * V i 0 := fun i ↦ by
    simpa [dotProduct, Fin.sum_univ_one] using hu i
  ext F
  simp only [mem_dissectionPatterns_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, hv, hFv⟩
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun j ↦ by fin_cases j; exact h)
    have hprod_ne : v 0 * (u 0)⁻¹ ≠ 0 := mul_ne_zero hv0 (inv_ne_zero hu0)
    rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
    · right
      ext i
      rw [hFv i, dotProduct, Fin.sum_univ_one]
      have hmul : v 0 * V i 0 = (v 0 * (u 0)⁻¹) * (u 0 * V i 0) := by
        field_simp [hu0]
      rw [hmul, sign_neg (mul_neg_of_neg_of_pos hneg (hdot_u i))]
    · left
      ext i
      rw [hFv i, dotProduct, Fin.sum_univ_one]
      have hmul : v 0 * V i 0 = (v 0 * (u 0)⁻¹) * (u 0 * V i 0) := by
        field_simp [hu0]
      rw [hmul, sign_pos (mul_pos hpos (hdot_u i))]
  · rintro (rfl | rfl)
    · exact ⟨u, hu_ne, fun i ↦ (sign_pos (hu i)).symm⟩
    · refine ⟨-u, neg_ne_zero.mpr hu_ne, fun i ↦ ?_⟩
      rw [neg_dotProduct, sign_neg (neg_lt_zero.mpr (hu i))]

private lemma gMatChain_zero_row_eq_zero_of_allPointed {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n)
    {V W : Fin n → Fin r → ℝ} {C : MutationChain V W} (hC : C.AllPointed)
    (k : Fin (n - r + 1)) :
    gMatChain C 0 k = 0 := by
  induction C with
  | refl _ _ => simp
  | @step V U W R hR hmut rest ih =>
    have hC' := (MutationChain.allPointed_step hmut rest).mp hC
    rw [gMatChain_step, Matrix.add_apply, ih hC'.2, add_zero]
    obtain ⟨Y, hY⟩ := exists_isMutationCell hr (le_of_lt hrn) hmut
    rw [gMatSingle_eq_of_isMutationCell hr (le_of_lt hrn) hmut hY, Matrix.of_apply]
    let i := (R.filter fun m ↦ Y m = -1).card
    let l := (Rᶜ.filter fun m ↦ Y m = -1).card
    have htype : IsMutationOfType V U i l :=
      (isMutationOfType_def V U i l).mpr ⟨R, hR, Y, hmut, hY, rfl, rfl⟩
    obtain ⟨hi1, hir⟩ := IsMutationOfType.j_ne_zero_of_isPointed hr hrn hC'.1 hC'.2.left htype
    have hne1 : (0 : ℕ) ≠ i := by omega
    have hne2 : (0 : ℕ) ≠ r - i := by omega
    change singleMutationEntry r (n - r) i l 0 k.1 = 0
    simp [singleMutationEntry_def, hne1, hne2]

/-- Pointed vanishing lemma (Section 4, L736–738): for any pointed configurations `V, W` in
general position (`1 ≤ r ≤ n`), `gMat V W 0 k = 0` for all `k`. -/
theorem gMat_zero_row_eq_zero_of_isPointed {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVp : IsPointed V) (hWp : IsPointed W)
    (k : Fin (n - r + 1)) :
    gMat V W 0 k = 0 := by
  classical
  rcases eq_or_lt_of_le hrn with rfl | hr_lt
  · have hdis : dissectionFinset W = dissectionFinset V := by
      ext F
      simp only [mem_dissectionFinset_iff, mem_dissectionPatterns_of_card_eq hW,
        mem_dissectionPatterns_of_card_eq hV]
    have hfpoly : fPoly W - fPoly V = 0 := by
      rw [fPoly_def, fPoly_def, hdis, sub_self]
    have hg0 : gMat V W = 0 := by
      refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hV hW 0 ?_
      simp [hfpoly]
    rw [hg0, Matrix.zero_apply]
  · rcases eq_or_lt_of_le hr with rfl | hr2
    · have hn : 1 ≤ n := by omega
      have hdis : dissectionFinset W = dissectionFinset V := by
        ext F
        simp only [mem_dissectionFinset_iff, dissectionPatterns_rank_one_isPointed hn hWp,
          dissectionPatterns_rank_one_isPointed hn hVp]
      have hfpoly : fPoly W - fPoly V = 0 := by
        rw [fPoly_def, fPoly_def, hdis, sub_self]
      have hg0 : gMat V W = 0 := by
        refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hV hW 0 ?_
        simp [hfpoly]
      rw [hg0, Matrix.zero_apply]
    · obtain ⟨uV, huV⟩ := (isPointed_def V).mp hVp
      have hn : 1 ≤ n := by omega
      have huV_ne : uV ≠ 0 := fun h0 ↦ by
        have hpos := huV ⟨0, hn⟩
        rw [h0, zero_dotProduct] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨A, hAdet, hAWu⟩ := exists_pos_det_map_into_halfspace hr2 hn hWp huV_ne
      let W' : Fin n → Fin r → ℝ := fun i ↦ A *ᵥ W i
      have hW' : TauCeti.InGeneralPosition W' :=
        inGeneralPosition_mulVec hW A (ne_of_gt hAdet)
      have hSameW : SameMinorSign W W' := by
        refine (sameMinorSign_def W W').mpr ⟨hW, hW', fun R hR ↦ ?_⟩
        rw [minorDet_mulVec W A R hR, sign_mul, sign_pos hAdet, one_mul]
      have hg_eq : gMat V W' = gMat V W :=
        gMat_eq_of_sameMinorSign hr hrn (SameMinorSign.refl hV) hSameW
      obtain ⟨C, hCu⟩ := exists_halfspace_mutationChain hr2 hrn uV hV hW' huV hAWu
      rw [← hg_eq, gMat_eq_gMatChain hr hrn C]
      exact gMatChain_zero_row_eq_zero_of_allPointed hr hr_lt hCu.allPointed k

/-- For pointed configurations `V, W` in general position (`1 ≤ r ≤ n`), the last row
`gMat V W ⟨r, _⟩ k` vanishes for all `k`. -/
theorem gMat_last_row_eq_zero_of_isPointed {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVp : IsPointed V) (hWp : IsPointed W)
    (k : Fin (n - r + 1)) :
    gMat V W ⟨r, Nat.lt_succ_self r⟩ k = 0 := by
  have hrev : Fin.rev (0 : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := by ext; simp
  rw [← hrev, gMat_rev_left, gMat_zero_row_eq_zero_of_isPointed hr hrn hV hW hVp hWp k, neg_zero]

lemma mem_GMatPointedSpace_gMatReal {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVp : IsPointed V) (hWp : IsPointed W) :
    gMatReal V W ∈ GMatPointedSpace n r := by
  refine (mem_GMatPointedSpace_iff n r _).mpr ⟨mem_GMatSpace_gMatReal n r V W, fun k ↦ ?_⟩
  simp [gMatReal_apply, gMat_zero_row_eq_zero_of_isPointed hr hrn hV hW hVp hWp k]

/-- For `1 ≤ r ≤ n`, the pointed $g$-matrix span `GMatrixPointedSpan n r` is contained in
`GMatPointedSpace n r`. -/
theorem GMatrixPointedSpan_le_GMatPointedSpace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    GMatrixPointedSpan n r ≤ GMatPointedSpace n r := by
  rw [GMatrixPointedSpan, Submodule.span_le]
  rintro g ⟨V, W, hV, hW, hVp, hWp, rfl⟩
  exact mem_GMatPointedSpace_gMatReal hr hrn hV hW hVp hWp

/-- Pointed equality theorem (`thm:f-space-g-space-pointed` and Section 4): for all `1 ≤ r ≤ n`,
the linear span of $g$-matrices of pointed configurations in general position equals
$\mathfrak{G}^0_{n,r}$. -/
theorem GMatrixPointedSpan_eq_GMatPointedSpace {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    GMatrixPointedSpan n r = GMatPointedSpace n r := by
  have hle : GMatrixPointedSpan n r ≤ GMatPointedSpace n r :=
    GMatrixPointedSpan_le_GMatPointedSpace hr hrn
  have : FiniteDimensional ℝ (GMatPointedSpace n r) :=
    FiniteDimensional.of_injective (gMatPointedSpaceEquiv hr).toLinearMap
      (gMatPointedSpaceEquiv hr).injective
  refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
  rw [finrank_GMatPointedSpace hr]
  let m : ℕ := ((r - 1) / 2) * ((n - r + 1) / 2)
  let e : Fin m ≃ Fin ((r - 1) / 2) × Fin ((n - r + 1) / 2) :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  obtain ⟨N, V, hV_gp_pt, hV_mut, hV_types⟩ := lem_all_mutations_seq hr hrn
  let G : ℕ → Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ := fun t ↦ gMatReal (V 0) (V t)
  have hG_pt : ∀ t ≤ N, G t ∈ GMatPointedSpace n r := fun t ht ↦
    mem_GMatPointedSpace_gMatReal hr hrn (hV_gp_pt 0 (Nat.zero_le N)).1 (hV_gp_pt t ht).1
      (hV_gp_pt 0 (Nat.zero_le N)).2 (hV_gp_pt t ht).2
  have hG_span : ∀ t ≤ N, G t ∈ GMatrixPointedSpan n r := fun t ht ↦
    Submodule.subset_span ⟨V 0, V t, (hV_gp_pt 0 (Nat.zero_le N)).1, (hV_gp_pt t ht).1,
      (hV_gp_pt 0 (Nat.zero_le N)).2, (hV_gp_pt t ht).2, rfl⟩
  let X : ℕ → Fin m → ℝ := fun t i ↦ G t ⟨(e i).1.1 + 1, by omega⟩ ⟨(e i).2.1, by omega⟩
  have hX0 : X 0 = 0 := by
    ext i
    simp [X, G, gMatReal_apply, gMat_self]
  have hX_diff : ∀ t < N, ∀ i₁ i₂ : Fin m,
      gMat (V t) (V (t + 1)) ⟨(e i₁).1.1 + 1, by omega⟩ ⟨(e i₁).2.1, by omega⟩ = 0 ∨
      gMat (V t) (V (t + 1)) ⟨(e i₂).1.1 + 1, by omega⟩ ⟨(e i₂).2.1, by omega⟩ = 0 ∨
      i₁ = i₂ := by
    intro t ht i₁ i₂
    obtain ⟨R, hR, hsm⟩ := hV_mut t ht
    obtain ⟨Y, hY⟩ := exists_isMutationCell hr hrn hsm
    let p := (R.filter fun x ↦ Y x = -1).card
    let q := (Rᶜ.filter fun x ↦ Y x = -1).card
    have htype : IsMutationOfType (V t) (V (t + 1)) p q :=
      (isMutationOfType_def (V t) (V (t + 1)) p q).mpr ⟨R, hR, Y, hsm, hY, rfl, rfl⟩
    have hgmat := gMat_eq_of_isMutationOfType hr hrn htype
    by_cases h1 : gMat (V t) (V (t + 1)) ⟨(e i₁).1.1 + 1, by omega⟩ ⟨(e i₁).2.1, by omega⟩ = 0
    · exact Or.inl h1
    · by_cases h2 : gMat (V t) (V (t + 1)) ⟨(e i₂).1.1 + 1, by omega⟩ ⟨(e i₂).2.1, by omega⟩ = 0
      · exact Or.inr (Or.inl h2)
      · right; right
        rw [hgmat, Matrix.of_apply, singleMutationEntry_def] at h1 h2
        have hj₁ : (e i₁).1.1 + 1 = p ∨ (e i₁).1.1 + 1 = r - p := by
          by_contra hnot
          push Not at hnot
          exact h1 (by simp [hnot.1, hnot.2])
        have hj₂ : (e i₂).1.1 + 1 = p ∨ (e i₂).1.1 + 1 = r - p := by
          by_contra hnot
          push Not at hnot
          exact h2 (by simp [hnot.1, hnot.2])
        have hk₁ : (e i₁).2.1 = q ∨ (e i₁).2.1 = n - r - q := by
          by_contra hnot
          push Not at hnot
          exact h1 (by simp [hnot.1, hnot.2])
        have hk₂ : (e i₂).2.1 = q ∨ (e i₂).2.1 = n - r - q := by
          by_contra hnot
          push Not at hnot
          exact h2 (by simp [hnot.1, hnot.2])
        have hj_eq : (e i₁).1 = (e i₂).1 := Fin.ext (by omega)
        have hk_eq : (e i₁).2 = (e i₂).2 := Fin.ext (by omega)
        exact e.injective (Prod.ext hj_eq hk_eq)
  have hXstep : ∀ t, t < N → ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      X (t + 1) i₁ = X t i₁ ∨ X (t + 1) i₂ = X t i₂ := by
    intro t ht i₁ i₂ hne
    have hadd := gMat_add hr hrn (hV_gp_pt 0 (Nat.zero_le N)).1
      (hV_gp_pt t (le_of_lt ht)).1 (hV_gp_pt (t + 1) ht).1
    rcases hX_diff t ht i₁ i₂ with h1 | h2 | heq
    · left
      have hEntry := congrArg (fun M ↦
        M ⟨(e i₁).1.1 + 1, by omega⟩ ⟨(e i₁).2.1, by omega⟩) hadd
      simp only [X, G, gMatReal_apply, Matrix.add_apply] at hEntry ⊢
      rw [← hEntry, h1, add_zero]
    · right
      have hEntry := congrArg (fun M ↦
        M ⟨(e i₂).1.1 + 1, by omega⟩ ⟨(e i₂).2.1, by omega⟩) hadd
      simp only [X, G, gMatReal_apply, Matrix.add_apply] at hEntry ⊢
      rw [← hEntry, h2, add_zero]
    · exact (hne heq).elim
  have hXne : ∀ i : Fin m, ∃ t ≤ N, X t i ≠ 0 := by
    intro i
    let j := (e i).1.1 + 1
    let k := (e i).2.1
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ (r - 1) / 2 := by omega
    have hk1 : 0 ≤ k := Nat.zero_le k
    have hk2 : k ≤ (n - r - 1) / 2 := by omega
    obtain ⟨t, htN, htype⟩ := hV_types j k hj1 hj2 hk1 hk2
    have hadd := gMat_add hr hrn (hV_gp_pt 0 (Nat.zero_le N)).1
      (hV_gp_pt t (le_of_lt htN)).1 (hV_gp_pt (t + 1) htN).1
    have hEntry := congrArg (fun M ↦ M ⟨j, by omega⟩ ⟨k, by omega⟩) hadd
    have hgmat := gMat_eq_of_isMutationOfType hr hrn htype
    have hsingle : gMat (V t) (V (t + 1)) ⟨j, by omega⟩ ⟨k, by omega⟩ = 1 := by
      rw [hgmat, Matrix.of_apply, singleMutationEntry_def]
      have hj_ne : j ≠ r - j := by omega
      have hk_ne : k ≠ n - r - k := by omega
      simp [hj_ne, hk_ne]
    by_cases hxt : X t i = 0
    · refine ⟨t + 1, htN, ?_⟩
      simp only [X, G, gMatReal_apply] at hxt ⊢
      have h0 : gMat (V 0) (V t) ⟨j, by omega⟩ ⟨k, by omega⟩ = 0 := Int.cast_eq_zero.mp hxt
      have hsum_val : gMat (V 0) (V (t + 1)) ⟨j, by omega⟩ ⟨k, by omega⟩ = 1 := by
        rw [← hEntry, Matrix.add_apply, h0, hsingle, zero_add]
      rw [hsum_val]
      norm_num
    · exact ⟨t, le_of_lt htN, hxt⟩
  obtain ⟨t_idx, _, ht_bounds, hli⟩ := lem_basis_of_atMostOne X hX0 hXstep hXne
  let ψ : (Fin m → ℝ) →ₗ[ℝ] Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ :=
    (GMatPointedSpace n r).subtype.comp
      ((gMatPointedSpaceEquiv hr).symm.toLinearMap.comp
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap)
  have hker : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h1 : ((gMatPointedSpaceEquiv hr).symm ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) x) :
        Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) =
        ((gMatPointedSpaceEquiv hr).symm ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) y) :
          Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ) := hxy
    have h2 := (gMatPointedSpaceEquiv hr).symm.injective (Subtype.ext h1)
    exact (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective h2
  have hli_mat : LinearIndependent ℝ (fun i : Fin m ↦ G (t_idx i)) := by
    have hcomp : (fun i : Fin m ↦ G (t_idx i)) = ψ ∘ (fun i : Fin m ↦ X (t_idx i)) := by
      ext i a b
      symm
      have hleN : t_idx i ≤ N := (ht_bounds i).2
      have hmem : G (t_idx i) ∈ GMatPointedSpace n r := hG_pt (t_idx i) hleN
      have heq_coord : (LinearEquiv.funCongrLeft ℝ ℝ e.symm) (X (t_idx i)) =
          gMatPointedSpaceEquiv hr ⟨G (t_idx i), hmem⟩ := by
        ext ⟨p, q⟩
        simp [X]
      change (((gMatPointedSpaceEquiv hr).symm
        ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) (X (t_idx i)))).1 a b) = G (t_idx i) a b
      rw [heq_coord, (gMatPointedSpaceEquiv hr).symm_apply_apply ⟨G (t_idx i), hmem⟩]
    rw [hcomp]
    exact hli.map' ψ hker
  have hspan_le : Submodule.span ℝ (Set.range fun i : Fin m ↦ G (t_idx i)) ≤
      GMatrixPointedSpan n r := by
    rw [Submodule.span_le]
    rintro g ⟨i, rfl⟩
    exact hG_span (t_idx i) (ht_bounds i).2
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ G (t_idx i))) :=
        (finrank_span_eq_card hli_mat).symm
    _ ≤ Module.finrank ℝ (GMatrixPointedSpan n r) := Submodule.finrank_mono hspan_le

/-- For `1 ≤ r ≤ n`, `GMatrixPointedSpan n r` has dimension
`((r - 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_GMatrixPointedSpan {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Module.finrank ℝ (GMatrixPointedSpan n r) = ((r - 1) / 2) * ((n - r + 1) / 2) := by
  rw [GMatrixPointedSpan_eq_GMatPointedSpace hr hrn, finrank_GMatPointedSpace hr]

/-- For `1 ≤ r ≤ n`, the direction of `FMatrixPointedAffineSpan n r` equals the image of
`GMatPointedSpace n r` under `gToFDiffMap n r`. -/
theorem direction_FMatrixPointedAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FMatrixPointedAffineSpan n r).direction =
      Submodule.map (gToFDiffMap n r) (GMatPointedSpace n r) := by
  rw [direction_FMatrixPointedAffineSpan hr hrn, GMatrixPointedSpan_eq_GMatPointedSpace hr hrn]

/-- For `1 ≤ r ≤ n`, the direction of `FMatrixPointedAffineSpan n r` has dimension
`((r - 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_FMatrixPointedAffineSpan_direction {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Module.finrank ℝ (FMatrixPointedAffineSpan n r).direction =
      ((r - 1) / 2) * ((n - r + 1) / 2) := by
  rw [direction_FMatrixPointedAffineSpan_eq hr hrn,
    finrank_map_gToFDiffMap_of_le (GMatPointedSpace n r) (GMatPointedSpace.le_GMatSpace n r),
    finrank_GMatPointedSpace hr]

/-- For `1 ≤ r ≤ n` and pointed `V₀` in general position, `FMatrixPointedAffineSpan n r` equals
`AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatPointedSpace n r))`. -/
theorem FMatrixPointedAffineSpan_eq_mk' {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) (hV₀p : IsPointed V₀) :
    FMatrixPointedAffineSpan n r =
      AffineSubspace.mk' (fMatReal V₀) (Submodule.map (gToFDiffMap n r) (GMatPointedSpace n r))
        := by
  rw [← direction_FMatrixPointedAffineSpan_eq hr hrn]
  refine (AffineSubspace.mk'_eq (subset_affineSpan ℝ _ ?_)).symm
  exact ⟨V₀, hV₀, hV₀p, rfl⟩

/-- Set-level parametrization of `FMatrixPointedAffineSpan n r` as the image of
`GMatPointedSpace n r` under `g ↦ fMatReal V₀ + gToFDiffMap n r g`. -/
theorem coe_FMatrixPointedAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) (hV₀p : IsPointed V₀) :
    (FMatrixPointedAffineSpan n r : Set (Matrix (Fin r) (Fin (n + 1)) ℝ)) =
      (fun g ↦ fMatReal V₀ + gToFDiffMap n r g) ''
        (GMatPointedSpace n r : Set (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ)) := by
  rw [FMatrixPointedAffineSpan_eq_mk' hr hrn hV₀ hV₀p]
  ext M
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map,
    Set.mem_image]
  constructor
  · rintro ⟨g, hg, hdiff⟩
    exact ⟨g, hg, by rw [hdiff, add_sub_cancel]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, by rw [add_sub_cancel_left]⟩

/-- For `1 ≤ r ≤ n`, the direction of `FStarMatrixPointedAffineSpan n r` equals the image of
`GMatPointedSpace n r` under `gToFStarDiffMap n r`. -/
theorem direction_FStarMatrixPointedAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (FStarMatrixPointedAffineSpan n r).direction =
      Submodule.map (gToFStarDiffMap n r) (GMatPointedSpace n r) := by
  rw [direction_FStarMatrixPointedAffineSpan hr hrn,
    GMatrixPointedSpan_eq_GMatPointedSpace hr hrn]

/-- For `1 ≤ r ≤ n`, the direction of `FStarMatrixPointedAffineSpan n r` has dimension
`((r - 1) / 2) * ((n - r + 1) / 2)`. -/
theorem finrank_FStarMatrixPointedAffineSpan_direction {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    Module.finrank ℝ (FStarMatrixPointedAffineSpan n r).direction =
      ((r - 1) / 2) * ((n - r + 1) / 2) := by
  rw [direction_FStarMatrixPointedAffineSpan_eq hr hrn,
    finrank_map_gToFStarDiffMap_of_le (GMatPointedSpace n r) (GMatPointedSpace.le_GMatSpace n r),
    finrank_GMatPointedSpace hr]

/-- For `1 ≤ r ≤ n` and pointed `V₀` in general position, `FStarMatrixPointedAffineSpan n r`
is the affine subspace through `fStarMatReal V₀` with direction
`Submodule.map (gToFStarDiffMap n r) (GMatPointedSpace n r)`. -/
theorem FStarMatrixPointedAffineSpan_eq_mk' {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) (hV₀p : IsPointed V₀) :
    FStarMatrixPointedAffineSpan n r =
      AffineSubspace.mk' (fStarMatReal V₀)
        (Submodule.map (gToFStarDiffMap n r) (GMatPointedSpace n r)) := by
  rw [← direction_FStarMatrixPointedAffineSpan_eq hr hrn]
  refine (AffineSubspace.mk'_eq (subset_affineSpan ℝ _ ?_)).symm
  exact ⟨V₀, hV₀, hV₀p, rfl⟩

/-- Set-level parametrization of `FStarMatrixPointedAffineSpan n r` as the image of
`GMatPointedSpace n r` under `g ↦ fStarMatReal V₀ + gToFStarDiffMap n r g`. -/
theorem coe_FStarMatrixPointedAffineSpan_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V₀ : Fin n → Fin r → ℝ} (hV₀ : TauCeti.InGeneralPosition V₀) (hV₀p : IsPointed V₀) :
    (FStarMatrixPointedAffineSpan n r : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      (fun g ↦ fStarMatReal V₀ + gToFStarDiffMap n r g) ''
        (GMatPointedSpace n r : Set (Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ)) := by
  rw [FStarMatrixPointedAffineSpan_eq_mk' hr hrn hV₀ hV₀p]
  ext M
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map,
    Set.mem_image]
  constructor
  · rintro ⟨g, hg, hdiff⟩
    exact ⟨g, hg, by rw [hdiff, add_sub_cancel]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, by rw [add_sub_cancel_left]⟩

/-- Non-vacuity witness: for every `1 ≤ r` and `n`, the cyclic configuration on `0, 1, ..., n - 1`
is both in general position and pointed. -/
theorem exists_inGeneralPosition_isPointed (n r : ℕ) (hr : 1 ≤ r) :
    ∃ V : Fin n → Fin r → ℝ, TauCeti.InGeneralPosition V ∧ IsPointed V := by
  let V : Fin n → Fin r → ℝ := cyclicConfig (r := r) (fun i : Fin n ↦ (i : ℝ))
  have hinj : Function.Injective (fun i : Fin n ↦ (i : ℝ)) :=
    fun a b h ↦ Fin.ext (Nat.cast_injective h)
  refine ⟨V, inGeneralPosition_cyclicConfig r hinj, (isPointed_def V).mpr
    ⟨Pi.single ⟨0, hr⟩ 1, fun i ↦ ?_⟩⟩
  rw [dotProduct_comm, dotProduct_single, mul_one]
  simp [V, cyclicConfig_apply]

end PointedSpaces

end Papers.arxiv_2504_07752
