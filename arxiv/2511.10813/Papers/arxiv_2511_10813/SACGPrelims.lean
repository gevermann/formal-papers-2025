module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2511_10813.Defs

import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminary Operations on Standardized Abelian Cayley Graphs

Formalization of Section 2 of `arXiv:2511.10813` (*Four plane unit vectors generate a
$3$-colorable graph*): unimodular column operations, signed permutation row operations,
zero-column and zero-row deletions, full-rank relation basis extraction, and the finiteness
criterion.

## Main declarations

* `heubergerSubgroup_mul_unimodular`, `sacgGraph_mul_unimodular`, `sacgGraph_signedPerm_mul`:
  unimodular column operations and signed-permutation row operations (`Prop 2.1`).
* `addColMatrix`, `permColMatrix`, `negColMatrix`, `swapRowMatrix`, `negRowMatrix`: elementary
  row and column transformation matrices and entry formulas.
* `sacgGraph_deleteZeroCol`, `exists_fullRank_heubergerSubgroup_eq`,
  `chromaticNumber_deleteZeroRow`: deleting zero columns (`Prop 2.2`), full-rank column reduction,
  and deleting zero rows when $m \ge 2$ and $M$ has no loops (`Prop 2.3`).
* `sacgGroup_finite_iff`: a full-rank $m \times r$ integer matrix has finite SACG iff $m = r$
  (`Section 2`, line 268).

## Source correspondence

* Section 2, Proposition 2.1: `heubergerSubgroup_mul_unimodular`,
  `sacgGraph_mul_unimodular`, `sacgGraph_signedPerm_mul`, `sacgGraph_permCols`,
  `sacgGraph_negCol`, `sacgGraph_addCol`.
* Section 2, Proposition 2.2: `sacgGraph_deleteZeroCol`.
* Section 2, Proposition 2.3: `chromaticNumber_deleteZeroRow`.
* Section 2, line 268: `sacgGroup_finite_iff`.

## Formalization Notes

None (standing tacit hypotheses $m \ge 2$ and no loops in Proposition 2.3 are explicit).
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Unimodular Column Operations and Signed Permutation Row Operations (Proposition 2.1) -/

/-- Right multiplication by a unimodular matrix $U$ preserves the column lattice
`heubergerSubgroup M`. -/
theorem heubergerSubgroup_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    heubergerSubgroup (M * U) = heubergerSubgroup M := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  ext y
  simp only [mem_heubergerSubgroup_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨U *ᵥ w, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨V *ᵥ w, by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hUV, Matrix.mul_one]⟩

/-- Right multiplication by a unimodular matrix $U$ induces a canonical graph isomorphism
$(M U)^{\mathrm{SACG}} \simeq_g M^{\mathrm{SACG}}$. -/
def sacgGraph_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    sacgGraph (M * U) ≃g sacgGraph M :=
  sacgGraphIsoOfSubgroupEq (heubergerSubgroup_mul_unimodular M hU)

theorem sacgGraph_mul_unimodular_heq {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    sacgGraph (M * U) ≍ sacgGraph M :=
  sacgGraph_eq_of_heubergerSubgroup_eq' (heubergerSubgroup_mul_unimodular M hU)

theorem chromaticNumber_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    (sacgGraph (M * U)).chromaticNumber = (sacgGraph M).chromaticNumber :=
  le_antisymm
    (SimpleGraph.chromaticNumber_mono_of_hom (sacgGraph_mul_unimodular M hU).toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom (sacgGraph_mul_unimodular M hU).symm.toHom)

theorem colorable_mul_unimodular_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) (k : ℕ) :
    (sacgGraph (M * U)).Colorable k ↔ (sacgGraph M).Colorable k :=
  ⟨fun h ↦ h.of_hom (sacgGraph_mul_unimodular M hU).symm.toHom,
    fun h ↦ h.of_hom (sacgGraph_mul_unimodular M hU).toHom⟩

theorem hasLoops_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    HasLoops (M * U) ↔ HasLoops M :=
  hasLoops_congr_heubergerSubgroup (heubergerSubgroup_mul_unimodular M hU)

theorem isBipartite_mul_unimodular_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    (sacgGraph (M * U)).IsBipartite ↔ (sacgGraph M).IsBipartite := by
  simp only [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite,
    chromaticNumber_mul_unimodular M hU]

private theorem signedPerm_mulVec_single {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (i : Fin m) :
    (Matrix.of fun r c ↦ if c = σ r then ε r else 0) *ᵥ Pi.single i 1 =
      ε (σ.symm i) • Pi.single (σ.symm i) 1 := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = σ.symm i
  · subst hk; simp
  · have hi : i ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [hk, hi]

private theorem signedPerm_mulVec_single_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (i : Fin m) :
    (Matrix.of fun r c ↦ if c = σ r then ε r else 0) *ᵥ Pi.single (σ i) 1 =
      ε i • Pi.single i 1 := by
  simpa using signedPerm_mulVec_single σ ε (σ i)

/-- Left multiplication by a signed permutation matrix $P$ induces a graph isomorphism
$M^{\mathrm{SACG}} \simeq_g (P M)^{\mathrm{SACG}}$. -/
def sacgGraph_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    sacgGraph M ≃g sacgGraph (P * M) :=
  let φ : (Fin m → ℤ) ≃+ (Fin m → ℤ) :=
    { toFun := fun v ↦ P *ᵥ v
      invFun := fun v ↦ Pᵀ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hP.transpose_mul_self, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, hP.mul_transpose_self, Matrix.one_mulVec]
      map_add' := fun u v ↦ Matrix.mulVec_add P u v }
  have hmapH : (heubergerSubgroup M).map φ.toAddMonoidHom = heubergerSubgroup (P * M) := by
    ext y
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, mem_heubergerSubgroup_iff]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, by simp only [φ, AddEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.mulVec_mulVec]⟩
    · rintro ⟨u, rfl⟩
      refine ⟨M *ᵥ u, ⟨u, rfl⟩, ?_⟩
      simp only [φ, AddEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.mulVec_mulVec]
  let e : sacgGroup M ≃+ sacgGroup (P * M) :=
    QuotientAddGroup.congr (heubergerSubgroup M) (heubergerSubgroup (P * M)) φ hmapH
  { toEquiv := e.toEquiv
    map_rel_iff' := fun {x y} ↦ by
      rcases hP with ⟨σ, ε, hε, rfl⟩
      have he_mk : ∀ v : Fin m → ℤ,
          e (sacgMk M v) = sacgMk ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) * M)
            ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) *ᵥ v) := fun _ ↦ rfl
      change (sacgGraph ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) * M)).Adj (e x) (e y) ↔
        (sacgGraph M).Adj x y
      rw [sacgGraph_adj_iff, sacgGraph_adj_iff]
      refine and_congr e.injective.ne_iff ?_
      have hdiff : -e x + e y = e (-x + y) := by rw [map_add, map_neg]
      rw [hdiff]
      constructor
      · rintro ⟨i, hi | hi⟩
        · refine ⟨σ i, ?_⟩
          rcases hε i with hs | hs
          · refine Or.inl (e.injective ?_)
            rw [hi, he_mk, signedPerm_mulVec_single_perm, hs, one_smul]
          · refine Or.inr (e.injective ?_)
            rw [hi, he_mk, Matrix.mulVec_neg,
              signedPerm_mulVec_single_perm, hs, neg_one_smul, neg_neg]
        · refine ⟨σ i, ?_⟩
          rcases hε i with hs | hs
          · refine Or.inr (e.injective ?_)
            rw [hi, he_mk, Matrix.mulVec_neg,
              signedPerm_mulVec_single_perm, hs, one_smul]
          · refine Or.inl (e.injective ?_)
            rw [hi, he_mk, signedPerm_mulVec_single_perm, hs, neg_one_smul, map_neg]
      · rintro ⟨i, hi | hi⟩
        · refine ⟨σ.symm i, ?_⟩
          have h1 : e (-x + y) = e (sacgMk M (Pi.single i 1)) := congrArg e hi
          rw [he_mk, signedPerm_mulVec_single] at h1
          rcases hε (σ.symm i) with hs | hs
          · rw [hs, one_smul] at h1; exact Or.inl h1
          · rw [hs, neg_one_smul, map_neg] at h1; exact Or.inr h1
        · refine ⟨σ.symm i, ?_⟩
          have h1 : e (-x + y) = e (sacgMk M (-Pi.single i 1)) := congrArg e hi
          rw [he_mk, Matrix.mulVec_neg, signedPerm_mulVec_single] at h1
          rcases hε (σ.symm i) with hs | hs
          · rw [hs, one_smul] at h1; exact Or.inr h1
          · rw [hs, neg_one_smul, neg_neg] at h1; exact Or.inl h1 }

theorem chromaticNumber_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    (sacgGraph (P * M)).chromaticNumber = (sacgGraph M).chromaticNumber :=
  le_antisymm
    (SimpleGraph.chromaticNumber_mono_of_hom (sacgGraph_signedPerm_mul M hP).symm.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom (sacgGraph_signedPerm_mul M hP).toHom)

theorem colorable_signedPerm_mul_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) (k : ℕ) :
    (sacgGraph (P * M)).Colorable k ↔ (sacgGraph M).Colorable k :=
  ⟨fun h ↦ h.of_hom (sacgGraph_signedPerm_mul M hP).toHom,
    fun h ↦ h.of_hom (sacgGraph_signedPerm_mul M hP).symm.toHom⟩

theorem isBipartite_signedPerm_mul_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    (sacgGraph (P * M)).IsBipartite ↔ (sacgGraph M).IsBipartite := by
  simp only [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite,
    chromaticNumber_signedPerm_mul M hP]

theorem hasLoops_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    HasLoops (P * M) ↔ HasLoops M := by
  have hmul : ∀ (Q : Matrix (Fin m) (Fin m) ℤ) (N : Matrix (Fin m) (Fin r) ℤ),
      IsSignedPermMatrix Q → HasLoops N → HasLoops (Q * N) := by
    rintro Q N ⟨σ, ε, hε, rfl⟩ ⟨i, u, hu⟩
    rw [hasLoops_iff]
    refine ⟨σ.symm i, ε (σ.symm i) • u, ?_⟩
    have hu' : N *ᵥ u = Pi.single i 1 := hu
    change ((Matrix.of fun r c ↦ if c = σ r then ε r else 0) * N) *ᵥ (ε (σ.symm i) • u) = _
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hu', Matrix.mulVec_smul,
      signedPerm_mulVec_single, smul_smul]
    rcases hε (σ.symm i) with hs | hs <;> simp [hs]
  constructor
  · intro h
    have h1 := hmul Pᵀ (P * M) hP.transpose h
    rwa [← Matrix.mul_assoc, hP.transpose_mul_self, Matrix.one_mul] at h1
  · exact hmul P M hP

theorem hasNoZeroRows_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P) :
    HasNoZeroRows (P * M) ↔ HasNoZeroRows M := by
  have hmul : ∀ (Q : Matrix (Fin m) (Fin m) ℤ) (N : Matrix (Fin m) (Fin r) ℤ),
      IsSignedPermMatrix Q → HasNoZeroRows N → HasNoZeroRows (Q * N) := by
    rintro Q N ⟨σ, ε, hε, rfl⟩ hN i
    obtain ⟨j, hj⟩ := hN (σ i)
    refine ⟨j, ?_⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rcases hε i with hs | hs <;> simp [hs, hj]
  constructor
  · intro h
    have h1 := hmul Pᵀ (P * M) hP.transpose h
    rwa [← Matrix.mul_assoc, hP.transpose_mul_self, Matrix.one_mul] at h1
  · exact hmul P M hP

/-! ### Elementary Row and Column Matrices -/

/-- The unimodular matrix adding `a` times column `i₀` to column `j₀` (`i₀ ≠ j₀`). -/
def addColMatrix {r : ℕ} (i₀ j₀ : Fin r) (a : ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  1 + Matrix.single i₀ j₀ a

theorem isUnimodular_addColMatrix {r : ℕ} {i₀ j₀ : Fin r} (hne : i₀ ≠ j₀) (a : ℤ) :
    IsUnimodular (addColMatrix i₀ j₀ a) := by
  have hsingle : Matrix.single i₀ j₀ a * Matrix.single i₀ j₀ (-a) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases h1 : j₀ = k <;> by_cases h2 : i₀ = k <;> simp_all
  have hcancel : Matrix.single i₀ j₀ a + Matrix.single i₀ j₀ (-a) = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply]
    split_ifs <;> ring
  have hmul : addColMatrix i₀ j₀ a * addColMatrix i₀ j₀ (-a) = 1 := by
    rw [addColMatrix, addColMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      Matrix.one_mul, hsingle, add_zero, add_assoc (1 : Matrix (Fin r) (Fin r) ℤ),
      hcancel, add_zero]
  have hdet : (addColMatrix i₀ j₀ a).det * (addColMatrix i₀ j₀ (-a)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

@[simp]
theorem mul_addColMatrix_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) {i₀ j₀ : Fin r}
    (hne : i₀ ≠ j₀) (a : ℤ) (i : Fin m) (j : Fin r) :
    (M * addColMatrix i₀ j₀ a) i j = if j = j₀ then M i j₀ + a * M i i₀ else M i j := by
  rw [addColMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  by_cases hj : j = j₀
  · subst hj
    rw [Finset.sum_eq_single i₀]
    · simp [mul_comm]
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hsum : (∑ k : Fin r, M i k * Matrix.single i₀ j₀ a k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
    simp [hj, hsum]

/-- The signed permutation matrix permuting columns on the right via `σ` (a unimodular matrix). -/
def permColMatrix {r : ℕ} (σ : Equiv.Perm (Fin r)) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

theorem isSignedPermMatrix_permColMatrix {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    IsSignedPermMatrix (permColMatrix σ) := by
  refine ⟨σ.symm, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  ext i j
  simp only [permColMatrix, Matrix.of_apply]
  by_cases h1 : i = σ j
  · subst h1; simp
  · have h2 : j ≠ σ.symm i := fun h ↦ h1 (by subst h; simp)
    simp only [h1, ↓reduceIte]
    simp only [h2, ↓reduceIte]

theorem isUnimodular_permColMatrix {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    IsUnimodular (permColMatrix σ) :=
  (isSignedPermMatrix_permColMatrix σ).isUnimodular

@[simp]
theorem mul_permColMatrix_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) (i : Fin m) (j : Fin r) :
    (M * permColMatrix σ) i j = M i (σ j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · simp [permColMatrix]
  · intro k _ hk; simp [permColMatrix, hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- The unimodular matrix negating column `j₀`. -/
def negColMatrix {r : ℕ} (j₀ : Fin r) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j ↦ if i = j then (if j = j₀ then -1 else 1) else 0

theorem isSignedPermMatrix_negColMatrix {r : ℕ} (j₀ : Fin r) :
    IsSignedPermMatrix (negColMatrix j₀) := by
  refine ⟨Equiv.refl (Fin r), fun i ↦ if i = j₀ then -1 else 1, fun i ↦ ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · ext i j
    simp only [negColMatrix, Matrix.of_apply, Equiv.refl_apply]
    split_ifs <;> simp_all [eq_comm]

theorem isUnimodular_negColMatrix {r : ℕ} (j₀ : Fin r) : IsUnimodular (negColMatrix j₀) :=
  (isSignedPermMatrix_negColMatrix j₀).isUnimodular

@[simp]
theorem mul_negColMatrix_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (j₀ : Fin r) (i : Fin m) (j : Fin r) :
    (M * negColMatrix j₀) i j = if j = j₀ then -M i j₀ else M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hj : j = j₀
    · subst hj; simp [negColMatrix]
    · simp [negColMatrix, hj]
  · intro k _ hk; simp [negColMatrix, hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- The signed permutation matrix swapping rows `i₁` and `i₂`. -/
def swapRowMatrix {m : ℕ} (i₁ i₂ : Fin m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if j = Equiv.swap i₁ i₂ i then 1 else 0

theorem isSignedPermMatrix_swapRowMatrix {m : ℕ} (i₁ i₂ : Fin m) :
    IsSignedPermMatrix (swapRowMatrix i₁ i₂) :=
  ⟨Equiv.swap i₁ i₂, fun _ ↦ 1, fun _ ↦ Or.inl rfl, rfl⟩

@[simp]
theorem swapRowMatrix_mul_apply {m r : ℕ} (i₁ i₂ : Fin m) (M : Matrix (Fin m) (Fin r) ℤ)
    (i : Fin m) (j : Fin r) :
    (swapRowMatrix i₁ i₂ * M) i j = M (Equiv.swap i₁ i₂ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i₁ i₂ i)]
  · simp [swapRowMatrix]
  · intro k _ hk; simp [swapRowMatrix, hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- The signed permutation matrix negating row `i₀`. -/
def negRowMatrix {m : ℕ} (i₀ : Fin m) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if j = i then (if i = i₀ then -1 else 1) else 0

theorem isSignedPermMatrix_negRowMatrix {m : ℕ} (i₀ : Fin m) :
    IsSignedPermMatrix (negRowMatrix i₀) :=
  ⟨Equiv.refl (Fin m), fun i ↦ if i = i₀ then -1 else 1, fun i ↦ by dsimp only; split_ifs <;> simp,
    rfl⟩

@[simp]
theorem negRowMatrix_mul_apply {m r : ℕ} (i₀ : Fin m) (M : Matrix (Fin m) (Fin r) ℤ)
    (i : Fin m) (j : Fin r) :
    (negRowMatrix i₀ * M) i j = if i = i₀ then -M i₀ j else M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hi : i = i₀
    · subst hi; simp [negRowMatrix]
    · simp [negRowMatrix, hi]
  · intro k _ hk; simp [negRowMatrix, hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Permuting columns leaves the SACG unchanged (`HEq`). -/
theorem sacgGraph_permCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) :
    sacgGraph (M * permColMatrix σ) ≍ sacgGraph M :=
  sacgGraph_mul_unimodular_heq M (isUnimodular_permColMatrix σ)

/-- Negating a column leaves the SACG unchanged (`HEq`). -/
theorem sacgGraph_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₀ : Fin r) :
    sacgGraph (M * negColMatrix j₀) ≍ sacgGraph M :=
  sacgGraph_mul_unimodular_heq M (isUnimodular_negColMatrix j₀)

/-- Adding a multiple of column `i₀` to column `j₀` (`i₀ ≠ j₀`) leaves the SACG unchanged
(`HEq`). -/
theorem sacgGraph_addCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {i₀ j₀ : Fin r} (hne : i₀ ≠ j₀) (a : ℤ) :
    sacgGraph (M * addColMatrix i₀ j₀ a) ≍ sacgGraph M :=
  sacgGraph_mul_unimodular_heq M (isUnimodular_addColMatrix hne a)

/-! ### Deleting Zero Columns, Full-Rank Reduction, and Deleting Zero Rows (Props 2.2, 2.3) -/

/-- Deleting a zero column $j_0$ leaves the column lattice unchanged. -/
theorem heubergerSubgroup_deleteZeroCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hzero : ∀ i : Fin m, M i j₀ = 0) :
    heubergerSubgroup (Matrix.of fun i (j : Fin r) ↦ M i (j₀.succAbove j)) =
      heubergerSubgroup M := by
  ext y
  simp only [mem_heubergerSubgroup_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨j₀.insertNth 0 u, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [j₀.sum_univ_succAbove]
    simp [hzero]
  · rintro ⟨u, rfl⟩
    refine ⟨fun j ↦ u (j₀.succAbove j), ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [j₀.sum_univ_succAbove]
    simp [hzero]

theorem sacgGraph_deleteZeroCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hzero : ∀ i : Fin m, M i j₀ = 0) :
    sacgGraph (Matrix.of fun i (j : Fin r) ↦ M i (j₀.succAbove j)) ≍ sacgGraph M :=
  sacgGraph_eq_of_heubergerSubgroup_eq (heubergerSubgroup_deleteZeroCol M j₀ hzero)

/-- Deleting a zero column yields a canonical graph isomorphism. -/
def sacgGraph_deleteZeroCol_iso {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hzero : ∀ i : Fin m, M i j₀ = 0) :
    sacgGraph (Matrix.of fun i (j : Fin r) ↦ M i (j₀.succAbove j)) ≃g sacgGraph M :=
  sacgGraphIsoOfSubgroupEq (heubergerSubgroup_deleteZeroCol M j₀ hzero)

private theorem linearIndependent_rat_of_int {m r : ℕ} (f : Fin r → Fin m → ℤ)
    (hf : LinearIndependent ℤ f) :
    LinearIndependent ℚ (fun j i ↦ (f j i : ℚ)) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let d : ℕ := ∏ k ∈ s, (g k).den
  let c : Fin r → ℤ := fun k ↦ if k ∈ s then (g k).num * ((d / (g k).den : ℕ) : ℤ) else 0
  have hq : ∀ k ∈ s, (c k : ℚ) = (d : ℚ) * g k := by
    intro k hk
    have hdvd : (g k).den ∣ d := Finset.dvd_prod_of_mem _ hk
    have hden_ne : ((g k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g k).den_nz
    have hd_eq : (d : ℚ) = ((d / (g k).den : ℕ) : ℚ) * ((g k).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hrat : g k * ((g k).den : ℚ) = ((g k).num : ℚ) := Rat.mul_den_eq_num (g k)
    apply mul_right_cancel₀ hden_ne
    simp only [c, hk, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    calc
      ((g k).num : ℚ) * ((d / (g k).den : ℕ) : ℚ) * ((g k).den : ℚ)
          = ((g k).num : ℚ) * (((d / (g k).den : ℕ) : ℚ) * ((g k).den : ℚ)) := by ring
      _ = ((g k).num : ℚ) * (d : ℚ) := by rw [← hd_eq]
      _ = (g k * ((g k).den : ℚ)) * (d : ℚ) := by rw [hrat]
      _ = (d : ℚ) * g k * ((g k).den : ℚ) := by ring
  have hsum0 : (∑ k ∈ s, c k • f k) = 0 := by
    ext i
    have h1 : (∑ k ∈ s, (c k : ℚ) * (f k i : ℚ)) = 0 := by
      calc
        ∑ k ∈ s, (c k : ℚ) * (f k i : ℚ)
            = ∑ k ∈ s, ((d : ℚ) * g k) * (f k i : ℚ) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hq k hk]
        _ = (d : ℚ) * ∑ k ∈ s, g k * (f k i : ℚ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (d : ℚ) * 0 := by
              congr 1
              simpa using congrFun hg i
        _ = 0 := mul_zero _
    have h1Z : (∑ k ∈ s, c k * f k i : ℤ) = 0 := by
      exact_mod_cast (by simpa using h1 : ((∑ k ∈ s, c k * f k i : ℤ) : ℚ) = 0)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1Z
  have hcj : c j = 0 := (linearIndependent_iff'.mp hf) s c hsum0 j hj
  simp only [c, hj, ↓reduceIte, mul_eq_zero] at hcj
  rcases hcj with hnum | hdiv
  · exact Rat.num_eq_zero.mp hnum
  · have hdvd : (g j).den ∣ d := Finset.dvd_prod_of_mem _ hj
    have hpos : 0 < d / (g j).den := Nat.div_pos (Nat.le_of_dvd (Finset.prod_pos fun k _ ↦
      (g k).pos) hdvd) (g j).pos
    omega

/-- Any $m \times r$ integer matrix $M$ admits a full-rank $m \times r'$ integer matrix $M'$
($r' \le m$) generating the same relation subgroup `heubergerSubgroup M`. -/
theorem exists_fullRank_heubergerSubgroup_eq {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    ∃ (r' : ℕ) (M' : Matrix (Fin m) (Fin r') ℤ),
      r' ≤ m ∧
      heubergerSubgroup M' = heubergerSubgroup M ∧
      Matrix.rank (M'.map (Int.castRingHom ℚ)) = r' := by
  let N : Submodule ℤ (Fin m → ℤ) := LinearMap.range M.mulVecLin
  obtain ⟨r', snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m)) N
  let M' : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun i j ↦ (snf.bN j : Fin m → ℤ) i
  have hr'_le : r' ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective snf.f snf.f.injective
  have hsub : heubergerSubgroup M' = heubergerSubgroup M := by
    ext y
    simp only [mem_heubergerSubgroup_iff]
    constructor
    · rintro ⟨u, rfl⟩
      have hy : (∑ j : Fin r', u j • (snf.bN j : Fin m → ℤ)) ∈ N :=
        Submodule.sum_mem N fun j _ ↦ N.smul_mem (u j) (snf.bN j).2
      rcases hy with ⟨w, hw⟩
      exact ⟨w, by ext i; simpa [M', Matrix.mulVec, dotProduct, mul_comm] using congrFun hw i⟩
    · intro hy
      refine ⟨fun j ↦ snf.bN.repr ⟨y, hy⟩ j, ?_⟩
      ext i
      have hrep := congrArg Subtype.val (snf.bN.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at hrep
      have hi := congrFun hrep i
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
      simpa [M', Matrix.mulVec, dotProduct, mul_comm] using hi
  have hli : LinearIndependent ℚ (Matrix.col (M'.map (Int.castRingHom ℚ))) := by
    have hliZ : LinearIndependent ℤ (fun j : Fin r' ↦ (snf.bN j : Fin m → ℤ)) :=
      snf.bN.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
    have hcol : Matrix.col (M'.map (Int.castRingHom ℚ)) =
        fun (j : Fin r') (i : Fin m) ↦ ((snf.bN j : Fin m → ℤ) i : ℚ) := by
      ext j i; rfl
    rw [hcol]
    exact linearIndependent_rat_of_int _ hliZ
  have hrank : Matrix.rank (M'.map (Int.castRingHom ℚ)) = r' := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨r', M', hr'_le, hsub, hrank⟩

/-- Deleting a zero row $i_0$ preserves `HasLoops`. -/
theorem hasLoops_deleteZeroRow {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (i₀ : Fin (m + 1)) (hzero : ∀ j : Fin r, M i₀ j = 0) :
    HasLoops (Matrix.of fun (i : Fin m) j ↦ M (i₀.succAbove i) j) ↔ HasLoops M := by
  let M' : Matrix (Fin m) (Fin r) ℤ := Matrix.of fun i j ↦ M (i₀.succAbove i) j
  constructor
  · rintro ⟨i, u, hu⟩
    refine ⟨i₀.succAbove i, u, ?_⟩
    ext k
    by_cases hk : k = i₀
    · subst hk; simp [Matrix.mulVec, dotProduct, hzero]
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hk
      have h1 := congrFun hu i'
      simpa [M', Matrix.mulVec, dotProduct, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
        using h1
  · rintro ⟨k, u, hu⟩
    have hk : k ≠ i₀ := by
      intro hk0; subst hk0
      have h1 := congrFun hu k
      simp [Matrix.mulVec, dotProduct, hzero] at h1
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    refine ⟨i, u, ?_⟩
    ext i'
    have h1 := congrFun hu (i₀.succAbove i')
    simpa [M', Matrix.mulVec, dotProduct, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
      using h1

private theorem nat_add_mod_eq_cancel {a b p q c : ℕ} (hc : 2 ≤ c) (ha : a < c) (hb : b < c)
    (hp : p < 2) (hq : q < 2) (h : (a + p) % c = (b + q) % c) :
    (p ≠ q → a ≠ b) ∧ (p = q → a = b) := by
  have h1 : (a + p) % c = if a + p < c then a + p else a + p - c := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (b + q) % c = if b + q < c then b + q else b + q - c := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> constructor <;> intro hpq <;> omega

/-- Deleting a zero row $i_0$ preserves $\chi(M^{\mathrm{SACG}})$ when $M$ has at least two rows
and no loops. -/
theorem chromaticNumber_deleteZeroRow {m r : ℕ} (hm : 0 < m)
    (M : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (i₀ : Fin (m + 1)) (hzero : ∀ j : Fin r, M i₀ j = 0) (hnoloop : ¬ HasLoops M) :
    (sacgGraph M).chromaticNumber =
      (sacgGraph (Matrix.of fun (i : Fin m) j ↦ M (i₀.succAbove i) j)).chromaticNumber := by
  let M' : Matrix (Fin m) (Fin r) ℤ := Matrix.of fun i j ↦ M (i₀.succAbove i) j
  have hnoloop' : ¬ HasLoops M' := by rwa [hasLoops_deleteZeroRow M i₀ hzero]
  let ins : (Fin m → ℤ) →+ (Fin (m + 1) → ℤ) :=
    { toFun := fun v ↦ i₀.insertNth (0 : ℤ) v
      map_zero' := by ext k; by_cases hk : k = i₀ <;> simp [hk]
      map_add' := fun a b ↦ by
        ext k
        by_cases hk : k = i₀
        · subst hk; simp
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hk; simp }
  have hinsH : ∀ v ∈ heubergerSubgroup M', ins v ∈ heubergerSubgroup M := by
    rintro _ ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    ext k
    by_cases hk : k = i₀
    · subst hk; simp [ins, Matrix.mulVec, dotProduct, hzero]
    · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hk
      simp [ins, M', Matrix.mulVec, dotProduct]
  let φ : sacgGroup M' →+ sacgGroup M :=
    QuotientAddGroup.map (heubergerSubgroup M') (heubergerSubgroup M) ins hinsH
  have hhom : sacgGraph M' →g sacgGraph M :=
    { toFun := φ
      map_rel' := by
        intro x y hadj
        rw [sacgGraph_adj_iff] at hadj ⊢
        rcases hadj with ⟨_, i, hi | hi⟩
        · have hstep : -φ x + φ y = sacgMk M (Pi.single (i₀.succAbove i) 1) := by
            rw [← map_neg, ← map_add, hi]
            change sacgMk M (ins (Pi.single i 1)) = _
            congr 1
            ext k
            by_cases hk : k = i₀
            · subst hk; simp [ins]
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hk
              simp [ins, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
          refine ⟨fun heq ↦ hnoloop ⟨i₀.succAbove i, ?_⟩, i₀.succAbove i, Or.inl hstep⟩
          have h0 : -φ x + φ y = 0 := by rw [heq, neg_add_cancel]
          rw [hstep] at h0
          exact (QuotientAddGroup.eq_zero_iff _).mp h0
        · have hstep : -φ x + φ y = sacgMk M (-Pi.single (i₀.succAbove i) 1) := by
            rw [← map_neg, ← map_add, hi]
            change sacgMk M (ins (-Pi.single i 1)) = _
            congr 1
            ext k
            by_cases hk : k = i₀
            · subst hk; simp [ins]
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hk
              simp [ins, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
          refine ⟨fun heq ↦ hnoloop ⟨i₀.succAbove i, ?_⟩, i₀.succAbove i, Or.inr hstep⟩
          have h0 : -φ x + φ y = 0 := by rw [heq, neg_add_cancel]
          rw [hstep] at h0
          have hmem : -Pi.single (i₀.succAbove i) (1 : ℤ) ∈ heubergerSubgroup M :=
            (QuotientAddGroup.eq_zero_iff _).mp h0
          simpa using (heubergerSubgroup M).neg_mem hmem }
  refine le_antisymm ?_ (SimpleGraph.chromaticNumber_mono_of_hom hhom)
  refine SimpleGraph.chromaticNumber_le_of_forall_imp fun c hc ↦ ?_
  have h2chi : (2 : ℕ∞) ≤ (sacgGraph M').chromaticNumber := by
    let i₁ : Fin m := ⟨0, hm⟩
    have hadj0 : (sacgGraph M').Adj 0 (sacgMk M' (Pi.single i₁ 1)) := by
      rw [sacgGraph_adj_iff]
      refine ⟨?_, i₁, Or.inl (by simp)⟩
      intro heq
      apply hnoloop'
      exact ⟨i₁, (QuotientAddGroup.eq_zero_iff _).mp (by simpa using heq.symm)⟩
    exact SimpleGraph.two_le_chromaticNumber_of_adj hadj0
  have hchi_le : (sacgGraph M').chromaticNumber ≤ c := SimpleGraph.Colorable.chromaticNumber_le hc
  have h2_le : 2 ≤ c := by exact_mod_cast h2chi.trans hchi_le
  obtain ⟨κ⟩ := hc
  let del : (Fin (m + 1) → ℤ) →+ (Fin m → ℤ) :=
    { toFun := fun v j ↦ v (i₀.succAbove j)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hdelH : ∀ v ∈ heubergerSubgroup M, del v ∈ heubergerSubgroup M' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, by ext j; simp [del, M', Matrix.mulVec, dotProduct]⟩
  let π : sacgGroup M →+ sacgGroup M' :=
    QuotientAddGroup.map (heubergerSubgroup M) (heubergerSubgroup M') del hdelH
  let coordHom : (Fin (m + 1) → ℤ) →+ ℤ :=
    { toFun := fun v ↦ v i₀
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let c₀ : sacgGroup M →+ ℤ :=
    QuotientAddGroup.lift (heubergerSubgroup M) coordHom (by
      rintro _ ⟨u, rfl⟩; simp [coordHom, Matrix.mulVec, dotProduct, hzero])
  have hc₀_mk : ∀ v : Fin (m + 1) → ℤ, c₀ (sacgMk M v) = v i₀ := fun _ ↦ rfl
  let parity : sacgGroup M → ℕ := fun x ↦ (c₀ x % 2).natAbs
  have hparity_lt : ∀ x, parity x < 2 := fun x ↦ by
    dsimp [parity]
    have hnonneg : 0 ≤ c₀ x % 2 := Int.emod_nonneg _ (by norm_num)
    have hlt : c₀ x % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨((κ (π x)).val + parity x) % c,
    Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro x y hadj hcol
  have hval : ((κ (π x)).val + parity x) % c = ((κ (π y)).val + parity y) % c :=
    congrArg Fin.val hcol
  have hcancel := nat_add_mod_eq_cancel h2_le (κ (π x)).isLt (κ (π y)).isLt
    (hparity_lt x) (hparity_lt y) hval
  rw [sacgGraph_adj_iff] at hadj
  rcases hadj with ⟨_, k, hk | hk⟩
  · by_cases hki : k = i₀
    · subst hki
      have hπ : π x = π y := by
        have hdiff : -π x + π y = 0 := by
          rw [← map_neg, ← map_add, hk]
          change sacgMk M' (del (Pi.single k 1)) = 0
          have hdel0 : del (Pi.single k 1) = 0 := by ext j; simp [del, Fin.succAbove_ne]
          rw [hdel0, map_zero]
        exact (eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using hdiff)).symm
      have hc0 : -c₀ x + c₀ y = 1 := by
        rw [← map_neg, ← map_add, hk, hc₀_mk, Pi.single_eq_same]
      have hpar_ne : parity x ≠ parity y := by
        dsimp [parity]
        have hpx : 0 ≤ c₀ x % 2 := Int.emod_nonneg _ (by norm_num)
        have hpy : 0 ≤ c₀ y % 2 := Int.emod_nonneg _ (by norm_num)
        have hx2 : c₀ x % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        have hy2 : c₀ y % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        omega
      exact hcancel.1 hpar_ne (congrArg (fun z ↦ (κ z).val) hπ)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      have hc0 : c₀ x = c₀ y := by
        have hdiff : -c₀ x + c₀ y = 0 := by
          rw [← map_neg, ← map_add, hk, hc₀_mk,
            Pi.single_eq_of_ne (Ne.symm (Fin.succAbove_ne i₀ j))]
        omega
      have hpar : parity x = parity y := by simp [parity, hc0]
      have hadj' : (sacgGraph M').Adj (π x) (π y) := by
        rw [sacgGraph_adj_iff]
        have hstep : -π x + π y = sacgMk M' (Pi.single j 1) := by
          rw [← map_neg, ← map_add, hk]
          change sacgMk M' (del (Pi.single (i₀.succAbove j) 1)) = _
          congr 1; ext j'; simp [del, Pi.single_apply]
        refine ⟨fun heq ↦ hnoloop' ⟨j, ?_⟩, j, Or.inl hstep⟩
        have h0 : -π x + π y = 0 := by rw [heq, neg_add_cancel]
        rw [hstep] at h0
        exact (QuotientAddGroup.eq_zero_iff _).mp h0
      exact Fin.val_ne_of_ne (κ.valid hadj') (hcancel.2 hpar)
  · by_cases hki : k = i₀
    · subst hki
      have hπ : π x = π y := by
        have hdiff : -π x + π y = 0 := by
          rw [← map_neg, ← map_add, hk]
          change sacgMk M' (del (-Pi.single k 1)) = 0
          have hdel0 : del (-Pi.single k 1) = 0 := by ext j; simp [del, Fin.succAbove_ne]
          rw [hdel0, map_zero]
        exact (eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using hdiff)).symm
      have hc0 : -c₀ x + c₀ y = -1 := by
        rw [← map_neg, ← map_add, hk, hc₀_mk, Pi.neg_apply, Pi.single_eq_same]
      have hpar_ne : parity x ≠ parity y := by
        dsimp [parity]
        have hpx : 0 ≤ c₀ x % 2 := Int.emod_nonneg _ (by norm_num)
        have hpy : 0 ≤ c₀ y % 2 := Int.emod_nonneg _ (by norm_num)
        have hx2 : c₀ x % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        have hy2 : c₀ y % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        omega
      exact hcancel.1 hpar_ne (congrArg (fun z ↦ (κ z).val) hπ)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      have hc0 : c₀ x = c₀ y := by
        have hdiff : -c₀ x + c₀ y = 0 := by
          rw [← map_neg, ← map_add, hk, hc₀_mk, Pi.neg_apply,
            Pi.single_eq_of_ne (Ne.symm (Fin.succAbove_ne i₀ j)), neg_zero]
        omega
      have hpar : parity x = parity y := by simp [parity, hc0]
      have hadj' : (sacgGraph M').Adj (π x) (π y) := by
        rw [sacgGraph_adj_iff]
        have hstep : -π x + π y = sacgMk M' (-Pi.single j 1) := by
          rw [← map_neg, ← map_add, hk]
          change sacgMk M' (del (-Pi.single (i₀.succAbove j) 1)) = _
          congr 1; ext j'; simp [del, Pi.single_apply]
        refine ⟨fun heq ↦ hnoloop' ⟨j, ?_⟩, j, Or.inr hstep⟩
        have h0 : -π x + π y = 0 := by rw [heq, neg_add_cancel]
        rw [hstep] at h0
        have hmem : -Pi.single j (1 : ℤ) ∈ heubergerSubgroup M' :=
          (QuotientAddGroup.eq_zero_iff _).mp h0
        simpa using (heubergerSubgroup M').neg_mem hmem
      exact Fin.val_ne_of_ne (κ.valid hadj') (hcancel.2 hpar)

/-! ### Finiteness Criterion (`Section 2`, line 268) -/

/-- Suppose $M$ is an $m \times r$ integer matrix of full rank over $\mathbb{Q}$. Then
$M^{\mathrm{SACG}}$ has finitely many vertices iff $m = r$. -/
theorem sacgGroup_finite_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hfull : Matrix.rank (M.map (Int.castRingHom ℚ)) = r) :
    Finite (sacgGroup M) ↔ m = r := by
  let MQ : Matrix (Fin m) (Fin r) ℚ := M.map (Int.castRingHom ℚ)
  have hrm : r ≤ m := by
    calc
      r = MQ.rank := hfull.symm
      _ ≤ m := Matrix.rank_le_height MQ
  constructor
  · intro hfin
    have hsurj : MQ.mulVec.Surjective := by
      rw [Matrix.mulVec_surjective_iff_rank_eq_card]
      have hcard : ∀ i : Fin m, ∃ d : ℕ, 0 < d ∧
          (d : ℤ) • Pi.single i (1 : ℤ) ∈ heubergerSubgroup M := by
        intro i
        have hfin_order : IsOfFinAddOrder (sacgMk M (Pi.single i 1)) :=
          isOfFinAddOrder_of_finite (sacgMk M (Pi.single i 1))
        refine ⟨addOrderOf (sacgMk M (Pi.single i 1)), hfin_order.addOrderOf_pos, ?_⟩
        rw [← QuotientAddGroup.eq_zero_iff]
        have hns : ((addOrderOf (sacgMk M (Pi.single i 1)) : ℤ) •
            sacgMk M (Pi.single i 1)) = 0 := by
          rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
        simp
      choose d hdpos hdmem using hcard
      let D : ℤ := ∏ i : Fin m, (d i : ℤ)
      have hD0 : D ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natCast_ne_zero.mpr (hdpos i).ne'
      have hmem_basis : ∀ i : Fin m, ∃ u : Fin r → ℤ, M *ᵥ u = D • Pi.single i 1 := by
        intro i
        obtain ⟨ui, hui⟩ := hdmem i
        let q : ℤ := ∏ j ∈ Finset.univ.erase i, (d j : ℤ)
        refine ⟨q • ui, ?_⟩
        have hui' : M *ᵥ ui = (d i : ℤ) • Pi.single i 1 := hui
        rw [Matrix.mulVec_smul, hui', smul_smul]
        have hq : q * (d i : ℤ) = D := by
          simpa [D, q, mul_comm] using Finset.mul_prod_erase Finset.univ (fun j ↦ (d j : ℤ))
            (Finset.mem_univ i)
        rw [hq]
      choose u hu using hmem_basis
      have hsurjQ : Function.Surjective MQ.mulVec := by
        intro b
        refine ⟨fun j ↦ ∑ i : Fin m, (b i / (D : ℚ)) * (u i j : ℚ), ?_⟩
        ext k
        simp only [MQ, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
        have hswap : (∑ j : Fin r, (M k j : ℚ) * ∑ i : Fin m, b i / (D : ℚ) * (u i j : ℚ)) =
            ∑ i : Fin m, (b i / (D : ℚ)) * ∑ j : Fin r, (M k j : ℚ) * (u i j : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hcol : ∀ i : Fin m, (∑ j : Fin r, (M k j : ℚ) * (u i j : ℚ)) =
            if i = k then (D : ℚ) else 0 := by
          intro i
          have hiZ : (∑ j : Fin r, M k j * u i j : ℤ) = if i = k then D else 0 := by
            have h1 := congrFun (hu i) k
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply] at h1
            by_cases hik : i = k
            · subst hik; simpa using h1
            · simp only [hik, ↓reduceIte]
              simpa [Ne.symm hik] using h1
          have hqZ : ((∑ j : Fin r, M k j * u i j : ℤ) : ℚ) =
              ((if i = k then D else 0 : ℤ) : ℚ) := congrArg Int.cast hiZ
          simpa [apply_ite] using hqZ
        rw [hswap]
        simp_rw [hcol]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]
          exact div_mul_cancel₀ (b k) (Int.cast_ne_zero.mpr hD0)
        · intro i _ hik; simp [hik]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      exact Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurjQ
    have hmr : MQ.rank = m := by
      simpa [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
    have hfull' : MQ.rank = r := hfull
    omega
  · rintro rfl
    have hdetQ : MQ.det ≠ 0 := by
      intro h0
      have hrk : MQ.rank = m := hfull
      have hsurj : MQ.mulVec.Surjective :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [Fintype.card_fin] using hrk)
      obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hsurj
      have hdet1 := congrArg Matrix.det hB
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet1
      exact zero_ne_one hdet1
    have hdetZ : M.det ≠ 0 := by
      intro h0
      apply hdetQ
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    let D : ℕ := M.det.natAbs
    have hD_pos : 0 < D := Int.natAbs_pos.mpr hdetZ
    have : NeZero D := ⟨hD_pos.ne'⟩
    let q : (Fin m → ZMod D) → sacgGroup M := fun c ↦ sacgMk M (fun i ↦ (c i).val)
    have hsurj : Function.Surjective q := by
      intro x
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (heubergerSubgroup M) x
      refine ⟨fun i ↦ (v i : ZMod D), ?_⟩
      apply QuotientAddGroup.eq.mpr
      have hdiv : ∀ i : Fin m, (D : ℤ) ∣ -((v i : ZMod D).val : ℤ) + v i := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      choose k hk using hdiv
      let sgn : ℤ := if 0 ≤ M.det then 1 else -1
      have hsgn2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hdet_eq : M.det = sgn * (D : ℤ) := by
        dsimp [sgn, D]
        split_ifs with h0
        · rw [one_mul, Int.natAbs_of_nonneg h0]
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; ring
      let w := fun i ↦ sgn * k i
      have hdiff : -(fun i ↦ ((v i : ZMod D).val : ℤ)) + v = M.det • w := by
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, w]
        calc
          -((v i : ZMod D).val : ℤ) + v i = (D : ℤ) * k i := hk i
          _ = (sgn * sgn) * ((D : ℤ) * k i) := by rw [hsgn2, one_mul]
          _ = (sgn * (D : ℤ)) * (sgn * k i) := by ring
          _ = M.det * (sgn * k i) := by rw [← hdet_eq]
      refine ⟨M.adjugate *ᵥ w, ?_⟩
      change M *ᵥ (M.adjugate *ᵥ w) = -(fun i ↦ ((v i : ZMod D).val : ℤ)) + v
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact hdiff.symm
    exact Finite.of_surjective q hsurj

end Papers.arxiv_2511_10813
