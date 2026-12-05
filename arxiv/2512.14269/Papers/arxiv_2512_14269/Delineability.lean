module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Promies, Jasper Nalbach, Erika
   Ábrahám, Paul Wagner, "More is Less: Adding Polynomials for Faster Explanations in NLSAT",
   arXiv:2512.14269, https://arxiv.org/abs/2512.14269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Papers.arxiv_2512_14269.Defs
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Delineation
public import TauCeti.RingTheory.Polynomial.SquarefreeBasis
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.Submanifold.Polynomial
import TauCeti.Analysis.Analytic.Submanifold.Transport
import TauCeti.Geometry.RealAlgebraic.OrderInvariant
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.SharedRoots
import TauCeti.Geometry.RealAlgebraic.Stack.Analytic
import TauCeti.Geometry.RealAlgebraic.Stack.Discriminant.Global
import TauCeti.Geometry.RealAlgebraic.Stack.Order
import TauCeti.Geometry.RealAlgebraic.Stack.Product
import TauCeti.Geometry.RealAlgebraic.Stack.Sectors
import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic
import TauCeti.RingTheory.MvPolynomial.Discriminant.Basic
import TauCeti.RingTheory.MvPolynomial.SquarefreeBasis.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.Product

/-!
# Analytic Delineability, Pairwise Resultant Non-Crossing, and Single-Cell Lifting

This module bridges the last-variable ordering (`x₁ ≺ … ≺ xⱼ₊₁`) of `arXiv:2512.14269` to
`TauCeti`'s McCallum analytic delineability and stack infrastructure
(`TauCeti.Geometry.RealAlgebraic`), and proves the three core geometric/algebraic ingredients of
Levelwise Single Cell Construction (`main.tex:397-420`):

## Main definitions

* `Papers.arxiv_2512_14269.revVec`: coordinate reversal `ℝʲ → ℝʲ` translating `Fin.snoc` to
  `Fin.cons`.
* `Papers.arxiv_2512_14269.toTauCetiUniv`: univariate polynomial image in
  `(MvPolynomial (Fin j) ℝ)[X]` compatible with `TauCeti`'s `finSuccEquiv`.

## Main results

* `Papers.arxiv_2512_14269.isDelineableOn_of_orderAt_discr_eq`: single-polynomial analytic
  delineability from constant fiber degree and order-invariant discriminant (`main.tex:407`).
* `Papers.arxiv_2512_14269.indexedRootExpr_order_invariant_of_resultant`: pairwise root-function
  non-crossing (`<`, `=`, `>`) from order-invariance of `polyResultant` (`main.tex:410`).
* `Papers.arxiv_2512_14269.lift_symbolicInterval_correct`: single-cell lifting theorem showing
  that a symbolic interval separated from all squarefree basis roots lifts a connected
  semialgebraic analytic submanifold to a connected semialgebraic analytic submanifold on which
  every polynomial in the family is both order-invariant and sign-invariant.
-/

public section

open Function MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### Coordinate-Reversal Bridge to `TauCeti` -/

/-- Coordinate reversal `(r₁, …, rⱼ) ↦ (rⱼ, …, r₁)` translating last-variable `Fin.snoc` to
`TauCeti`'s first-variable `Fin.cons`. -/
def revVec {j : ℕ} (r : Fin j → ℝ) : Fin j → ℝ :=
  fun k ↦ r k.rev

/-- `revVec` is an involution. -/
@[simp]
theorem revVec_revVec {j : ℕ} (r : Fin j → ℝ) : revVec (revVec r) = r := by
  ext k
  simp [revVec]

/-- `revVec` translates `Fin.snoc r t` to `Fin.cons t (revVec r)`. -/
theorem revVec_snoc {j : ℕ} (r : Fin j → ℝ) (t : ℝ) :
    revVec (Fin.snoc r t) = Fin.cons t (revVec r) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [revVec]
  · intro i
    change Fin.snoc (α := fun _ ↦ ℝ) r t (Fin.rev i.succ) = r i.rev
    rw [Fin.rev_succ]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) t r i.rev

/-- `Fin.tail` of `revVec v` is `revVec (Fin.init v)`. -/
theorem tail_revVec {j : ℕ} (v : Fin (j + 1) → ℝ) :
    Fin.tail (revVec v) = revVec (Fin.init v) := by
  ext k
  simp [revVec, Fin.tail, Fin.init, Fin.rev_succ]

/-- Coordinate `0` of `revVec v` is `v (Fin.last j)`. -/
theorem revVec_zero {j : ℕ} (v : Fin (j + 1) → ℝ) :
    revVec v 0 = v (Fin.last j) := by
  simp [revVec]

/-- `revVec` as a homeomorphism of `ℝʲ`. -/
def revVecHomeomorph (j : ℕ) : (Fin j → ℝ) ≃ₜ (Fin j → ℝ) where
  toFun := revVec
  invFun := revVec
  left_inv := revVec_revVec
  right_inv := revVec_revVec
  continuous_toFun := continuous_pi fun k ↦ continuous_apply k.rev
  continuous_invFun := continuous_pi fun k ↦ continuous_apply k.rev

private lemma revVec_preimage_eq_image {j : ℕ} (S : Set (Fin j → ℝ)) :
    revVec ⁻¹' S = (revVecHomeomorph j) '' S := by
  ext x
  constructor
  · intro hx
    exact ⟨revVec x, hx, revVec_revVec x⟩
  · rintro ⟨y, hy, rfl⟩
    change revVec (revVec y) ∈ S
    rwa [revVec_revVec]

/-- Coordinate reversal preserves analytic submanifolds. -/
theorem isAnalyticSubmanifold_preimage_revVec_iff {j d : ℕ} {S : Set (Fin j → ℝ)} :
    TauCeti.IsAnalyticSubmanifold d (revVec ⁻¹' S) ↔ TauCeti.IsAnalyticSubmanifold d S := by
  constructor
  · intro h
    have h' := h.preimage_comp_equiv Fin.revPerm
    convert h' using 1
    ext x
    have hcomp : revVec (x ∘ Fin.revPerm) = x := revVec_revVec x
    simp [hcomp]
  · intro h
    exact h.preimage_comp_equiv Fin.revPerm

/-- Coordinate reversal preserves semialgebraicity. -/
theorem isSemialgebraic_preimage_revVec_iff {j : ℕ} {S : Set (Fin j → ℝ)} :
    TauCeti.IsSemialgebraic (revVec ⁻¹' S) ↔ TauCeti.IsSemialgebraic S :=
  TauCeti.isSemialgebraic_preimage_comp_equiv Fin.revPerm

/-- Coordinate reversal preserves connectedness. -/
theorem isConnected_preimage_revVec_iff {j : ℕ} {S : Set (Fin j → ℝ)} :
    IsConnected (revVec ⁻¹' S) ↔ IsConnected S := by
  rw [revVec_preimage_eq_image]
  exact ⟨fun hc ↦ by
    have := hc.image (revVecHomeomorph j).symm (revVecHomeomorph j).symm.continuous.continuousOn
    simpa using this,
    fun hc ↦ hc.image (revVecHomeomorph j) (revVecHomeomorph j).continuous.continuousOn⟩

/-- Coordinate reversal preserves preconnectedness. -/
theorem isPreconnected_preimage_revVec_iff {j : ℕ} {S : Set (Fin j → ℝ)} :
    IsPreconnected (revVec ⁻¹' S) ↔ IsPreconnected S := by
  rw [revVec_preimage_eq_image]
  exact ⟨fun hc ↦ by
    have := hc.image (revVecHomeomorph j).symm (revVecHomeomorph j).symm.continuous.continuousOn
    simpa using this,
    fun hc ↦ hc.image (revVecHomeomorph j) (revVecHomeomorph j).continuous.continuousOn⟩

/-- Ring homomorphism `ℚ[x₁, …, xⱼ] →+* ℝ[x₁, …, xⱼ]` reversing variables and embedding `ℚ ↪ ℝ`. -/
noncomputable def revRealHom (j : ℕ) : Poly j →+* MvPolynomial (Fin j) ℝ :=
  (MvPolynomial.rename Fin.rev).toRingHom.comp (MvPolynomial.map (algebraMap ℚ ℝ))

/-- `revRealHom j` is injective. -/
theorem revRealHom_injective (j : ℕ) : Function.Injective (revRealHom j) :=
  (MvPolynomial.rename_injective (Fin.rev (n := j)) Fin.rev_injective).comp
    (MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective)

/-- Evaluating `revRealHom j p` at `revVec r` equals `evalReal p r`. -/
theorem eval_revRealHom {j : ℕ} (p : Poly j) (r : Fin j → ℝ) :
    MvPolynomial.eval (revVec r) (revRealHom j p) = evalReal p r := by
  rw [revRealHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.eval_rename, evalReal_eq_eval_polyToReal, polyToReal_eq_map]
  have hcomp : revVec r ∘ Fin.rev = r := by ext k; simp [revVec]
  rw [hcomp]

/-- Ambient `orderAt` of `revRealHom j p` at `revVec r` equals `polyOrder p r`. -/
theorem orderAt_revRealHom {j : ℕ} (p : Poly j) (r : Fin j → ℝ) :
    (revRealHom j p).orderAt (revVec r) = polyOrder p r := by
  rw [revRealHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.orderAt_rename Fin.rev_injective, polyOrder_eq_orderAt, polyToReal_eq_map]
  have hcomp : revVec r ∘ Fin.rev = r := by ext k; simp [revVec]
  rw [hcomp]

/-- Univariate image of `p ∈ Poly (j + 1)` in `(MvPolynomial (Fin j) ℝ)[X]` compatible with
`TauCeti`'s `finSuccEquiv ℝ j`. -/
noncomputable def toTauCetiUniv {j : ℕ} (p : Poly (j + 1)) :
    Polynomial (MvPolynomial (Fin j) ℝ) :=
  (toUnivPoly j p).map (revRealHom j)

/-- `toTauCetiUniv p` agrees with `finSuccEquiv ℝ j (revRealHom (j + 1) p)`. -/
theorem toTauCetiUniv_eq_finSuccEquiv {j : ℕ} (p : Poly (j + 1)) :
    toTauCetiUniv p = MvPolynomial.finSuccEquiv ℝ j (revRealHom (j + 1) p) := by
  let lhsHom : Poly (j + 1) →+* Polynomial (MvPolynomial (Fin j) ℝ) :=
    (Polynomial.mapRingHom (revRealHom j)).comp (toUnivPoly j).toRingEquiv.toRingHom
  let rhsHom : Poly (j + 1) →+* Polynomial (MvPolynomial (Fin j) ℝ) :=
    (MvPolynomial.finSuccEquiv ℝ j).toRingEquiv.toRingHom.comp (revRealHom (j + 1))
  change lhsHom p = rhsHom p
  have heq : lhsHom = rhsHom := by
    refine MvPolynomial.ringHom_ext (fun q ↦ ?_) (fun k ↦ ?_)
    · simp only [lhsHom, rhsHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgEquiv.coe_toRingEquiv, Polynomial.coe_mapRingHom, toUnivPoly_C, Polynomial.map_C]
      simp only [revRealHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.map_C, MvPolynomial.rename_C]
      rw [← MvPolynomial.finSuccEquiv'_zero, MvPolynomial.finSuccEquiv'_C]
    · refine Fin.lastCases ?_ ?_ k
      · simp only [lhsHom, rhsHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toRingEquiv, Polynomial.coe_mapRingHom, toUnivPoly_X_last, Polynomial.map_X]
        simp [revRealHom, MvPolynomial.finSuccEquiv_X_zero]
      · intro m
        simp only [lhsHom, rhsHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.coe_toRingEquiv, Polynomial.coe_mapRingHom, toUnivPoly_X_castSucc,
          Polynomial.map_C]
        simp [revRealHom, Fin.rev_castSucc, MvPolynomial.finSuccEquiv_X_succ]
  rw [heq]

/-- `(finSuccEquiv ℝ j).symm (toTauCetiUniv p) = revRealHom (j + 1) p`. -/
theorem finSuccEquiv_symm_toTauCetiUniv {j : ℕ} (p : Poly (j + 1)) :
    (MvPolynomial.finSuccEquiv ℝ j).symm (toTauCetiUniv p) = revRealHom (j + 1) p := by
  rw [toTauCetiUniv_eq_finSuccEquiv, AlgEquiv.symm_apply_apply]

/-- Specializing `toTauCetiUniv p` at `revVec r` recovers `substLower p r`. -/
theorem map_eval_toTauCetiUniv {j : ℕ} (p : Poly (j + 1)) (r : Fin j → ℝ) :
    (toTauCetiUniv p).map (MvPolynomial.eval (revVec r)) = substLower p r := by
  rw [toTauCetiUniv, Polynomial.map_map]
  exact map_toUnivPoly_eq_substLower p r _ fun q ↦ by
    simp only [RingHom.comp_apply]
    exact eval_revRealHom q r

/-- `toTauCetiUniv` preserves `natDegree`. -/
theorem natDegree_toTauCetiUniv {j : ℕ} (p : Poly (j + 1)) :
    (toTauCetiUniv p).natDegree = degInLast p :=
  natDegree_map_toUnivPoly_of_injective (revRealHom_injective j) p

/-- `toTauCetiUniv` preserves discriminants. -/
theorem discr_toTauCetiUniv {j : ℕ} (p : Poly (j + 1)) :
    (toTauCetiUniv p).discr = revRealHom j (polyDiscr p) := by
  rw [toTauCetiUniv, polyDiscr_eq_discr]
  exact Polynomial.discr_map_of_natDegree_eq (revRealHom j)
    ((natDegree_toTauCetiUniv p).trans (natDegree_toUnivPoly p).symm)

/-- `toTauCetiUniv` preserves resultants. -/
theorem resultant_toTauCetiUniv {j : ℕ} (p q : Poly (j + 1)) :
    Polynomial.resultant (toTauCetiUniv p) (toTauCetiUniv q) =
      revRealHom j (polyResultant p q) := by
  rw [toTauCetiUniv, toTauCetiUniv, polyResultant_eq_resultant]
  exact Polynomial.resultant_map_of_natDegree_eq (revRealHom j)
    ((natDegree_toTauCetiUniv p).trans (natDegree_toUnivPoly p).symm)
    ((natDegree_toTauCetiUniv q).trans (natDegree_toUnivPoly q).symm)

/-- `toTauCetiUniv` is multiplicative. -/
theorem toTauCetiUniv_mul {j : ℕ} (p q : Poly (j + 1)) :
    toTauCetiUniv (p * q) = toTauCetiUniv p * toTauCetiUniv q := by
  simp [toTauCetiUniv, map_mul]

/-! ### Delineation and Indexed Root Expressions -/

/-- Over a subset `S ⊆ ℝʲ`, if `D` is a `TauCeti.Delineation` of `substLower p` (pulled back along
`revVec`), then `sortedRealRoots p r` has length `D.count` and its `l`-th entry is
`D.root l ⟨revVec r, _⟩`. -/
theorem sortedRealRoots_eq_ofFn_delineation {j : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    (D : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
      (toTauCetiUniv p).map (MvPolynomial.eval x.1))
    (hnull : ∀ r ∈ S, ¬ IsNullified p r) {r : Fin j → ℝ} (hr : r ∈ S) :
    sortedRealRoots p r =
      List.ofFn fun l : Fin D.count ↦ D.root l ⟨revVec r, by simpa using hr⟩ := by
  have hhr : revVec r ∈ revVec ⁻¹' S := by simpa using hr
  let x : revVec ⁻¹' S := ⟨revVec r, hhr⟩
  have hne : substLower p r ≠ 0 := (isNullified_iff_substLower_eq_zero p r).not.mp (hnull r hr)
  have hmap : (toTauCetiUniv p).map (MvPolynomial.eval x.1) = substLower p r :=
    map_eval_toTauCetiUniv p r
  have hset : ∀ t : ℝ, t ∈ sortedRealRoots p r ↔
      t ∈ List.ofFn (fun l : Fin D.count ↦ D.root l x) := by
    intro t
    rw [mem_sortedRealRoots_iff (hnull r hr), mem_realRoots_iff_isRoot, List.mem_ofFn, ← hmap]
    constructor
    · intro ht
      exact D.exists_root_eq () x (hmap.symm ▸ hne) t ht
    · rintro ⟨l, rfl⟩
      obtain ⟨_, hpos⟩ := D.exists_multiplicity_pos l
      have hm := D.rootMultiplicity_root () l x
      rw [← hm] at hpos
      exact (Polynomial.rootMultiplicity_pos (hmap.symm ▸ hne)).mp hpos
  have hnd1 : (sortedRealRoots p r).Nodup := sortedRealRoots_nodup p r
  have hnd2 : (List.ofFn fun l : Fin D.count ↦ D.root l x).Nodup :=
    (List.pairwise_ofFn.mpr (D.strictMono_root x)).imp ne_of_lt
  have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hset
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((sortedRealRoots_pairwise_lt p r).imp le_of_lt)
    ((List.pairwise_ofFn.mpr (D.strictMono_root x)).imp le_of_lt)

/-- If `D` is a delineation of `p` over `S` (no nullified fibers), then `p` satisfies Definition 2
(`IsDelineableOn p S`). -/
theorem isDelineableOn_of_delineation {j : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    (hp : p ≠ 0)
    (D : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
      (toTauCetiUniv p).map (MvPolynomial.eval x.1))
    (hnull : ∀ r ∈ S, ¬ IsNullified p r) : IsDelineableOn p S := by
  rw [isDelineableOn_iff]
  refine ⟨hp, D.count, fun l r ↦ D.root l ⟨revVec r.1, by simp [r.2]⟩,
    fun l ↦ D.multiplicity () l, ?_, ?_, ?_, ?_⟩
  · intro l
    have hcont : Continuous (fun r : S ↦ (⟨revVec r.1, by simp [r.2]⟩ : revVec ⁻¹' S)) :=
      ((revVecHomeomorph j).continuous.comp continuous_subtype_val).subtype_mk _
    exact (D.continuous_root l).comp hcont
  · intro r
    exact D.strictMono_root ⟨revVec r.1, by simp [r.2]⟩
  · intro r
    ext t
    rw [← mem_sortedRealRoots_iff (hnull r.1 r.2),
      sortedRealRoots_eq_ofFn_delineation D hnull r.2, List.mem_ofFn]
    exact Iff.rfl
  · intro l r
    simpa [map_eval_toTauCetiUniv] using
      D.rootMultiplicity_root () l ⟨revVec r.1, by simp [r.2]⟩

/-- Over a delineable base `S`, an indexed root expression `⟨p, k⟩` with `1 ≤ k ≤ D.count` evaluates
at every `r ∈ S` to `some (D.root ⟨k - 1, _⟩ ⟨revVec r, _⟩)`. -/
theorem eval_indexedRootExpr_of_delineation {j : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    (D : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
      (toTauCetiUniv p).map (MvPolynomial.eval x.1))
    (hnull : ∀ r ∈ S, ¬ IsNullified p r) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ D.count)
    {r : Fin j → ℝ} (hr : r ∈ S) :
    (IndexedRootExpr.mk p k).eval r =
      some (D.root ⟨k - 1, by omega⟩ ⟨revVec r, by simpa using hr⟩) := by
  have hne0 : k ≠ 0 := by omega
  rw [IndexedRootExpr.eval_eq_getElem?_of_not_isNullified (hnull r hr) hne0,
    sortedRealRoots_eq_ofFn_delineation D hnull hr]
  simp [show k - 1 < D.count by omega]

/-- If `⟨p, k⟩` is defined at `s ∈ S` and `D` delineates `p` over `S`, then `1 ≤ k ≤ D.count`. -/
theorem index_bounds_of_eval_ne_none {j : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    (D : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
      (toTauCetiUniv p).map (MvPolynomial.eval x.1))
    (hnull : ∀ r ∈ S, ¬ IsNullified p r) {k : ℕ} {s : Fin j → ℝ} (hs : s ∈ S)
    (hdef : (IndexedRootExpr.mk p k).eval s ≠ none) :
    1 ≤ k ∧ k ≤ D.count := by
  by_cases hk0 : k = 0
  · subst hk0
    exact absurd (IndexedRootExpr.eval_eq_none_of_index_zero s) hdef
  · rw [IndexedRootExpr.eval_eq_getElem?_of_not_isNullified (hnull s hs) hk0,
      sortedRealRoots_eq_ofFn_delineation D hnull hs, ne_eq, List.getElem?_eq_none_iff,
      List.length_ofFn, not_le] at hdef
    have hlt : k - 1 < D.count := hdef
    omega

/-! ### Constant Fiber Degree from Order-Invariant Truncation Coefficients -/

/-- The truncation coefficients of `p` at `s`: all coefficients `coeff_k(p)` for
`(substLower p s).natDegree ≤ k ≤ degInLast p`. When `ldcfInLast p` does not vanish at `s`, this
equals `{ldcfInLast p}` (`main.tex:407, 419`). -/
noncomputable def truncationCoeffs {j : ℕ} (p : Poly (j + 1)) (s : Fin j → ℝ) :
    Finset (Poly j) := by
  classical
  exact (Finset.Icc (substLower p s).natDegree (degInLast p)).image (toUnivPoly j p).coeff

/-- Every truncation coefficient belongs to `coeffsInLast p`. -/
theorem truncationCoeffs_subset_coeffsInLast {j : ℕ} (p : Poly (j + 1)) (s : Fin j → ℝ) :
    truncationCoeffs p s ⊆ coeffsInLast p := by
  classical
  intro c hc
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
  exact mem_coeffsInLast_iff.mpr ⟨k, (Finset.mem_Icc.mp hk).2, rfl⟩

/-- When the leading coefficient does not vanish at `s`, `truncationCoeffs p s = {ldcfInLast p}`
(`main.tex:407`). -/
theorem truncationCoeffs_eq_singleton_ldcf {j : ℕ} {p : Poly (j + 1)} {s : Fin j → ℝ}
    (hld : evalReal (ldcfInLast p) s ≠ 0) :
    truncationCoeffs p s = {ldcfInLast p} := by
  classical
  have hdeg : (substLower p s).natDegree = degInLast p := by
    refine le_antisymm (by
      rw [substLower_eq_map, ← natDegree_toUnivPoly]
      exact Polynomial.natDegree_map_le) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_substLower, ← ldcfInLast_eq_coeff]
    exact hld
  simp only [truncationCoeffs, hdeg, Finset.Icc_self, Finset.image_singleton, ldcfInLast_eq_coeff]

/-- If every truncation coefficient of `p` at `s ∈ S` is order-invariant on `S` and `p` is not
nullified at `s`, then `p` is nowhere nullified on `S` and has constant fiber degree on `S`
(`main.tex:407, 419`). -/
theorem fiber_nonzero_and_const_deg_of_truncationCoeffs_orderInvariant {j : ℕ} {p : Poly (j + 1)}
    {S : Set (Fin j → ℝ)} {s : Fin j → ℝ} (hs : s ∈ S) (hnull : ¬ IsNullified p s)
    (hcoeff : ∀ c ∈ truncationCoeffs p s, IsOrderInvariantOn c S) :
    (∀ r ∈ S, ¬ IsNullified p r) ∧
      ∀ r ∈ S, ∀ r' ∈ S, (substLower p r).natDegree = (substLower p r').natDegree := by
  classical
  set d₀ := (substLower p s).natDegree
  have hne_s : substLower p s ≠ 0 := (isNullified_iff_substLower_eq_zero p s).not.mp hnull
  have hd₀_le : d₀ ≤ degInLast p := by
    dsimp only [d₀]
    rw [substLower_eq_map, ← natDegree_toUnivPoly]
    exact Polynomial.natDegree_map_le
  have hzero_ge : ∀ k, d₀ ≤ k → ∀ r ∈ S,
      (substLower p r).coeff k = 0 ↔ (substLower p s).coeff k = 0 := by
    intro k hk r hr
    by_cases hkle : k ≤ degInLast p
    · have hmem : (toUnivPoly j p).coeff k ∈ truncationCoeffs p s :=
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkle⟩, rfl⟩
      have ho : polyOrder ((toUnivPoly j p).coeff k) r =
          polyOrder ((toUnivPoly j p).coeff k) s :=
        (isOrderInvariantOn_iff.mp (hcoeff _ hmem)) r hr s hs
      rw [coeff_substLower, coeff_substLower]
      exact evalReal_eq_zero_iff_of_polyOrder_eq ho
    · have h1 : (toUnivPoly j p).coeff k = 0 :=
        coeff_toUnivPoly_eq_zero_of_lt p (Nat.lt_of_not_ge hkle)
      simp [coeff_substLower, h1, evalReal_eq_eval_polyToReal]
  have hdeg_r : ∀ r ∈ S, ¬ IsNullified p r ∧ (substLower p r).natDegree = d₀ := by
    intro r hr
    have hcd₀ : (substLower p r).coeff d₀ ≠ 0 := by
      intro h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hne_s ((hzero_ge d₀ le_rfl r hr).mp h0)
    refine ⟨?_, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcd₀)⟩
    · intro hnr
      rw [isNullified_iff_substLower_eq_zero] at hnr
      exact hcd₀ (by rw [hnr, Polynomial.coeff_zero])
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact (hzero_ge k (le_of_lt hk) r hr).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt hk)
  exact ⟨fun r hr ↦ (hdeg_r r hr).1, fun r hr r' hr' ↦
    (hdeg_r r hr).2.trans (hdeg_r r' hr').2.symm⟩

/-- If every coefficient of `p` in `x_{j+1}` is order-invariant on `S` and `p` is not nullified at
`s ∈ S`, then `p` is nowhere nullified on `S` and has constant fiber degree on `S`. -/
theorem fiber_nonzero_and_const_deg_of_coeffs_orderInvariant {j : ℕ} {p : Poly (j + 1)}
    {S : Set (Fin j → ℝ)} {s : Fin j → ℝ} (hs : s ∈ S) (hnull : ¬ IsNullified p s)
    (hcoeff : ∀ c ∈ coeffsInLast p, IsOrderInvariantOn c S) :
    (∀ r ∈ S, ¬ IsNullified p r) ∧
      ∀ r ∈ S, ∀ r' ∈ S, (substLower p r).natDegree = (substLower p r').natDegree :=
  fiber_nonzero_and_const_deg_of_truncationCoeffs_orderInvariant hs hnull
    fun c hc ↦ hcoeff c (truncationCoeffs_subset_coeffsInLast p s hc)

/-! ### Single-Polynomial Analytic Delineability (`main.tex:407`) -/

/-- **Single-polynomial analytic delineability (`main.tex:407`)**: over a preconnected analytic
submanifold `S ⊆ ℝʲ`, if `p ∈ ℚ[x₁, …, xⱼ₊₁]` is squarefree (`polyDiscr p ≠ 0`), non-nullified of
constant fiber degree over `S`, and `polyDiscr p` is order-invariant on `S`, then `p` has a global
analytic delineation over `S` and constant ambient order along every root section. -/
theorem exists_analytic_delineation_of_orderAt_discr_eq {j d : ℕ} {p : Poly (j + 1)}
    {S : Set (Fin j → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hnull : ∀ r ∈ S, ¬ IsNullified p r)
    (hdeg : ∀ r ∈ S, ∀ r' ∈ S, (substLower p r).natDegree = (substLower p r').natDegree)
    (hdiscr : polyDiscr p ≠ 0) (horder : IsOrderInvariantOn (polyDiscr p) S) :
    ∃ D : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
        (toTauCetiUniv p).map (MvPolynomial.eval x.1),
      (∀ l, ∃ fn : (Fin j → ℝ) → ℝ,
        TauCeti.AnalyticOnSubmanifold d fn (revVec ⁻¹' S) ∧
          ∀ x : revVec ⁻¹' S, fn x = D.root l x) ∧
      ∀ l (x y : revVec ⁻¹' S),
        polyOrder p (Fin.snoc (revVec x.1) (D.root l x)) =
          polyOrder p (Fin.snoc (revVec y.1) (D.root l y)) := by
  have hS' : TauCeti.IsAnalyticSubmanifold d (revVec ⁻¹' S) :=
    isAnalyticSubmanifold_preimage_revVec_iff.mpr hS
  have hconn' : IsPreconnected (revVec ⁻¹' S) :=
    isPreconnected_preimage_revVec_iff.mpr hconn
  have hp' : ∀ x ∈ revVec ⁻¹' S, (toTauCetiUniv p).map (MvPolynomial.eval x) ≠ 0 := by
    intro x hx
    have hrx : revVec x ∈ S := by simpa using hx
    have := (isNullified_iff_substLower_eq_zero p (revVec x)).not.mp (hnull (revVec x) hrx)
    rwa [← map_eval_toTauCetiUniv p (revVec x), revVec_revVec] at this
  have hdeg' : ∀ x ∈ revVec ⁻¹' S, ∀ y ∈ revVec ⁻¹' S,
      ((toTauCetiUniv p).map (MvPolynomial.eval x)).natDegree =
        ((toTauCetiUniv p).map (MvPolynomial.eval y)).natDegree := by
    intro x hx y hy
    have := hdeg (revVec x) (by simpa using hx) (revVec y) (by simpa using hy)
    simpa [← map_eval_toTauCetiUniv, revVec_revVec] using this
  have hdiscr' : (toTauCetiUniv p).discr ≠ 0 := by
    rw [discr_toTauCetiUniv]
    intro h0
    exact hdiscr ((revRealHom_injective j) (h0.trans (map_zero _).symm))
  have horder' : ∀ x ∈ revVec ⁻¹' S, ∀ y ∈ revVec ⁻¹' S,
      (toTauCetiUniv p).discr.orderAt x = (toTauCetiUniv p).discr.orderAt y := by
    intro x hx y hy
    rw [discr_toTauCetiUniv]
    have hx' : x = revVec (revVec x) := (revVec_revVec x).symm
    have hy' : y = revVec (revVec y) := (revVec_revVec y).symm
    rw [hx', hy', orderAt_revRealHom, orderAt_revRealHom]
    exact (isOrderInvariantOn_iff.mp horder) (revVec x) (by simpa using hx)
      (revVec y) (by simpa using hy)
  obtain ⟨D, hana, hord⟩ :=
    TauCeti.exists_analytic_delineation_of_orderAt_discr_eq hS' hconn' hp' hdeg' hdiscr' horder'
  refine ⟨D, hana, fun l x y ↦ ?_⟩
  have h := hord l x y
  rw [finSuccEquiv_symm_toTauCetiUniv] at h
  have h1 : Fin.cons (D.root l x) x.1 = revVec (Fin.snoc (revVec x.1) (D.root l x)) := by
    rw [revVec_snoc, revVec_revVec]
  have h2 : Fin.cons (D.root l y) y.1 = revVec (Fin.snoc (revVec y.1) (D.root l y)) := by
    rw [revVec_snoc, revVec_revVec]
  rw [h1, h2, orderAt_revRealHom, orderAt_revRealHom] at h
  exact h

/-- Corollary matching Definition 2 (`IsDelineableOn`) directly. -/
theorem isDelineableOn_of_orderAt_discr_eq {j d : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    (hp : p ≠ 0) (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hnull : ∀ r ∈ S, ¬ IsNullified p r)
    (hdeg : ∀ r ∈ S, ∀ r' ∈ S, (substLower p r).natDegree = (substLower p r').natDegree)
    (hdiscr : polyDiscr p ≠ 0) (horder : IsOrderInvariantOn (polyDiscr p) S) :
    IsDelineableOn p S := by
  obtain ⟨D, -, -⟩ :=
    exists_analytic_delineation_of_orderAt_discr_eq hS hconn hnull hdeg hdiscr horder
  exact isDelineableOn_of_delineation hp D hnull

/-! ### Pairwise Resultant Non-Crossing (`main.tex:410`) -/

/-- **Pairwise non-crossing of root functions (`main.tex:410`)**: over a preconnected analytic
submanifold `S ⊆ ℝʲ` containing `s`, suppose `p, q ∈ ℚ[x₁, …, xⱼ₊₁]` are positive-degree
polynomials with nonzero discriminants and nonzero resultant (`polyResultant p q ≠ 0`), both
non-nullified of constant fiber degree on `S`, such that `polyDiscr p`, `polyDiscr q`, and
`polyResultant p q` are order-invariant on `S`. Then the relative order (`<`, `=`, `>`) between any
root expression `ξ` of `p` and any root expression `ξ'` of `q` at `s` persists across all `r ∈ S`.
-/
theorem indexedRootExpr_order_invariant_of_resultant {j d : ℕ} {p q : Poly (j + 1)}
    {S : Set (Fin j → ℝ)} {s : Fin j → ℝ} (hs : s ∈ S)
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hp_deg : 0 < degInLast p) (hq_deg : 0 < degInLast q)
    (hp_null : ∀ r ∈ S, ¬ IsNullified p r) (hq_null : ∀ r ∈ S, ¬ IsNullified q r)
    (hp_fdeg : ∀ r ∈ S, ∀ r' ∈ S, (substLower p r).natDegree = (substLower p r').natDegree)
    (hq_fdeg : ∀ r ∈ S, ∀ r' ∈ S, (substLower q r).natDegree = (substLower q r').natDegree)
    (hp_discr_ne : polyDiscr p ≠ 0) (hq_discr_ne : polyDiscr q ≠ 0)
    (hres_ne : polyResultant p q ≠ 0)
    (hp_discr : IsOrderInvariantOn (polyDiscr p) S)
    (hq_discr : IsOrderInvariantOn (polyDiscr q) S)
    (hres : IsOrderInvariantOn (polyResultant p q) S)
    {k₁ k₂ : ℕ} {v₁ v₂ : ℝ}
    (hξ₁ : (IndexedRootExpr.mk p k₁).eval s = some v₁)
    (hξ₂ : (IndexedRootExpr.mk q k₂).eval s = some v₂) :
    ∀ r ∈ S, ∃ u₁ u₂ : ℝ,
      (IndexedRootExpr.mk p k₁).eval r = some u₁ ∧
      (IndexedRootExpr.mk q k₂).eval r = some u₂ ∧
      ((v₁ < v₂ → u₁ < u₂) ∧ (v₁ = v₂ → u₁ = u₂) ∧ (v₂ < v₁ → u₂ < u₁)) := by
  classical
  have hdiscr_mul : polyDiscr (p * q) =
      polyDiscr p * polyDiscr q * (polyResultant p q) ^ 2 := by
    rw [polyDiscr_eq_discr, polyDiscr_eq_discr, polyDiscr_eq_discr, polyResultant_eq_resultant,
      map_mul]
    exact Polynomial.discr_mul_of_natDegree_pos (toUnivPoly j p) (toUnivPoly j q)
      (by rwa [natDegree_toUnivPoly]) (by rwa [natDegree_toUnivPoly])
  have hprod_discr_ne : polyDiscr (p * q) ≠ 0 := by
    rw [hdiscr_mul]
    exact mul_ne_zero (mul_ne_zero hp_discr_ne hq_discr_ne) (pow_ne_zero 2 hres_ne)
  have hprod_discr_ord : IsOrderInvariantOn (polyDiscr (p * q)) S := by
    rw [hdiscr_mul, sq]
    exact (hp_discr.mul hq_discr).mul (hres.mul hres)
  have hprod_null : ∀ r ∈ S, ¬ IsNullified (p * q) r := by
    intro r hr
    rw [isNullified_iff_substLower_eq_zero, substLower_mul]
    exact mul_ne_zero
      ((isNullified_iff_substLower_eq_zero p r).not.mp (hp_null r hr))
      ((isNullified_iff_substLower_eq_zero q r).not.mp (hq_null r hr))
  have hprod_fdeg : ∀ r ∈ S, ∀ r' ∈ S,
      (substLower (p * q) r).natDegree = (substLower (p * q) r').natDegree := by
    intro r hr r' hr'
    rw [substLower_mul, substLower_mul,
      Polynomial.natDegree_mul
        ((isNullified_iff_substLower_eq_zero p r).not.mp (hp_null r hr))
        ((isNullified_iff_substLower_eq_zero q r).not.mp (hq_null r hr)),
      Polynomial.natDegree_mul
        ((isNullified_iff_substLower_eq_zero p r').not.mp (hp_null r' hr'))
        ((isNullified_iff_substLower_eq_zero q r').not.mp (hq_null r' hr'))]
    rw [hp_fdeg r hr r' hr', hq_fdeg r hr r' hr']
  obtain ⟨Dp, -, -⟩ :=
    exists_analytic_delineation_of_orderAt_discr_eq hS hconn hp_null hp_fdeg hp_discr_ne hp_discr
  obtain ⟨Dq, -, -⟩ :=
    exists_analytic_delineation_of_orderAt_discr_eq hS hconn hq_null hq_fdeg hq_discr_ne hq_discr
  obtain ⟨Dpq, -, -⟩ :=
    exists_analytic_delineation_of_orderAt_discr_eq hS hconn hprod_null hprod_fdeg
      hprod_discr_ne hprod_discr_ord
  have hk₁ := index_bounds_of_eval_ne_none Dp hp_null hs (k := k₁) (by rw [hξ₁]; simp)
  have hk₂ := index_bounds_of_eval_ne_none Dq hq_null hs (k := k₂) (by rw [hξ₂]; simp)
  -- Lift `Dpq` to a joint delineation `Djoint` of the 2-element family `{p, q}` via `Dpq.ofProd`.
  let fam : Bool → Polynomial (MvPolynomial (Fin j) ℝ) :=
    fun b ↦ if b then toTauCetiUniv p else toTauCetiUniv q
  let P_fam : Bool → revVec ⁻¹' S → ℝ[X] :=
    fun b x ↦ (fam b).map (MvPolynomial.eval x.1)
  have hprod_eq :
      (fun (_ : Unit) (x : revVec ⁻¹' S) ↦ ∏ b : Bool, P_fam b x) =
      (fun (_ : Unit) (x : revVec ⁻¹' S) ↦
        (toTauCetiUniv (p * q)).map (MvPolynomial.eval x.1)) := by
    funext _ x
    simp only [P_fam, fam, Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, toTauCetiUniv_mul,
      Polynomial.map_mul]
  have hPreconn : PreconnectedSpace (revVec ⁻¹' S) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_preimage_revVec_iff.mpr hconn)
  have hNonempty : Nonempty (revVec ⁻¹' S) := ⟨⟨revVec s, by simpa using hs⟩⟩
  let Dpq' : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦ ∏ b : Bool, P_fam b x :=
    hprod_eq.symm ▸ Dpq
  have hcoeff_cont : ∀ (b : Bool) (n : ℕ),
      Continuous fun x : revVec ⁻¹' S ↦ (P_fam b x).coeff n := by
    intro b n
    simp only [P_fam, Polynomial.coeff_map]
    exact (MvPolynomial.continuous_eval ((fam b).coeff n)).comp continuous_subtype_val
  have hfam_ne : ∀ (b : Bool) (x : revVec ⁻¹' S), P_fam b x ≠ 0 := by
    intro b x
    cases b
    · have := (isNullified_iff_substLower_eq_zero q (revVec x.1)).not.mp
        (hq_null (revVec x.1) x.2)
      simpa only [P_fam, fam, Bool.false_eq_true, ↓reduceIte, ← map_eval_toTauCetiUniv,
        revVec_revVec] using this
    · have := (isNullified_iff_substLower_eq_zero p (revVec x.1)).not.mp
        (hp_null (revVec x.1) x.2)
      simpa only [P_fam, fam, ↓reduceIte, ← map_eval_toTauCetiUniv, revVec_revVec] using this
  have hfam_deg : ∀ (b : Bool) (x y : revVec ⁻¹' S),
      (P_fam b x).natDegree = (P_fam b y).natDegree := by
    intro b x y
    cases b
    · have := hq_fdeg (revVec x.1) x.2 (revVec y.1) y.2
      simpa only [P_fam, fam, Bool.false_eq_true, ↓reduceIte, ← map_eval_toTauCetiUniv,
        revVec_revVec] using this
    · have := hp_fdeg (revVec x.1) x.2 (revVec y.1) y.2
      simpa only [P_fam, fam, ↓reduceIte, ← map_eval_toTauCetiUniv, revVec_revVec] using this
  let Djoint := Dpq'.ofProd hcoeff_cont hfam_ne hfam_deg
  let xs : revVec ⁻¹' S := ⟨revVec s, by simpa using hs⟩
  have hlocate : ∀ (b : Bool) (D_b : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
      P_fam b x) (l : Fin D_b.count),
      ∃ idx : Fin Djoint.count, ∀ x : revVec ⁻¹' S, D_b.root l x = Djoint.root idx x := by
    intro b D_b l
    let active : Finset (Fin Djoint.count) :=
      Finset.univ.filter fun i ↦ 0 < Djoint.multiplicity b i
    let enum : Fin active.card ≃o active := active.orderIsoOfFin rfl
    have henum_mono : StrictMono fun m : Fin active.card ↦ (enum m).1 :=
      fun _ _ hab ↦ enum.strictMono hab
    have hroots_eq : ∀ x : revVec ⁻¹' S,
        List.ofFn (fun m : Fin D_b.count ↦ D_b.root m x) =
          List.ofFn (fun m : Fin active.card ↦ Djoint.root (enum m).1 x) := by
      intro x
      have hnd1 : (List.ofFn fun m : Fin D_b.count ↦ D_b.root m x).Nodup :=
        (List.pairwise_ofFn.mpr (D_b.strictMono_root x)).imp ne_of_lt
      have hnd2 : (List.ofFn fun m : Fin active.card ↦ Djoint.root (enum m).1 x).Nodup :=
        (List.pairwise_ofFn.mpr ((Djoint.strictMono_root x).comp henum_mono)).imp ne_of_lt
      have hperm : (List.ofFn fun m : Fin D_b.count ↦ D_b.root m x).Perm
          (List.ofFn fun m : Fin active.card ↦ Djoint.root (enum m).1 x) := by
        refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun t ↦ ?_
        rw [List.mem_ofFn, List.mem_ofFn]
        constructor
        · rintro ⟨m, rfl⟩
          obtain ⟨_, hpos⟩ := D_b.exists_multiplicity_pos m
          have hrt : (P_fam b x).IsRoot (D_b.root m x) := by
            rw [← D_b.rootMultiplicity_root () m x] at hpos
            exact (Polynomial.rootMultiplicity_pos (hfam_ne b x)).mp hpos
          obtain ⟨i, hi⟩ := Djoint.exists_root_eq b x (hfam_ne b x) _ hrt
          have himem : i ∈ active := by
            simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Djoint.rootMultiplicity_root b i x, hi]
            exact (Polynomial.rootMultiplicity_pos (hfam_ne b x)).mpr hrt
          exact ⟨enum.symm ⟨i, himem⟩, by simpa using hi⟩
        · rintro ⟨m, rfl⟩
          have hpos : 0 < Djoint.multiplicity b (enum m).1 :=
            (Finset.mem_filter.mp (enum m).2).2
          rw [← Djoint.rootMultiplicity_root b (enum m).1 x] at hpos
          exact D_b.exists_root_eq () x (hfam_ne b x) _
            ((Polynomial.rootMultiplicity_pos (hfam_ne b x)).mp hpos)
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        ((List.pairwise_ofFn.mpr (D_b.strictMono_root x)).imp le_of_lt)
        ((List.pairwise_ofFn.mpr ((Djoint.strictMono_root x).comp henum_mono)).imp le_of_lt)
    have hcard : D_b.count = active.card := by
      have hlen := congrArg List.length (hroots_eq xs)
      simpa only [List.length_ofFn] using hlen
    refine ⟨(enum (Fin.cast hcard l)).1, fun x ↦ ?_⟩
    have hget := congrArg (fun L ↦ L[l.val]?) (hroots_eq x)
    simp only [List.getElem?_ofFn, l.isLt, ↓reduceDIte,
      show l.val < active.card by omega] at hget
    exact Option.some.inj hget
  obtain ⟨idx₁, hidx₁⟩ := hlocate true Dp ⟨k₁ - 1, by omega⟩
  obtain ⟨idx₂, hidx₂⟩ := hlocate false Dq ⟨k₂ - 1, by omega⟩
  have hv₁ : v₁ = Djoint.root idx₁ xs := by
    have h := eval_indexedRootExpr_of_delineation Dp hp_null hk₁.1 hk₁.2 hs
    rw [hξ₁] at h
    exact (Option.some.inj h).trans (hidx₁ xs)
  have hv₂ : v₂ = Djoint.root idx₂ xs := by
    have h := eval_indexedRootExpr_of_delineation Dq hq_null hk₂.1 hk₂.2 hs
    rw [hξ₂] at h
    exact (Option.some.inj h).trans (hidx₂ xs)
  intro r hr
  let xr : revVec ⁻¹' S := ⟨revVec r, by simpa using hr⟩
  refine ⟨Djoint.root idx₁ xr, Djoint.root idx₂ xr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_indexedRootExpr_of_delineation Dp hp_null hk₁.1 hk₁.2 hr, hidx₁ xr]
  · rw [eval_indexedRootExpr_of_delineation Dq hq_null hk₂.1 hk₂.2 hr, hidx₂ xr]
  · intro hlt
    rw [hv₁, hv₂] at hlt
    exact Djoint.strictMono_root xr ((Djoint.strictMono_root xs).lt_iff_lt.mp hlt)
  · intro heq
    rw [hv₁, hv₂] at heq
    rw [(Djoint.strictMono_root xs).injective heq]
  · intro hgt
    rw [hv₁, hv₂] at hgt
    exact Djoint.strictMono_root xr ((Djoint.strictMono_root xs).lt_iff_lt.mp hgt)

/-- Same-polynomial root ordering: distinct indices of the same delineable polynomial never cross.
-/
theorem indexedRootExpr_same_poly_order {j d : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    {s : Fin j → ℝ} (hs : s ∈ S) (hS : TauCeti.IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S) (hnull : ∀ r ∈ S, ¬ IsNullified p r)
    (hfdeg : ∀ r ∈ S, ∀ r' ∈ S, (substLower p r).natDegree = (substLower p r').natDegree)
    (hdiscr_ne : polyDiscr p ≠ 0) (hdiscr : IsOrderInvariantOn (polyDiscr p) S)
    {k₁ k₂ : ℕ} {v₁ v₂ : ℝ}
    (hξ₁ : (IndexedRootExpr.mk p k₁).eval s = some v₁)
    (hξ₂ : (IndexedRootExpr.mk p k₂).eval s = some v₂) :
    ∀ r ∈ S, ∃ u₁ u₂ : ℝ,
      (IndexedRootExpr.mk p k₁).eval r = some u₁ ∧
      (IndexedRootExpr.mk p k₂).eval r = some u₂ ∧
      ((v₁ < v₂ → u₁ < u₂) ∧ (v₁ = v₂ → u₁ = u₂) ∧ (v₂ < v₁ → u₂ < u₁)) := by
  obtain ⟨Dp, -, -⟩ :=
    exists_analytic_delineation_of_orderAt_discr_eq hS hconn hnull hfdeg hdiscr_ne hdiscr
  have hk₁ := index_bounds_of_eval_ne_none Dp hnull hs (k := k₁) (by rw [hξ₁]; simp)
  have hk₂ := index_bounds_of_eval_ne_none Dp hnull hs (k := k₂) (by rw [hξ₂]; simp)
  let xs : revVec ⁻¹' S := ⟨revVec s, by simpa using hs⟩
  have hv₁ : v₁ = Dp.root ⟨k₁ - 1, by omega⟩ xs := by
    have h := eval_indexedRootExpr_of_delineation Dp hnull hk₁.1 hk₁.2 hs
    rw [hξ₁] at h
    exact Option.some.inj h
  have hv₂ : v₂ = Dp.root ⟨k₂ - 1, by omega⟩ xs := by
    have h := eval_indexedRootExpr_of_delineation Dp hnull hk₂.1 hk₂.2 hs
    rw [hξ₂] at h
    exact Option.some.inj h
  intro r hr
  let xr : revVec ⁻¹' S := ⟨revVec r, by simpa using hr⟩
  refine ⟨Dp.root ⟨k₁ - 1, by omega⟩ xr, Dp.root ⟨k₂ - 1, by omega⟩ xr, ?_, ?_, ?_, ?_, ?_⟩
  · exact eval_indexedRootExpr_of_delineation Dp hnull hk₁.1 hk₁.2 hr
  · exact eval_indexedRootExpr_of_delineation Dp hnull hk₂.1 hk₂.2 hr
  · intro hlt
    rw [hv₁, hv₂] at hlt
    exact Dp.strictMono_root xr ((Dp.strictMono_root xs).lt_iff_lt.mp hlt)
  · intro heq
    rw [hv₁, hv₂] at heq
    rw [(Dp.strictMono_root xs).injective heq]
  · intro hgt
    rw [hv₁, hv₂] at hgt
    exact Dp.strictMono_root xr ((Dp.strictMono_root xs).lt_iff_lt.mp hgt)

/-! ### Semialgebraicity, Connectedness, and Analytic Submanifold Lifting of Symbolic Intervals -/

/-- Helper: a single indexed root expression `ξ` of a delineable polynomial `p` cuts out
semialgebraic `sec`, `lower`, and `upper` cells over any semialgebraic base `S`. -/
private theorem isSemialgebraic_single_root_sets {j : ℕ} {p : Poly (j + 1)} {S : Set (Fin j → ℝ)}
    (hsemi : TauCeti.IsSemialgebraic S)
    (D : TauCeti.Delineation fun (_ : Unit) (x : revVec ⁻¹' S) ↦
      (toTauCetiUniv p).map (MvPolynomial.eval x.1))
    (hnull : ∀ r ∈ S, ¬ IsNullified p r) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ D.count) :
    TauCeti.IsSemialgebraic
        {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
          v (Fin.last j) ∈ (SymbolicInterval.sec ⟨p, k⟩).eval (Fin.init v)} ∧
    TauCeti.IsSemialgebraic
        {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
          v (Fin.last j) ∈ (SymbolicInterval.lower ⟨p, k⟩).eval (Fin.init v)} ∧
    TauCeti.IsSemialgebraic
        {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
          v (Fin.last j) ∈ (SymbolicInterval.upper ⟨p, k⟩).eval (Fin.init v)} := by
  classical
  let S' : Set (Fin j → ℝ) := revVec ⁻¹' S
  have hS' : TauCeti.IsSemialgebraic S' := isSemialgebraic_preimage_revVec_iff.mpr hsemi
  let F : Finset (MvPolynomial (Fin j) ℝ)[X] := {toTauCetiUniv p}
  have heval_eq : ∀ (q : F) (x : S'),
      q.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1) =
        (toTauCetiUniv p).map (MvPolynomial.eval x.1) := by
    intro q x
    have hq : q.1 = toTauCetiUniv p := Finset.mem_singleton.mp q.2
    rw [hq]
    congr 1
  let D_F : TauCeti.Delineation fun (q : F) (x : S') ↦
      q.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1) := {
    count := D.count
    root := D.root
    continuous_root := D.continuous_root
    strictMono_root := D.strictMono_root
    multiplicity := fun _ l ↦ D.multiplicity () l
    rootMultiplicity_root := fun q l x ↦ by
      rw [heval_eq q x]
      exact D.rootMultiplicity_root () l x
    exists_root_eq := fun q x hne t hrt ↦ by
      rw [heval_eq q x] at hne hrt
      exact D.exists_root_eq () x hne t hrt
    exists_multiplicity_pos := fun l ↦ by
      obtain ⟨_, hpos⟩ := D.exists_multiplicity_pos l
      exact ⟨⟨toTauCetiUniv p, Finset.mem_singleton_self _⟩, hpos⟩
    eq_zero_or_ne_zero := fun q ↦ by
      rcases D.eq_zero_or_ne_zero () with h0 | hne
      · exact Or.inl fun x ↦ (heval_eq q x).trans (h0 x)
      · exact Or.inr fun x ↦ (heval_eq q x).trans_ne (hne x)
    natDegree_eq := fun q x y ↦ by
      rw [heval_eq q x, heval_eq q y]
      exact D.natDegree_eq () x y
    signInvariant_sectionSet := fun q l ↦
      (D.signInvariant_sectionSet () l).congr fun z _ ↦ by rw [heval_eq q z.1]
    signInvariant_sectorSet := fun q j' ↦
      (D.signInvariant_sectorSet () j').congr fun z _ ↦ by rw [heval_eq q z.1] }
  have hstack : TauCeti.IsSemialgebraicStack S' D_F.root := D_F.isSemialgebraicStack hS'
  have hcnt : D_F.count = D.count := rfl
  let k0 : Fin D_F.count := ⟨k - 1, by omega⟩
  have hroot_eq : ∀ (x : S'), D_F.root k0 x = D.root ⟨k - 1, by omega⟩ x := fun _ ↦ rfl
  have hsec_eq : {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
      v (Fin.last j) ∈ (SymbolicInterval.sec ⟨p, k⟩).eval (Fin.init v)} =
      revVec ⁻¹' (TauCeti.cylinder S' '' TauCeti.sectionSet D_F.root k0) := by
    ext v
    simp only [mem_ofPred_eq, SymbolicInterval.eval_sec, mem_preimage, TauCeti.mem_image_cylinder,
      TauCeti.mem_sectionSet, tail_revVec, revVec_zero]
    constructor
    · rintro ⟨hvS, hv⟩
      have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
      refine ⟨hvS', ?_⟩
      have hev := eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
      rw [hv] at hev
      rw [hroot_eq]
      exact (Option.some.inj hev).symm
    · rintro ⟨hvS', hv⟩
      have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
      refine ⟨hvS, ?_⟩
      rw [eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS, ← hroot_eq]
      exact congrArg some hv
  have hlow_eq : {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
      v (Fin.last j) ∈ (SymbolicInterval.lower ⟨p, k⟩).eval (Fin.init v)} =
      revVec ⁻¹' ((⋃ i ∈ (Finset.univ.filter fun i : Fin D_F.count ↦ k0 < i),
          TauCeti.cylinder S' '' TauCeti.sectionSet D_F.root i) ∪
        (⋃ j' ∈ (Finset.univ.filter fun j' : Fin (D_F.count + 1) ↦ k0.castSucc < j'),
          TauCeti.cylinder S' '' TauCeti.sectorSet D_F.root j')) := by
    ext v
    simp only [mem_ofPred_eq, SymbolicInterval.eval_lower, mem_preimage, mem_union, mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_image_cylinder,
      TauCeti.mem_sectionSet, TauCeti.mem_sectorSet, tail_revVec, revVec_zero]
    constructor
    · rintro ⟨hvS, u, hu, hult⟩
      have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
      have hu_eq : u = D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩ := by
        have := eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
        rw [hu] at this
        rw [hroot_eq]
        exact Option.some.inj this
      rw [hu_eq] at hult
      have hcov : ((⟨revVec (Fin.init v), hvS'⟩, v (Fin.last j)) : S' × ℝ) ∈
          (⋃ i, TauCeti.sectionSet D_F.root i) ∪ ⋃ j', TauCeti.sectorSet D_F.root j' := by
        rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet
          (fun x ↦ (D_F.strictMono_root x).monotone)]
        exact mem_univ _
      rcases hcov with hsec | hsect
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hsec
        rw [TauCeti.mem_sectionSet] at hi
        refine Or.inl ⟨i, ?_, hvS', hi⟩
        have hlt : D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩ <
            D_F.root i ⟨revVec (Fin.init v), hvS'⟩ := by
          simpa [hi] using hult
        exact (D_F.strictMono_root ⟨revVec (Fin.init v), hvS'⟩).lt_iff_lt.mp hlt
      · obtain ⟨j', hj'⟩ := mem_iUnion.mp hsect
        rw [TauCeti.mem_sectorSet] at hj'
        refine Or.inr ⟨j', ?_, hvS', hj'⟩
        by_contra hle
        push Not at hle
        exact lt_asymm hult (hj'.2 k0 hle)
    · rintro (⟨i, hki, hvS', hi⟩ | ⟨j', hkj, hvS', hj'⟩)
      · have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
        refine ⟨hvS, D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩, ?_, ?_⟩
        · rw [hroot_eq]
          exact eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
        · rw [← hi]
          exact D_F.strictMono_root ⟨revVec (Fin.init v), hvS'⟩ hki
      · have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
        refine ⟨hvS, D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩, ?_, hj'.1 k0 hkj⟩
        rw [hroot_eq]
        exact eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
  have hup_eq : {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
      v (Fin.last j) ∈ (SymbolicInterval.upper ⟨p, k⟩).eval (Fin.init v)} =
      revVec ⁻¹' ((⋃ i ∈ (Finset.univ.filter fun i : Fin D_F.count ↦ i < k0),
          TauCeti.cylinder S' '' TauCeti.sectionSet D_F.root i) ∪
        (⋃ j' ∈ (Finset.univ.filter fun j' : Fin (D_F.count + 1) ↦ j' ≤ k0.castSucc),
          TauCeti.cylinder S' '' TauCeti.sectorSet D_F.root j')) := by
    ext v
    simp only [mem_ofPred_eq, SymbolicInterval.eval_upper, mem_preimage, mem_union, mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.mem_image_cylinder,
      TauCeti.mem_sectionSet, TauCeti.mem_sectorSet, tail_revVec, revVec_zero]
    constructor
    · rintro ⟨hvS, u, hu, hlt⟩
      have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
      have hu_eq : u = D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩ := by
        have := eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
        rw [hu] at this
        rw [hroot_eq]
        exact Option.some.inj this
      rw [hu_eq] at hlt
      have hcov : ((⟨revVec (Fin.init v), hvS'⟩, v (Fin.last j)) : S' × ℝ) ∈
          (⋃ i, TauCeti.sectionSet D_F.root i) ∪ ⋃ j', TauCeti.sectorSet D_F.root j' := by
        rw [TauCeti.iUnion_sectionSet_union_iUnion_sectorSet
          (fun x ↦ (D_F.strictMono_root x).monotone)]
        exact mem_univ _
      rcases hcov with hsec | hsect
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hsec
        rw [TauCeti.mem_sectionSet] at hi
        refine Or.inl ⟨i, ?_, hvS', hi⟩
        have hlt' : D_F.root i ⟨revVec (Fin.init v), hvS'⟩ <
            D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩ := by
          simpa [hi] using hlt
        exact (D_F.strictMono_root ⟨revVec (Fin.init v), hvS'⟩).lt_iff_lt.mp hlt'
      · obtain ⟨j', hj'⟩ := mem_iUnion.mp hsect
        rw [TauCeti.mem_sectorSet] at hj'
        refine Or.inr ⟨j', ?_, hvS', hj'⟩
        by_contra hgt
        push Not at hgt
        exact lt_asymm hlt (hj'.1 k0 hgt)
    · rintro (⟨i, hik, hvS', hi⟩ | ⟨j', hjk, hvS', hj'⟩)
      · have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
        refine ⟨hvS, D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩, ?_, ?_⟩
        · rw [hroot_eq]
          exact eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
        · rw [← hi]
          exact D_F.strictMono_root ⟨revVec (Fin.init v), hvS'⟩ hik
      · have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
        refine ⟨hvS, D_F.root k0 ⟨revVec (Fin.init v), hvS'⟩, ?_, hj'.2 k0 hjk⟩
        rw [hroot_eq]
        exact eval_indexedRootExpr_of_delineation D hnull hk1 hk2 hvS
  refine ⟨?_, ?_, ?_⟩
  · rw [hsec_eq, isSemialgebraic_preimage_revVec_iff]
    exact hstack.isSemialgebraic_sectionSet k0
  · rw [hlow_eq, isSemialgebraic_preimage_revVec_iff]
    exact (TauCeti.IsSemialgebraic.biUnion (Finset.finite_toSet _) fun i _ ↦
        hstack.isSemialgebraic_sectionSet i).union
      (TauCeti.IsSemialgebraic.biUnion (Finset.finite_toSet _) fun j' _ ↦
        hstack.isSemialgebraic_sectorSet j')
  · rw [hup_eq, isSemialgebraic_preimage_revVec_iff]
    exact (TauCeti.IsSemialgebraic.biUnion (Finset.finite_toSet _) fun i _ ↦
        hstack.isSemialgebraic_sectionSet i).union
      (TauCeti.IsSemialgebraic.biUnion (Finset.finite_toSet _) fun j' _ ↦
        hstack.isSemialgebraic_sectorSet j')

/-- **Single-cell lifting theorem** (`main.tex:406-420`): let `S ⊆ ℝʲ` be a connected semialgebraic
`d`-dimensional analytic submanifold containing `s`, let `P ⊆ ℚ[x₁, …, xⱼ₊₁]` be finite, and let
`B ⊆ ℚ[x₁, …, xⱼ₊₁]` be a squarefree basis of `P` (via `toUnivPoly`) whose members are non-nullified
at `s` with order-invariant coefficients and discriminants on `S`, and whose contents of `P` are
order-invariant on `S`. Suppose a symbolic interval `I` (with bounds from `irExp B s` containing `t`
at `s`) is globally separated on `S` from every root of every `b ∈ B` (and has `lo < hi` on `S` if
`I = sector lo hi`). Then the lifted cell `E` over `S` is a connected semialgebraic analytic
submanifold containing `(s, t)` on which every `f ∈ P` is both order-invariant and sign-invariant.
-/
theorem lift_symbolicInterval_correct {j d : ℕ} {S : Set (Fin j → ℝ)} {s : Fin j → ℝ} {t : ℝ}
    (hs : s ∈ S) (hconn : IsConnected S) (hsemi : TauCeti.IsSemialgebraic S)
    (hS : TauCeti.IsAnalyticSubmanifold d S)
    [NormalizedGCDMonoid (Poly j)]
    {P B : Finset (Poly (j + 1))}
    (hB : (P.image (toUnivPoly j)).IsSquarefreeBasis (B.image (toUnivPoly j)))
    (hcontent : ∀ f ∈ P, IsOrderInvariantOn (toUnivPoly j f).content S)
    (hB_null : ∀ b ∈ B, ¬ IsNullified b s)
    (hB_coeff : ∀ b ∈ B, ∀ c ∈ truncationCoeffs b s, IsOrderInvariantOn c S)
    (hB_discr : ∀ b ∈ B, IsOrderInvariantOn (polyDiscr b) S)
    (I : SymbolicInterval j)
    (ht : t ∈ I.eval s)
    (hI_bounds : ∀ ξ ∈ I.bounds, ξ ∈ irExp B s)
    (hI_sector : ∀ lo hi, I = .sector lo hi → ∀ r ∈ S,
      ∃ u v, lo.eval r = some u ∧ hi.eval r = some v ∧ u < v)
    (hI_sep : ∀ b ∈ B,
      (∀ ξ, I = .sec ξ →
        (∀ r ∈ S, ∀ y, ξ.eval r = some y → y ∈ realRoots b r) ∨
        (∀ r ∈ S, ∀ y, ξ.eval r = some y → y ∉ realRoots b r)) ∧
      (∀ r ∈ S, ∀ y ∈ realRoots b r,
        (∀ ξ, I = .lower ξ → ∀ v, ξ.eval r = some v → y ≤ v) ∧
        (∀ ξ, I = .upper ξ → ∀ v, ξ.eval r = some v → v ≤ y) ∧
        (∀ lo hi, I = .sector lo hi → ∀ u v, lo.eval r = some u → hi.eval r = some v →
          y ≤ u ∨ v ≤ y) ∧
        (I = .univ → False))) :
    let E : Set (Fin (j + 1) → ℝ) :=
      {v | Fin.init v ∈ S ∧ v (Fin.last j) ∈ I.eval (Fin.init v)}
    Fin.snoc s t ∈ E ∧
    IsCell E ∧
    TauCeti.IsSemialgebraic E ∧
    (∃ e, (e = d ∨ e = d + 1) ∧ TauCeti.IsAnalyticSubmanifold e E) ∧
    ∀ f ∈ P, IsOrderInvariantOn f E ∧ IsSignInvariantOn f E := by
  classical
  intro E
  let S' : Set (Fin j → ℝ) := revVec ⁻¹' S
  have hS' : TauCeti.IsAnalyticSubmanifold d S' := isAnalyticSubmanifold_preimage_revVec_iff.mpr hS
  have hconn' : IsConnected S' := isConnected_preimage_revVec_iff.mpr hconn
  have hsemi' : TauCeti.IsSemialgebraic S' := isSemialgebraic_preimage_revVec_iff.mpr hsemi
  have hB_fiber : ∀ b ∈ B, (∀ r ∈ S, ¬ IsNullified b r) ∧
      (∀ r ∈ S, ∀ r' ∈ S, (substLower b r).natDegree = (substLower b r').natDegree) :=
    fun b hb ↦
      fiber_nonzero_and_const_deg_of_truncationCoeffs_orderInvariant hs (hB_null b hb)
        (hB_coeff b hb)
  have hB_discr_ne : ∀ b ∈ B, polyDiscr b ≠ 0 := fun b hb ↦ by
    rw [polyDiscr_eq_discr]
    exact hB.discr_ne_zero (Finset.mem_image_of_mem _ hb)
  have hB_delin : ∀ b ∈ B, ∃ D : TauCeti.Delineation fun (_ : Unit) (x : S') ↦
        (toTauCetiUniv b).map (MvPolynomial.eval x.1),
      (∀ l, ∃ fn : (Fin j → ℝ) → ℝ,
        TauCeti.AnalyticOnSubmanifold d fn S' ∧ ∀ x : S', fn x = D.root l x) ∧
      ∀ l (x y : S'),
        polyOrder b (Fin.snoc (revVec x.1) (D.root l x)) =
          polyOrder b (Fin.snoc (revVec y.1) (D.root l y)) := fun b hb ↦
    exists_analytic_delineation_of_orderAt_discr_eq hS hconn.isPreconnected
      (hB_fiber b hb).1 (hB_fiber b hb).2 (hB_discr_ne b hb) (hB_discr b hb)
  have hmem_st : Fin.snoc s t ∈ E := by
    simp [E, Fin.init_snoc, Fin.snoc_last, hs, ht]
  have hgeom : IsCell E ∧ TauCeti.IsSemialgebraic E ∧
      ∃ e, (e = d ∨ e = d + 1) ∧ TauCeti.IsAnalyticSubmanifold e E := by
    cases hI : I with
    | univ =>
      have hE_eq : E = revVec ⁻¹'
          (TauCeti.cylinder S' '' TauCeti.sectorSet (Fin.elim0 : Fin 0 → S' → ℝ) 0) := by
        ext v
        simp only [E, hI, SymbolicInterval.eval_univ, mem_ofPred_eq, mem_univ, and_true,
          mem_preimage, TauCeti.mem_image_cylinder, TauCeti.sectorSet_fin_zero, tail_revVec, S',
          revVec_revVec]
        exact ⟨fun h ↦ ⟨h, trivial⟩, fun ⟨h, _⟩ ↦ h⟩
      rw [hE_eq, isCell_iff, isConnected_preimage_revVec_iff, isSemialgebraic_preimage_revVec_iff]
      refine ⟨TauCeti.isConnected_of_mem_stackCells hconn' (fun i ↦ i.elim0)
          (fun _ i ↦ i.elim0) (TauCeti.image_cylinder_sectorSet_mem_stackCells 0), ?_,
        d + 1, Or.inr rfl, isAnalyticSubmanifold_preimage_revVec_iff.mpr
          (TauCeti.isAnalyticSubmanifold_image_cylinder_sectorSet hS' (fun i ↦ i.elim0)
            (fun _ i ↦ i.elim0) 0)⟩
      have hcyl : TauCeti.cylinder S' '' TauCeti.sectorSet (Fin.elim0 : Fin 0 → S' → ℝ) 0 =
          Fin.tail ⁻¹' S' := by
        ext y
        simp only [TauCeti.mem_image_cylinder, TauCeti.sectorSet_fin_zero, mem_univ,
          mem_preimage]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩
      rw [hcyl]
      exact hsemi'.preimage_tail
    | sec ξ =>
      have hξmem : ξ ∈ irExp B s := hI_bounds ξ (by simp [hI])
      obtain ⟨hb, hdef⟩ := mem_irExp_iff.mp hξmem
      obtain ⟨D, hana, -⟩ := hB_delin ξ.poly hb
      have hk := index_bounds_of_eval_ne_none D (hB_fiber ξ.poly hb).1 hs hdef
      let k0 : Fin D.count := ⟨ξ.index - 1, by omega⟩
      have hE_eq : E = revVec ⁻¹' (TauCeti.cylinder S' '' TauCeti.sectionSet D.root k0) := by
        ext v
        simp only [E, hI, SymbolicInterval.eval_sec, mem_ofPred_eq, mem_preimage,
          TauCeti.mem_image_cylinder, TauCeti.mem_sectionSet, tail_revVec, revVec_zero]
        constructor
        · rintro ⟨hvS, hv⟩
          have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
          refine ⟨hvS', ?_⟩
          have hev := eval_indexedRootExpr_of_delineation D (hB_fiber ξ.poly hb).1 hk.1 hk.2 hvS
          rw [hv] at hev
          exact (Option.some.inj hev).symm
        · rintro ⟨hvS', hv⟩
          have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
          refine ⟨hvS, ?_⟩
          rw [eval_indexedRootExpr_of_delineation D (hB_fiber ξ.poly hb).1 hk.1 hk.2 hvS]
          exact congrArg some hv
      have hsemiE : TauCeti.IsSemialgebraic E := by
        have h := (isSemialgebraic_single_root_sets hsemi D (hB_fiber ξ.poly hb).1 hk.1 hk.2).1
        simpa only [E, hI] using h
      obtain ⟨fn, hfn_ana, hfn_eq⟩ := hana k0
      refine ⟨?_, hsemiE, d, Or.inl rfl, ?_⟩
      · rw [hE_eq, isCell_iff, isConnected_preimage_revVec_iff]
        exact TauCeti.isConnected_of_mem_stackCells hconn' D.continuous_root D.strictMono_root
          (TauCeti.image_cylinder_sectionSet_mem_stackCells k0)
      · rw [hE_eq, isAnalyticSubmanifold_preimage_revVec_iff]
        exact TauCeti.isAnalyticSubmanifold_image_cylinder_sectionSet hS' k0 hfn_eq hfn_ana
    | lower ξ =>
      have hξmem : ξ ∈ irExp B s := hI_bounds ξ (by simp [hI])
      obtain ⟨hb, hdef⟩ := mem_irExp_iff.mp hξmem
      obtain ⟨D, -, -⟩ := hB_delin ξ.poly hb
      have hk := index_bounds_of_eval_ne_none D (hB_fiber ξ.poly hb).1 hs hdef
      let k0 : Fin D.count := ⟨ξ.index - 1, by omega⟩
      let θ : Fin 1 → S' → ℝ := fun _ x ↦ D.root k0 x
      have hθc : ∀ i, Continuous (θ i) := fun _ ↦ D.continuous_root k0
      have hθm : ∀ x, StrictMono fun i ↦ θ i x := fun _ a b hab ↦ absurd hab (by omega)
      have hE_eq : E = revVec ⁻¹' (TauCeti.cylinder S' '' TauCeti.sectorSet θ (Fin.last 1)) := by
        ext v
        simp only [E, hI, SymbolicInterval.eval_lower, mem_ofPred_eq, mem_preimage,
          TauCeti.mem_image_cylinder, TauCeti.sectorSet_last (fun x ↦ (hθm x).monotone),
          θ, tail_revVec, revVec_zero]
        constructor
        · rintro ⟨hvS, u, hu, hlt⟩
          have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
          have hev := eval_indexedRootExpr_of_delineation D (hB_fiber ξ.poly hb).1 hk.1 hk.2 hvS
          rw [hu] at hev
          exact ⟨hvS', (Option.some.inj hev) ▸ hlt⟩
        · rintro ⟨hvS', hlt⟩
          have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
          exact ⟨hvS, D.root k0 ⟨revVec (Fin.init v), hvS'⟩,
            eval_indexedRootExpr_of_delineation D (hB_fiber ξ.poly hb).1 hk.1 hk.2 hvS, hlt⟩
      have hsemiE : TauCeti.IsSemialgebraic E := by
        have h := (isSemialgebraic_single_root_sets hsemi D (hB_fiber ξ.poly hb).1 hk.1 hk.2).2.1
        simpa only [E, hI] using h
      refine ⟨?_, hsemiE, d + 1, Or.inr rfl, ?_⟩
      · rw [hE_eq, isCell_iff, isConnected_preimage_revVec_iff]
        exact TauCeti.isConnected_of_mem_stackCells hconn' hθc hθm
          (TauCeti.image_cylinder_sectorSet_mem_stackCells (Fin.last 1))
      · rw [hE_eq, isAnalyticSubmanifold_preimage_revVec_iff]
        exact TauCeti.isAnalyticSubmanifold_image_cylinder_sectorSet hS' hθc hθm (Fin.last 1)
    | upper ξ =>
      have hξmem : ξ ∈ irExp B s := hI_bounds ξ (by simp [hI])
      obtain ⟨hb, hdef⟩ := mem_irExp_iff.mp hξmem
      obtain ⟨D, -, -⟩ := hB_delin ξ.poly hb
      have hk := index_bounds_of_eval_ne_none D (hB_fiber ξ.poly hb).1 hs hdef
      let k0 : Fin D.count := ⟨ξ.index - 1, by omega⟩
      let θ : Fin 1 → S' → ℝ := fun _ x ↦ D.root k0 x
      have hθc : ∀ i, Continuous (θ i) := fun _ ↦ D.continuous_root k0
      have hθm : ∀ x, StrictMono fun i ↦ θ i x := fun _ a b hab ↦ absurd hab (by omega)
      have hE_eq : E = revVec ⁻¹' (TauCeti.cylinder S' '' TauCeti.sectorSet θ 0) := by
        ext v
        simp only [E, hI, SymbolicInterval.eval_upper, mem_ofPred_eq, mem_preimage,
          TauCeti.mem_image_cylinder, TauCeti.sectorSet_zero (fun x ↦ (hθm x).monotone),
          θ, tail_revVec, revVec_zero]
        constructor
        · rintro ⟨hvS, u, hu, hlt⟩
          have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
          have hev := eval_indexedRootExpr_of_delineation D (hB_fiber ξ.poly hb).1 hk.1 hk.2 hvS
          rw [hu] at hev
          exact ⟨hvS', (Option.some.inj hev) ▸ hlt⟩
        · rintro ⟨hvS', hlt⟩
          have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
          exact ⟨hvS, D.root k0 ⟨revVec (Fin.init v), hvS'⟩,
            eval_indexedRootExpr_of_delineation D (hB_fiber ξ.poly hb).1 hk.1 hk.2 hvS, hlt⟩
      have hsemiE : TauCeti.IsSemialgebraic E := by
        have h := (isSemialgebraic_single_root_sets hsemi D (hB_fiber ξ.poly hb).1 hk.1 hk.2).2.2
        simpa only [E, hI] using h
      refine ⟨?_, hsemiE, d + 1, Or.inr rfl, ?_⟩
      · rw [hE_eq, isCell_iff, isConnected_preimage_revVec_iff]
        exact TauCeti.isConnected_of_mem_stackCells hconn' hθc hθm
          (TauCeti.image_cylinder_sectorSet_mem_stackCells 0)
      · rw [hE_eq, isAnalyticSubmanifold_preimage_revVec_iff]
        exact TauCeti.isAnalyticSubmanifold_image_cylinder_sectorSet hS' hθc hθm 0
    | sector lo hi =>
      have hlo_mem : lo ∈ irExp B s := hI_bounds lo (by simp [hI])
      have hhi_mem : hi ∈ irExp B s := hI_bounds hi (by simp [hI])
      obtain ⟨hlo_b, hlo_def⟩ := mem_irExp_iff.mp hlo_mem
      obtain ⟨hhi_b, hhi_def⟩ := mem_irExp_iff.mp hhi_mem
      obtain ⟨Dlo, -, -⟩ := hB_delin lo.poly hlo_b
      obtain ⟨Dhi, -, -⟩ := hB_delin hi.poly hhi_b
      have hklo := index_bounds_of_eval_ne_none Dlo (hB_fiber lo.poly hlo_b).1 hs hlo_def
      have hkhi := index_bounds_of_eval_ne_none Dhi (hB_fiber hi.poly hhi_b).1 hs hhi_def
      let klo : Fin Dlo.count := ⟨lo.index - 1, by omega⟩
      let khi : Fin Dhi.count := ⟨hi.index - 1, by omega⟩
      let θ : Fin 2 → S' → ℝ := fun i x ↦ if i.val = 0 then Dlo.root klo x else Dhi.root khi x
      have hθc : ∀ i, Continuous (θ i) := fun i ↦ by
        fin_cases i
        · exact Dlo.continuous_root klo
        · exact Dhi.continuous_root khi
      have hθm : ∀ x : S', StrictMono fun i ↦ θ i x := by
        intro x a b hab
        have hxS : revVec x.1 ∈ S := x.2
        obtain ⟨u, v, hu, hv, huv⟩ := hI_sector lo hi hI (revVec x.1) hxS
        have hu_eq := eval_indexedRootExpr_of_delineation Dlo (hB_fiber lo.poly hlo_b).1
          hklo.1 hklo.2 hxS
        have hv_eq := eval_indexedRootExpr_of_delineation Dhi (hB_fiber hi.poly hhi_b).1
          hkhi.1 hkhi.2 hxS
        rw [hu] at hu_eq
        rw [hv] at hv_eq
        have ha : a = 0 := by omega
        have hb : b = 1 := by omega
        subst ha hb
        simpa [θ, Option.some.inj hu_eq, Option.some.inj hv_eq, revVec_revVec] using huv
      have hE_eq : E = revVec ⁻¹'
          (TauCeti.cylinder S' '' TauCeti.sectorSet θ (0 : Fin 1).castSucc.succ) := by
        ext v
        simp only [E, hI, SymbolicInterval.eval_sector, mem_ofPred_eq, mem_preimage,
          TauCeti.mem_image_cylinder,
          TauCeti.sectorSet_castSucc_succ (fun x ↦ (hθm x).monotone) (0 : Fin 1),
          θ, tail_revVec, revVec_zero]
        constructor
        · rintro ⟨hvS, u, w, hu, hw, hlt1, hlt2⟩
          have hvS' : revVec (Fin.init v) ∈ S' := by simpa [S'] using hvS
          have hu_eq := eval_indexedRootExpr_of_delineation Dlo (hB_fiber lo.poly hlo_b).1
            hklo.1 hklo.2 hvS
          have hw_eq := eval_indexedRootExpr_of_delineation Dhi (hB_fiber hi.poly hhi_b).1
            hkhi.1 hkhi.2 hvS
          rw [hu] at hu_eq
          rw [hw] at hw_eq
          refine ⟨hvS', ?_, ?_⟩
          · simpa [Option.some.inj hu_eq] using hlt1
          · simpa [Option.some.inj hw_eq] using hlt2
        · rintro ⟨hvS', hlt1, hlt2⟩
          have hvS : Fin.init v ∈ S := by simpa [S'] using hvS'
          refine ⟨hvS, Dlo.root klo ⟨revVec (Fin.init v), hvS'⟩,
            Dhi.root khi ⟨revVec (Fin.init v), hvS'⟩,
            eval_indexedRootExpr_of_delineation Dlo (hB_fiber lo.poly hlo_b).1 hklo.1 hklo.2 hvS,
            eval_indexedRootExpr_of_delineation Dhi (hB_fiber hi.poly hhi_b).1 hkhi.1 hkhi.2 hvS,
            by simpa using hlt1, by simpa using hlt2⟩
      have hsemiE : TauCeti.IsSemialgebraic E := by
        have h1 := (isSemialgebraic_single_root_sets hsemi Dlo
          (hB_fiber lo.poly hlo_b).1 hklo.1 hklo.2).2.1
        have h2 := (isSemialgebraic_single_root_sets hsemi Dhi
          (hB_fiber hi.poly hhi_b).1 hkhi.1 hkhi.2).2.2
        have hinter : E =
            {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
              v (Fin.last j) ∈ (SymbolicInterval.lower lo).eval (Fin.init v)} ∩
            {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧
              v (Fin.last j) ∈ (SymbolicInterval.upper hi).eval (Fin.init v)} := by
          ext v
          simp only [E, hI, SymbolicInterval.eval_sector, SymbolicInterval.eval_lower,
            SymbolicInterval.eval_upper, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro ⟨hvS, u, w, hu, hw, h1', h2'⟩
            exact ⟨⟨hvS, u, hu, h1'⟩, ⟨hvS, w, hw, h2'⟩⟩
          · rintro ⟨⟨hvS, u, hu, h1'⟩, ⟨_, w, hw, h2'⟩⟩
            exact ⟨hvS, u, w, hu, hw, h1', h2'⟩
        rw [hinter]
        exact h1.inter h2
      refine ⟨?_, hsemiE, d + 1, Or.inr rfl, ?_⟩
      · rw [hE_eq, isCell_iff, isConnected_preimage_revVec_iff]
        exact TauCeti.isConnected_of_mem_stackCells hconn' hθc hθm
          (TauCeti.image_cylinder_sectorSet_mem_stackCells (0 : Fin 1).castSucc.succ)
      · rw [hE_eq, isAnalyticSubmanifold_preimage_revVec_iff]
        exact TauCeti.isAnalyticSubmanifold_image_cylinder_sectorSet hS' hθc hθm
          (0 : Fin 1).castSucc.succ
  have hB_order : ∀ b ∈ B, IsOrderInvariantOn b E := by
    intro b hb
    obtain ⟨Db, -, hDb_ord⟩ := hB_delin b hb
    have hnonsec : (∀ ξ, I ≠ .sec ξ) → IsOrderInvariantOn b E := by
      intro hns
      have hne : ∀ v ∈ E, evalReal b v ≠ 0 := by
        intro v hv h0
        have hvS : Fin.init v ∈ S := hv.1
        have hvrt : v (Fin.last j) ∈ realRoots b (Fin.init v) := by
          rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower, Fin.snoc_init_self]
          exact h0
        have hsep := (hI_sep b hb).2 (Fin.init v) hvS _ hvrt
        cases hI : I with
        | sec ξ => exact hns ξ hI
        | univ => exact hsep.2.2.2 hI
        | lower ξ =>
          have hv2 : v (Fin.last j) ∈ (SymbolicInterval.lower ξ).eval (Fin.init v) := by
            simpa [E, hI] using hv.2
          simp only [SymbolicInterval.eval_lower, mem_ofPred_eq] at hv2
          obtain ⟨u, hu, hlt⟩ := hv2
          exact not_lt_of_ge (hsep.1 ξ hI u hu) hlt
        | upper ξ =>
          have hv2 : v (Fin.last j) ∈ (SymbolicInterval.upper ξ).eval (Fin.init v) := by
            simpa [E, hI] using hv.2
          simp only [SymbolicInterval.eval_upper, mem_ofPred_eq] at hv2
          obtain ⟨u, hu, hlt⟩ := hv2
          exact not_lt_of_ge (hsep.2.1 ξ hI u hu) hlt
        | sector lo hi =>
          have hv2 : v (Fin.last j) ∈ (SymbolicInterval.sector lo hi).eval (Fin.init v) := by
            simpa [E, hI] using hv.2
          simp only [SymbolicInterval.eval_sector, mem_ofPred_eq] at hv2
          obtain ⟨u, w, hu, hw, hlt1, hlt2⟩ := hv2
          rcases hsep.2.2.1 lo hi hI u w hu hw with hle | hge
          · exact not_lt_of_ge hle hlt1
          · exact not_lt_of_ge hge hlt2
      rw [isOrderInvariantOn_iff]
      intro v hv w hw
      rw [(polyOrder_eq_zero_iff b v).mpr (hne v hv),
        (polyOrder_eq_zero_iff b w).mpr (hne w hw)]
    cases hI : I with
    | univ => exact hnonsec (fun _ h ↦ by simp [hI] at h)
    | lower _ => exact hnonsec (fun _ h ↦ by simp [hI] at h)
    | upper _ => exact hnonsec (fun _ h ↦ by simp [hI] at h)
    | sector _ _ => exact hnonsec (fun _ h ↦ by simp [hI] at h)
    | sec ξ =>
      have hξmem : ξ ∈ irExp B s := hI_bounds ξ (by simp [hI])
      obtain ⟨hξb, hξdef⟩ := mem_irExp_iff.mp hξmem
      obtain ⟨Dξ, -, -⟩ := hB_delin ξ.poly hξb
      have hkξ := index_bounds_of_eval_ne_none Dξ (hB_fiber ξ.poly hξb).1 hs hξdef
      let kξ : Fin Dξ.count := ⟨ξ.index - 1, by omega⟩
      have hξs : ξ.eval s = some t := by simpa [hI] using ht
      rcases (hI_sep b hb).1 ξ hI with hroot_all | hnotroot_all
      · have hrt_s : t ∈ realRoots b s := hroot_all s hs t hξs
        obtain ⟨l, hl⟩ : ∃ l : Fin Db.count,
            Db.root l ⟨revVec s, by simpa [S'] using hs⟩ = t := by
          have hmem : t ∈ sortedRealRoots b s :=
            (mem_sortedRealRoots_iff (hB_null b hb)).mpr hrt_s
          rw [sortedRealRoots_eq_ofFn_delineation Db (hB_fiber b hb).1 hs, List.mem_ofFn] at hmem
          exact hmem
        have hPreconn' : PreconnectedSpace S' :=
          isPreconnected_iff_preconnectedSpace.mp hconn'.isPreconnected
        let xs : S' := ⟨revVec s, by simpa [S'] using hs⟩
        let A : Set S' := {x : S' | Dξ.root kξ x = Db.root l x}
        have hxsA : xs ∈ A := by
          change Dξ.root kξ xs = Db.root l xs
          have hev := eval_indexedRootExpr_of_delineation Dξ (hB_fiber ξ.poly hξb).1
            hkξ.1 hkξ.2 hs
          rw [hξs] at hev
          exact (Option.some.inj hev).symm.trans hl.symm
        have hA_closed : IsClosed A := isClosed_eq (Dξ.continuous_root kξ) (Db.continuous_root l)
        have hAc_eq : Aᶜ = ⋃ l' ∈ (Finset.univ.filter fun l' : Fin Db.count ↦ l' ≠ l),
            {x : S' | Dξ.root kξ x = Db.root l' x} := by
          ext x
          simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, A]
          constructor
          · intro hne
            have hxS : revVec x.1 ∈ S := x.2
            have hev := eval_indexedRootExpr_of_delineation Dξ (hB_fiber ξ.poly hξb).1
              hkξ.1 hkξ.2 hxS
            have hmem_rt : Dξ.root kξ x ∈ realRoots b (revVec x.1) := by
              have hval : ξ.eval (revVec x.1) = some (Dξ.root kξ x) := by
                simpa [revVec_revVec] using hev
              exact hroot_all (revVec x.1) hxS _ hval
            have hmem_list : Dξ.root kξ x ∈ sortedRealRoots b (revVec x.1) :=
              (mem_sortedRealRoots_iff ((hB_fiber b hb).1 (revVec x.1) hxS)).mpr hmem_rt
            rw [sortedRealRoots_eq_ofFn_delineation Db (hB_fiber b hb).1 hxS,
              List.mem_ofFn] at hmem_list
            obtain ⟨l', hl'⟩ := hmem_list
            have hl'_eq : Dξ.root kξ x = Db.root l' x := by
              simpa [revVec_revVec] using hl'.symm
            exact ⟨l', fun heql ↦ hne (hl'_eq.trans (heql ▸ rfl)), hl'_eq⟩
          · rintro ⟨l', hl'ne, hxeq⟩ heql
            exact hl'ne ((Db.strictMono_root x).injective (hxeq.symm.trans heql))
        have hA_clopen : IsClopen A := by
          refine ⟨hA_closed, ?_⟩
          rw [← isClosed_compl_iff, hAc_eq]
          exact (Finset.finite_toSet _).isClosed_biUnion fun l' _ ↦
            isClosed_eq (Dξ.continuous_root kξ) (Db.continuous_root l')
        have hA_univ : A = Set.univ := hA_clopen.eq_univ ⟨xs, hxsA⟩
        rw [isOrderInvariantOn_iff]
        intro v hv w hw
        have hvS : Fin.init v ∈ S := hv.1
        have hwS : Fin.init w ∈ S := hw.1
        let xv : S' := ⟨revVec (Fin.init v), by simpa [S'] using hvS⟩
        let xw : S' := ⟨revVec (Fin.init w), by simpa [S'] using hwS⟩
        have hv_last : v (Fin.last j) = Db.root l xv := by
          have hvξ : ξ.eval (Fin.init v) = some (v (Fin.last j)) := by
            simpa [E, hI] using hv.2
          have hev := eval_indexedRootExpr_of_delineation Dξ (hB_fiber ξ.poly hξb).1
            hkξ.1 hkξ.2 hvS
          rw [hvξ] at hev
          have hmemA : xv ∈ A := hA_univ.symm ▸ mem_univ xv
          exact (Option.some.inj hev).trans hmemA
        have hw_last : w (Fin.last j) = Db.root l xw := by
          have hwξ : ξ.eval (Fin.init w) = some (w (Fin.last j)) := by
            simpa [E, hI] using hw.2
          have hev := eval_indexedRootExpr_of_delineation Dξ (hB_fiber ξ.poly hξb).1
            hkξ.1 hkξ.2 hwS
          rw [hwξ] at hev
          have hmemA : xw ∈ A := hA_univ.symm ▸ mem_univ xw
          exact (Option.some.inj hev).trans hmemA
        have hv_eq : v = Fin.snoc (revVec xv.1) (Db.root l xv) := by
          rw [← hv_last]
          simp [xv, revVec_revVec]
        have hw_eq : w = Fin.snoc (revVec xw.1) (Db.root l xw) := by
          rw [← hw_last]
          simp [xw, revVec_revVec]
        rw [hv_eq, hw_eq]
        exact hDb_ord l xv xw
      · have hne : ∀ v ∈ E, evalReal b v ≠ 0 := by
          intro v hv h0
          have hvS : Fin.init v ∈ S := hv.1
          have hvt : ξ.eval (Fin.init v) = some (v (Fin.last j)) := by
            simpa [E, hI] using hv.2
          have hvrt : v (Fin.last j) ∈ realRoots b (Fin.init v) := by
            rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower, Fin.snoc_init_self]
            exact h0
          exact hnotroot_all (Fin.init v) hvS _ hvt hvrt
        rw [isOrderInvariantOn_iff]
        intro v hv w hw
        rw [(polyOrder_eq_zero_iff b v).mpr (hne v hv),
          (polyOrder_eq_zero_iff b w).mpr (hne w hw)]
  refine ⟨hmem_st, hgeom.1, hgeom.2.1, hgeom.2.2, fun f hf ↦ ?_⟩
  have hford : IsOrderInvariantOn f E := by
    obtain ⟨u, e, hfe⟩ := hB.exists_eq_C_content_mul_unit_mul_prod (Finset.mem_image_of_mem _ hf)
    have hf_eq : f = embedPoly (Nat.le_succ j) ((toUnivPoly j f).content * u) *
        ∏ b ∈ B, b ^ (e (toUnivPoly j b)) := by
      apply (toUnivPoly j).injective
      rw [map_mul, toUnivPoly_embedPoly_succ, map_prod]
      have hprod : ∏ b ∈ B, toUnivPoly j (b ^ e (toUnivPoly j b)) =
          ∏ q ∈ B.image (toUnivPoly j), q ^ e q := by
        rw [Finset.prod_image (fun x _ y _ hxy ↦ (toUnivPoly j).injective hxy)]
        refine Finset.prod_congr rfl fun b _ ↦ by rw [map_pow]
      rw [hprod]
      exact hfe
    rw [isOrderInvariantOn_iff]
    intro v hv w hw
    rw [hf_eq]
    have hmul : ∀ z : Fin (j + 1) → ℝ,
        polyOrder (embedPoly (Nat.le_succ j) ((toUnivPoly j f).content * u) *
          ∏ b ∈ B, b ^ (e (toUnivPoly j b))) z =
        polyOrder ((toUnivPoly j f).content) (Fin.init z) +
          ∑ b ∈ B, e (toUnivPoly j b) • polyOrder b z := by
      intro z
      rw [polyOrder_mul, polyOrder_prod, polyOrder_embedPoly, polyOrder_mul,
        polyOrder_eq_zero_of_isUnit u.isUnit, add_zero, prefixVec_succ_eq_init]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ polyOrder_pow b _ z
    rw [hmul v, hmul w, (isOrderInvariantOn_iff.mp (hcontent f hf)) (Fin.init v) hv.1
      (Fin.init w) hw.1]
    congr 1
    refine Finset.sum_congr rfl fun b hb ↦ by
      rw [(isOrderInvariantOn_iff.mp (hB_order b hb)) v hv w hw]
  exact ⟨hford, hford.isSignInvariantOn (isCell_iff.mp hgeom.1).isPreconnected⟩

end Papers.arxiv_2512_14269
