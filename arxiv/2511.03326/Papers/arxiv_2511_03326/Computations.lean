module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Module.PID
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2511_03326.Homology

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.QuotientRing

/-!
# Homology Computation Algorithm and Triangle Boundary (`arXiv:2511.03326`, Section 6.1)

Formalization of the finite-complex homology computation algorithm and the triangle-boundary worked
example in Section 6 (*Computation of Homology Group of Simplicial Complex*,
`5HomologyGroups.tex`, lines 1332–1472) of Sanjay Mishra,
*Simplicial Homology Groups* (`arXiv:2511.03326`). For the square boundary and triangulated
square computations, see `Papers.arxiv_2511_03326.SquareBoundary` and
`Papers.arxiv_2511_03326.TriangulatedSquare`.

## Main declarations

- **General finite-complex algorithm**:
  - `Papers.arxiv_2511_03326.algorithm_finite_cells`,
    `Papers.arxiv_2511_03326.algorithmChainBasis`,
    `Papers.arxiv_2511_03326.algorithm_boundaryMatrix_eq`,
    `Papers.arxiv_2511_03326.algorithm_mem_cycles_iff_mulVec_eq_zero`,
    `Papers.arxiv_2511_03326.algorithm_homology_finite`,
    `Papers.arxiv_2511_03326.algorithm_homology_decomposition`,
    `Papers.arxiv_2511_03326.algorithmHomologyOrderInvariant`.
- **Boundary of triangle**:
  - `Papers.arxiv_2511_03326.triBdryOrient0`,
    `Papers.arxiv_2511_03326.triangleBoundaryChain2_subsingleton`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_e01`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_e12`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_e20`,
    `Papers.arxiv_2511_03326.triangleBoundaryMatrix1`,
    `Papers.arxiv_2511_03326.triangleBoundary_d1_matrix_eq`,
    `Papers.arxiv_2511_03326.orientedBoundaryMatrix_triBdry_eq`,
    `Papers.arxiv_2511_03326.triangleBoundary_cycles1_iff`,
    `Papers.arxiv_2511_03326.triangleBoundaryCycles1EquivInt`,
    `Papers.arxiv_2511_03326.triangleBoundary_boundaries1_eq_bot`,
    `Papers.arxiv_2511_03326.triangleBoundaryHomology1EquivInt`,
    `Papers.arxiv_2511_03326.triangleBoundaryHomology0EquivInt`,
    `Papers.arxiv_2511_03326.triangleBoundary_homology_ge_two_subsingleton`.

## Source correspondence

- `5HomologyGroups.tex`
  (Section 6, *Computation of Homology Group of Simplicial Complex*, lines 1332–1472):
  - Algorithm 2 (lines 1334–1373): `algorithm_finite_cells`, `algorithmChainBasis`,
    `algorithm_boundaryMatrix_eq`, `algorithm_mem_cycles_iff_mulVec_eq_zero`,
    `algorithm_homology_finite`, `algorithm_homology_decomposition`,
    `algorithmHomologyOrderInvariant`.
  - Example 6.1 (*Homology Group of Boundary of Triangle*, lines 1377–1472): `triBdryOrient0`,
    `triangleBoundaryChain2_subsingleton`, `triangleBoundary_d1_e01`–`triangleBoundary_d1_e20`,
    `triangleBoundaryMatrix1`, `triangleBoundary_d1_matrix_eq`,
    `orientedBoundaryMatrix_triBdry_eq`, `triangleBoundary_cycles1_iff`,
    `triangleBoundaryCycles1EquivInt`, `triangleBoundary_boundaries1_eq_bot`,
    `triangleBoundaryHomology1EquivInt`, `triangleBoundaryHomology0EquivInt`,
    `triangleBoundary_homology_ge_two_subsingleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

/-! ### Private helpers -/

private lemma orientedSimplex_zero_eq_of_face {ι : Type*}
    {K : AbstractSimplicialComplex ι} {σ τ : K.OrientedSimplex 0}
    (hface : σ.face = τ.face) : σ = τ := by
  obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
  exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω')

private lemma elem_zero_of_face {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : t ≠ s) :
    elementaryChain σ τ = 0 :=
  elementaryChain_apply_of_ne_face fun h ↦
    hne (ht.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans hs))

private lemma cell_ne {ι : Type*} {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} {s t : Finset ι}
    (hs : σ.face.1.1 = s) (ht : τ.face.1.1 = t) (hne : s ≠ t) : σ.face ≠ τ.face :=
  fun h ↦ hne (hs.symm.trans ((congrArg (fun c ↦ c.1.1) h).trans ht))

private lemma boundary_edge_ofTuple {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {a b : ι}
    (inj : Function.Injective ![a, b]) (hm : Finset.univ.image ![a, b] ∈ K)
    {va vb : K.OrientedSimplex 0} (hva : va.face.1.1 = {a}) (hvb : vb.face.1.1 = {b}) :
    orientedBoundary K 0 (elementaryChain (OrientedSimplex.ofTuple K ![a, b] inj hm)) =
      elementaryChain vb - elementaryChain va := by
  have hmem : ∀ x : ι, Finset.univ.image (fun _ : Fin 1 ↦ x) ∈ K := fun x ↦ by
    have hs : Finset.univ.image (fun _ : Fin 1 ↦ x) = {x} := by ext y; simp
    rw [hs]; exact K.singleton_mem x
  rw [orientedBoundary_elementaryChain_zero_succ K ![a, b] inj hm (hmem b) (hmem a)]
  congr 1
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hvb]; ext y; simp [Matrix.cons_val_one, Matrix.cons_val_fin_one]))))
  · exact congrArg elementaryChain (orientedSimplex_zero_eq_of_face (RealizationCell.ext
      ((OrientedSimplex.ofTuple_face K _ _ _).trans
        (by rw [hva]; ext y; simp [Matrix.cons_val_zero]))))

/-! ### 1. General finite-complex homology algorithm -/

section GeneralAlgorithm

open scoped DirectSum

universe u

/-- Step 1 of the algorithm: on a finite simplicial complex `K` (`K.faces.Finite`), both the cell
set `K.RealizationCell p` and the oriented `p`-simplex set `K.OrientedSimplex p` are finite in
every degree `p`. -/
theorem algorithm_finite_cells {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) :
    Finite (K.RealizationCell p) ∧ Finite (K.OrientedSimplex p) :=
  ⟨finite_realizationCell_of_finite_faces hK p, OrientedSimplex.finite_of_finite_faces hK p⟩

/-- Step 2 of the algorithm: every orientation choice `ω : K.OrientationChoice p` provides a
`ℤ`-basis of `K.OrientedChain p` and a linear equivalence with finitely supported integer
functions on `K.RealizationCell p`. -/
@[nolint defsWithUnderscore]
noncomputable def algorithmChainBasis {ι : Type u} (K : AbstractSimplicialComplex ι) (p : ℕ)
    (ω : K.OrientationChoice p) :
    Module.Basis (K.RealizationCell p) ℤ (K.OrientedChain p) ×
      (K.OrientedChain p ≃ₗ[ℤ] (K.RealizationCell p →₀ ℤ)) :=
  (orientedChainBasis ω, orientedChainEquivFinsupp ω)

/-- Step 3 of the algorithm: relative to orientation choices `ω₁` and `ω₀`, the boundary
linear map `∂_{p+1}` has matrix `orientedBoundaryMatrix ω₁ ω₀` with all entries in
`{-1, 0, 1}`. -/
theorem algorithm_boundaryMatrix_eq {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    [Finite (K.RealizationCell p)] [Fintype (K.RealizationCell (p + 1))]
    [DecidableEq (K.RealizationCell (p + 1))] :
    LinearMap.toMatrix (orientedChainBasis ω₁) (orientedChainBasis ω₀)
        (orientedBoundaryLinearMap K p) = orientedBoundaryMatrix ω₁ ω₀ ∧
      ∀ d c, orientedBoundaryMatrix ω₁ ω₀ d c = 1 ∨
        orientedBoundaryMatrix ω₁ ω₀ d c = -1 ∨ orientedBoundaryMatrix ω₁ ω₀ d c = 0 :=
  ⟨orientedBoundaryMatrix_eq_toMatrix ω₁ ω₀, orientedBoundaryMatrix_entry_mem ω₁ ω₀⟩

/-- Step 4 of the algorithm: a `(p + 1)`-chain `z` is a cycle (`z ∈ Z_{p+1}(K)`) if and only if
its coordinate vector lies in the kernel of `orientedBoundaryMatrix ω₁ ω₀`. -/
theorem algorithm_mem_cycles_iff_mulVec_eq_zero {ι : Type u} {K : AbstractSimplicialComplex ι}
    {p : ℕ} (ω₁ : K.OrientationChoice (p + 1)) (ω₀ : K.OrientationChoice p)
    [Fintype (K.RealizationCell (p + 1))] (z : K.OrientedChain (p + 1)) :
    z ∈ K.orientedCycles (p + 1) ↔
      (orientedBoundaryMatrix ω₁ ω₀).mulVec (fun c ↦ orientedChainEquivFinsupp ω₁ z c) = 0 := by
  rw [mem_orientedCycles_succ_iff, orientedBoundaryMatrix_mulVec]
  constructor
  · intro hz; ext d; rw [hz, map_zero]; rfl
  · intro hvec
    apply (orientedChainEquivFinsupp ω₀).injective
    ext d
    exact (congrFun hvec d).trans (by rw [map_zero]; rfl)

/-- Step 5 finiteness: on a finite simplicial complex `K`, every oriented homology group
`K.OrientedHomology p` is a finitely generated `ℤ`-module (`AddCommGroup`). -/
theorem algorithm_homology_finite {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) : Module.Finite ℤ (K.OrientedHomology p) := by
  have : Finite (K.RealizationCell p) := finite_realizationCell_of_finite_faces hK p
  let ω : K.OrientationChoice p := Classical.choice (nonempty_orientationChoice K p)
  have : Module.Finite ℤ (K.OrientedChain p) := Module.Finite.of_basis (orientedChainBasis ω)
  have : IsNoetherian ℤ (K.OrientedChain p) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ (K.OrientedChain p)
  have hcyc : Module.Finite ℤ (K.orientedCycles p).toIntSubmodule :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact Module.Finite.of_surjective (hM := hcyc)
    (orientedHomologyClassHom K p).toIntLinearMap (K.orientedHomologyClass_surjective p)

private def directSumAddEquivPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] :
    (⨁ i : ι, M i) ≃+ (∀ i : ι, M i) :=
  let ev (i : ι) : (⨁ j : ι, M j) →+ M i :=
    { toFun := fun x ↦ x i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  { toFun := fun x i ↦ x i
    invFun := fun f ↦ ∑ i : ι, DirectSum.of M i (f i)
    left_inv := fun x ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i m =>
        dsimp only
        rw [Finset.sum_eq_single i]
        · exact DirectSum.ext_iff.mpr fun j ↦ by
            by_cases hij : j = i
            · subst hij; simp [DirectSum.of_eq_same]
            · simp [DirectSum.of_eq_of_ne _ _ _ hij]
        · intro j _ hji
          rw [DirectSum.of_eq_of_ne _ _ _ hji, map_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | add x y hx hy =>
        dsimp only at hx hy ⊢
        simp only [DirectSum.add_apply, map_add, Finset.sum_add_distrib]
        rw [hx, hy]
    right_inv := fun f ↦ funext fun i ↦ by
      dsimp only
      change ev i (∑ j : ι, DirectSum.of M j (f j)) = f i
      rw [map_sum, Finset.sum_eq_single i]
      · dsimp only [ev]; exact DirectSum.of_eq_same i (f i)
      · intro j _ hji
        dsimp only [ev]; exact DirectSum.of_eq_of_ne j i (f j) hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    map_add' := fun _ _ ↦ rfl }

private lemma zmodFinsetProdAddEquiv {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    Nonempty (ZMod (∏ i ∈ s, f i) ≃+ (∀ i : s, ZMod (f i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨{ toFun := fun _ i ↦ False.elim (Finset.notMem_empty i.1 i.2)
             invFun := fun _ ↦ 0
             left_inv := fun _ ↦ Subsingleton.elim _ _
             right_inv := fun g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
             map_add' := fun _ _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2) }⟩
  | insert a s ha ih =>
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij ↦
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨es⟩ := ih hcop_s
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hcrt := (ZMod.chineseRemainder hcop_a).toAddEquiv.trans
      (AddEquiv.prodCongr (AddEquiv.refl (ZMod (f a))) es)
    rw [Finset.prod_insert ha]
    refine ⟨hcrt.trans ?_⟩
    refine
      { toFun := fun p i ↦
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun g ↦
          (g ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun p ↦ Prod.ext (by simp) (funext fun i ↦ by
          have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
          simp [hne])
        right_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ by
          dsimp only
          by_cases h : x = a
          · subst h; simp
          · simp [h]
        map_add' := fun p q ↦ funext fun ⟨x, hx⟩ ↦ by
          dsimp only
          by_cases h : x = a
          · subst h; simp
          · simp [h] }

private def zmodPiCongr {α β : Type*} (e : α ≃ β) (f : α → ℕ) (g : β → ℕ)
    (h : ∀ a, f a = g (e a)) : (∀ a, ZMod (f a)) ≃+ (∀ b, ZMod (g b)) :=
  let h' : ∀ b, f (e.symm b) = g b :=
    fun b ↦ (h (e.symm b)).trans (congrArg g (e.apply_symm_apply b))
  have h_add : ∀ {m n : ℕ} (hm : m = n) (x y : ZMod m),
      hm ▸ (x + y) = (hm ▸ x) + (hm ▸ y) := fun hm x y ↦ by cases hm; rfl
  { toFun := fun u b ↦ (h' b) ▸ u (e.symm b)
    invFun := fun v a ↦ (h a).symm ▸ v (e a)
    left_inv := fun u ↦ funext fun a ↦ by
      apply eq_of_heq
      refine (eqRec_heq _ _).trans ((eqRec_heq _ _).trans ?_)
      rw [e.symm_apply_apply a]
    right_inv := fun v ↦ funext fun b ↦ by
      apply eq_of_heq
      refine (eqRec_heq _ _).trans ((eqRec_heq _ _).trans ?_)
      rw [e.apply_symm_apply b]
    map_add' := fun u₁ u₂ ↦ funext fun b ↦ h_add (h' b) _ _ }

private lemma invariant_factors_of_prime_powers
    {κ : Type} [Finite κ] (q : κ → ℤ) (hq : ∀ i, Irreducible (q i)) (e : κ → ℕ) :
    ∃ (t : ℕ) (d : Fin t → ℕ),
      (∀ i, 1 < d i) ∧
      (∀ i j : Fin t, i ≤ j → d i ∣ d j) ∧
      Nonempty ((⨁ i : κ, ℤ ⧸ Ideal.span {q i ^ e i}) ≃ₗ[ℤ]
        (⨁ i : Fin t, ℤ ⧸ Ideal.span {(d i : ℤ)})) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let κ' := {i : κ // 0 < e i}
  let p : κ' → ℕ := fun i ↦ (q i.1).natAbs
  let e' : κ' → ℕ := fun i ↦ e i.1
  have hp : ∀ i : κ', Nat.Prime (p i) := fun i ↦
    Int.prime_iff_natAbs_prime.mp (irreducible_iff_prime.mp (hq i.1))
  have hspan : ∀ i : κ',
      Ideal.span {q i.1 ^ e i.1} = Ideal.span {((p i ^ e' i : ℕ) : ℤ)} := fun i ↦ by
    rw [Ideal.span_singleton_eq_span_singleton, Nat.cast_pow]
    exact associated_of_dvd_dvd
      (pow_dvd_pow_of_dvd (Int.dvd_natAbs.mpr dvd_rfl) (e i.1))
      (pow_dvd_pow_of_dvd (Int.natAbs_dvd.mpr dvd_rfl) (e i.1))
  let eq_κ : (⨁ i : κ, ℤ ⧸ Ideal.span {q i ^ e i}) ≃+
      (∀ i : κ', ZMod (p i ^ e' i)) :=
    let e1 := directSumAddEquivPi (fun i : κ ↦ ℤ ⧸ Ideal.span {q i ^ e i})
    let e2 : (∀ i : κ, ℤ ⧸ Ideal.span {q i ^ e i}) ≃+
        (∀ i : κ', ℤ ⧸ Ideal.span {q i.1 ^ e i.1}) :=
      { toFun := fun g i ↦ g i.1
        invFun := fun g i ↦ if h : 0 < e i then g ⟨i, h⟩ else 0
        left_inv := fun g ↦ funext fun i ↦ by
          dsimp only
          by_cases h : 0 < e i
          · simp [h]
          · have h0 : e i = 0 := Nat.eq_zero_of_not_pos h
            have hsub : Subsingleton (ℤ ⧸ Ideal.span {q i ^ e i}) :=
              Ideal.Quotient.subsingleton_iff.mpr (by simp [h0, Ideal.span_singleton_one])
            exact @Subsingleton.elim _ hsub _ _
        right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
        map_add' := fun _ _ ↦ rfl }
    let e3 : (∀ i : κ', ℤ ⧸ Ideal.span {q i.1 ^ e i.1}) ≃+ (∀ i : κ', ZMod (p i ^ e' i)) :=
      AddEquiv.piCongrRight fun i ↦
        (Submodule.quotEquivOfEq _ _ (hspan i)).toAddEquiv.trans
          (Int.quotientSpanNatEquivZMod (p i ^ e' i)).toAddEquiv
    (e1.trans e2).trans e3
  let P : Finset ℕ := Finset.univ.image p
  let κr (r : P) := {i : κ' // p i = r.1}
  let n : P → ℕ := fun r ↦ Fintype.card (κr r)
  let eqv (r : P) : κr r ≃ Fin (n r) := Fintype.equivFin (κr r)
  let f (r : P) : Fin (n r) → ℕ := fun k ↦ e' ((eqv r).symm k).1
  let σ (r : P) : Equiv.Perm (Fin (n r)) := Tuple.sort (f r)
  let sortEqv (r : P) : Fin (n r) ≃ κr r := (σ r).trans (eqv r).symm
  let a (r : P) (k : Fin (n r)) : ℕ := e' (sortEqv r k).1
  have ha_mono : ∀ r, Monotone (a r) := fun r ↦ Tuple.monotone_sort (f r)
  have ha_pos : ∀ r k, 0 < a r k := fun r k ↦ (sortEqv r k).1.2
  let t : ℕ := (Finset.univ : Finset P).sup n
  let exp : P → Fin t → ℕ := fun r j ↦
    if h : t - n r ≤ j.1 then
      a r ⟨j.1 - (t - n r), by
        have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
        omega⟩
    else 0
  let d : Fin t → ℕ := fun j ↦ ∏ r : P, r.1 ^ exp r j
  have hd_prime : ∀ r : P, Nat.Prime r.1 := fun r ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp r.2
    exact hi ▸ hp i
  have hd_one : ∀ j : Fin t, 1 < d j := fun j ↦ by
    have htpos : 0 < t := lt_of_le_of_lt (Nat.zero_le _) j.2
    have hPne : (Finset.univ : Finset P).Nonempty := by
      by_contra hPe
      rw [Finset.not_nonempty_iff_eq_empty] at hPe
      have ht0 : t = 0 := by simp [t, hPe]
      omega
    obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset P) hPne n
    have hle0 : t - n r₀ ≤ j.1 := by rw [← hr₀]; omega
    have hexp_pos : 0 < exp r₀ j := by
      dsimp only [exp]
      rw [dite_eq_left_of_eq_true (eq_true hle0)]
      exact ha_pos r₀ _
    have hpow_gt : 1 < r₀.1 ^ exp r₀ j :=
      one_lt_pow₀ (hd_prime r₀).one_lt hexp_pos.ne'
    have hd_pos : 0 < d j := Finset.prod_pos fun r _ ↦
      pow_pos (hd_prime r).pos _
    have hdvd : r₀.1 ^ exp r₀ j ∣ d j := Finset.dvd_prod_of_mem _ (Finset.mem_univ r₀)
    exact lt_of_lt_of_le hpow_gt (Nat.le_of_dvd hd_pos hdvd)
  have hd_dvd : ∀ j₁ j₂ : Fin t, j₁ ≤ j₂ → d j₁ ∣ d j₂ := fun j₁ j₂ hj ↦ by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ Nat.pow_dvd_pow r.1 ?_
    by_cases h1 : t - n r ≤ j₁.1
    · have h2 : t - n r ≤ j₂.1 := le_trans h1 hj
      dsimp only [exp]
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      exact ha_mono r (Nat.sub_le_sub_right hj _)
    · dsimp only [exp]
      rw [dite_eq_right_of_eq_false (eq_false h1)]
      exact Nat.zero_le _
  let φ1 : κ' ≃ Σ r : P, κr r :=
    { toFun := fun i ↦ ⟨⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩, ⟨i, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨r, ⟨i, hi⟩⟩ ↦ by
        rcases r with ⟨rval, hr⟩
        dsimp only at hi
        subst hi; rfl }
  let φ2 : (Σ r : P, κr r) ≃ Σ r : P, Fin (n r) :=
    Equiv.sigmaCongrRight fun r ↦ (sortEqv r).symm
  let φ3 : (Σ r : P, Fin (n r)) ≃ {x : Fin t × P // t - n x.2 ≤ x.1.1} :=
    { toFun := fun ⟨r, k⟩ ↦
        ⟨(⟨t - n r + k.1, by
            have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
            omega⟩, r), by
          have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
          dsimp only; omega⟩
      invFun := fun ⟨(j, r), h⟩ ↦
        ⟨r, ⟨j.1 - (t - n r), by
          have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
          dsimp only at h
          omega⟩⟩
      left_inv := fun ⟨r, k⟩ ↦ by
        have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
      right_inv := fun ⟨(j, r), h⟩ ↦ by
        have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
        exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only at h ⊢; omega)) rfl) }
  let φ : κ' ≃ {x : Fin t × P // t - n x.2 ≤ x.1.1} := (φ1.trans φ2).trans φ3
  have hφ_eq : ∀ i : κ', p i ^ e' i = (φ i).1.2.1 ^ exp (φ i).1.2 (φ i).1.1 := fun i ↦ by
    let r : P := ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
    let k : Fin (n r) := (sortEqv r).symm ⟨i, rfl⟩
    have hsub : t - n r ≤ (φ i).1.1.1 := (φ i).2
    have hk_eq : ⟨(φ i).1.1.1 - (t - n r), by
        have hle : n r ≤ t := Finset.le_sup (Finset.mem_univ r)
        omega⟩ = k := Fin.ext (by simp [φ, φ1, φ2, φ3, r, k])
    have hexp_eq : exp (φ i).1.2 (φ i).1.1 = a r k := by
      change exp r (φ i).1.1 = a r k
      dsimp only [exp]
      rw [dite_eq_left_of_eq_true (eq_true hsub), hk_eq]
    have ha_eq : a r k = e' i := by
      simp only [a, k, (sortEqv r).apply_symm_apply]
    rw [hexp_eq, ha_eq]; rfl
  let eq_sub : (∀ i : κ', ZMod (p i ^ e' i)) ≃+
      (∀ x : {x : Fin t × P // t - n x.2 ≤ x.1.1}, ZMod (x.1.2.1 ^ exp x.1.2 x.1.1)) :=
    zmodPiCongr φ (fun i ↦ p i ^ e' i) (fun x ↦ x.1.2.1 ^ exp x.1.2 x.1.1) hφ_eq
  let eq_full : (∀ x : {x : Fin t × P // t - n x.2 ≤ x.1.1},
        ZMod (x.1.2.1 ^ exp x.1.2 x.1.1)) ≃+
      (∀ x : Fin t × P, ZMod (x.2.1 ^ exp x.2 x.1)) :=
    { toFun := fun g x ↦ if h : t - n x.2 ≤ x.1.1 then g ⟨x, h⟩ else 0
      invFun := fun g x ↦ g x.1
      left_inv := fun g ↦ funext fun x ↦ by simp [x.2]
      right_inv := fun g ↦ funext fun x ↦ by
        dsimp only
        by_cases h : t - n x.2 ≤ x.1.1
        · simp [h]
        · have hexp0 : exp x.2 x.1 = 0 := by
            dsimp only [exp]
            rw [dite_eq_right_of_eq_false (eq_false h)]
          have hpow1 : x.2.1 ^ exp x.2 x.1 = 1 := by simp [hexp0]
          have hsub : Subsingleton (ZMod (x.2.1 ^ exp x.2 x.1)) := by
            rw [hpow1]; infer_instance
          rw [dite_eq_right_of_eq_false (eq_false h)]
          exact @Subsingleton.elim _ hsub _ _
      map_add' := fun g₁ g₂ ↦ funext fun x ↦ by
        simp only [Pi.add_apply]
        by_cases h : t - n x.2 ≤ x.1.1
        · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
            dite_eq_left_of_eq_true (eq_true h)]
        · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
            dite_eq_right_of_eq_false (eq_false h), add_zero] }
  let eq_curry : (∀ x : Fin t × P, ZMod (x.2.1 ^ exp x.2 x.1)) ≃+
      (∀ j : Fin t, ∀ r : P, ZMod (r.1 ^ exp r j)) :=
    { toFun := fun g j r ↦ g (j, r)
      invFun := fun g x ↦ g x.1 x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have eq_crt : ∀ j : Fin t,
      Nonempty ((∀ r : P, ZMod (r.1 ^ exp r j)) ≃+ ZMod (d j)) := fun j ↦ by
    have hcop : ∀ r₁ ∈ (Finset.univ : Finset P), ∀ r₂ ∈ (Finset.univ : Finset P),
        r₁ ≠ r₂ → Nat.Coprime (r₁.1 ^ exp r₁ j) (r₂.1 ^ exp r₂ j) := fun r₁ _ r₂ _ hne ↦ by
      have hne' : r₁.1 ≠ r₂.1 := fun h ↦ hne (Subtype.ext h)
      exact ((Nat.coprime_primes (hd_prime r₁) (hd_prime r₂)).mpr hne').pow _ _
    obtain ⟨ecrt⟩ := zmodFinsetProdAddEquiv (Finset.univ : Finset P) (fun r ↦ r.1 ^ exp r j) hcop
    let eFin : P ≃ (Finset.univ : Finset P) :=
      { toFun := fun r ↦ ⟨r, Finset.mem_univ r⟩
        invFun := fun r ↦ r.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eSet : (∀ r : P, ZMod (r.1 ^ exp r j)) ≃+
        (∀ r : (Finset.univ : Finset P), ZMod (r.1.1 ^ exp r.1 j)) :=
      zmodPiCongr eFin (fun r ↦ r.1 ^ exp r j) (fun r ↦ r.1.1 ^ exp r.1 j) fun _ ↦ rfl
    exact ⟨eSet.trans ecrt.symm⟩
  let eq_d_pi : (∀ j : Fin t, ∀ r : P, ZMod (r.1 ^ exp r j)) ≃+ (∀ j : Fin t, ZMod (d j)) :=
    AddEquiv.piCongrRight fun j ↦ Classical.choice (eq_crt j)
  let eq_final : (∀ j : Fin t, ZMod (d j)) ≃+ (⨁ j : Fin t, ℤ ⧸ Ideal.span {(d j : ℤ)}) :=
    (AddEquiv.piCongrRight fun j ↦
      (Int.quotientSpanNatEquivZMod (d j)).symm.toAddEquiv).trans
      (directSumAddEquivPi (fun j : Fin t ↦ ℤ ⧸ Ideal.span {(d j : ℤ)})).symm
  let eq_all :=
    ((eq_κ.trans eq_sub).trans eq_full).trans ((eq_curry.trans eq_d_pi).trans eq_final)
  exact ⟨t, d, hd_one, hd_dvd, ⟨eq_all.toIntLinearEquiv⟩⟩

/-- Step 5 direct-sum classification: on a finite simplicial complex `K`, `K.OrientedHomology p`
decomposes in invariant-factor form into a free `ℤ`-factor `ℤ^{β_p}` (Betti rank) and a finite
direct sum of cyclic torsion factors `ℤ ⧸ (d i)ℤ` (`ZMod (d i)`) with `1 < d i` and
`d 0 ∣ d 1 ∣ ⋯ ∣ d (t - 1)`. -/
theorem algorithm_homology_decomposition {ι : Type u} {K : AbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (p : ℕ) :
    ∃ (β t : ℕ) (d : Fin t → ℕ),
      (∀ i, 1 < d i) ∧
      (∀ i j : Fin t, i ≤ j → d i ∣ d j) ∧
      Nonempty (K.OrientedHomology p ≃ₗ[ℤ]
        (Fin β →₀ ℤ) × (⨁ i : Fin t, ℤ ⧸ Ideal.span {(d i : ℤ)})) ∧
      Nonempty (K.OrientedHomology p ≃+ (Fin β → ℤ) × (∀ i : Fin t, ZMod (d i))) := by
  have hfin : Module.Finite ℤ (K.OrientedHomology p) := algorithm_homology_finite hK p
  obtain ⟨β, κ, _, q, hq, e, ⟨e₀⟩⟩ :=
    Module.equiv_free_prod_directSum ℤ (K.OrientedHomology p) (h' := hfin)
  obtain ⟨t, d, hd1, hd_dvd, ⟨etors⟩⟩ := invariant_factors_of_prime_powers q hq e
  let e_lin : K.OrientedHomology p ≃ₗ[ℤ]
      (Fin β →₀ ℤ) × (⨁ i : Fin t, ℤ ⧸ Ideal.span {(d i : ℤ)}) :=
    e₀.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) etors)
  let e_add : K.OrientedHomology p ≃+ (Fin β → ℤ) × (∀ i : Fin t, ZMod (d i)) :=
    e_lin.toAddEquiv.trans (AddEquiv.prodCongr
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin β)).toAddEquiv
      ((directSumAddEquivPi _).trans
        (AddEquiv.piCongrRight fun i ↦ (Int.quotientSpanNatEquivZMod (d i)).toAddEquiv)))
  exact ⟨β, t, d, hd1, hd_dvd, ⟨e_lin⟩, ⟨e_add⟩⟩

/-- Step 5 and topological invariance: `K.OrientedHomology p` matches ordered simplicial homology
for every linear order on `ι` and is invariant across choices of vertex ordering. -/
@[nolint defsWithUnderscore]
noncomputable def algorithmHomologyOrderInvariant {ι : Type u}
    (h₁ h₂ : LinearOrder ι) (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (@AbstractSimplicialComplex.SimplicialHomology ι h₁ K ℤ inferInstance p ≃+
        K.OrientedHomology p) ×
      (@AbstractSimplicialComplex.SimplicialHomology ι h₁ K ℤ inferInstance p ≃+
        @AbstractSimplicialComplex.SimplicialHomology ι h₂ K ℤ inferInstance p) :=
  ((@orientedHomologyEquivOrdered ι h₁ K p).symm,
    simplicialHomologyEquivOfLinearOrder h₁ h₂ K p)

end GeneralAlgorithm

/-! ### 2. Boundary of a triangle -/

section TriangleBoundaryExample

/-- Orientation choice on `0`-cells of `triangleBoundaryComplex` selecting `triBdryV0`,
`triBdryV1`, and `triBdryV2`. -/
@[nolint defsWithUnderscore]
noncomputable def triBdryOrient0 : triangleBoundaryComplex.OrientationChoice 0 := fun c ↦ by
  classical
  exact
    if h0 : c = triBdryV0.face then h0 ▸ triBdryV0.orient
    else if h1 : c = triBdryV1.face then h1 ▸ triBdryV1.orient
    else
      have h2 : c = triBdryV2.face := by
        rcases mem_triangleBoundaryComplex_card_one_iff.mp ⟨c.1.2, c.2⟩ with h | h | h
        · exact (h0 (RealizationCell.ext (h.trans triBdryV0_face.symm))).elim
        · exact (h1 (RealizationCell.ext (h.trans triBdryV1_face.symm))).elim
        · exact RealizationCell.ext (h.trans triBdryV2_face.symm)
      h2 ▸ triBdryV2.orient

private lemma triBdryOrient0_simplex_eq {σ : triangleBoundaryComplex.OrientedSimplex 0}
    (h : triBdryOrient0 σ.face = σ.orient) : triBdryOrient0.simplex σ.face = σ := by
  rw [OrientationChoice.simplex_def]; obtain ⟨c, ω⟩ := σ; exact congrArg (OrientedSimplex.mk c) h

private lemma triBdryOrient0_simplex_0 : triBdryOrient0.simplex triBdryV0.face = triBdryV0 :=
  triBdryOrient0_simplex_eq (by classical simp [triBdryOrient0])

private lemma triBdryOrient0_simplex_1 : triBdryOrient0.simplex triBdryV1.face = triBdryV1 :=
  have hne := cell_ne triBdryV1_face triBdryV0_face (by decide)
  triBdryOrient0_simplex_eq (by classical simp [triBdryOrient0, hne])

private lemma triBdryOrient0_simplex_2 : triBdryOrient0.simplex triBdryV2.face = triBdryV2 :=
  have hne0 := cell_ne triBdryV2_face triBdryV0_face (by decide)
  have hne1 := cell_ne triBdryV2_face triBdryV1_face (by decide)
  triBdryOrient0_simplex_eq (by classical simp [triBdryOrient0, hne0, hne1])

/-- `triangleBoundaryComplex` has trivial (`Subsingleton`) `2`-chain group. -/
theorem triangleBoundaryChain2_subsingleton :
    Subsingleton (triangleBoundaryComplex.OrientedChain 2) := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
  exact subsingleton_orientedChain_of_isEmpty triangleBoundaryComplex 2

/-- On `triangleBoundaryComplex`, `∂₁([0, 1]) = [1] - [0]`. -/
theorem triangleBoundary_d1_e01 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE01) =
      elementaryChain triBdryV1 - elementaryChain triBdryV0 := by
  rw [triBdryE01_def]
  exact boundary_edge_ofTuple triangleBoundaryComplex (by decide) _ triBdryV0_face triBdryV1_face

/-- On `triangleBoundaryComplex`, `∂₁([1, 2]) = [2] - [1]`. -/
theorem triangleBoundary_d1_e12 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE12) =
      elementaryChain triBdryV2 - elementaryChain triBdryV1 := by
  rw [triBdryE12_def]
  exact boundary_edge_ofTuple triangleBoundaryComplex (by decide) _ triBdryV1_face triBdryV2_face

/-- On `triangleBoundaryComplex`, `∂₁([2, 0]) = [0] - [2]`. -/
theorem triangleBoundary_d1_e20 :
    orientedBoundary triangleBoundaryComplex 0 (elementaryChain triBdryE20) =
      elementaryChain triBdryV0 - elementaryChain triBdryV2 := by
  rw [triBdryE20_def]
  exact boundary_edge_ofTuple triangleBoundaryComplex (by decide) _ triBdryV2_face triBdryV0_face

/-- The `3 × 3` boundary matrix `[∂₁]` for `triangleBoundaryComplex` relative to
`([0, 1], [1, 2], [2, 0])` and `([0], [1], [2])`. -/
@[nolint defsWithUnderscore]
def triangleBoundaryMatrix1 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![ ![-1, 0, 1], ![1, -1, 0], ![0, 1, -1] ]

/-- `triangleBoundaryMatrix1` computes `∂₁` under `triangleBoundaryChain1Equiv` and
`triangleBoundaryChain0Equiv`. -/
theorem triangleBoundary_d1_matrix_eq (v : Fin 3 → ℤ) :
    triangleBoundaryChain0Equiv
        (orientedBoundary triangleBoundaryComplex 0 (triangleBoundaryChain1Equiv.symm v)) =
      triangleBoundaryMatrix1.mulVec v := by
  have hexp : orientedBoundary triangleBoundaryComplex 0 (triangleBoundaryChain1Equiv.symm v) =
      (v 2 - v 0) • elementaryChain triBdryV0 + (v 0 - v 1) • elementaryChain triBdryV1 +
        (v 1 - v 2) • elementaryChain triBdryV2 := by
    rw [triangleBoundaryChain1Equiv_symm_apply, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      triangleBoundary_d1_e01, triangleBoundary_d1_e12, triangleBoundary_d1_e20]
    simp only [smul_sub, sub_smul]; abel
  have h01 := triBdryV0_face; have h1 := triBdryV1_face; have h2 := triBdryV2_face
  rw [hexp]
  ext i
  fin_cases i <;>
    simp [triangleBoundaryChain0Equiv_apply, triangleBoundaryMatrix1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, elem_zero_of_face h01 h1 (by decide),
      elem_zero_of_face h01 h2 (by decide), elem_zero_of_face h1 h01 (by decide),
      elem_zero_of_face h1 h2 (by decide), elem_zero_of_face h2 h01 (by decide),
      elem_zero_of_face h2 h1 (by decide)] <;> ring

/-- Entrywise comparison between `orientedBoundaryMatrix triBdryOrient1 triBdryOrient0` and
`triangleBoundaryMatrix1`. -/
theorem orientedBoundaryMatrix_triBdry_eq (i j : Fin 3) :
    let vCell : Fin 3 → triangleBoundaryComplex.RealizationCell 0 :=
      ![triBdryV0.face, triBdryV1.face, triBdryV2.face]
    let eCell : Fin 3 → triangleBoundaryComplex.RealizationCell 1 :=
      ![triBdryE01.face, triBdryE12.face, triBdryE20.face]
    orientedBoundaryMatrix triBdryOrient1 triBdryOrient0 (vCell i) (eCell j) =
      triangleBoundaryMatrix1 i j := by
  intro vCell eCell
  rw [orientedBoundaryMatrix_apply]
  have h01 := triBdryV0_face; have h1 := triBdryV1_face; have h2 := triBdryV2_face
  fin_cases j
  · change (orientedBoundary triangleBoundaryComplex 0
        (elementaryChain (triBdryOrient1.simplex triBdryE01.face)))
        (triBdryOrient0.simplex (vCell i)) = _
    rw [triBdryOrient1_simplex_01, triangleBoundary_d1_e01]
    fin_cases i <;> simp [vCell, triBdryOrient0_simplex_0, triBdryOrient0_simplex_1,
      triBdryOrient0_simplex_2, triangleBoundaryMatrix1,
      elem_zero_of_face h1 h01 (by decide), elem_zero_of_face h01 h1 (by decide),
      elem_zero_of_face h1 h2 (by decide), elem_zero_of_face h01 h2 (by decide)]
  · change (orientedBoundary triangleBoundaryComplex 0
        (elementaryChain (triBdryOrient1.simplex triBdryE12.face)))
        (triBdryOrient0.simplex (vCell i)) = _
    rw [triBdryOrient1_simplex_12, triangleBoundary_d1_e12]
    fin_cases i <;> simp [vCell, triBdryOrient0_simplex_0, triBdryOrient0_simplex_1,
      triBdryOrient0_simplex_2, triangleBoundaryMatrix1,
      elem_zero_of_face h2 h01 (by decide), elem_zero_of_face h1 h01 (by decide),
      elem_zero_of_face h2 h1 (by decide), elem_zero_of_face h1 h2 (by decide)]
  · change (orientedBoundary triangleBoundaryComplex 0
        (elementaryChain (triBdryOrient1.simplex triBdryE20.face)))
        (triBdryOrient0.simplex (vCell i)) = _
    rw [triBdryOrient1_simplex_20, triangleBoundary_d1_e20]
    fin_cases i <;> simp [vCell, triBdryOrient0_simplex_0, triBdryOrient0_simplex_1,
      triBdryOrient0_simplex_2, triangleBoundaryMatrix1,
      elem_zero_of_face h01 h1 (by decide), elem_zero_of_face h2 h1 (by decide),
      elem_zero_of_face h01 h2 (by decide), elem_zero_of_face h2 h01 (by decide)]

/-- `1`-cycles on `triangleBoundaryComplex` are precisely integer multiples of
`[0, 1] + [1, 2] + [2, 0]`. -/
theorem triangleBoundary_cycles1_iff (z : triangleBoundaryComplex.OrientedChain 1) :
    z ∈ triangleBoundaryComplex.orientedCycles 1 ↔
      ∃ x : ℤ, z = x • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
        elementaryChain triBdryE20) := by
  rw [mem_orientedCycles_succ_iff]
  constructor
  · intro hz
    let v := triangleBoundaryChain1Equiv z
    have hmul : triangleBoundaryMatrix1.mulVec v = 0 := by
      rw [← triangleBoundary_d1_matrix_eq v,
        show triangleBoundaryChain1Equiv.symm v = z from
          triangleBoundaryChain1Equiv.symm_apply_apply z,
        hz, map_zero]
    have hx1 : v 2 - v 0 = 0 := by
      have h := congrFun hmul 0
      simp [triangleBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      omega
    have hx2 : v 0 - v 1 = 0 := by
      have h := congrFun hmul 1
      simp [triangleBoundaryMatrix1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
      omega
    refine ⟨v 0, ?_⟩
    have hv1 : v 1 = v 0 := (sub_eq_zero.mp hx2).symm
    have hv2 : v 2 = v 0 := sub_eq_zero.mp hx1
    calc
      z = triangleBoundaryChain1Equiv.symm v :=
          (triangleBoundaryChain1Equiv.symm_apply_apply z).symm
      _ = v 0 • elementaryChain triBdryE01 + v 1 • elementaryChain triBdryE12 +
            v 2 • elementaryChain triBdryE20 := triangleBoundaryChain1Equiv_symm_apply v
      _ = v 0 • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
            elementaryChain triBdryE20) := by rw [hv1, hv2, smul_add, smul_add]
  · rintro ⟨x, rfl⟩
    rw [map_zsmul, map_add, map_add, triangleBoundary_d1_e01, triangleBoundary_d1_e12,
      triangleBoundary_d1_e20]
    simp only [sub_eq_add_neg, smul_add, smul_neg]
    abel

/-- `triangleBoundaryComplex.orientedCycles 1` is isomorphic to `ℤ`. -/
@[nolint defsWithUnderscore]
noncomputable def triangleBoundaryCycles1EquivInt :
    triangleBoundaryComplex.orientedCycles 1 ≃+ ℤ :=
  { toFun := fun z ↦ z.1 triBdryE01
    invFun := fun x ↦ ⟨x • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
        elementaryChain triBdryE20),
      (triangleBoundary_cycles1_iff _).mpr ⟨x, rfl⟩⟩
    left_inv := fun z ↦ by
      obtain ⟨x, hx⟩ := (triangleBoundary_cycles1_iff z.1).mp z.2
      refine Subtype.ext ?_
      change (z.1 triBdryE01) • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
        elementaryChain triBdryE20) = z.1
      have hev : z.1 triBdryE01 = x := by
        rw [hx, OrientedChain.zsmul_apply, OrientedChain.add_apply, OrientedChain.add_apply,
          elementaryChain_apply_self, elem_zero_of_face triBdryE12_face triBdryE01_face (by decide),
          elem_zero_of_face triBdryE20_face triBdryE01_face (by decide),
          add_zero, add_zero, smul_eq_mul, mul_one]
      rw [hev, ← hx]
    right_inv := fun x ↦ by
      change (x • (elementaryChain triBdryE01 + elementaryChain triBdryE12 +
          elementaryChain triBdryE20)) triBdryE01 = x
      rw [OrientedChain.zsmul_apply, OrientedChain.add_apply, OrientedChain.add_apply,
        elementaryChain_apply_self, elem_zero_of_face triBdryE12_face triBdryE01_face (by decide),
        elem_zero_of_face triBdryE20_face triBdryE01_face (by decide),
        add_zero, add_zero, smul_eq_mul, mul_one]
    map_add' := fun _ _ ↦ rfl }

/-- On `triangleBoundaryComplex`, `B_1 = ⊥`. -/
theorem triangleBoundary_boundaries1_eq_bot :
    triangleBoundaryComplex.orientedBoundaries 1 = ⊥ := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
  exact orientedBoundaries_eq_bot_of_isEmpty triangleBoundaryComplex 1

/-- On `triangleBoundaryComplex`, `H_1(K) ≃+ ℤ` computed directly from `ker ∂₁ / im ∂₂`. -/
@[nolint defsWithUnderscore]
noncomputable def triangleBoundaryHomology1EquivInt :
    triangleBoundaryComplex.OrientedHomology 1 ≃+ ℤ := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell 2) :=
    isEmpty_realizationCell_triangleBoundaryComplex (le_refl 2)
  exact (orientedHomologyEquivCyclesOfIsEmpty triangleBoundaryComplex 1).trans
    triangleBoundaryCycles1EquivInt

/-- On `triangleBoundaryComplex`, `H_0(K) ≃+ ℤ` (vertex `0` is a star vertex). -/
@[nolint defsWithUnderscore]
noncomputable def triangleBoundaryHomology0EquivInt :
    triangleBoundaryComplex.OrientedHomology 0 ≃+ ℤ :=
  orientedHomologyZeroEquivIntOfStar triangleBoundaryComplex 0 fun w hw ↦ by
    rw [mem_triangleBoundaryComplex_iff]
    exact ⟨Finset.insert_nonempty _ _, (Finset.card_insert_le _ _).trans (by simp)⟩

/-- On `triangleBoundaryComplex`, `H_p(K)` vanishes (`Subsingleton`) for all `p ≥ 2`. -/
theorem triangleBoundary_homology_ge_two_subsingleton {p : ℕ} (hp : 2 ≤ p) :
    Subsingleton (triangleBoundaryComplex.OrientedHomology p) := by
  have : IsEmpty (triangleBoundaryComplex.RealizationCell p) :=
    isEmpty_realizationCell_triangleBoundaryComplex hp
  exact subsingleton_orientedHomology_of_isEmpty triangleBoundaryComplex p

end TriangleBoundaryExample

end Papers.arxiv_2511_03326
