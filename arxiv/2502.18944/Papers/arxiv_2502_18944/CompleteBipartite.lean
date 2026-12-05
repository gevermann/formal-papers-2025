module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.Basic

/-!
# Complete Bipartite 2-qBMGs and Concrete Separating Witnesses

This module continues the formalization of Sections 1 and 2 of Annachiara Korchmaros,
"Automorphisms and quotients of 2-colored quasi best match graphs" (`arXiv:2502.18944v1`), in
`namespace Papers.arxiv_2502_18944`:

1. **Complete bipartite 2-qBMGs (`completeBipartiteGraph U W`)**: `completeBipartiteGraph U W`
   has only symmetric edges (`isSymmetric_completeBipartiteGraph`), is a 2-qBMG
   (`isTwoQBMG_completeBipartiteGraph`), and has color-preserving automorphism group canonically
   isomorphic to `Equiv.Perm U × Equiv.Perm W` (`colorPreservingAutCompleteBipartiteEquiv`).
2. **Concrete `[Nontrivial]` witnesses**: `symmEdgeFinTwo`, `dirEdgeFinTwo`, and
   `propChainFinFour` separating the `(N1)`, `(N2)`, `(N3)`, proper, and `(N)`-trivial regimes
   and certifying the necessity of `D.IsOriented` in
   `IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial`.

## Main declarations

- `Papers.arxiv_2502_18944.isSymmetric_completeBipartiteGraph`,
  `Papers.arxiv_2502_18944.isTwoQBMG_completeBipartiteGraph`,
  `Papers.arxiv_2502_18944.colorPreservingAutCompleteBipartiteEquiv`
- `Papers.arxiv_2502_18944.isTwoQBMG_symmEdgeFinTwo`,
  `Papers.arxiv_2502_18944.isN3Trivial_symmEdgeFinTwo`,
  `Papers.arxiv_2502_18944.not_isN2Trivial_symmEdgeFinTwo`,
  `Papers.arxiv_2502_18944.isNTrivial_dirEdgeFinTwo`,
  `Papers.arxiv_2502_18944.isTwoQBMG_dirEdgeFinTwo`
- `Papers.arxiv_2502_18944.propChainFinFour`,
  `Papers.arxiv_2502_18944.isTwinFree_propChainFinFour`,
  `Papers.arxiv_2502_18944.isProperTwoQBMG_propChainFinFour`

## Source correspondence (`main_arxiv.tex`)

- `L115`: `isSymmetric_completeBipartiteGraph`, `isTwoQBMG_completeBipartiteGraph`,
  `colorPreservingAutCompleteBipartiteEquiv`.
- `L161-165`: concrete separation witnesses (`symmEdgeFinTwo`, `dirEdgeFinTwo`, `propChainFinFour`).

## Formalization Notes

- Section 2.3 (`L164`, `arXiv:2502.18944v1`): `symmEdgeFinTwo` (`0 ↔ 1`, i.e., `K_{1,1}`) is a
  finite connected 2-qBMG that is not `(N2)`-trivial yet is `(N3)`-trivial, confirming the sharp
  orientation guard in `IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial`.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph

/-! ### 1. Complete Bipartite 2-qBMGs -/

section CompleteBipartite

/-- Every complete bipartite digraph `Digraph.completeBipartiteGraph U W` is symmetric. -/
theorem isSymmetric_completeBipartiteGraph (U W : Type*) :
    (Digraph.completeBipartiteGraph U W).IsSymmetric := by
  intro u v huv
  rcases u with a | a <;> rcases v with b | b <;> simp_all

/-- Every complete bipartite digraph `Digraph.completeBipartiteGraph U W` is a 2-qBMG with parts
`(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem isTwoQBMG_completeBipartiteGraph (U W : Type*) :
    IsTwoQBMG (Digraph.completeBipartiteGraph U W) (Set.range Sum.inl) (Set.range Sum.inr) := by
  have hbip := isBipartiteWith_completeBipartiteGraph U W
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, ?_⟩
  · intro u v w t hut hvw htw
    rcases u with a | a <;> rcases t with b | b <;> rcases w with c | c <;> rcases v with d | d <;>
      simp_all
  · intro u v w t huv hvw hwt
    rcases u with a | a <;> rcases v with b | b <;> rcases w with c | c <;> rcases t with d | d <;>
      simp_all
  · intro u v ⟨w, huw, hvw⟩
    rw [mem_outNeighborSet_iff] at huw hvw
    rcases u with a | a <;> rcases v with b | b <;> rcases w with c | c <;>
      simp_all [Set.subset_def, mem_outNeighborSet_iff]

private lemma inl_sumElim {U W : Type*}
    {σ : (Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)} (u : U) :
    Sum.inl (Sum.elim id (fun _ ↦ u) (σ.1 (Sum.inl u))) = σ.1 (Sum.inl u) := by
  obtain ⟨u', hu'⟩ := Set.mem_range.mp ((σ.2 (Sum.inl u)).mpr ⟨u, rfl⟩)
  simp [← hu']

private lemma inr_sumElim {U W : Type*}
    {σ : (Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)} (w : W) :
    Sum.inr (Sum.elim (fun _ ↦ w) id (σ.1 (Sum.inr w))) = σ.1 (Sum.inr w) := by
  have hmem := (isBipartiteWith_completeBipartiteGraph U W).mem_colorPreservingAut_iff_right.mp
    σ.2 (Sum.inr w)
  obtain ⟨w', hw'⟩ := Set.mem_range.mp (hmem.mpr ⟨w, rfl⟩)
  simp [← hw']

/-- Canonical group isomorphism identifying the color-preserving automorphism group of
`Digraph.completeBipartiteGraph U W` with `Equiv.Perm U × Equiv.Perm W`. -/
def colorPreservingAutCompleteBipartiteEquiv (U W : Type*) :
    ((Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)) ≃*
      (Equiv.Perm U × Equiv.Perm W) :=
  let toPermU (σ : (Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)) :
      Equiv.Perm U :=
    { toFun := fun u ↦ Sum.elim id (fun _ ↦ u) (σ.1 (Sum.inl u))
      invFun := fun u ↦ Sum.elim id (fun _ ↦ u) (σ⁻¹.1 (Sum.inl u))
      left_inv := fun u ↦ Sum.inl.inj (β := W) (by
        dsimp only; rw [inl_sumElim, inl_sumElim]
        change (σ⁻¹ * σ).1 (Sum.inl u) = Sum.inl u; simp)
      right_inv := fun u ↦ Sum.inl.inj (β := W) (by
        dsimp only; rw [inl_sumElim, inl_sumElim]
        change (σ * σ⁻¹).1 (Sum.inl u) = Sum.inl u; simp) }
  let toPermW (σ : (Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)) :
      Equiv.Perm W :=
    { toFun := fun w ↦ Sum.elim (fun _ ↦ w) id (σ.1 (Sum.inr w))
      invFun := fun w ↦ Sum.elim (fun _ ↦ w) id (σ⁻¹.1 (Sum.inr w))
      left_inv := fun w ↦ Sum.inr.inj (α := U) (by
        dsimp only; rw [inr_sumElim, inr_sumElim]
        change (σ⁻¹ * σ).1 (Sum.inr w) = Sum.inr w; simp)
      right_inv := fun w ↦ Sum.inr.inj (α := U) (by
        dsimp only; rw [inr_sumElim, inr_sumElim]
        change (σ * σ⁻¹).1 (Sum.inr w) = Sum.inr w; simp) }
  { toFun := fun σ ↦ (toPermU σ, toPermW σ)
    invFun := fun pq ↦
      ⟨ { toEquiv := Equiv.sumCongr pq.1 pq.2
          map_rel_iff' := fun {x y} ↦ by rcases x with u | w <;> rcases y with u' | w' <;> simp },
        fun x ↦ by rcases x with u | w <;> simp ⟩
    left_inv := fun σ ↦ by
      apply Subtype.ext; ext x; rcases x with u | w
      · change Sum.inl (Sum.elim id (fun _ ↦ u) (σ.1 (Sum.inl u))) = σ.1 (Sum.inl u)
        exact inl_sumElim u
      · change Sum.inr (Sum.elim (fun _ ↦ w) id (σ.1 (Sum.inr w))) = σ.1 (Sum.inr w)
        exact inr_sumElim w
    right_inv := fun pq ↦ by apply Prod.ext <;> ext x <;> simp [toPermU, toPermW]
    map_mul' := fun σ τ ↦ Prod.ext
      (Equiv.ext fun u ↦ Sum.inl.inj (β := W) (by
        change Sum.inl (toPermU (σ * τ) u) = Sum.inl ((toPermU σ * toPermU τ) u)
        rw [Equiv.Perm.mul_apply]; dsimp only [toPermU, Equiv.coe_fn_mk]
        rw [inl_sumElim, inl_sumElim, inl_sumElim]; rfl))
      (Equiv.ext fun w ↦ Sum.inr.inj (α := U) (by
        change Sum.inr (toPermW (σ * τ) w) = Sum.inr ((toPermW σ * toPermW τ) w)
        rw [Equiv.Perm.mul_apply]; dsimp only [toPermW, Equiv.coe_fn_mk]
        rw [inr_sumElim, inr_sumElim, inr_sumElim]; rfl)) }

@[simp] theorem colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl (U W : Type*)
    (p : Equiv.Perm U) (q : Equiv.Perm W) (u : U) :
    ((colorPreservingAutCompleteBipartiteEquiv U W).symm (p, q)).1 (Sum.inl u) =
      Sum.inl (p u) := rfl
@[simp] theorem colorPreservingAutCompleteBipartiteEquiv_symm_apply_inr (U W : Type*)
    (p : Equiv.Perm U) (q : Equiv.Perm W) (w : W) :
    ((colorPreservingAutCompleteBipartiteEquiv U W).symm (p, q)).1 (Sum.inr w) =
      Sum.inr (q w) := rfl
theorem inl_colorPreservingAutCompleteBipartiteEquiv_fst (U W : Type*)
    (σ : (Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)) (u : U) :
    Sum.inl ((colorPreservingAutCompleteBipartiteEquiv U W σ).1 u) = σ.1 (Sum.inl u) :=
  inl_sumElim u
theorem inr_colorPreservingAutCompleteBipartiteEquiv_snd (U W : Type*)
    (σ : (Digraph.completeBipartiteGraph U W).colorPreservingAut (Set.range Sum.inl)) (w : W) :
    Sum.inr ((colorPreservingAutCompleteBipartiteEquiv U W σ).2 w) = σ.1 (Sum.inr w) :=
  inr_sumElim w

end CompleteBipartite

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `symmEdgeFinTwo` (`0 ↔ 1`) is a 2-qBMG with parts `({0}, {1})`. -/
theorem isTwoQBMG_symmEdgeFinTwo : IsTwoQBMG symmEdgeFinTwo {0} {1} := by
  refine ⟨isBipartiteWith_symmEdgeFinTwo, isBipartiteWith_symmEdgeFinTwo.isLoopless, ?_, ?_, ?_⟩
  · intro u v w t hut hvw htw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> simp_all
  · intro u v w t huv hvw hwt
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> simp_all
  · intro u v ⟨w, huw, hvw⟩; rw [mem_outNeighborSet_iff] at huw hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- `symmEdgeFinTwo` is not `(N2)`-trivial (`0 → 1 → 0 → 1`). -/
theorem not_isN2Trivial_symmEdgeFinTwo : ¬ IsN2Trivial symmEdgeFinTwo := fun h ↦
  h ⟨0, 1, 0, 1, Fin.zero_ne_one, Fin.zero_ne_one.symm, Fin.zero_ne_one⟩
/-- `symmEdgeFinTwo` is not `(N1)`-trivial. -/
theorem not_isN1Trivial_symmEdgeFinTwo : ¬ IsN1Trivial symmEdgeFinTwo :=
  isTwoQBMG_symmEdgeFinTwo.not_isN1Trivial_of_not_isN2Trivial not_isN2Trivial_symmEdgeFinTwo
/-- `symmEdgeFinTwo` is `(N3)`-trivial despite not being `(N2)`-trivial, showing `IsOriented` is
necessary in `IsTwoQBMG.not_isN3Trivial_of_isOriented_of_not_isN2Trivial`. -/
theorem isN3Trivial_symmEdgeFinTwo : IsN3Trivial symmEdgeFinTwo := by
  rintro ⟨u, v, w, hne, huw, hvw⟩; fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- `dirEdgeFinTwo` (`0 → 1`) is `(N)`-trivial. -/
theorem isNTrivial_dirEdgeFinTwo : IsNTrivial dirEdgeFinTwo := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v, w, t, hut, -, htw⟩; simp_all
  · rintro ⟨u, v, w, t, huv, hvw, -⟩; simp_all
  · rintro ⟨u, v, w, hne, huw, hvw⟩; simp_all
/-- `dirEdgeFinTwo` (`0 → 1`) is an `(N)`-trivial 2-qBMG with parts `({0}, {1})`. -/
theorem isTwoQBMG_dirEdgeFinTwo : IsTwoQBMG dirEdgeFinTwo {0} {1} :=
  ⟨isBipartiteWith_dirEdgeFinTwo, isNTrivial_dirEdgeFinTwo.isQBMG⟩

/-- The canonical 4-vertex proper oriented twin-free 2-qBMG (`0 → 1`, `1 → 2`, `2 → 3`, `0 → 3`).
-/
def propChainFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)
lemma propChainFinFour_def :
    propChainFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3)⟩ := rfl
@[simp, grind =] theorem propChainFinFour_adj (u v : Fin 4) :
    propChainFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3) := .rfl

/-- `propChainFinFour` is bipartite with color classes `{0, 2}` and `{1, 3}`. -/
theorem isBipartiteWith_propChainFinFour : propChainFinFour.IsBipartiteWith {0, 2} {1, 3} where
  disjoint := Set.disjoint_left.mpr fun v hv1 hv2 ↦ by fin_cases v <;> simp_all
  union_eq := by ext v; fin_cases v <;> simp
  mem_of_adj u v hadj := by
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp
    · right; simp
    · left; simp
    · left; simp

/-- `propChainFinFour` is oriented (every arc strictly increases in `Fin 4`). -/
theorem isOriented_propChainFinFour : propChainFinFour.IsOriented := by
  intro u v huv hvu
  have h1 : u < v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h2 : v < u := by
    rcases hvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  exact lt_asymm h1 h2

/-- `propChainFinFour` is twin-free. -/
theorem isTwinFree_propChainFinFour : propChainFinFour.IsTwinFree := by
  rw [isTwinFree_iff_sameNeighbor_eq]; intro u v huv
  have h1 := sameOutNeighbor_iff.mp huv.sameOutNeighbor 1
  have h2 := sameOutNeighbor_iff.mp huv.sameOutNeighbor 2
  have h3 := sameOutNeighbor_iff.mp huv.sameOutNeighbor 3
  fin_cases u <;> fin_cases v <;> simp_all

/-- `propChainFinFour` is a 2-qBMG with parts `({0, 2}, {1, 3})`. -/
theorem isTwoQBMG_propChainFinFour : IsTwoQBMG propChainFinFour {0, 2} {1, 3} := by
  refine ⟨isBipartiteWith_propChainFinFour, isBipartiteWith_propChainFinFour.isLoopless,
    ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    fin_cases t <;> fin_cases w <;> simp_all
  · intro u v w t huv hvw hwt
    fin_cases v <;> fin_cases w <;> simp_all
  · intro u v w huw hvw
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, propChainFinFour_adj] at huw hvw <;>
      first | (exfalso; revert huw hvw; decide) |
        exact .inl (fun _ h ↦ h) |
        (left; intro x hx; fin_cases x <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, propChainFinFour_adj] at hx ⊢ <;>
          revert huw hvw hx <;> decide) |
        (right; intro x hx; fin_cases x <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, propChainFinFour_adj] at hx ⊢ <;>
          revert huw hvw hx <;> decide)

/-- `propChainFinFour` is a proper oriented twin-free 2-qBMG. -/
theorem isProperTwoQBMG_propChainFinFour : IsProperTwoQBMG propChainFinFour {0, 2} {1, 3} :=
  isTwoQBMG_propChainFinFour.isProperTwoQBMG_of_isOriented_of_not_isN2Trivial
    isOriented_propChainFinFour fun h ↦
      h ⟨0, 1, 2, 3, .inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩))⟩

end Witnesses

end Papers.arxiv_2502_18944
