module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Saturation.Basic
public import PaperLib.ModelTheory.Stability.Categoricity.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Uniqueness of Saturated Models (Chang–Keisler Theorem 5.1.13)

Formalization of the uniqueness of saturated models of the same cardinality used in the Corollary
(`main.tex:904`) of Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`):
- `isSaturated_nonempty_equiv_of_elementarilyEquivalent`: any two elementarily equivalent saturated
  $L$-structures $M$ and $N$ with $\#M = \#N$ are isomorphic ($M \simeq_L N$), proved by
  transfinite back-and-forth recursion along $(\#M).\mathrm{ord}$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v w

open Cardinal FirstOrder FirstOrder.Language

section ChangKeislerUniqueness

/-- Uniqueness of saturated models (Chang–Keisler, Theorem 5.1.13): any two elementarily
equivalent saturated $L$-structures of the same cardinality are isomorphic. -/
theorem isSaturated_nonempty_equiv_of_elementarilyEquivalent {L : Language.{u, v}}
    {M N : Type w} [L.Structure M] [L.Structure N]
    (hsatM : L.IsSaturated M) (hsatN : L.IsSaturated N)
    (hcard : #M = #N) (helem : M ≅[L] N) :
    Nonempty (M ≃[L] N) := by
  classical
  by_cases hfin : Finite M
  · exact PaperLib.FirstOrder.Language.ElementarilyEquivalent.nonempty_equiv_of_finite helem
  have _ : Infinite M := not_finite_iff_infinite.mp hfin
  let κ : Cardinal.{w} := #M
  have hκ_inf : ℵ₀ ≤ κ := Cardinal.aleph0_le_mk M
  have hsatM' : L.IsLambdaSaturated M κ := FirstOrder.Language.isSaturated_iff.mp hsatM
  have hsatN' : L.IsLambdaSaturated N κ := by
    rw [FirstOrder.Language.isSaturated_iff, ← hcard] at hsatN
    exact hsatN
  let OrdIdx := κ.ord.ToType
  have hOrd_card : #OrdIdx = κ := (Cardinal.mk_toType κ.ord).trans (Cardinal.card_ord κ)
  obtain ⟨eM⟩ := Cardinal.eq.mp hOrd_card
  obtain ⟨eN⟩ := Cardinal.eq.mp (hOrd_card.trans hcard)
  have hlt_ord : ∀ i : OrdIdx, #{j : OrdIdx // j < i} < κ := fun i ↦
    (Cardinal.mk_Iio_lt i (by simp [OrdIdx])).trans_eq hOrd_card
  have hlt_sum : ∀ i : OrdIdx, #({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) < κ := fun i ↦ by
    rw [Cardinal.mk_sum]
    exact Cardinal.add_lt_of_lt hκ_inf (by simpa using hlt_ord i) (by simpa using hlt_ord i)
  have hlt_sum_unit : ∀ i : OrdIdx,
      #(({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) ⊕ PUnit.{w + 1}) < κ := fun i ↦ by
    rw [Cardinal.mk_sum, Cardinal.mk_punit]
    exact Cardinal.add_lt_of_lt hκ_inf (by simpa using hlt_sum i)
      (by simpa using Cardinal.one_lt_aleph0.trans_le hκ_inf)
  have ee_of_finset_le : ∀ {J : Type w} (B : Set OrdIdx) (ordOf : J → OrdIdx)
      (a : J → M) (b : J → N), (∀ v : J, ordOf v ∈ B) →
      (∀ k ∈ B, L.ElementarilyEquivalentOnTuples
        (a ∘ (Subtype.val : {v : J // ordOf v ≤ k} → J))
        (b ∘ (Subtype.val : {v : J // ordOf v ≤ k} → J))) →
      L.ElementarilyEquivalentOnTuples a b := by
    intro J B ordOf a b hB hstage
    rw [FirstOrder.Language.elementarilyEquivalentOnTuples_iff]
    intro φ
    let s : Finset J := FirstOrder.Language.BoundedFormula.freeVarFinset φ
    rcases s.eq_empty_or_nonempty with hs_emp | hs_ne
    · let g : ↥s → Empty := fun x ↦
        False.elim (by rw [hs_emp] at x; exact Finset.notMem_empty x.1 x.2)
      let φ₀ : L.Formula Empty := FirstOrder.Language.BoundedFormula.restrictFreeVar φ g
      have hA : φ₀.Realize (isEmptyElim : Empty → M) ↔ φ.Realize a := by
        simpa [FirstOrder.Language.Formula.Realize] using
          FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
            (φ := φ) (f := g) (v := (isEmptyElim : Empty → M)) (xs := default) a
            fun x ↦ isEmptyElim (g x)
      have hB' : φ₀.Realize (isEmptyElim : Empty → N) ↔ φ.Realize b := by
        simpa [FirstOrder.Language.Formula.Realize] using
          FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
            (φ := φ) (f := g) (v := (isEmptyElim : Empty → N)) (xs := default) b
            fun x ↦ isEmptyElim (g x)
      have h0 :=
        (FirstOrder.Language.elementarilyEquivalentOnTuples_of_isEmpty_iff
          (L := L) (isEmptyElim : Empty → M) (isEmptyElim : Empty → N)).mpr helem φ₀
      exact hA.symm.trans (h0.trans hB')
    · let k : OrdIdx := (s.image ordOf).max' (hs_ne.image ordOf)
      have hkB : k ∈ B := by
        obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hs_ne.image ordOf))
        change (s.image ordOf).max' (hs_ne.image ordOf) ∈ B
        rw [← hv_eq]
        exact hB v
      let g : ↥s → {v : J // ordOf v ≤ k} := fun x ↦
        ⟨x.1, Finset.le_max' (s.image ordOf) (ordOf x.1) (Finset.mem_image_of_mem ordOf x.2)⟩
      let φ₀ : L.Formula {v : J // ordOf v ≤ k} :=
        FirstOrder.Language.BoundedFormula.restrictFreeVar φ g
      have hA : φ₀.Realize (a ∘ Subtype.val) ↔ φ.Realize a := by
        simpa [FirstOrder.Language.Formula.Realize] using
          FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
            (φ := φ) (f := g) (v := a ∘ Subtype.val) (xs := default) a fun _ ↦ rfl
      have hB' : φ₀.Realize (b ∘ Subtype.val) ↔ φ.Realize b := by
        simpa [FirstOrder.Language.Formula.Realize] using
          FirstOrder.Language.BoundedFormula.realize_restrictFreeVar
            (φ := φ) (f := g) (v := b ∘ Subtype.val) (xs := default) b fun _ ↦ rfl
      exact hA.symm.trans
        (((FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp (hstage k hkB)) φ₀).trans hB')
  let step : ∀ (i : OrdIdx), (∀ j < i, M × N) → M × N := fun i g ↦
    let aLt : ({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) → M :=
      Sum.elim (fun j ↦ eM j.1) (fun j ↦ (g j.1 j.2).1)
    let bLt : ({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) → N :=
      Sum.elim (fun j ↦ (g j.1 j.2).2) (fun j ↦ eN j.1)
    if h : L.ElementarilyEquivalentOnTuples aLt bLt then
      let hy := hsatN'.exists_elementarilyEquivalentOnTuples_extend (κ := PUnit.{w + 1})
        (hlt_sum i) bLt aLt h.symm (eM i)
      let y := Classical.choose hy
      let hx := hsatM'.exists_elementarilyEquivalentOnTuples_extend (κ := PUnit.{w + 1})
        (hlt_sum_unit i) (Sum.elim aLt (fun _ ↦ eM i)) (Sum.elim bLt (fun _ ↦ y))
        (Classical.choose_spec hy).symm (eN i)
      (Classical.choose hx, y)
    else (eM i, eN i)
  let bf : OrdIdx → M × N := WellFounded.fix wellFounded_lt step
  have hbf_le : ∀ i : OrdIdx, L.ElementarilyEquivalentOnTuples
      (Sum.elim (fun j : {j : OrdIdx // j ≤ i} ↦ eM j.1)
        (fun j : {j : OrdIdx // j ≤ i} ↦ (bf j.1).1))
      (Sum.elim (fun j : {j : OrdIdx // j ≤ i} ↦ (bf j.1).2)
        (fun j : {j : OrdIdx // j ≤ i} ↦ eN j.1)) := by
    intro i
    refine wellFounded_lt.induction
      (C := fun i ↦ L.ElementarilyEquivalentOnTuples
        (Sum.elim (fun j : {j : OrdIdx // j ≤ i} ↦ eM j.1)
          (fun j : {j : OrdIdx // j ≤ i} ↦ (bf j.1).1))
        (Sum.elim (fun j : {j : OrdIdx // j ≤ i} ↦ (bf j.1).2)
          (fun j : {j : OrdIdx // j ≤ i} ↦ eN j.1))) i fun i ih ↦ ?_
    let aLt : ({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) → M :=
      Sum.elim (fun j ↦ eM j.1) (fun j ↦ (bf j.1).1)
    let bLt : ({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) → N :=
      Sum.elim (fun j ↦ (bf j.1).2) (fun j ↦ eN j.1)
    have hLt : L.ElementarilyEquivalentOnTuples aLt bLt := by
      refine ee_of_finset_le {j : OrdIdx | j < i} (Sum.elim Subtype.val Subtype.val)
        aLt bLt (fun v ↦ match v with | Sum.inl j => j.2 | Sum.inr j => j.2) fun k hk ↦ ?_
      let incl : {v : {j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i} //
          Sum.elim Subtype.val Subtype.val v ≤ k} →
          ({j : OrdIdx // j ≤ k} ⊕ {j : OrdIdx // j ≤ k}) := fun
        | ⟨Sum.inl j, hv⟩ => Sum.inl ⟨j.1, hv⟩
        | ⟨Sum.inr j, hv⟩ => Sum.inr ⟨j.1, hv⟩
      rw [FirstOrder.Language.elementarilyEquivalentOnTuples_iff]
      intro φ
      have h1 := (FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp (ih k hk))
        (φ.relabel incl)
      rw [FirstOrder.Language.Formula.realize_relabel,
        FirstOrder.Language.Formula.realize_relabel] at h1
      have hcompM : (Sum.elim (fun j : {j : OrdIdx // j ≤ k} ↦ eM j.1)
          (fun j ↦ (bf j.1).1)) ∘ incl = aLt ∘ Subtype.val := by ext ⟨z | z, hz⟩ <;> rfl
      have hcompB : (Sum.elim (fun j : {j : OrdIdx // j ≤ k} ↦ (bf j.1).2)
          (fun j ↦ eN j.1)) ∘ incl = bLt ∘ Subtype.val := by ext ⟨z | z, hz⟩ <;> rfl
      rwa [hcompM, hcompB] at h1
    let hy := hsatN'.exists_elementarilyEquivalentOnTuples_extend (κ := PUnit.{w + 1})
      (hlt_sum i) bLt aLt hLt.symm (eM i)
    let hx := hsatM'.exists_elementarilyEquivalentOnTuples_extend (κ := PUnit.{w + 1})
      (hlt_sum_unit i) (Sum.elim aLt (fun _ ↦ eM i))
      (Sum.elim bLt (fun _ ↦ Classical.choose hy)) (Classical.choose_spec hy).symm (eN i)
    have hstep_val : bf i = (Classical.choose hx, Classical.choose hy) := by
      dsimp only [bf]; rw [WellFounded.fix_eq]; dsimp only [step]; exact dite_eq_left hLt
    have hext : L.ElementarilyEquivalentOnTuples
        (Sum.elim (Sum.elim aLt (fun _ : PUnit.{w + 1} ↦ eM i))
          (fun _ : PUnit.{w + 1} ↦ (bf i).1))
        (Sum.elim (Sum.elim bLt (fun _ : PUnit.{w + 1} ↦ (bf i).2))
          (fun _ : PUnit.{w + 1} ↦ eN i)) := by rw [hstep_val]; exact Classical.choose_spec hx
    let reidx : ({j : OrdIdx // j ≤ i} ⊕ {j : OrdIdx // j ≤ i}) →
        (({j : OrdIdx // j < i} ⊕ {j : OrdIdx // j < i}) ⊕ PUnit.{w + 1}) ⊕ PUnit.{w + 1} := fun
      | Sum.inl j => if h : j.1 < i then Sum.inl (Sum.inl (Sum.inl ⟨j.1, h⟩))
          else Sum.inl (Sum.inr PUnit.unit)
      | Sum.inr j => if h : j.1 < i then Sum.inl (Sum.inl (Sum.inr ⟨j.1, h⟩))
          else Sum.inr PUnit.unit
    rw [FirstOrder.Language.elementarilyEquivalentOnTuples_iff]
    intro φ
    have h1 := (FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp hext) (φ.relabel reidx)
    rw [FirstOrder.Language.Formula.realize_relabel,
      FirstOrder.Language.Formula.realize_relabel] at h1
    have hcompM : (Sum.elim (Sum.elim aLt (fun _ : PUnit.{w + 1} ↦ eM i))
        (fun _ : PUnit.{w + 1} ↦ (bf i).1)) ∘ reidx =
        Sum.elim (fun j : {j : OrdIdx // j ≤ i} ↦ eM j.1) (fun j ↦ (bf j.1).1) := by
      ext (⟨j, hj⟩ | ⟨j, hj⟩) <;> dsimp only [Function.comp_apply, reidx] <;> split_ifs with hlt
      · rfl
      · simp [aLt, le_antisymm hj (not_lt.mp hlt)]
      · rfl
      · simp [aLt, le_antisymm hj (not_lt.mp hlt)]
    have hcompN : (Sum.elim (Sum.elim bLt (fun _ : PUnit.{w + 1} ↦ (bf i).2))
        (fun _ : PUnit.{w + 1} ↦ eN i)) ∘ reidx =
        Sum.elim (fun j : {j : OrdIdx // j ≤ i} ↦ (bf j.1).2) (fun j ↦ eN j.1) := by
      ext (⟨j, hj⟩ | ⟨j, hj⟩) <;> dsimp only [Function.comp_apply, reidx] <;> split_ifs with hlt
      · rfl
      · simp [bLt, le_antisymm hj (not_lt.mp hlt)]
      · rfl
      · simp [bLt, le_antisymm hj (not_lt.mp hlt)]
    rwa [hcompM, hcompN] at h1
  let fullM : OrdIdx ⊕ OrdIdx → M := Sum.elim eM (fun i ↦ (bf i).1)
  let fullN : OrdIdx ⊕ OrdIdx → N := Sum.elim (fun i ↦ (bf i).2) eN
  have hfull : L.ElementarilyEquivalentOnTuples fullM fullN := by
    refine ee_of_finset_le Set.univ (Sum.elim id id) fullM fullN (fun _ ↦ trivial) fun k _ ↦ ?_
    let incl : {v : OrdIdx ⊕ OrdIdx // Sum.elim id id v ≤ k} →
        ({j : OrdIdx // j ≤ k} ⊕ {j : OrdIdx // j ≤ k}) := fun
      | ⟨Sum.inl j, hv⟩ => Sum.inl ⟨j, hv⟩
      | ⟨Sum.inr j, hv⟩ => Sum.inr ⟨j, hv⟩
    rw [FirstOrder.Language.elementarilyEquivalentOnTuples_iff]
    intro φ
    have h1 := (FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp (hbf_le k))
      (φ.relabel incl)
    rw [FirstOrder.Language.Formula.realize_relabel,
      FirstOrder.Language.Formula.realize_relabel] at h1
    have hcompM : (Sum.elim (fun j : {j : OrdIdx // j ≤ k} ↦ eM j.1)
        (fun j ↦ (bf j.1).1)) ∘ incl = fullM ∘ Subtype.val := by ext ⟨z | z, hz⟩ <;> rfl
    have hcompN : (Sum.elim (fun j : {j : OrdIdx // j ≤ k} ↦ (bf j.1).2)
        (fun j ↦ eN j.1)) ∘ incl = fullN ∘ Subtype.val := by ext ⟨z | z, hz⟩ <;> rfl
    rwa [hcompM, hcompN] at h1
  have hsurjM : Function.Surjective fullM := fun x ↦ ⟨Sum.inl (eM.symm x), eM.apply_symm_apply x⟩
  have hsurjN : Function.Surjective fullN := fun y ↦ ⟨Sum.inr (eN.symm y), eN.apply_symm_apply y⟩
  let sM := ‹L.Structure M›
  let sN := ‹L.Structure N›
  have heq_iff : ∀ u v : OrdIdx ⊕ OrdIdx, fullM u = fullM v ↔ fullN u = fullN v := fun u v ↦ by
    simpa [FirstOrder.Language.Formula.Realize] using
      (FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp hfull)
        ((FirstOrder.Language.Term.var (Sum.inl u)).bdEqual
          (FirstOrder.Language.Term.var (Sum.inl v)))
  refine ⟨{
    toFun := fun x ↦ fullN (Classical.choose (hsurjM x))
    invFun := fun y ↦ fullM (Classical.choose (hsurjN y))
    left_inv := fun x ↦
      ((heq_iff _ _).mpr (Classical.choose_spec (hsurjN _))).trans
        (Classical.choose_spec (hsurjM x))
    right_inv := fun y ↦
      ((heq_iff _ _).mp (Classical.choose_spec (hsurjM _))).trans
        (Classical.choose_spec (hsurjN y))
    map_fun' := fun {n} fn x ↦ by
      let us : Fin n → OrdIdx ⊕ OrdIdx := fun i ↦ Classical.choose (hsurjM (x i))
      let u₀ := Classical.choose (hsurjM (sM.funMap fn x))
      have hM_eq : sM.funMap fn (fun i ↦ fullM (us i)) = fullM u₀ := by
        have hargs : (fun i ↦ fullM (us i)) = x :=
          funext fun i ↦ Classical.choose_spec (hsurjM (x i))
        rw [hargs]; exact (Classical.choose_spec (hsurjM (sM.funMap fn x))).symm
      have h1 := (FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp hfull)
        ((FirstOrder.Language.Term.func fn
          fun i ↦ FirstOrder.Language.Term.var (Sum.inl (us i))).bdEqual
          (FirstOrder.Language.Term.var (Sum.inl u₀)))
      have h1' : fullN u₀ = sN.funMap fn (fun i ↦ fullN (us i)) := by
        simpa [FirstOrder.Language.Formula.Realize] using (h1.mp hM_eq).symm
      exact h1'
    map_rel' := fun {n} r x ↦ by
      let us : Fin n → OrdIdx ⊕ OrdIdx := fun i ↦ Classical.choose (hsurjM (x i))
      have hargs : (fun i ↦ fullM (us i)) = x :=
        funext fun i ↦ Classical.choose_spec (hsurjM (x i))
      have h1 := (FirstOrder.Language.elementarilyEquivalentOnTuples_iff.mp hfull)
        (FirstOrder.Language.Relations.boundedFormula r
          fun i ↦ FirstOrder.Language.Term.var (Sum.inl (us i)))
      simp only [FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.realize_rel,
        FirstOrder.Language.Term.realize_var] at h1
      change (Structure.RelMap r fun i ↦ fullM (us i)) ↔
        (Structure.RelMap r fun i ↦ fullN (us i)) at h1
      rw [hargs] at h1; exact h1.symm
  }⟩

end ChangKeislerUniqueness

end Papers.arxiv_2502_09451
