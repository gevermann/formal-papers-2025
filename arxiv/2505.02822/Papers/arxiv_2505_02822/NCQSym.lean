module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Papers.arxiv_2505_02822.Scheduling
public import TauCeti.RingTheory.WordSeries.Basic

import Mathlib.Data.Fintype.Powerset
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Monomial Noncommutative Quasisymmetric Functions (`NCQSym`)

Formalization of the ordered-set-partition map $\Delta(a)$, the monomial noncommutative
quasisymmetric functions $\mathcal{M}_\Phi$ in `TauCeti.WordSeries ℕ R`, their finite-variable
polynomial restrictions in `FreeAlgebra R (Fin k)`, their specializations at $\mathbf{1}^k$, and
the `NCQSym` identity $\chi_S(k) = \sum_\Phi \mathcal{M}_\Phi(\mathbf{1}^k)$, following
Section 3 of Breuer and Klivans, *The Arboricity Polynomial*
(`arXiv:2505.02822`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_02822.orderedSetPartition`: the standardization map $\Delta(a)$ assigning
  to `a : Fin n → α` (`[LinearOrder α]`, covering `ℤ` and `ℕ`) the unique ordered set partition of
  `Fin n` (as a surjection `Fin n → Fin i`) on whose blocks `a` is constant and strictly increasing.
- `Papers.arxiv_2505_02822.hasOrderedPartition`: predicate `hasOrderedPartition f a` stating
  that `a` has ordered set partition `f` (`∃ e : Fin i → α, StrictMono e ∧ e ∘ f = a`), with
  characterizations `hasOrderedPartition_iff_const_and_lt`,
  `hasOrderedPartition_iff_orderedSetPartition_eq`, and `natCard_hasOrderedPartition_fin`.
- `Papers.arxiv_2505_02822.ncMonomialSeries`: the formal noncommutative monomial
  quasisymmetric function $\mathcal{M}_\Phi \in R\langle\langle x_0, x_1, \dots\rangle\rangle$
  in `TauCeti.WordSeries ℕ R`.
- `Papers.arxiv_2505_02822.ncMonomialTrunc`, `Papers.arxiv_2505_02822.evalOnes`,
  `Papers.arxiv_2505_02822.evalOnes_ncMonomialTrunc`,
  `Papers.arxiv_2505_02822.schedulingCount_eq_sum_evalOnes_ncMonomialTrunc`: the $k$-variable
  polynomial restriction of $\mathcal{M}_\Phi$ in `FreeAlgebra R (Fin k)`, its specialization
  $\mathcal{M}_\Phi(\mathbf{1}^k) = \binom{k}{i}$, and the second equality of Equation (1)
  expressing $\chi_S(k)$ as the sum of $\mathcal{M}_\Phi(\mathbf{1}^k)$ over ordered set
  partitions $\Phi$ satisfying `S`.

## Source correspondence

Source file: `Arborarxiv.tex` (Section 3, lines 495–522):
- Ordered partition map $\Delta(a)$: `orderedSetPartition`, `hasOrderedPartition`,
  `hasOrderedPartition_iff_const_and_lt`, `hasOrderedPartition_iff_orderedSetPartition_eq`.
- Monomial nc-quasisymmetric function $\mathcal{M}_\Phi$: `ncMonomialSeries`,
  `coeff_ncMonomialSeries_ofFn`, `ncMonomialTrunc`, `coeff_repr_ncMonomialTrunc`.
- Specialization at $\mathbf{1}^k$ and Equation `\ref{eqn:fbasis}`: `evalOnes`,
  `evalOnes_ncMonomialTrunc`, `schedulingCount_eq_sum_evalOnes_ncMonomialTrunc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_02822

/-! ### 1. Ordered Set Partitions and Standardization $\Delta(a)$ -/

/-- Predicate expressing that `a : Fin n → α` has ordered set partition `f : Fin n → Fin i`, i.e.,
`a = e ∘ f` for some strictly increasing map `e : Fin i → α`. -/
def hasOrderedPartition {α : Type*} [LinearOrder α] {n i : ℕ} (f : Fin n → Fin i)
    (a : Fin n → α) : Prop :=
  ∃ e : Fin i → α, StrictMono e ∧ e ∘ f = a

lemma hasOrderedPartition_def {α : Type*} [LinearOrder α] {n i : ℕ} (f : Fin n → Fin i)
    (a : Fin n → α) :
    hasOrderedPartition f a ↔ ∃ e : Fin i → α, StrictMono e ∧ e ∘ f = a :=
  Iff.rfl

/-- For a surjective map `f : Fin n → Fin i`, `hasOrderedPartition f a` holds if and only if `a`
is constant on each block of `f` and strictly increasing across blocks. -/
theorem hasOrderedPartition_iff_const_and_lt {α : Type*} [LinearOrder α] {n i : ℕ}
    {f : Fin n → Fin i} (hf : Function.Surjective f) (a : Fin n → α) :
    hasOrderedPartition f a ↔
      (∀ x y : Fin n, f x = f y → a x = a y) ∧ (∀ x y : Fin n, f x < f y → a x < a y) := by
  classical
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨fun x y hxy ↦ congrArg e hxy, fun x y hxy ↦ he hxy⟩
  · rintro ⟨hconst, hlt⟩
    let e : Fin i → α := fun r ↦ a (hf r).choose
    refine ⟨e, fun r₁ r₂ hr ↦ ?_, funext fun x ↦ ?_⟩
    · exact hlt (hf r₁).choose (hf r₂).choose (by
        rw [(hf r₁).choose_spec, (hf r₂).choose_spec]
        exact hr)
    · exact hconst (hf (f x)).choose x (hf (f x)).choose_spec

/-- The standardization map $\Delta(a)$, sending `a : Fin n → α` (in particular `a : Fin n → ℤ` or
`a : Fin n → ℕ`) to the ordered set partition represented as a surjection `Fin n → Fin i` onto its
distinct value ranks. -/
noncomputable def orderedSetPartition {α : Type*} [LinearOrder α] {n : ℕ} (a : Fin n → α) :
    Σ i : Fin (n + 1), {f : Fin n → Fin i.1 // Function.Surjective f} := by
  classical
  let s := Finset.univ.image a
  have hs_le : s.card ≤ n := by
    simpa [s] using Finset.card_image_le.trans_eq (Finset.card_fin n)
  let i : Fin (n + 1) := ⟨s.card, Nat.lt_succ_of_le hs_le⟩
  let iso := s.orderIsoOfFin (rfl : s.card = i.1)
  let f : Fin n → Fin i.1 := fun x ↦
    iso.symm ⟨a x, Finset.mem_image_of_mem a (Finset.mem_univ x)⟩
  have hf : Function.Surjective f := fun j ↦ by
    have hj : (iso j).1 ∈ s := (iso j).2
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hj
    refine ⟨x, ?_⟩
    change iso.symm ⟨a x, Finset.mem_image_of_mem a (Finset.mem_univ x)⟩ = j
    rw [← iso.symm_apply_apply j]
    exact congrArg iso.symm (Subtype.ext hx)
  exact ⟨i, f, hf⟩

/-- Every tuple `a : Fin n → α` satisfies `hasOrderedPartition` with its own
`orderedSetPartition a`. -/
theorem orderedSetPartition_hasOrderedPartition {α : Type*} [LinearOrder α] {n : ℕ}
    (a : Fin n → α) :
    hasOrderedPartition (orderedSetPartition a).2.1 a := by
  classical
  let s := Finset.univ.image a
  have hs_le : s.card ≤ n := by
    simpa [s] using Finset.card_image_le.trans_eq (Finset.card_fin n)
  let iso := s.orderIsoOfFin (rfl : s.card = (⟨s.card, Nat.lt_succ_of_le hs_le⟩ : Fin (n + 1)).1)
  refine ⟨fun j ↦ (iso j).1, fun j₁ j₂ h ↦ Subtype.coe_lt_coe.mpr (iso.strictMono h), ?_⟩
  funext x
  change (iso (iso.symm ⟨a x, Finset.mem_image_of_mem a (Finset.mem_univ x)⟩)).1 = a x
  rw [iso.apply_symm_apply]

/-- Uniqueness of the ordered set partition representation of `a : Fin n → α`. -/
theorem hasOrderedPartition_iff_orderedSetPartition_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {i : Fin (n + 1)} (f : {g : Fin n → Fin i.1 // Function.Surjective g}) (a : Fin n → α) :
    hasOrderedPartition f.1 a ↔ orderedSetPartition a = ⟨i, f⟩ := by
  classical
  constructor
  · rintro ⟨e, he, rfl⟩
    have hΦ := orderedSetPartition_hasOrderedPartition (e ∘ f.1)
    rcases hΦeq : orderedSetPartition (e ∘ f.1) with ⟨Φi, Φf⟩
    have hΦ' : hasOrderedPartition Φf.1 (e ∘ f.1) := by
      rw [hΦeq] at hΦ
      exact hΦ
    obtain ⟨e', he', heq⟩ := hΦ'
    have himg : Finset.univ.image e = Finset.univ.image e' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        obtain ⟨x, rfl⟩ := f.2 r
        exact ⟨Φf.1 x, congrFun heq x⟩
      · rintro ⟨r, rfl⟩
        obtain ⟨x, rfl⟩ := Φf.2 r
        exact ⟨f.1 x, (congrFun heq x).symm⟩
    have hi : Φi = i := Fin.ext <| by
      calc Φi.1 = (Finset.univ.image e').card := by
            rw [Finset.card_image_of_injective _ he'.injective, Finset.card_fin]
        _ = (Finset.univ.image e).card := by rw [himg]
        _ = i.1 := by
            rw [Finset.card_image_of_injective _ he.injective, Finset.card_fin]
    subst hi
    have hcard : (Finset.univ.image e').card = Φi.1 := by
      rw [Finset.card_image_of_injective _ he'.injective, Finset.card_fin]
    have he₁ : e' = (Finset.univ.image e').orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun j ↦ Finset.mem_image_of_mem e' (Finset.mem_univ j)) he'
    have he₂ : e = (Finset.univ.image e').orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard
        (fun j ↦ himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ j)) he
    have hf_eq : Φf = f := Subtype.ext <| funext fun x ↦ by
      have hval_eq : e' (Φf.1 x) = e (f.1 x) := congrFun heq x
      rw [he₁, he₂] at hval_eq
      exact ((Finset.univ.image e').orderEmbOfFin hcard).strictMono.injective hval_eq
    subst hf_eq
    rfl
  · intro h
    have h0 := orderedSetPartition_hasOrderedPartition a
    rw [h] at h0
    exact h0

/-- Characterization of `hasOrderedPartition` on finite-range maps `a : Fin n → Fin k`. -/
theorem hasOrderedPartition_fin_iff {n i k : ℕ} {f : Fin n → Fin i}
    (hf : Function.Surjective f) (a : Fin n → Fin k) :
    hasOrderedPartition f (Fin.val ∘ a) ↔ ∃ e : Fin i → Fin k, StrictMono e ∧ e ∘ f = a := by
  constructor
  · rintro ⟨e, he, hea⟩
    have hlt : ∀ r : Fin i, e r < k := fun r ↦ by
      obtain ⟨x, rfl⟩ := hf r
      have hx := congrFun hea x
      change e (f x) = (a x).1 at hx
      rw [hx]
      exact (a x).2
    refine ⟨fun r ↦ ⟨e r, hlt r⟩, fun r₁ r₂ hr ↦ he hr, funext fun x ↦ Fin.ext ?_⟩
    exact congrFun hea x
  · rintro ⟨e, he, rfl⟩
    exact ⟨Fin.val ∘ e, fun r₁ r₂ hr ↦ he hr, rfl⟩

/-- Canonical bijection between strictly increasing maps `Fin i → Fin k` and `k`-tuples
`a : Fin n → Fin k` realizing a given ordered set partition `f : Fin n → Fin i`. -/
noncomputable def strictMonoFinEquivOrderedPartitionMaps {n i k : ℕ} (f : Fin n → Fin i)
    (hf : Function.Surjective f) :
    {e : Fin i → Fin k // StrictMono e} ≃
      {a : Fin n → Fin k // hasOrderedPartition f (Fin.val ∘ a)} where
  toFun e := ⟨e.1 ∘ f, (hasOrderedPartition_fin_iff hf (e.1 ∘ f)).mpr ⟨e.1, e.2, rfl⟩⟩
  invFun a :=
    let h := (hasOrderedPartition_fin_iff hf a.1).mp a.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv e := Subtype.ext <| funext fun r ↦ by
    let h := (hasOrderedPartition_fin_iff hf (e.1 ∘ f)).mp
      ((hasOrderedPartition_fin_iff hf (e.1 ∘ f)).mpr ⟨e.1, e.2, rfl⟩)
    obtain ⟨x, rfl⟩ := hf r
    exact congrFun (Classical.choose_spec h).2 x
  right_inv a := Subtype.ext <| by
    let h := (hasOrderedPartition_fin_iff hf a.1).mp a.2
    exact (Classical.choose_spec h).2

/-- The number of tuples `a : Fin n → Fin k` realizing a surjective `i`-block ordered set
partition `f` is `k.choose i`. -/
theorem natCard_hasOrderedPartition_fin {n i k : ℕ} (f : Fin n → Fin i)
    (hf : Function.Surjective f) :
    Nat.card {a : Fin n → Fin k // hasOrderedPartition f (Fin.val ∘ a)} = k.choose i := by
  classical
  rw [Nat.card_eq_fintype_card,
    ← Fintype.card_congr (strictMonoFinEquivOrderedPartitionMaps f hf), card_strictMono]

/-! ### 2. Monomial `NCQSym` Functions and $\mathbf{1}^k$ Specialization -/

/-- The monomial noncommutative quasisymmetric function $\mathcal{M}_f$ in
`TauCeti.WordSeries ℕ R`, supported with coefficient `1` on all words `x_{a_0} ⋯ x_{a_{n-1}}`
whose coordinates `a : Fin n → ℕ` have ordered set partition `f`. -/
noncomputable def ncMonomialSeries (R : Type*) [Semiring R] {n i : ℕ} (f : Fin n → Fin i) :
    TauCeti.WordSeries ℕ R := by
  classical
  exact TauCeti.WordSeries.mk fun w ↦
    if h : w.toList.length = n then
      if hasOrderedPartition f (fun j : Fin n ↦ w.toList[j.1]'(h ▸ j.2)) then 1 else 0
    else 0

theorem coeff_ncMonomialSeries_ofFn_of_pos (R : Type*) [Semiring R] {n i : ℕ} (f : Fin n → Fin i)
    {a : Fin n → ℕ} (ha : hasOrderedPartition f a) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList (List.ofFn a)) (ncMonomialSeries R f) = 1 := by
  classical
  rw [ncMonomialSeries, TauCeti.WordSeries.coeff_mk]
  split_ifs with hlen hpart
  · rfl
  · exfalso
    apply hpart
    convert ha using 1
    funext j
    simp
  · exfalso
    apply hlen
    simp

theorem coeff_ncMonomialSeries_ofFn_of_neg (R : Type*) [Semiring R] {n i : ℕ} (f : Fin n → Fin i)
    {a : Fin n → ℕ} (ha : ¬ hasOrderedPartition f a) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList (List.ofFn a)) (ncMonomialSeries R f) = 0 := by
  classical
  rw [ncMonomialSeries, TauCeti.WordSeries.coeff_mk]
  split_ifs with hlen hpart
  · exfalso
    apply ha
    convert hpart using 1
    funext j
    simp
  · rfl
  · rfl

@[simp]
theorem coeff_ncMonomialSeries_ofFn (R : Type*) [Semiring R] {n i : ℕ} (f : Fin n → Fin i)
    (a : Fin n → ℕ) [Decidable (hasOrderedPartition f a)] :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList (List.ofFn a)) (ncMonomialSeries R f) =
      if hasOrderedPartition f a then 1 else 0 := by
  by_cases ha : hasOrderedPartition f a
  · rw [ite_eq_left ha, coeff_ncMonomialSeries_ofFn_of_pos R f ha]
  · rw [ite_eq_right ha, coeff_ncMonomialSeries_ofFn_of_neg R f ha]

theorem coeff_ncMonomialSeries_eq_zero_of_length_ne (R : Type*) [Semiring R] {n i : ℕ}
    (f : Fin n → Fin i) {w : FreeMonoid ℕ} (hw : w.toList.length ≠ n) :
    TauCeti.WordSeries.coeff w (ncMonomialSeries R f) = 0 := by
  classical
  rw [ncMonomialSeries, TauCeti.WordSeries.coeff_mk, dite_eq_right hw]

/-- Finite $k$-variable polynomial restriction of $\mathcal{M}_f$ in `FreeAlgebra R (Fin k)`
(specializing $x_j = 0$ for $j \ge k$). -/
noncomputable def ncMonomialTrunc (R : Type*) [CommSemiring R] (k : ℕ) {n i : ℕ}
    (f : Fin n → Fin i) : FreeAlgebra R (Fin k) := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin k ↦ hasOrderedPartition f (Fin.val ∘ a)),
    ((List.finRange n).map fun j ↦ FreeAlgebra.ι R (a j)).prod

lemma ncMonomialTrunc_def (R : Type*) [CommSemiring R] (k : ℕ) {n i : ℕ} (f : Fin n → Fin i)
    [inst : DecidablePred fun a : Fin n → Fin k ↦ hasOrderedPartition f (Fin.val ∘ a)] :
    ncMonomialTrunc R k f =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin k ↦ hasOrderedPartition f (Fin.val ∘ a)),
        ((List.finRange n).map fun j ↦ FreeAlgebra.ι R (a j)).prod := by
  classical
  have hinst : inst = Classical.decPred _ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- Every word coefficient of `ncMonomialTrunc R k f` in `FreeAlgebra R (Fin k)` agrees with the
corresponding lifted word coefficient of `ncMonomialSeries R f` in `TauCeti.WordSeries ℕ R`. -/
theorem coeff_repr_ncMonomialTrunc (R : Type*) [CommSemiring R] (k : ℕ) {n i : ℕ}
    (f : Fin n → Fin i) (w : FreeMonoid (Fin k)) :
    (FreeAlgebra.basisFreeMonoid R (Fin k)).repr (ncMonomialTrunc R k f) w =
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (w.toList.map Fin.val))
        (ncMonomialSeries R f) := by
  classical
  have hword : ∀ a : Fin n → Fin k,
      ((List.finRange n).map fun j ↦ FreeAlgebra.ι R (a j)).prod =
        FreeAlgebra.basisFreeMonoid R (Fin k) (FreeMonoid.ofList (List.ofFn a)) := fun a ↦ by
    rw [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_ofList, List.ofFn_eq_map, List.map_map]
    rfl
  rw [ncMonomialTrunc_def, map_sum]
  change (Finsupp.applyAddHom w) (∑ a ∈ _, _) = _
  rw [map_sum]
  simp_rw [Finsupp.applyAddHom_apply, hword, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hw : w.toList.length = n
  · let a₀ : Fin n → Fin k := fun j ↦ w.toList[j.1]'(hw ▸ j.2)
    have ha₀ : FreeMonoid.ofList (List.ofFn a₀) = w := FreeMonoid.ext (by
      rw [FreeMonoid.toList_ofList]
      exact List.ext_get (by simp [hw]) fun j hj₁ hj₂ ↦ by simp [a₀])
    have hinj : ∀ a b : Fin n → Fin k,
        FreeMonoid.ofList (List.ofFn a) = FreeMonoid.ofList (List.ofFn b) → a = b := by
      intro a b hab
      have hlist := congrArg FreeMonoid.toList hab
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_ofList] at hlist
      exact funext fun j ↦ by
        have := congrArg (fun l : List (Fin k) ↦ l[j.1]?) hlist
        simpa using this
    have hmap : FreeMonoid.ofList (w.toList.map Fin.val) =
        FreeMonoid.ofList (List.ofFn (Fin.val ∘ a₀)) := by
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]
      exact List.ext_get (by simp [hw]) fun j hj₁ hj₂ ↦ by simp [a₀]
    rw [hmap, coeff_ncMonomialSeries_ofFn]
    by_cases hp : hasOrderedPartition f (Fin.val ∘ a₀)
    · rw [ite_eq_left hp, Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro b _ hba₀
        have hne : FreeMonoid.ofList (List.ofFn b) ≠ w := fun h ↦
          hba₀ (hinj b a₀ (h.trans ha₀.symm))
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hp⟩)).elim
    · rw [ite_eq_right hp, Finset.sum_eq_zero]
      intro b hb
      have hne : FreeMonoid.ofList (List.ofFn b) ≠ w := fun h ↦
        hp ((hinj b a₀ (h.trans ha₀.symm)) ▸ (Finset.mem_filter.mp hb).2)
      simp [hne]
  · rw [coeff_ncMonomialSeries_eq_zero_of_length_ne R f (by simpa using hw)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : FreeMonoid.ofList (List.ofFn a) ≠ w := fun h ↦ hw (by
      have := congrArg (fun u : FreeMonoid (Fin k) ↦ u.toList.length) h
      simpa using this.symm)
    simp [hne]

/-- The specialization homomorphism $\mathbf{1}^k : R\langle x_0, \dots, x_{k-1}\rangle \to R$
evaluating every noncommuting variable at `1`. -/
noncomputable def evalOnes (R : Type*) [CommSemiring R] (k : ℕ) : FreeAlgebra R (Fin k) →ₐ[R] R :=
  FreeAlgebra.lift R (fun _ : Fin k ↦ (1 : R))

lemma evalOnes_def (R : Type*) [CommSemiring R] (k : ℕ) :
    evalOnes R k = FreeAlgebra.lift R (fun _ : Fin k ↦ (1 : R)) := rfl

@[simp, grind =]
theorem evalOnes_ι (R : Type*) [CommSemiring R] (k : ℕ) (x : Fin k) :
    evalOnes R k (FreeAlgebra.ι R x) = 1 := by
  rw [evalOnes_def, FreeAlgebra.lift_ι_apply]

@[simp]
theorem evalOnes_list_prod_ι (R : Type*) [CommSemiring R] {k n : ℕ} (a : Fin n → Fin k) :
    evalOnes R k (((List.finRange n).map fun j ↦ FreeAlgebra.ι R (a j)).prod) = 1 := by
  rw [map_list_prod, List.map_map]
  have hconst : (List.finRange n).map (⇑(evalOnes R k) ∘ fun j ↦ FreeAlgebra.ι R (a j)) =
      List.replicate n (1 : R) := by
    refine List.ext_get (by simp) fun j hj₁ hj₂ ↦ by
      simp [Function.comp_apply]
  rw [hconst, List.prod_replicate, one_pow]

/-- Evaluating the $k$-variable monomial nc-quasisymmetric function $\mathcal{M}_f$ at
$\mathbf{1}^k$ yields $\binom{k}{i}$, where $i$ is the number of blocks of $f$. -/
theorem evalOnes_ncMonomialTrunc (R : Type*) [CommSemiring R] (k : ℕ) {n i : ℕ}
    (f : Fin n → Fin i) (hf : Function.Surjective f) :
    evalOnes R k (ncMonomialTrunc R k f) = (k.choose i : R) := by
  classical
  rw [ncMonomialTrunc_def, map_sum]
  simp only [evalOnes_list_prod_ι, Finset.sum_const, nsmul_eq_mul, mul_one]
  have heqv :
      ↥(Finset.univ.filter fun a : Fin n → Fin k ↦ hasOrderedPartition f (Fin.val ∘ a)) ≃
        {a : Fin n → Fin k // hasOrderedPartition f (Fin.val ∘ a)} :=
    { toFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr heqv, ← Nat.card_eq_fintype_card,
    natCard_hasOrderedPartition_fin f hf]

/-- **`NCQSym` representation of the scheduling counting function**:
for any scheduling problem `S` on `n` items, `(schedulingCount S k : R)` equals the sum of
`evalOnes R k (ncMonomialTrunc R k f.1)` over all ordered set partitions `f : Fin n → Fin i`
(`0 ≤ i ≤ n`) satisfying `S`. -/
theorem schedulingCount_eq_sum_evalOnes_ncMonomialTrunc (R : Type*) [CommSemiring R]
    {n : ℕ} (S : SchedulingProblem n) (k : ℕ) :
    (schedulingCount S k : R) =
      ∑ i ∈ Finset.range (n + 1),
        ∑ f : {f : Fin n → Fin i // Function.Surjective f ∧ S.evalSurj f},
          evalOnes R k (ncMonomialTrunc R k f.1) := by
  classical
  rw [schedulingCount_eq_sum_fCoeff_mul_choose]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [fun f : {f : Fin n → Fin i // Function.Surjective f ∧ S.evalSurj f} ↦
    evalOnes_ncMonomialTrunc R k f.1 f.2.1]
  rw [Finset.sum_const, Finset.card_univ, fCoeff_eq_card_surj, nsmul_eq_mul]

end Papers.arxiv_2505_02822

end
