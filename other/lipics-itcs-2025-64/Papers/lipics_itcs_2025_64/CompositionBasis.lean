module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petteri Kaski and Mateusz Michałek, "A
   Universal Sequence of Tensors for the Asymptotic Rank Conjecture", lipics-itcs-2025-64, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.64. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_64.AsymptoticRank
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Composition Basis for the Kronecker Power Map

This module formalizes Section 1.3 and Section 3.1 of the paper:
- Integer compositions `Comp Δ q` and triple-counting compositions `tripleCount` (`Φ_{I,J,K}`).
- Definition 7: the composition basis tensors `compTensor F g` (`T^{(g)}`).
- Definition 12: the linear span `compSpan F Δ q` (`L_{Δ, q}`, `L_{d, q}`) and its dimension
  `((|Δ| + q - 1).choose q)`.
- Lemma 9: equivalent characterizations of `T^{(g)}` (orbit sums, Kronecker power expansion,
  and inclusion-minimal supports).
- Remark 10 (marginal invariant subspaces) and Example 11 (small Coppersmith-Winograd tensor).
- Corollary 13: coincidence of `L_{d, q}` with the `S_q`-invariant subspace and uniqueness of the
  disjoint-support basis.
- Lemma 14: dual space isomorphism between `L_{Δ, q}^*` and homogeneous degree-`q` polynomials.
- Proposition 15: `L_{Δ, q}` is the linear span of `K_{d, q}(F^Δ)` whenever `|F| > q`.
-/

public section

namespace Papers.lipics_itcs_2025_64

open Cslib Cslib.Tensor Finset

/-! ### Triple-counting compositions and integer compositions -/

section Compositions

/-- The triple-counting composition
`Φ_{I, J, K}(u, v, w) = |{ℓ ∈ Fin q : I ℓ = u, J ℓ = v, K ℓ = w}|` from Equation (6). -/
def tripleCount {d q : ℕ} (I J K : Fin q → Fin d) : Fin d × Fin d × Fin d → ℕ :=
  fun x => (Finset.univ.filter fun ℓ : Fin q => (I ℓ, J ℓ, K ℓ) = x).card

/-- Pointwise evaluation of `tripleCount`. -/
theorem tripleCount_apply {d q : ℕ} (I J K : Fin q → Fin d) (x : Fin d × Fin d × Fin d) :
    tripleCount I J K x = (Finset.univ.filter fun ℓ : Fin q => (I ℓ, J ℓ, K ℓ) = x).card := by
  unfold tripleCount; rfl

/-- The values of `tripleCount I J K` sum to `q`. -/
theorem sum_tripleCount {d q : ℕ} (I J K : Fin q → Fin d) :
    ∑ x : Fin d × Fin d × Fin d, tripleCount I J K x = q := by
  unfold tripleCount
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin q)))
    (t := (Finset.univ : Finset (Fin d × Fin d × Fin d)))
    (f := fun ℓ => (I ℓ, J ℓ, K ℓ))
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

/-- `tripleCount` is invariant under simultaneous permutation by `σ ∈ S_q`. -/
theorem tripleCount_comp_perm {d q : ℕ} (I J K : Fin q → Fin d) (σ : Equiv.Perm (Fin q)) :
    tripleCount (I ∘ σ) (J ∘ σ) (K ∘ σ) = tripleCount I J K := by
  funext x
  unfold tripleCount
  refine Finset.card_bij (fun ℓ _ => σ ℓ) ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hℓ ⊢
    exact hℓ
  · intro a _ b _ h
    exact σ.injective h
  · intro ℓ hℓ
    refine ⟨σ.symm ℓ, ?_, σ.apply_symm_apply ℓ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hℓ ⊢
    simpa using hℓ

/-- Two triples `(I, J, K)` and `(I', J', K')` have the same `tripleCount` iff they lie in the
same diagonal `S_q`-orbit. -/
theorem tripleCount_eq_iff_exists_perm {d q : ℕ} (I J K I' J' K' : Fin q → Fin d) :
    tripleCount I J K = tripleCount I' J' K' ↔
      ∃ σ : Equiv.Perm (Fin q), I' = I ∘ σ ∧ J' = J ∘ σ ∧ K' = K ∘ σ := by
  constructor
  · intro heq
    classical
    let f : Fin q → Fin d × Fin d × Fin d := fun ℓ => (I ℓ, J ℓ, K ℓ)
    let f' : Fin q → Fin d × Fin d × Fin d := fun ℓ => (I' ℓ, J' ℓ, K' ℓ)
    have hcard : ∀ x, Fintype.card {ℓ : Fin q // f' ℓ = x} =
        Fintype.card {ℓ : Fin q // f ℓ = x} := fun x => by
      simp only [Fintype.card_subtype]
      exact (congrFun heq x).symm
    let eFiber : ∀ x, {ℓ : Fin q // f' ℓ = x} ≃ {ℓ : Fin q // f ℓ = x} :=
      fun x => Fintype.equivOfCardEq (hcard x)
    let σ : Equiv.Perm (Fin q) := Equiv.ofFiberEquiv eFiber
    refine ⟨σ, ?_, ?_, ?_⟩ <;> funext ℓ
    · have h := Equiv.ofFiberEquiv_map eFiber ℓ
      exact (congrArg Prod.fst h).symm
    · have h := Equiv.ofFiberEquiv_map eFiber ℓ
      exact (congrArg (fun p => p.2.1) h).symm
    · have h := Equiv.ofFiberEquiv_map eFiber ℓ
      exact (congrArg (fun p => p.2.2) h).symm
  · rintro ⟨σ, rfl, rfl, rfl⟩
    exact (tripleCount_comp_perm I J K σ).symm

/-- The type `C_q^Δ` of compositions of `q` supported in `Δ ⊆ [d]^3`. -/
abbrev Comp {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) : Type :=
  {g : Fin d × Fin d × Fin d → ℕ // (∀ x, x ∉ Δ → g x = 0) ∧ ∑ x, g x = q}

/-- Convert a composition `g : Comp Δ q` to a multiset of cardinality `q` in `Δ` (`Sym Δ q`). -/
def compToSym {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} {q : ℕ} (g : Comp Δ q) :
    Sym {x // x ∈ Δ} q :=
  ⟨Δ.attach.val.bind (fun x => Multiset.replicate (g.1 x.1) x), by
    rw [Multiset.card_bind]
    simp only [Function.comp_def, Multiset.card_replicate]
    change ∑ x ∈ Δ.attach, g.1 x.1 = q
    rw [Finset.sum_attach Δ g.1]
    exact (Finset.sum_subset (Finset.subset_univ Δ) fun x _ hx => g.2.1 x hx).trans g.2.2⟩

/-- Convert `s : Sym Δ q` back to a composition `Comp Δ q`. -/
def symToComp {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} {q : ℕ} (s : Sym {x // x ∈ Δ} q) :
    Comp Δ q :=
  ⟨fun x => if hx : x ∈ Δ then s.1.count ⟨x, hx⟩ else 0,
    ⟨fun x hx => dite_eq_right hx, by
      rw [← Finset.sum_subset (Finset.subset_univ Δ) (fun x _ hx => dite_eq_right hx)]
      rw [← Finset.sum_attach Δ]
      have hsum : ∑ x ∈ Δ.attach, (if hx : x.1 ∈ Δ then s.1.count ⟨x.1, hx⟩ else 0) =
          ∑ x : {x // x ∈ Δ}, s.1.count x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [x.2]
      rw [hsum]
      have hcard : ∀ m : Multiset {x // x ∈ Δ}, ∑ x : {x // x ∈ Δ}, m.count x = m.card :=
        fun m => Multiset.induction_on m (by simp) fun a m _ => by
          simp [Multiset.count_cons, Finset.sum_add_distrib]
      exact (hcard s.1).trans s.2⟩⟩

/-- Bijection between `Comp Δ q` and `Sym Δ q`. -/
def compEquivSym {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Comp Δ q ≃ Sym {x // x ∈ Δ} q where
  toFun := compToSym
  invFun := symToComp
  left_inv g := by
    apply Subtype.ext
    funext x
    simp only [symToComp, compToSym]
    split_ifs with hx
    · rw [Multiset.count_bind]
      change ∑ y ∈ Δ.attach, (Multiset.replicate (g.1 y.1) y).count ⟨x, hx⟩ = g.1 x
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro y _ hy
        simp [Multiset.count_replicate, hy]
      · intro hnot
        exact absurd (Finset.mem_attach Δ ⟨x, hx⟩) hnot
    · exact (g.2.1 x hx).symm
  right_inv s := by
    apply Subtype.ext
    ext y
    simp only [compToSym, symToComp]
    rw [Multiset.count_bind]
    change ∑ z ∈ Δ.attach, (Multiset.replicate
      (if hz : z.1 ∈ Δ then s.val.count ⟨z.1, hz⟩ else 0) z).count y = s.val.count y
    rw [Finset.sum_eq_single y]
    · simp [y.2]
    · intro z _ hz
      simp [Multiset.count_replicate, hz]
    · intro hnot
      exact absurd (Finset.mem_attach Δ y) hnot

noncomputable instance instFintypeComp {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Fintype (Comp Δ q) :=
  Fintype.ofEquiv (Sym {x // x ∈ Δ} q) (compEquivSym Δ q).symm

/-- The number of compositions in `C_q^Δ` is `(|Δ| + q - 1).choose q`. -/
theorem card_comp {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Fintype.card (Comp Δ q) = (Δ.card + q - 1).choose q := by
  rw [Fintype.card_congr (compEquivSym Δ q), Sym.card_sym_eq_choose]
  simp

/-- For nonempty `Δ`, `|C_q^Δ| = (|Δ| - 1 + q).choose (|Δ| - 1)`. -/
theorem card_comp_eq_choose {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty)
    (q : ℕ) : Fintype.card (Comp Δ q) = (Δ.card - 1 + q).choose (Δ.card - 1) := by
  rw [card_comp]
  have h1 : 1 ≤ Δ.card := hΔ.card_pos
  have heq : Δ.card + q - 1 = Δ.card - 1 + q := by omega
  rw [heq, ← Nat.choose_symm_add]

/-- For `Δ = [d]^3` with `d ≥ 1`, `|C_q^{[d]^3}| = (d^3 - 1 + q).choose (d^3 - 1)`. -/
theorem card_comp_univ {d : ℕ} (hd : 1 ≤ d) (q : ℕ) :
    Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) =
      (d ^ 3 - 1 + q).choose (d ^ 3 - 1) := by
  have hne : (Finset.univ : Finset (Fin d × Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  rw [card_comp_eq_choose hne q]
  have hcard : (Finset.univ : Finset (Fin d × Fin d × Fin d)).card = d ^ 3 := by
    simp [pow_succ, mul_assoc]
  rw [hcard]

/-- `Comp Δ q` is nonempty whenever `Δ` is nonempty. -/
theorem nonempty_comp {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} (hΔ : Δ.Nonempty) (q : ℕ) :
    Nonempty (Comp Δ q) := by
  obtain ⟨x, hx⟩ := hΔ
  refine ⟨⟨fun y => if y = x then q else 0, ?_, ?_⟩⟩
  · intro y hy
    have hne : y ≠ x := fun h => hy (h ▸ hx)
    simp [hne]
  · simp

/-- Every composition `g` with `∑ x, g x = q` is realized as `tripleCount I J K` for some
`(I, J, K) ∈ ([d]^q)^3`. -/
theorem exists_tripleCount_eq {d q : ℕ} {g : Fin d × Fin d × Fin d → ℕ} (hg : ∑ x, g x = q) :
    ∃ I J K : Fin q → Fin d, tripleCount I J K = g := by
  let e : (Σ x : Fin d × Fin d × Fin d, Fin (g x)) ≃ Fin q :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hg])
  refine ⟨fun ℓ => (e.symm ℓ).1.1, fun ℓ => (e.symm ℓ).1.2.1, fun ℓ => (e.symm ℓ).1.2.2, ?_⟩
  funext x
  unfold tripleCount
  have hproj : ∀ ℓ : Fin q,
      ((e.symm ℓ).1.1, (e.symm ℓ).1.2.1, (e.symm ℓ).1.2.2) = (e.symm ℓ).1 := fun ℓ => rfl
  simp_rw [hproj]
  have hbij : (Finset.univ : Finset (Fin (g x))).card =
      (Finset.univ.filter fun ℓ : Fin q => (e.symm ℓ).1 = x).card := by
    refine Finset.card_bij (fun t _ => e ⟨x, t⟩) ?_ ?_ ?_
    · intro t _; simp
    · intro t₁ _ t₂ _ h
      have hsig := e.injective h
      exact eq_of_heq (Sigma.mk.inj hsig).2
    · intro ℓ hℓ
      have hx : (e.symm ℓ).1 = x := (Finset.mem_filter.mp hℓ).2
      rcases h : e.symm ℓ with ⟨y, t⟩
      simp only [h] at hx
      subst hx
      refine ⟨t, Finset.mem_univ _, ?_⟩
      rw [← h, e.apply_symm_apply]
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

end Compositions

/-! ### Definition 7, Definition 12, Lemma 9, and Corollary 13 -/

section CompositionBasis

/-- **Definition 7 (Composition basis tensor `T^{(g)}`).** For a composition `g` of `q`,
`(T^{(g)})_{I, J, K} = ⟦Φ_{I, J, K} = g⟧`. -/
def compTensor (F : Type*) [Zero F] [One F] {d : ℕ} (q : ℕ) (g : Fin d × Fin d × Fin d → ℕ) :
    Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d) :=
  fun I J K => if tripleCount I J K = g then 1 else 0

@[simp]
theorem compTensor_apply (F : Type*) [Zero F] [One F] {d : ℕ} (q : ℕ)
    (g : Fin d × Fin d × Fin d → ℕ) (I J K : Fin q → Fin d) :
    compTensor F q g I J K = if tripleCount I J K = g then 1 else 0 := by
  unfold compTensor; rfl

/-- Every composition basis tensor `T^{(g)}` is zero-one-valued. -/
theorem compTensor_zero_or_one (F : Type*) [Zero F] [One F] {d : ℕ} (q : ℕ)
    (g : Fin d × Fin d × Fin d → ℕ) (I J K : Fin q → Fin d) :
    compTensor F q g I J K = 0 ∨ compTensor F q g I J K = 1 := by
  simp only [compTensor_apply]
  split_ifs <;> simp

/-- Every composition basis tensor `T^{(g)}` for `g ∈ C_q^Δ` is nonzero over any ring with
`1 ≠ 0`. -/
theorem compTensor_ne_zero (F : Type*) [Zero F] [One F] [NeZero (1 : F)] {d q : ℕ}
    {g : Fin d × Fin d × Fin d → ℕ} (hg : ∑ x, g x = q) :
    compTensor F q g ≠ 0 := by
  obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq hg
  intro h0
  have hev := congrFun (congrFun (congrFun h0 I) J) K
  simp only [compTensor_apply, hIJK, ↓reduceIte, Pi.zero_apply] at hev
  exact NeZero.ne (1 : F) hev

/-- Distinct compositions give tensors with disjoint supports. -/
theorem compTensor_disjoint_support (F : Type*) [Zero F] [One F] {d q : ℕ}
    {g₁ g₂ : Fin d × Fin d × Fin d → ℕ} (hne : g₁ ≠ g₂) (I J K : Fin q → Fin d) :
    compTensor F q g₁ I J K = 0 ∨ compTensor F q g₂ I J K = 0 := by
  by_cases h1 : tripleCount I J K = g₁
  · right
    simp [compTensor_apply, h1, hne]
  · left
    simp [compTensor_apply, h1]

/-- The composition basis tensors `(T^{(g)} : g ∈ C_q^Δ)` are linearly independent over any
field. -/
theorem linearIndependent_compTensor (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    LinearIndependent F (fun g : Comp Δ q => compTensor F q g.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq g.2.2
  have hev := congrFun (congrFun (congrFun hc I) J) K
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply, hIJK,
    Pi.zero_apply] at hev
  rw [Fintype.sum_eq_single g] at hev
  · simpa using hev
  · intro g' hg'
    have hne : g.1 ≠ g'.1 := fun h => hg' (Subtype.ext h.symm)
    simp [hne]

/-- **Definition 12 (Linear span of the composition basis `L_{Δ, q}`).** -/
def compSpan (F : Type*) [Field F] {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Submodule F (Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) :=
  Submodule.span F (Set.range fun g : Comp Δ q => compTensor F q g.1)

/-- The full linear span `L_{d, q} = L_{[d]^3, q}`. -/
abbrev fullCompSpan (F : Type*) [Field F] (d q : ℕ) :
    Submodule F (Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) :=
  compSpan F (Finset.univ : Finset (Fin d × Fin d × Fin d)) q

/-- Every `compTensor F q g.1` lies in `compSpan F Δ q`. -/
theorem compTensor_mem_compSpan (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) (g : Comp Δ q) :
    compTensor F q g.1 ∈ compSpan F Δ q :=
  Submodule.subset_span ⟨g, rfl⟩

/-- The composition basis of `L_{Δ, q}` as a `Module.Basis`. -/
noncomputable def compBasis (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Module.Basis (Comp Δ q) F (compSpan F Δ q) :=
  Module.Basis.span (linearIndependent_compTensor F Δ q)

/-- `compBasis F Δ q g` is `compTensor F q g.1`. -/
@[simp]
theorem compBasis_apply (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) (g : Comp Δ q) :
    (compBasis F Δ q g : Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) =
      compTensor F q g.1 := by
  unfold compBasis
  exact Module.Basis.coe_span_apply (linearIndependent_compTensor F Δ q) g

/-- **Definition 12 dimension formula:** `dim L_{Δ, q} = (|Δ| + q - 1).choose q`. -/
theorem finrank_compSpan (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Module.finrank F (compSpan F Δ q) = (Δ.card + q - 1).choose q := by
  rw [Module.finrank_eq_card_basis (compBasis F Δ q), card_comp]

/-- `dim L_{d, q} = (d ^ 3 + q - 1).choose q`. -/
theorem finrank_fullCompSpan (F : Type*) [Field F] (d q : ℕ) :
    Module.finrank F (fullCompSpan F d q) = (d ^ 3 + q - 1).choose q := by
  change Module.finrank F (compSpan F (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) = _
  rw [finrank_compSpan]
  have hcard : (Finset.univ : Finset (Fin d × Fin d × Fin d)).card = d ^ 3 := by
    simp [pow_succ, mul_assoc]
  rw [hcard]

/-- The monomial `S ^ g = ∏_{i, j, k} S_{i, j, k} ^ g(i, j, k)` from Equation (4). -/
def tensorMonomial {R : Type*} [CommSemiring R] {d : ℕ}
    (S : Tensor R (Fin d) (Fin d) (Fin d)) (g : Fin d × Fin d × Fin d → ℕ) : R :=
  ∏ x : Fin d × Fin d × Fin d, S x.1 x.2.1 x.2.2 ^ g x

/-- Predicate that a tensor `S ∈ F^{d × d × d}` has support contained in `Δ`. -/
def HasSupportIn {R : Type*} [Zero R] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (S : Tensor R (Fin d) (Fin d) (Fin d)) : Prop :=
  ∀ i j k, (i, j, k) ∉ Δ → S i j k = 0

/-- Characterization of `HasSupportIn`. -/
theorem hasSupportIn_iff {R : Type*} [Zero R] {d : ℕ}
    {Δ : Finset (Fin d × Fin d × Fin d)} {S : Tensor R (Fin d) (Fin d) (Fin d)} :
    HasSupportIn Δ S ↔ ∀ i j k, (i, j, k) ∉ Δ → S i j k = 0 := by
  unfold HasSupportIn; rfl

/-- Every tensor has support in `Finset.univ`. -/
theorem hasSupportIn_univ {R : Type*} [Zero R] {d : ℕ}
    (S : Tensor R (Fin d) (Fin d) (Fin d)) :
    HasSupportIn (Finset.univ : Finset (Fin d × Fin d × Fin d)) S :=
  fun _ _ _ h => absurd (Finset.mem_univ _) h

/-- **Equation (5) & Lemma 9(2):** For any tensor `S` with support in `Δ`,
`K_{d, q}(S) = S ^ ⊠ q = ∑_{g ∈ C_q^Δ} S ^ g • T^{(g)}`. -/
theorem tpow_eq_sum_compTensor {F : Type*} [CommSemiring F] {d : ℕ}
    {Δ : Finset (Fin d × Fin d × Fin d)} (q : ℕ)
    {S : Tensor F (Fin d) (Fin d) (Fin d)} (hS : HasSupportIn Δ S) :
    Tensor.tpow q S = ∑ g : Comp Δ q, tensorMonomial S g.1 • compTensor F q g.1 := by
  funext I J K
  simp only [Tensor.tpow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply]
  by_cases hmem : ∀ ℓ : Fin q, (I ℓ, J ℓ, K ℓ) ∈ Δ
  · let g₀ : Comp Δ q := ⟨tripleCount I J K,
      ⟨fun x hx => by
        unfold tripleCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ℓ _ heq
        exact hx (heq ▸ hmem ℓ),
      sum_tripleCount I J K⟩⟩
    rw [Fintype.sum_eq_single g₀]
    · simp only [g₀, ↓reduceIte, mul_one, tensorMonomial, tripleCount]
      have hfib := Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin q)))
        (t := (Finset.univ : Finset (Fin d × Fin d × Fin d)))
        (g := fun ℓ => (I ℓ, J ℓ, K ℓ))
        (fun _ _ => Finset.mem_univ _)
        (fun ℓ => S (I ℓ) (J ℓ) (K ℓ))
      rw [← hfib]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hconst : ∏ ℓ ∈ Finset.univ.filter (fun ℓ => (I ℓ, J ℓ, K ℓ) = x), S (I ℓ) (J ℓ) (K ℓ) =
          ∏ _ℓ ∈ Finset.univ.filter (fun ℓ => (I ℓ, J ℓ, K ℓ) = x), S x.1 x.2.1 x.2.2 := by
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hx := (Finset.mem_filter.mp hℓ).2
        rw [← hx]
      rw [hconst, Finset.prod_const]
    · intro g hg
      have hne : tripleCount I J K ≠ g.1 := fun h => hg (Subtype.ext h.symm)
      simp [hne]
  · push Not at hmem
    obtain ⟨ℓ₀, hℓ₀⟩ := hmem
    have hlhs : ∏ ℓ : Fin q, S (I ℓ) (J ℓ) (K ℓ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (hS _ _ _ hℓ₀)
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun g _ => ?_
    have hne : tripleCount I J K ≠ g.1 := by
      intro heq
      have hpos : 0 < tripleCount I J K (I ℓ₀, J ℓ₀, K ℓ₀) := by
        unfold tripleCount
        exact Finset.card_pos.mpr ⟨ℓ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hzero : g.1 (I ℓ₀, J ℓ₀, K ℓ₀) = 0 := g.2.1 _ hℓ₀
      rw [heq, hzero] at hpos
      omega
    simp [hne]

/-- `K_{d, q}(S) ∈ L_{Δ, q}` for every `S` with support in `Δ`. -/
theorem tpow_mem_compSpan {F : Type*} [Field F] {d : ℕ}
    {Δ : Finset (Fin d × Fin d × Fin d)} (q : ℕ)
    {S : Tensor F (Fin d) (Fin d) (Fin d)} (hS : HasSupportIn Δ S) :
    Tensor.tpow q S ∈ compSpan F Δ q := by
  rw [tpow_eq_sum_compTensor q hS]
  exact Submodule.sum_mem _ fun g _ =>
    Submodule.smul_mem _ _ (compTensor_mem_compSpan F Δ q g)

/-- The diagonal action of `S_q` on `(F^{d^q})^{⊗ 3}` by permuting coordinates. -/
@[expose] def permAction {R : Type*} {d q : ℕ} (σ : Equiv.Perm (Fin q))
    (T : Tensor R (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) :
    Tensor R (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d) :=
  fun I J K => T (I ∘ σ) (J ∘ σ) (K ∘ σ)

/-- Coordinate evaluation of `permAction`. -/
@[simp]
theorem permAction_apply {R : Type*} {d q : ℕ} (σ : Equiv.Perm (Fin q))
    (T : Tensor R (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d))
    (I J K : Fin q → Fin d) :
    permAction σ T I J K = T (I ∘ σ) (J ∘ σ) (K ∘ σ) :=
  rfl

/-- Additivity of `permAction`. -/
theorem permAction_add {R : Type*} [Add R] {d q : ℕ} (σ : Equiv.Perm (Fin q))
    (S T : Tensor R (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) :
    permAction σ (S + T) = permAction σ S + permAction σ T :=
  rfl

/-- The subspace `((F^{[d]^q})^{⊗ 3})^{S_q}` of `S_q`-invariant tensors. -/
def permInvariantSubmodule (F : Type*) [Field F] (d q : ℕ) :
    Submodule F (Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) where
  carrier := {T | ∀ σ : Equiv.Perm (Fin q), permAction σ T = T}
  add_mem' hS hT σ := by
    funext I J K
    have hS' : _ := congrFun (congrFun (congrFun (hS σ) I) J) K
    have hT' : _ := congrFun (congrFun (congrFun (hT σ) I) J) K
    simp only [permAction] at hS' hT'
    simp only [permAction, Pi.add_apply, hS', hT']
  zero_mem' _ := rfl
  smul_mem' c T hT σ := by
    funext I J K
    have hT' : _ := congrFun (congrFun (congrFun (hT σ) I) J) K
    simp only [permAction] at hT'
    simp only [permAction, Pi.smul_apply, hT']

theorem mem_permInvariantSubmodule_iff {F : Type*} [Field F] {d q : ℕ}
    {T : Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)} :
    T ∈ permInvariantSubmodule F d q ↔ ∀ σ : Equiv.Perm (Fin q), permAction σ T = T :=
  Iff.rfl

/-- **Lemma 9(1):** `T^{(g)}` is the indicator of a single `S_q`-orbit of canonical basis
tensors. -/
theorem lemma9_orbit_indicator (F : Type*) [Zero F] [One F] {d q : ℕ}
    {g : Fin d × Fin d × Fin d → ℕ} {I₀ J₀ K₀ : Fin q → Fin d}
    (h₀ : tripleCount I₀ J₀ K₀ = g) (I J K : Fin q → Fin d) :
    compTensor F q g I J K =
      if ∃ σ : Equiv.Perm (Fin q), I = I₀ ∘ σ ∧ J = J₀ ∘ σ ∧ K = K₀ ∘ σ then 1 else 0 := by
  simp only [compTensor_apply, ← h₀]
  refine if_congr ?_ rfl rfl
  rw [eq_comm, tripleCount_eq_iff_exists_perm]

/-- **Corollary 13 (part 1):** The `S_q`-invariant subspace coincides with `L_{d, q}`
(and the `T^{(g)}` form a basis of it). -/
theorem corollary13_permInvariant_eq_fullCompSpan (F : Type*) [Field F] (d q : ℕ) :
    permInvariantSubmodule F d q = fullCompSpan F d q := by
  apply le_antisymm
  · intro T hT
    have hrep : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        ∃ I J K : Fin q → Fin d, tripleCount I J K = g.1 :=
      fun g => exists_tripleCount_eq g.2.2
    choose I₀ J₀ K₀ hIJK₀ using hrep
    have hT_eq : T = ∑ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        T (I₀ g) (J₀ g) (K₀ g) • compTensor F q g.1 := by
      funext I J K
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply]
      let g₀ : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q :=
        ⟨tripleCount I J K, ⟨fun _ h => absurd (Finset.mem_univ _) h, sum_tripleCount I J K⟩⟩
      rw [Fintype.sum_eq_single g₀]
      · simp only [g₀, ↓reduceIte, mul_one]
        obtain ⟨σ, hI, hJ, hK⟩ := (tripleCount_eq_iff_exists_perm (I₀ g₀) (J₀ g₀) (K₀ g₀) I J K).mp
          (hIJK₀ g₀)
        have hinv := congrFun (congrFun (congrFun (hT σ) (I₀ g₀)) (J₀ g₀)) (K₀ g₀)
        simp only [permAction] at hinv
        calc T I J K = T (I₀ g₀ ∘ σ) (J₀ g₀ ∘ σ) (K₀ g₀ ∘ σ) := by rw [hI, hJ, hK]
          _ = T (I₀ g₀) (J₀ g₀) (K₀ g₀) := hinv
      · intro g hg
        have hne : tripleCount I J K ≠ g.1 := fun h => hg (Subtype.ext h.symm)
        simp [hne]
    rw [hT_eq]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (compTensor_mem_compSpan F Finset.univ q g)
  · rw [fullCompSpan, compSpan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩ σ
    funext I J K
    simp only [permAction, compTensor_apply, tripleCount_comp_perm]

/-- Support of a coordinate tensor as a set of index triples. -/
def tensorSupport {R X Y Z : Type*} [Zero R] (T : Tensor R X Y Z) : Set (X × Y × Z) :=
  {p | T p.1 p.2.1 p.2.2 ≠ 0}

/-- **Corollary 13 (part 2):** Up to rescaling, the composition basis is the unique basis of
`L_{d, q}` consisting of tensors with pairwise disjoint supports. -/
theorem corollary13_unique_disjoint_basis (F : Type*) [Field F] {d q : ℕ} {ι : Type*}
    (b : Module.Basis ι F (fullCompSpan F d q))
    (hdisj : Pairwise fun i j => Disjoint (tensorSupport (b i).1) (tensorSupport (b j).1)) :
    ∀ i : ι, ∃ (g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) (c : F),
      c ≠ 0 ∧ (b i).1 = c • compTensor F q g.1 := by
  classical
  have hsupp : ∀ (v : fullCompSpan F d q)
    (g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q),
      (compBasis F Finset.univ q).repr v g ≠ 0 ↔
        tensorSupport (compTensor F q g.1) ⊆ tensorSupport v.1 := by
    intro v g
    have hv : v.1 = ∑ h : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        (compBasis F Finset.univ q).repr v h • compTensor F q h.1 := by
      have h0 := (compBasis F Finset.univ q).sum_repr v
      have h1 := congrArg Subtype.val h0
      rw [← h1, Submodule.coe_sum]
      simp [compBasis_apply]
    constructor
    · intro hne ⟨I, J, K⟩ hmem
      simp only [tensorSupport, Set.mem_ofPred_eq, compTensor_apply] at hmem ⊢
      have hIJK : tripleCount I J K = g.1 := by
        by_contra h
        simp [h] at hmem
      rw [hv]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply, hIJK]
      rw [Fintype.sum_eq_single g]
      · simpa using hne
      · intro h hh
        have : g.1 ≠ h.1 := fun eq => hh (Subtype.ext eq.symm)
        simp [this]
    · intro hsub
      obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq g.2.2
      have hmem : (I, J, K) ∈ tensorSupport (compTensor F q g.1) := by
        simp [tensorSupport, compTensor_apply, hIJK]
      have hvmem := hsub hmem
      simp only [tensorSupport, Set.mem_ofPred_eq] at hvmem
      rw [hv] at hvmem
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply, hIJK] at hvmem
      rw [Fintype.sum_eq_single g] at hvmem
      · simpa using hvmem
      · intro h hh
        have : g.1 ≠ h.1 := fun eq => hh (Subtype.ext eq.symm)
        simp [this]
  have hcover : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
      ∃ i : ι, (compBasis F Finset.univ q).repr (b i) g ≠ 0 := by
    intro g
    by_contra hall
    push Not at hall
    have hzero : ∀ v : fullCompSpan F d q, (compBasis F Finset.univ q).repr v g = 0 := by
      intro v
      have hv := (b.linearCombination_repr v).symm
      rw [hv, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      change (Finsupp.applyAddHom g) _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Finsupp.applyAddHom, map_smul, hall i]
    have h1 := hzero (compBasis F Finset.univ q g)
    simp at h1
  have huniq : ∀ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
      ∀ i j : ι, (compBasis F Finset.univ q).repr (b i) g ≠ 0 →
        (compBasis F Finset.univ q).repr (b j) g ≠ 0 → i = j := by
    intro g i j hi hj
    by_contra hij
    obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq g.2.2
    have hmem : (I, J, K) ∈ tensorSupport (compTensor F q g.1) := by
      simp [tensorSupport, compTensor_apply, hIJK]
    exact Set.disjoint_left.mp (hdisj hij) ((hsupp (b i) g).mp hi hmem)
      ((hsupp (b j) g).mp hj hmem)
  have hnonempty : ∀ i : ι,
      ∃ g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q,
        (compBasis F Finset.univ q).repr (b i) g ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have h0 : (compBasis F Finset.univ q).repr (b i) = 0 := Finsupp.ext hall
    exact b.ne_zero i ((compBasis F Finset.univ q).repr.map_eq_zero_iff.mp h0)
  let φ : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q → ι :=
    fun g => (hcover g).choose
  have hφ_ne : ∀ g, (compBasis F Finset.univ q).repr (b (φ g)) g ≠ 0 :=
    fun g => (hcover g).choose_spec
  have hφ_surj : Function.Surjective φ := by
    intro i
    obtain ⟨g, hg⟩ := hnonempty i
    exact ⟨g, huniq g (φ g) i (hφ_ne g) hg⟩
  have : Finite ι := Finite.of_surjective φ hφ_surj
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card (Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) =
      Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis (compBasis F Finset.univ q),
      Module.finrank_eq_card_basis b]
  have hφ_inj : Function.Injective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard⟩ |>.1
  intro i
  obtain ⟨g, rfl⟩ := hφ_surj i
  refine ⟨g, (compBasis F Finset.univ q).repr (b (φ g)) g, hφ_ne g, ?_⟩
  have hv := congrArg Subtype.val ((compBasis F Finset.univ q).sum_repr (b (φ g))).symm
  simp only [Submodule.coe_sum, SetLike.val_smul, compBasis_apply] at hv
  rw [hv, Fintype.sum_eq_single g]
  intro h hh
  by_contra hne
  have hcoeff : (compBasis F Finset.univ q).repr (b (φ g)) h ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have heq : φ h = φ g := huniq h (φ h) (φ g) (hφ_ne h) hcoeff
  exact hh (hφ_inj heq)

/-- **Remark 10 (Invariant subspaces defined by marginals of `g`).**
The first, second, and third marginals of `g` define `S_q`-invariant subsets `U₁, U₂, U₃ ⊆ [d]^q`
such that `T^{(g)}` is supported in `U₁ × U₂ × U₃`. -/
def marginal1 {d : ℕ} (g : Fin d × Fin d × Fin d → ℕ) (a : Fin d) : ℕ :=
  ∑ b : Fin d, ∑ c : Fin d, g (a, b, c)

/-- The second marginal of a composition `g` on `[d]^3`. -/
def marginal2 {d : ℕ} (g : Fin d × Fin d × Fin d → ℕ) (b : Fin d) : ℕ :=
  ∑ a : Fin d, ∑ c : Fin d, g (a, b, c)

/-- The third marginal of a composition `g` on `[d]^3`. -/
def marginal3 {d : ℕ} (g : Fin d × Fin d × Fin d → ℕ) (c : Fin d) : ℕ :=
  ∑ a : Fin d, ∑ b : Fin d, g (a, b, c)

/-- Frequency count of coordinate value `a` in a tuple `I : Fin q → Fin d`. -/
def tupleCount {d q : ℕ} (I : Fin q → Fin d) (a : Fin d) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin q => I ℓ = a).card

theorem remark10_marginal_support {F : Type*} [Zero F] [One F] {d q : ℕ}
    (g : Fin d × Fin d × Fin d → ℕ) {I J K : Fin q → Fin d}
    (h : compTensor F q g I J K ≠ 0) :
    tupleCount I = marginal1 g ∧ tupleCount J = marginal2 g ∧ tupleCount K = marginal3 g := by
  have hIJK : tripleCount I J K = g := by
    by_contra hne
    simp [compTensor_apply, hne] at h
  subst hIJK
  refine ⟨funext fun a => ?_, funext fun b => ?_, funext fun c => ?_⟩
  · unfold tupleCount marginal1 tripleCount
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun ℓ : Fin q => I ℓ = a)
      (t := (Finset.univ : Finset (Fin d × Fin d)))
      (f := fun ℓ => (J ℓ, K ℓ)) (fun _ _ => Finset.mem_univ _)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1; ext ℓ; simp [Prod.mk.injEq]
  · unfold tupleCount marginal2 tripleCount
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun ℓ : Fin q => J ℓ = b)
      (t := (Finset.univ : Finset (Fin d × Fin d)))
      (f := fun ℓ => (I ℓ, K ℓ)) (fun _ _ => Finset.mem_univ _)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1; ext ℓ; simp [Prod.mk.injEq, and_left_comm]
  · unfold tupleCount marginal3 tripleCount
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun ℓ : Fin q => K ℓ = c)
      (t := (Finset.univ : Finset (Fin d × Fin d)))
      (f := fun ℓ => (I ℓ, J ℓ)) (fun _ _ => Finset.mem_univ _)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1; ext ℓ; simp [Prod.mk.injEq, and_assoc, and_comm]

/-- **Example 11 (The small Coppersmith-Winograd tensor):**
For `d = 2`, `q = 3`, and `g` assigning `1` on `(0, 0, 1)`, `(0, 1, 0)`, and `(1, 0, 0)` (and `0`
elsewhere), restricting `T^{(g)}` to the marginal-1 tuples
`e a := (fun ℓ => if ℓ = a then 1 else 0)` (`a : Fin 3`) yields the small Coppersmith-Winograd
tensor in `(F^3)^{⊗ 3}`:
`e₀⊗e₁⊗e₂ + e₀⊗e₂⊗e₁ + e₁⊗e₀⊗e₂ + e₁⊗e₂⊗e₀ + e₂⊗e₀⊗e₁ + e₂⊗e₁⊗e₀`. -/
theorem example11_small_cw (F : Type*) [Zero F] [One F] :
    let g : Fin 2 × Fin 2 × Fin 2 → ℕ := fun x =>
      if x = (0, 0, 1) ∨ x = (0, 1, 0) ∨ x = (1, 0, 0) then 1 else 0
    let e : Fin 3 → (Fin 3 → Fin 2) := fun a ℓ => if ℓ = a then 1 else 0
    ∀ a b c : Fin 3,
      compTensor F 3 g (e a) (e b) (e c) = if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0 := by
  intro g e a b c
  simp only [compTensor_apply]
  refine if_congr ?_ rfl rfl
  have hdec : (tripleCount (e a) (e b) (e c) = g) ↔ (∀ x, tripleCount (e a) (e b) (e c) x = g x) :=
    funext_iff
  rw [hdec]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end CompositionBasis

/-! ### Polynomial vanishing, Lemma 14, Proposition 15, and Lemma 9(3) -/

section PolynomialInterpolation

/-- If a field `F` has `q < ENat.card F`, then there exists a `Finset F` of cardinality `q + 1`. -/
theorem exists_finset_card_eq_succ_of_lt_enatCard {F : Type*} {q : ℕ}
    (hq : (q : ENat) < ENat.card F) : ∃ s : Finset F, s.card = q + 1 := by
  by_cases hfin : Finite F
  · have : Fintype F := Fintype.ofFinite F
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hq
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := q + 1)
      (by simp; omega)
    exact ⟨t, ht⟩
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    exact Infinite.exists_subset_card_eq F (q + 1)

/-- A univariate polynomial of degree `≤ q` over a field with `|F| > q` that vanishes everywhere
is identically zero. -/
private theorem polynomial_eq_zero_of_eval_eq_zero {F : Type*} [Field F] {q : ℕ}
    (hq : (q : ENat) < ENat.card F) {p : Polynomial F} (hdeg : p.natDegree ≤ q)
    (heval : ∀ x : F, p.eval x = 0) : p = 0 := by
  by_contra hp
  obtain ⟨s, hs⟩ := exists_finset_card_eq_succ_of_lt_enatCard hq
  have hsub : s.val ⊆ p.roots := by
    intro x hx
    rw [Polynomial.mem_roots hp]
    exact heval x
  have hle : s.card ≤ p.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset s.nodup).mpr hsub)
  have hroots : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

/-- A multivariate polynomial in `n` variables with each individual degree `≤ q` over a field `F`
with `|F| > q` that vanishes identically on `F ^ n` is the zero polynomial. -/
private theorem mvPolynomial_fin_eq_zero_of_eval_eq_zero {F : Type*} [Field F] {q : ℕ}
    (hq : (q : ENat) < ENat.card F) :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) F),
      (∀ i, P.degreeOf i ≤ q) → (∀ v : Fin n → F, MvPolynomial.eval v P = 0) → P = 0
  | 0, P, _, heval => by
    have hP : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      rw [Subsingleton.elim m 0, MvPolynomial.coeff_C, ite_eq_left rfl]
    rw [hP] at heval ⊢
    have h0 : P.coeff 0 = 0 := by simpa using heval Fin.elim0
    rw [h0, map_zero]
  | n + 1, P, hdeg, heval => by
    let Q : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n P
    suffices hQ : Q = 0 by
      exact (MvPolynomial.finSuccEquiv F n).injective (by simpa [Q] using hQ)
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    change Q.coeff k = 0
    refine mvPolynomial_fin_eq_zero_of_eval_eq_zero hq (Q.coeff k) ?_ ?_
    · intro i
      have hle : (Q.coeff k).degreeOf i ≤ P.degreeOf i.succ := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm => ?_
        have hmem : Finsupp.cons k m ∈ P.support :=
          (MvPolynomial.mem_support_coeff_finSuccEquiv).mp hm
        exact (Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s i.succ) hmem).trans_eq' (by simp)
      exact hle.trans (hdeg i.succ)
    · intro v
      let pv : Polynomial F := Q.map (MvPolynomial.eval v)
      have hpv_deg : pv.natDegree ≤ q := by
        refine Polynomial.natDegree_map_le.trans ?_
        have hdeg0 : Q.natDegree ≤ P.degreeOf 0 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro m hm
          by_contra hne
          have hmem : m ∈ Q.support := Polynomial.mem_support_iff.mpr hne
          rw [show Q.support = Finset.image (fun s : Fin (n + 1) →₀ ℕ => s 0) P.support from
            MvPolynomial.support_finSuccEquiv P] at hmem
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hmem
          have hle : s 0 ≤ P.degreeOf 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s 0) hs
          omega
        exact hdeg0.trans (hdeg 0)
      have hpv_zero : ∀ x : F, pv.eval x = 0 := by
        intro x
        rw [show pv.eval x = MvPolynomial.eval (Fin.cons x v) P from
          (MvPolynomial.eval_eq_eval_mv_eval' v x P).symm]
        exact heval (Fin.cons x v)
      have hpv : pv = 0 := polynomial_eq_zero_of_eval_eq_zero hq hpv_deg hpv_zero
      have hck := congrArg (fun r : Polynomial F => r.coeff k) hpv
      simpa [pv] using hck

/-- **Multivariate polynomial vanishing lemma:** Over a field `F` with `|F| > q`, any polynomial
`P : MvPolynomial σ F` of total degree `≤ q` (on a finite variable set `σ`) that vanishes at all
points of `σ → F` is identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero {F σ : Type*} [Field F] [Finite σ] {q : ℕ}
    (hq : (q : ENat) < ENat.card F) {P : MvPolynomial σ F}
    (hdeg : P.totalDegree ≤ q) (heval : ∀ v : σ → F, MvPolynomial.eval v P = 0) : P = 0 := by
  have : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let P' : MvPolynomial (Fin (Fintype.card σ)) F := MvPolynomial.rename e P
  have hP'_zero : P' = 0 := by
    refine mvPolynomial_fin_eq_zero_of_eval_eq_zero hq P' ?_ ?_
    · intro i
      have h1 : P'.degreeOf i ≤ P'.totalDegree := MvPolynomial.degreeOf_le_totalDegree P' i
      have h2 : P'.totalDegree ≤ P.totalDegree := MvPolynomial.totalDegree_rename_le e P
      exact h1.trans (h2.trans hdeg)
    · intro v
      rw [show MvPolynomial.eval v P' = MvPolynomial.eval (v ∘ e) P by
        simp [P', MvPolynomial.eval_rename]]
      exact heval (v ∘ e)
  exact MvPolynomial.rename_injective e e.injective (by simpa [P'] using hP'_zero)

/-- Convert a composition `g : Comp Δ q` to an exponent vector `Δ →₀ ℕ` of degree `q`. -/
noncomputable def compToFinsupp {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} {q : ℕ}
    (g : Comp Δ q) : {m : {x // x ∈ Δ} →₀ ℕ // m.degree = q} :=
  ⟨Finsupp.equivFunOnFinite.symm (fun x => g.1 x.1), by
    rw [Finsupp.degree_eq_sum]
    change ∑ x ∈ Δ.attach, g.1 x.1 = q
    rw [Finset.sum_attach Δ g.1]
    exact (Finset.sum_subset (Finset.subset_univ Δ) fun x _ hx => g.2.1 x hx).trans g.2.2⟩

/-- Convert an exponent vector `m : {x // x ∈ Δ} →₀ ℕ` of degree `q` back to `Comp Δ q`. -/
def finsuppToComp {d : ℕ} {Δ : Finset (Fin d × Fin d × Fin d)} {q : ℕ}
    (m : {m : {x // x ∈ Δ} →₀ ℕ // m.degree = q}) : Comp Δ q :=
  ⟨fun x => if hx : x ∈ Δ then m.1 ⟨x, hx⟩ else 0,
    ⟨fun _ hx => dite_eq_right hx, by
      rw [← Finset.sum_subset (Finset.subset_univ Δ) (fun _ _ hx => dite_eq_right hx),
        ← Finset.sum_attach Δ]
      have h1 : ∑ x ∈ Δ.attach, (if hx : x.1 ∈ Δ then m.1 ⟨x.1, hx⟩ else 0) =
          ∑ x : {x // x ∈ Δ}, m.1 x :=
        Finset.sum_congr rfl fun x _ => by simp [x.2]
      rw [h1, ← Finsupp.degree_eq_sum]
      exact m.2⟩⟩

/-- Equivalence between `Comp Δ q` and degree-`q` exponent vectors on `Δ`. -/
noncomputable def compEquivFinsupp {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Comp Δ q ≃ {m : {x // x ∈ Δ} →₀ ℕ // m.degree = q} where
  toFun := compToFinsupp
  invFun := finsuppToComp
  left_inv g := by
    apply Subtype.ext
    funext x
    simp only [finsuppToComp, compToFinsupp]
    split_ifs with hx
    · exact Finsupp.equivFunOnFinite_symm_apply_apply (fun y : {x // x ∈ Δ} => g.1 y.1) ⟨x, hx⟩
    · exact (g.2.1 x hx).symm
  right_inv m := by
    apply Subtype.ext
    ext x
    simp [compToFinsupp, finsuppToComp]

/-- The linear map `L_{Δ, q}^* → MvPolynomial.homogeneousSubmodule Δ F q` sending a linear form
`l` to `∑ g, l(T^{(g)}) X^g`. -/
noncomputable def dualToHomogPoly (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Module.Dual F (compSpan F Δ q) →ₗ[F] MvPolynomial.homogeneousSubmodule {x // x ∈ Δ} F q where
  toFun l := ⟨∑ g : Comp Δ q,
      l ⟨compTensor F q g.1, compTensor_mem_compSpan F Δ q g⟩ •
        MvPolynomial.monomial (compToFinsupp g).1 1,
    Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_monomial (1 : F) (compToFinsupp g).2)⟩
  map_add' l₁ l₂ := by
    apply Subtype.ext
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c l := by
    apply Subtype.ext
    simp [Finset.smul_sum, smul_smul]

/-- Evaluating `dualToHomogPoly F Δ q l` at a tensor `S` with support in `Δ` gives
`l (K_{d, q}(S))`. -/
theorem eval_dualToHomogPoly {F : Type*} [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ)
    (l : Module.Dual F (compSpan F Δ q))
    {S : Tensor F (Fin d) (Fin d) (Fin d)} (hS : HasSupportIn Δ S) :
    MvPolynomial.eval (fun x : {x // x ∈ Δ} => S x.1.1 x.1.2.1 x.1.2.2)
        (dualToHomogPoly F Δ q l).1 =
      l ⟨Tensor.tpow q S, tpow_mem_compSpan q hS⟩ := by
  have htpow : (⟨Tensor.tpow q S, tpow_mem_compSpan q hS⟩ : compSpan F Δ q) =
      ∑ g : Comp Δ q, tensorMonomial S g.1 •
        (⟨compTensor F q g.1, compTensor_mem_compSpan F Δ q g⟩ : compSpan F Δ q) := by
    apply Subtype.ext
    simpa [Submodule.coe_sum] using tpow_eq_sum_compTensor q hS
  rw [htpow, map_sum]
  simp only [dualToHomogPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.eval_monomial, mul_comm]
  congr 1
  unfold tensorMonomial
  rw [← Finset.prod_subset (Finset.subset_univ Δ) (fun x _ hx => by rw [g.2.1 x hx, pow_zero])]
  rw [← Finset.prod_attach Δ]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [compToFinsupp]

/-- `dualToHomogPoly F Δ q` is bijective. -/
theorem bijective_dualToHomogPoly (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Function.Bijective (dualToHomogPoly F Δ q) := by
  refine ⟨?_, ?_⟩
  · intro l₁ l₂ h
    have hcoeff : ∀ g : Comp Δ q,
        l₁ ⟨compTensor F q g.1, compTensor_mem_compSpan F Δ q g⟩ =
          l₂ ⟨compTensor F q g.1, compTensor_mem_compSpan F Δ q g⟩ := by
      intro g
      have h1 := congrArg (fun p => p.1.coeff (compToFinsupp g).1) h
      simp only [dualToHomogPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial] at h1
      rw [Fintype.sum_eq_single g, Fintype.sum_eq_single g] at h1
      · simpa using h1
      · intro g' hg'
        have hne : (compToFinsupp g').1 ≠ (compToFinsupp g).1 :=
          fun eq => hg' ((compEquivFinsupp Δ q).injective (Subtype.ext eq))
        simp [hne]
      · intro g' hg'
        have hne : (compToFinsupp g').1 ≠ (compToFinsupp g).1 :=
          fun eq => hg' ((compEquivFinsupp Δ q).injective (Subtype.ext eq))
        simp [hne]
    exact (compBasis F Δ q).ext fun g => by
      have hbg : compBasis F Δ q g =
          ⟨compTensor F q g.1, compTensor_mem_compSpan F Δ q g⟩ :=
        Subtype.ext (compBasis_apply F Δ q g)
      rw [hbg]
      exact hcoeff g
  · rintro ⟨P, hP⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hP
    let l : Module.Dual F (compSpan F Δ q) :=
      (compBasis F Δ q).constr F (fun g => P.coeff (compToFinsupp g).1)
    refine ⟨l, Subtype.ext ?_⟩
    simp only [dualToHomogPoly, LinearMap.coe_mk, AddHom.coe_mk]
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    by_cases hm : m.degree = q
    · let g₀ : Comp Δ q := finsuppToComp ⟨m, hm⟩
      have hg₀ : (compToFinsupp g₀).1 = m := by
        have := (compEquivFinsupp Δ q).apply_symm_apply ⟨m, hm⟩
        exact congrArg Subtype.val this
      rw [Fintype.sum_eq_single g₀]
      · simp only [hg₀, ↓reduceIte, mul_one, l]
        have hbg₀ : (⟨compTensor F q g₀.1, compTensor_mem_compSpan F Δ q g₀⟩ :
            compSpan F Δ q) = compBasis F Δ q g₀ :=
          Subtype.ext (compBasis_apply F Δ q g₀).symm
        rw [hbg₀]
        simp [hg₀]
      · intro g hg
        have hne : (compToFinsupp g).1 ≠ m := by
          intro eq
          apply hg
          exact (compEquivFinsupp Δ q).injective (Subtype.ext (eq.trans hg₀.symm))
        simp [hne]
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hdeg : m.degree = q := by
          have hw := hP hne
          rw [Finsupp.degree_eq_weight_one]
          exact hw
        exact hm hdeg
      · intro g _
        have hne : (compToFinsupp g).1 ≠ m := fun eq => hm (eq ▸ (compToFinsupp g).2)
        simp [hne]

/-- `dualToHomogPoly F Δ q` is a linear isomorphism
`L_{Δ, q}^* ≃ₗ[F] homogeneousSubmodule Δ F q`. -/
noncomputable def dualEquivHomogPoly (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) (q : ℕ) :
    Module.Dual F (compSpan F Δ q) ≃ₗ[F] MvPolynomial.homogeneousSubmodule {x // x ∈ Δ} F q :=
  LinearEquiv.ofBijective (dualToHomogPoly F Δ q) (bijective_dualToHomogPoly F Δ q)

/-- The subspace `F^Δ` of tensors in `F^{d × d × d}` supported in `Δ`. -/
def supportedSubspace (F : Type*) [Field F] {d : ℕ} (Δ : Finset (Fin d × Fin d × Fin d)) :
    Submodule F (Tensor F (Fin d) (Fin d) (Fin d)) where
  carrier := {S | HasSupportIn Δ S}
  add_mem' hS hT i j k h := by simp [hS i j k h, hT i j k h]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c S hS i j k h := by simp [hS i j k h]

/-- Membership in `supportedSubspace F Δ` is `HasSupportIn Δ`. -/
theorem mem_supportedSubspace_iff {F : Type*} [Field F] {d : ℕ}
    {Δ : Finset (Fin d × Fin d × Fin d)} {S : Tensor F (Fin d) (Fin d) (Fin d)} :
    S ∈ supportedSubspace F Δ ↔ HasSupportIn Δ S := by
  unfold supportedSubspace; rfl

/-- **Lemma 14 (Dual space of homogeneous polynomials).**
When `|F| > q`, the map `l ↦ (S ↦ l(K_{d, q}(S)))` is an isomorphism of vector spaces from
`L_{Δ, q}^*` onto the space of functions on `F^Δ` given by homogeneous polynomials of degree `q`
(and `l ↦ l ∘ K_{d, q}` is injective). -/
theorem lemma14_dual_eval_injective {F : Type*} [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) {q : ℕ} (hq : (q : ENat) < ENat.card F) :
    Function.Injective (fun l : Module.Dual F (compSpan F Δ q) =>
      fun S : supportedSubspace F Δ =>
        l ⟨Tensor.tpow q S.1, tpow_mem_compSpan q (mem_supportedSubspace_iff.mp S.2)⟩) := by
  intro l₁ l₂ heq
  apply (bijective_dualToHomogPoly F Δ q).1
  apply Subtype.ext
  have hsub_zero : (dualToHomogPoly F Δ q (l₁ - l₂)).1 = 0 := by
    refine mvPolynomial_eq_zero_of_eval_eq_zero hq ?_ ?_
    · exact MvPolynomial.IsHomogeneous.totalDegree_le
        ((MvPolynomial.mem_homogeneousSubmodule q _).mp (dualToHomogPoly F Δ q (l₁ - l₂)).2)
    · intro v
      let S : Tensor F (Fin d) (Fin d) (Fin d) :=
        fun i j k => if h : (i, j, k) ∈ Δ then v ⟨(i, j, k), h⟩ else 0
      have hS : HasSupportIn Δ S := fun i j k h => dite_eq_right h
      have hv : (fun x : {x // x ∈ Δ} => S x.1.1 x.1.2.1 x.1.2.2) = v := by
        funext ⟨⟨i, j, k⟩, h⟩
        simp [S, h]
      rw [← hv, eval_dualToHomogPoly Δ q (l₁ - l₂) hS]
      have hpt := congrFun heq ⟨S, mem_supportedSubspace_iff.mpr hS⟩
      simp [hpt]
  have hdiff : (dualToHomogPoly F Δ q l₁).1 - (dualToHomogPoly F Δ q l₂).1 = 0 := by
    simpa [map_sub] using hsub_zero
  exact sub_eq_zero.mp hdiff

/-- **Lemma 14 (Isomorphism form):** The linear map `l ↦ l ∘ K_{d, q}` induces an isomorphism
between `L_{Δ, q}^*` and the subspace of functions `F^Δ → F` represented by homogeneous
polynomials of degree `q`. -/
noncomputable def lemma14_dualEquivPolyFun (F : Type*) [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) {q : ℕ} (hq : (q : ENat) < ENat.card F) :
    Module.Dual F (compSpan F Δ q) ≃ₗ[F]
      LinearMap.range
        (show Module.Dual F (compSpan F Δ q) →ₗ[F] (supportedSubspace F Δ → F) from
          { toFun := fun l S =>
              l ⟨Tensor.tpow q S.1, tpow_mem_compSpan q (mem_supportedSubspace_iff.mp S.2)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }) :=
  LinearEquiv.ofInjective _ (lemma14_dual_eval_injective Δ hq)

/-- **Proposition 15 (Support-localized version):** Whenever `|F| > q`, `L_{Δ, q}` is the linear
span of the image `K_{d, q}(F^Δ)`. -/
theorem proposition15_span_tpow_supported {F : Type*} [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) {q : ℕ} (hq : (q : ENat) < ENat.card F) :
    Submodule.span F {T | ∃ S : Tensor F (Fin d) (Fin d) (Fin d),
        HasSupportIn Δ S ∧ T = Tensor.tpow q S} = compSpan F Δ q := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    exact tpow_mem_compSpan q hS
  · set M : Submodule F (compSpan F Δ q) :=
      Submodule.span F {v : compSpan F Δ q | ∃ S : Tensor F (Fin d) (Fin d) (Fin d),
        HasSupportIn Δ S ∧ v.1 = Tensor.tpow q S}
    suffices hM : M = ⊤ by
      intro x hx
      have hmem : (⟨x, hx⟩ : compSpan F Δ q) ∈ M := by rw [hM]; trivial
      have hmap : M.map (compSpan F Δ q).subtype =
          Submodule.span F {T | ∃ S : Tensor F (Fin d) (Fin d) (Fin d),
            HasSupportIn Δ S ∧ T = Tensor.tpow q S} := by
        rw [Submodule.map_span]
        congr 1
        ext T
        simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨S, hS, hEq⟩, rfl⟩
          exact ⟨S, hS, hEq⟩
        · rintro ⟨S, hS, rfl⟩
          exact ⟨⟨Tensor.tpow q S, tpow_mem_compSpan q hS⟩, ⟨S, hS, rfl⟩, rfl⟩
      rw [← hmap]
      exact ⟨⟨x, hx⟩, hmem, rfl⟩
    by_contra hne
    have hlt : M < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨v, _, hv⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨l, hlv, hlM⟩ := Submodule.exists_le_ker_of_notMem hv
    have hl0 : l = 0 := by
      apply lemma14_dual_eval_injective Δ hq
      funext S
      have hS := mem_supportedSubspace_iff.mp S.2
      have hmem : (⟨Tensor.tpow q S.1, tpow_mem_compSpan q hS⟩ : compSpan F Δ q) ∈ M :=
        Submodule.subset_span ⟨S.1, hS, rfl⟩
      exact hlM hmem
    exact hlv (by simp [hl0])

/-- **Proposition 15 (Full space):** Whenever `|F| > q`, `L_{d, q}` is the linear span of the
image of `K_{d, q}`. -/
theorem proposition15_span_tpow {F : Type*} [Field F] (d : ℕ) {q : ℕ}
    (hq : (q : ENat) < ENat.card F) :
    Submodule.span F (Set.range (Tensor.tpow q :
        Tensor F (Fin d) (Fin d) (Fin d) → _)) = fullCompSpan F d q := by
  rw [fullCompSpan, ← proposition15_span_tpow_supported Finset.univ hq]
  congr 1
  ext T
  simp [hasSupportIn_univ, eq_comm]

/-- **Equation (8):** When `|F| > q`, every composition basis tensor `T^{(g)}` (`g ∈ C_q^Δ`) is a
linear combination of at most `|C_q^Δ|` tensors of the form `S ^ ⊠ q` with `S ∈ F^Δ`. -/
theorem exists_compTensor_eq_sum_tpow {F : Type*} [Field F] {d : ℕ}
    (Δ : Finset (Fin d × Fin d × Fin d)) {q : ℕ} (hq : (q : ENat) < ENat.card F) :
    ∃ (S : Comp Δ q → Tensor F (Fin d) (Fin d) (Fin d)),
      (∀ f, HasSupportIn Δ (S f)) ∧
      ∀ g : Comp Δ q, ∃ lam : Comp Δ q → F,
        compTensor F q g.1 = ∑ f : Comp Δ q, lam f • Tensor.tpow q (S f) := by
  classical
  let gen : Set (compSpan F Δ q) :=
    {v | ∃ S : Tensor F (Fin d) (Fin d) (Fin d), HasSupportIn Δ S ∧ v.1 = Tensor.tpow q S}
  have hspan : Submodule.span F gen = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v.1 ∈ Submodule.span F {T | ∃ S : Tensor F (Fin d) (Fin d) (Fin d),
        HasSupportIn Δ S ∧ T = Tensor.tpow q S} := by
      rw [proposition15_span_tpow_supported Δ hq]
      exact v.2
    have hmap : (Submodule.span F gen).map (compSpan F Δ q).subtype =
        Submodule.span F {T | ∃ S : Tensor F (Fin d) (Fin d) (Fin d),
          HasSupportIn Δ S ∧ T = Tensor.tpow q S} := by
      rw [Submodule.map_span]
      congr 1
      ext T
      simp only [gen, Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨S, hS, hEq⟩, rfl⟩; exact ⟨S, hS, hEq⟩
      · rintro ⟨S, hS, rfl⟩
        exact ⟨⟨Tensor.tpow q S, tpow_mem_compSpan q hS⟩, ⟨S, hS, rfl⟩, rfl⟩
    rw [← hmap] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    exact (Subtype.ext hwv) ▸ hw
  obtain ⟨t, ht_sub, hspan_t, hli_t⟩ := exists_linearIndependent F gen
  rw [hspan] at hspan_t
  let bt : Module.Basis t F (compSpan F Δ q) :=
    Module.Basis.mk hli_t (le_of_eq (by simpa [Subtype.range_coe_subtype] using hspan_t.symm))
  have : Finite t := by
    have : FiniteDimensional F (compSpan F Δ q) :=
      Module.Finite.of_basis (compBasis F Δ q)
    exact Module.Finite.finite_basis bt
  have : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card (Comp Δ q) = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis (compBasis F Δ q), Module.finrank_eq_card_basis bt]
  let e : Comp Δ q ≃ t := Fintype.equivOfCardEq hcard
  have hmem_gen : ∀ f : Comp Δ q, (e f).1 ∈ gen := fun f => ht_sub (e f).2
  choose S hS_supp hS_eq using hmem_gen
  refine ⟨S, hS_supp, fun g => ?_⟩
  let v : compSpan F Δ q := ⟨compTensor F q g.1, compTensor_mem_compSpan F Δ q g⟩
  refine ⟨fun f => bt.repr v (e f), ?_⟩
  have hv := congrArg Subtype.val (bt.sum_repr v).symm
  simp only [Submodule.coe_sum, SetLike.val_smul] at hv
  change v.1 = _
  rw [hv]
  refine (Fintype.sum_equiv e.symm _ _ fun x => ?_).trans rfl
  simp only [bt, Module.Basis.coe_mk, Equiv.apply_symm_apply]
  rw [← hS_eq (e.symm x), Equiv.apply_symm_apply]

/-- **Lemma 9(3):** When `|F| > q`, the nonzero tensors in `span(im K_{d, q})` with
inclusion-minimal support are precisely the nonzero scalar multiples of `T^{(g)}`. -/
theorem lemma9_minimal_support {F : Type*} [Field F] {d q : ℕ}
    (hq : (q : ENat) < ENat.card F)
    (T : Tensor F (Fin q → Fin d) (Fin q → Fin d) (Fin q → Fin d)) :
    (T ∈ Submodule.span F (Set.range (Tensor.tpow q :
        Tensor F (Fin d) (Fin d) (Fin d) → _)) ∧
      T ≠ 0 ∧
      ∀ S ∈ Submodule.span F (Set.range (Tensor.tpow q :
        Tensor F (Fin d) (Fin d) (Fin d) → _)),
        S ≠ 0 → tensorSupport S ⊆ tensorSupport T → tensorSupport S = tensorSupport T) ↔
      ∃ (g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q) (c : F),
        c ≠ 0 ∧ T = c • compTensor F q g.1 := by
  rw [proposition15_span_tpow d hq]
  have hsupp : ∀ (v : fullCompSpan F d q)
    (g : Comp (Finset.univ : Finset (Fin d × Fin d × Fin d)) q),
      (compBasis F Finset.univ q).repr v g ≠ 0 ↔
        tensorSupport (compTensor F q g.1) ⊆ tensorSupport v.1 := by
    intro v g
    have hv := congrArg Subtype.val ((compBasis F Finset.univ q).sum_repr v).symm
    simp only [Submodule.coe_sum, SetLike.val_smul, compBasis_apply] at hv
    constructor
    · intro hne ⟨I, J, K⟩ hmem
      simp only [tensorSupport, Set.mem_ofPred_eq, compTensor_apply] at hmem ⊢
      have hIJK : tripleCount I J K = g.1 := by
        by_contra h; simp [h] at hmem
      rw [hv]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply, hIJK]
      rw [Fintype.sum_eq_single g]
      · simpa using hne
      · intro h hh
        have : g.1 ≠ h.1 := fun eq => hh (Subtype.ext eq.symm)
        simp [this]
    · intro hsub
      obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq g.2.2
      have hvmem := hsub (by simp [tensorSupport, compTensor_apply, hIJK] :
        (I, J, K) ∈ tensorSupport (compTensor F q g.1))
      simp only [tensorSupport, Set.mem_ofPred_eq] at hvmem
      rw [hv] at hvmem
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compTensor_apply, hIJK] at hvmem
      rw [Fintype.sum_eq_single g] at hvmem
      · simpa using hvmem
      · intro h hh
        have : g.1 ≠ h.1 := fun eq => hh (Subtype.ext eq.symm)
        simp [this]
  constructor
  · rintro ⟨hTmem, hTne, hmin⟩
    let v : fullCompSpan F d q := ⟨T, hTmem⟩
    have hvne : v ≠ 0 := fun h => hTne (congrArg Subtype.val h)
    have ⟨g, hg⟩ : ∃ g, (compBasis F Finset.univ q).repr v g ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvne ((compBasis F Finset.univ q).repr.map_eq_zero_iff.mp (Finsupp.ext hall))
    have hsub : tensorSupport (compTensor F q g.1) ⊆ tensorSupport T := (hsupp v g).mp hg
    have heq_supp := hmin (compTensor F q g.1) (compTensor_mem_compSpan F Finset.univ q g)
      (compTensor_ne_zero F g.2.2) hsub
    refine ⟨g, (compBasis F Finset.univ q).repr v g, hg, ?_⟩
    have hv := congrArg Subtype.val ((compBasis F Finset.univ q).sum_repr v).symm
    simp only [Submodule.coe_sum, SetLike.val_smul, compBasis_apply] at hv
    change v.1 = _
    rw [hv, Fintype.sum_eq_single g]
    intro h hh
    by_contra hne
    have hcoeff : (compBasis F Finset.univ q).repr v h ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq h.2.2
    have hmem : (I, J, K) ∈ tensorSupport T := (hsupp v h).mp hcoeff (by
      simp [tensorSupport, compTensor_apply, hIJK])
    rw [← heq_supp] at hmem
    simp only [tensorSupport, Set.mem_ofPred_eq, compTensor_apply, hIJK] at hmem
    have : h.1 ≠ g.1 := fun eq => hh (Subtype.ext eq)
    simp [this] at hmem
  · rintro ⟨g, c, hc, rfl⟩
    refine ⟨Submodule.smul_mem _ _ (compTensor_mem_compSpan F Finset.univ q g),
      smul_ne_zero hc (compTensor_ne_zero F g.2.2), ?_⟩
    intro S hS hSne hsub
    have hsupp_smul : tensorSupport (c • compTensor F q g.1) =
        tensorSupport (compTensor F q g.1) := by
      ext ⟨I, J, K⟩
      simp [tensorSupport, hc]
    rw [hsupp_smul] at hsub ⊢
    let w : fullCompSpan F d q := ⟨S, hS⟩
    have ⟨h, hh⟩ : ∃ h, (compBasis F Finset.univ q).repr w h ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hSne (congrArg Subtype.val ((compBasis F Finset.univ q).repr.map_eq_zero_iff.mp
        (Finsupp.ext hall)))
    obtain ⟨I, J, K, hIJK⟩ := exists_tripleCount_eq h.2.2
    have hmem : (I, J, K) ∈ tensorSupport (compTensor F q g.1) :=
      hsub ((hsupp w h).mp hh (by simp [tensorSupport, compTensor_apply, hIJK]))
    simp only [tensorSupport, Set.mem_ofPred_eq, compTensor_apply, hIJK] at hmem
    have hhg : h = g := Subtype.ext (by by_contra hne; simp [hne] at hmem)
    subst hhg
    exact Set.Subset.antisymm hsub ((hsupp w h).mp hh)

end PolynomialInterpolation

end Papers.lipics_itcs_2025_64
