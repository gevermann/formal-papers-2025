module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton Sawczuk, Edinah Gnang, "Two Proofs
   of the Hamiltonian Cycle Identity", arXiv:2510.02473 (v1), https://arxiv.org/abs/2510.02473v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02473.Defs
public import Papers.arxiv_2510_02473.DifferentialOperator
public import Papers.arxiv_2510_02473.SymbolicBackground

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Hamiltonian Path Polynomial Identity

Formalizes the Hamiltonian path polynomial identity and its symbolic proof from the closing part of
Section 3 of Sawczuk and Gnang, *Two Proofs of the Hamiltonian Cycle Identity*
(`arXiv:2510.02473v1`, lines 617–678), under standard Lean axioms:

1. **Derivative Formula for Functional `(i, j)`-Paths**:
   Using Tutte's Directed Matrix-Tree Theorem (`treePoly_rooted_eq_det_submatrix`) and an exact
   combinatorial characterization of functional `(i, j)`-paths among `j`-rooted functional trees by
   their in-degree exponent sequence (`isFunctionalPathFromTo_iff_sum_single_eq`), we show that
   applying `finsetPDeriv (Finset.univ.erase i)` to the `{j}ᶜ`-principal minor of the
   indeterminate-weighted outgoing Laplacian of `weightedXMatrix A` extracts the symbolic listing of
   `functionalPathFromToSet i j` (`hamPathPoly_pair_eq_finsetPDeriv`,
   `hamPathPoly_eq_sum_finsetPDeriv`).
2. **Algebraic Expansion and Hamiltonian Path Identity**:
   Expanding via `principalMinor_add_diagonal` and `multivariable_product_rule`, eliminating off-
   diagonal derivative terms by variable-support and homogeneity bounds, identifying the diagonal
   minor derivative with `rectPermanent`, and reindexing by complement sets `T = Sᶜ` yields the
   pairwise identity `hamPathIdentity_pair` and the full Hamiltonian path polynomial identities
   `hamPathIdentity`, `hamPathIdentity_sum_sets`, `hamPathIdentity_diag_eq_zero`,
   `hamPathIdentity_nontrivial`, and `hamPathIdentity_fin`.

Low-order explicit evaluations (`Fin 1`, `Fin 2`, `Fin 3`) and the concrete `2 × 2` counterexamples
for unordered `{i, j}` pairs live in `Papers.arxiv_2510_02473.LowOrderEvaluations`.

## Main declarations

- `Papers.arxiv_2510_02473.isFunctionalPathFromTo_iff_sum_single_eq`
- `Papers.arxiv_2510_02473.hamPathPoly_pair_eq_finsetPDeriv`,
  `Papers.arxiv_2510_02473.hamPathPoly_eq_sum_finsetPDeriv`
- `Papers.arxiv_2510_02473.hamPathIdentity_pair`,
  `Papers.arxiv_2510_02473.hamPathIdentity`,
  `Papers.arxiv_2510_02473.hamPathIdentity_sum_sets`,
  `Papers.arxiv_2510_02473.hamPathIdentity_diag_eq_zero`,
  `Papers.arxiv_2510_02473.hamPathIdentity_nontrivial`,
  `Papers.arxiv_2510_02473.hamPathIdentity_fin`

## Source correspondence

Corresponds to `main.tex` (lines 617–678):
- Theorem (`main.tex:619–624`, `674–677`): `hamPathIdentity`, `hamPathIdentity_sum_sets`,
  `hamPathIdentity_diag_eq_zero`, `hamPathIdentity_nontrivial`, `hamPathIdentity_fin`
- Proof step 1 (`main.tex:628–639`): `isFunctionalPathFromTo_iff_sum_single_eq`,
  `hamPathPoly_pair_eq_finsetPDeriv`, `hamPathPoly_eq_sum_finsetPDeriv`
- Proof step 2 (`main.tex:640–673`): `hamPathIdentity_pair`

## Formalization Notes

- In `main.tex:622` and `main.tex:676`, the subscript `\{i, j\} \subseteq T \subseteq [n]` is
  written with set braces, whereas the summand
  `a_{j,j} \det(-A)_{[n] \setminus T} \mathrm{per}(A)_{T \setminus \{j\}, T \setminus \{i\}}` is
  asymmetric in `i` and `j` and the proof (`main.tex:628–672`) sums over all ordered pairs
  `(i, j) \in [n]^2` satisfying `i \in T` and `j \in T` (with diagonal terms `i = j` canceling to
  `0` for `n \ge 2` by `hamPathIdentity_diag_eq_zero`, while for `n = 1` the single `i = j` term
  equals `a_{1,1}`). Interpreting `\{i, j\}` as unordered pairs fails already at `n = 2` for every
  choice of ordered pair representative (`hamPathPoly_unordered_pair_counterexample` and
  `hamPathPoly_unordered_rep_counterexample` in `LowOrderEvaluations.lean`; see
  `README.md#formalization-notes`).
- In the intermediate display `main.tex:672`, `\det(-A\mathrm{diag}(\boldsymbol{x}))_S` retains
  `\mathrm{diag}(\boldsymbol{x})` after differentiating, corrected to `\det(-A)_{[n] \setminus T}`
  on `main.tex:676`.
-/

public section

namespace Papers.arxiv_2510_02473

open Finset Function
open scoped Matrix

/-! ### Degree and Monomial Helpers -/

section MonomialHelpers

variable {ι R : Type*}

private lemma prod_X_apply_eq_monomial {α : Type*} [CommSemiring R]
    (U : Finset α) (g : α → ι) :
    (∏ u ∈ U, (MvPolynomial.X (g u) : MvPolynomial ι R)) =
      MvPolynomial.monomial (∑ u ∈ U, Finsupp.single (g u) 1) (1 : R) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_apply_weight {α : Type*} (U : Finset α) (g : α → ι) :
    (∑ u ∈ U, Finsupp.single (g u) 1).sum (fun _ k ↦ k) = #U := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]
    omega

private lemma sum_single_eq_card_filter {α : Type*} [DecidableEq ι]
    (U : Finset α) (g : α → ι) (w : ι) :
    (∑ u ∈ U, Finsupp.single (g u) 1) w = #(U.filter fun u ↦ g u = w) := by
  change (Finsupp.applyAddHom w) (∑ u ∈ U, Finsupp.single (g u) 1) = _
  rw [map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]

private lemma isHomogeneous_linear_sum [CommSemiring R] (V : Finset ι) (c : ι → R) :
    (∑ v ∈ V, MvPolynomial.C (c v) * MvPolynomial.X v).IsHomogeneous 1 := by
  classical
  induction V using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero ι R 1
  | @insert v V hv ih =>
    rw [Finset.sum_insert hv]
    exact (MvPolynomial.isHomogeneous_C_mul_X (c v) v).add ih

private lemma isHomogeneous_principalMinor_diag_weightedX [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (U : Finset ι) :
    ((Matrix.diagonal (weightedXMatrix A *ᵥ 1)).principalMinor U).IsHomogeneous #U := by
  rw [principalMinor_diagonal]
  have h1 : ∀ u ∈ U, ((weightedXMatrix A *ᵥ 1) u).IsHomogeneous 1 := fun u _ ↦ by
    rw [weightedXMatrix_mulVec_one]
    exact isHomogeneous_linear_sum Finset.univ (fun v ↦ A u v)
  simpa using
    MvPolynomial.IsHomogeneous.prod U (fun u ↦ (weightedXMatrix A *ᵥ 1) u) (fun _ ↦ 1) h1

end MonomialHelpers

/-! ### Derivative Formula for Functional `(i, j)`-Paths -/

section DerivativeFormula

variable {ι R : Type*}

/-- Among functional trees `f : ι → ι` rooted at `j`, `f` is a functional `(i, j)`-path if and only
if the non-loop target multi-index `∑ v ∈ Finset.univ.erase j, Finsupp.single (f v) 1` equals
`∑ w ∈ Finset.univ.erase i, Finsupp.single w 1` (so `i` has in-degree `0`, `j` has total in-degree
`2` including its self-loop, and every other vertex has in-degree `1`). -/
theorem isFunctionalPathFromTo_iff_sum_single_eq [Fintype ι] [DecidableEq ι]
    {i j : ι} {f : ι → ι} (hf : IsFunctionalTreeRootedAt j f) :
    IsFunctionalPathFromTo i j f ↔
      (∑ v ∈ Finset.univ.erase j, Finsupp.single (f v) 1) =
        ∑ w ∈ Finset.univ.erase i, Finsupp.single w 1 := by
  classical
  have hf_pair := (isFunctionalTreeRootedAt_iff j f).mp hf
  have hroot : f j = j := hf_pair.1
  have hreach : ∀ v : ι, ∃ k : ℕ, (f^[k]) v = j := hf_pair.2
  constructor
  · intro hpath
    rcases subsingleton_or_nontrivial ι with hsub | hnon
    · have hej : (Finset.univ.erase j : Finset ι) = ∅ := by
        ext x; simp [Subsingleton.elim x j]
      have hei : (Finset.univ.erase i : Finset ι) = ∅ := by
        ext x; simp [Subsingleton.elim x i]
      simp [hej, hei]
    · have hno_i : ∀ v : ι, f v ≠ i := hpath.not_exists_apply_eq
      have hpath_reach := ((isFunctionalPathFromTo_iff i j f).mp hpath).2
      let g : ↥(Finset.univ.erase j) → ↥(Finset.univ.erase i) :=
        fun v ↦ ⟨f v.1, Finset.mem_erase.mpr ⟨hno_i v.1, Finset.mem_univ _⟩⟩
      have hsurj : Function.Surjective g := by
        rintro ⟨u, hu⟩
        have hui : u ≠ i := (Finset.mem_erase.mp hu).1
        have hex : ∃ k : ℕ, (f^[k]) i = u := hpath_reach u
        let k₀ := Nat.find hex
        have hk₀ : (f^[k₀]) i = u := Nat.find_spec hex
        have hk₀_ne : k₀ ≠ 0 := by
          intro h0
          rw [h0, Function.iterate_zero_apply] at hk₀
          exact hui hk₀.symm
        let v := (f^[k₀ - 1]) i
        have hfv : f v = u := by
          have hstep : k₀ - 1 + 1 = k₀ := by omega
          rw [← Function.iterate_succ_apply' f (k₀ - 1) i, Nat.succ_eq_add_one, hstep, hk₀]
        have hvj : v ≠ j := by
          intro hvj_eq
          have hu_eq : (f^[k₀ - 1]) i = u := by
            calc (f^[k₀ - 1]) i = j := hvj_eq
              _ = f j := hroot.symm
              _ = f v := by rw [hvj_eq]
              _ = u := hfv
          exact Nat.find_min hex (by omega : k₀ - 1 < k₀) hu_eq
        exact ⟨⟨v, Finset.mem_erase.mpr ⟨hvj, Finset.mem_univ v⟩⟩, Subtype.ext hfv⟩
      have hcard :
          Fintype.card ↥(Finset.univ.erase j) = Fintype.card ↥(Finset.univ.erase i) := by
        simp
      have hbij : Function.Bijective g :=
        (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, hcard⟩
      let b : ↥(Finset.univ.erase j) ≃ ↥(Finset.univ.erase i) := Equiv.ofBijective g hbij
      rw [← Finset.sum_coe_sort (Finset.univ.erase j),
        ← Finset.sum_coe_sort (Finset.univ.erase i)]
      exact Equiv.sum_comp b (fun w : ↥(Finset.univ.erase i) ↦ Finsupp.single w.1 1)
  · intro hsum
    have hcard_eq : ∀ w : ι,
        #((Finset.univ.erase j).filter fun v ↦ f v = w) = if w = i then 0 else 1 := fun w ↦ by
      have hw := congrArg (fun m : ι →₀ ℕ ↦ m w) hsum
      rw [sum_single_eq_card_filter, sum_single_eq_card_filter] at hw
      rw [hw]
      by_cases hwi : w = i
      · subst hwi
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro x hx hxi
        exact (Finset.mem_erase.mp hx).1 hxi
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwi, Finset.card_eq_one]
        refine ⟨w, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwi, Finset.mem_univ w⟩, rfl⟩
        · intro x hx
          exact (Finset.mem_filter.mp hx).2
    have hno_i : ∀ u : ι, u ≠ j → f u ≠ i := fun u huj hfu ↦ by
      have h0 := hcard_eq i
      simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_erase.mpr ⟨huj, Finset.mem_univ u⟩) hfu
    have hinj : ∀ u₁ u₂ : ι, u₁ ≠ j → u₂ ≠ j → f u₁ = f u₂ → u₁ = u₂ := by
      intro u₁ u₂ hu₁ hu₂ hfu
      have hne_i : f u₁ ≠ i := hno_i u₁ hu₁
      have h1 := hcard_eq (f u₁)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_i, Finset.card_eq_one] at h1
      obtain ⟨z, hz⟩ := h1
      have hm₁ : u₁ ∈ ({z} : Finset ι) :=
        hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ u₁⟩, rfl⟩
      have hm₂ : u₂ ∈ ({z} : Finset ι) :=
        hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu₂, Finset.mem_univ u₂⟩, hfu.symm⟩
      exact (Finset.mem_singleton.mp hm₁).trans (Finset.mem_singleton.mp hm₂).symm
    rw [isFunctionalPathFromTo_iff]
    refine ⟨hroot, fun v ↦ ?_⟩
    by_contra hv_not
    have hj_orb : ∃ k : ℕ, (f^[k]) i = j := hreach i
    have hex_t : ∃ t : ℕ, ∃ k : ℕ, (f^[k]) i = (f^[t]) v := by
      obtain ⟨tv, htv⟩ := hreach v
      exact ⟨tv, hj_orb.choose, hj_orb.choose_spec.trans htv.symm⟩
    let t := Nat.find hex_t
    have ht : ∃ k : ℕ, (f^[k]) i = (f^[t]) v := Nat.find_spec hex_t
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, Function.iterate_zero_apply] at ht
      exact hv_not ht
    let u := (f^[t - 1]) v
    have hu_not : ¬ ∃ k : ℕ, (f^[k]) i = u := Nat.find_min hex_t (by omega : t - 1 < t)
    have hfu : f u = (f^[t]) v := by
      have hstep : t - 1 + 1 = t := by omega
      rw [← Function.iterate_succ_apply' f (t - 1) v, Nat.succ_eq_add_one, hstep]
    have huj : u ≠ j := fun huj_eq ↦ hu_not (huj_eq ▸ hj_orb)
    have hex_m : ∃ m : ℕ, (f^[m]) i = f u := by rwa [hfu]
    let m₀ := Nat.find hex_m
    have hm₀ : (f^[m₀]) i = f u := Nat.find_spec hex_m
    have hm₀_ne : m₀ ≠ 0 := by
      intro hm0
      rw [hm0, Function.iterate_zero_apply] at hm₀
      exact hno_i u huj hm₀.symm
    let y := (f^[m₀ - 1]) i
    have hfy : f y = f u := by
      have hstep : m₀ - 1 + 1 = m₀ := by omega
      rw [← Function.iterate_succ_apply' f (m₀ - 1) i, Nat.succ_eq_add_one, hstep, hm₀]
    have hyj : y ≠ j := by
      intro hyj_eq
      have hsmaller : (f^[m₀ - 1]) i = f u := by
        calc (f^[m₀ - 1]) i = j := hyj_eq
          _ = f j := hroot.symm
          _ = f y := by rw [hyj_eq]
          _ = f u := hfy
      exact Nat.find_min hex_m (by omega : m₀ - 1 < m₀) hsmaller
    have huy : u = y := hinj u y huj hyj hfy.symm
    exact hu_not ⟨m₀ - 1, huy.symm⟩

private lemma principalMinor_compl_weightedX_eq_sum_trees [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (j : ι) :
    (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({j}ᶜ) =
      ∑ f ∈ functionalTreeRootedSet j,
        ∏ v ∈ Finset.univ.erase j, (MvPolynomial.C (A v (f v)) * MvPolynomial.X (f v)) := by
  let B : Matrix ι ι (MvPolynomial ι R) :=
    Matrix.of fun u v ↦ if u = j then (if v = j then 1 else 0) else weightedXMatrix A u v
  have hBjj : B j j = 1 := by simp [B]
  have hminor :
      (Matrix.diagonal (B *ᵥ 1) - B).principalMinor ({j}ᶜ) =
        (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({j}ᶜ) := by
    rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
    congr 1
    refine Matrix.ext fun u v ↦ ?_
    have huj : u.1 ≠ j := Finset.notMem_singleton.mp (Finset.mem_compl.mp u.2)
    have hmul : (B *ᵥ 1) u.1 = (weightedXMatrix A *ᵥ 1) u.1 := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, B, Matrix.of_apply, huj,
        ↓reduceIte]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, hmul, B,
      Matrix.of_apply, huj, ↓reduceIte]
  have htdmtt := treePoly_rooted_eq_det_submatrix B j
  rw [hBjj, one_mul, hminor] at htdmtt
  rw [← htdmtt]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_root : f j = j :=
    ((isFunctionalTreeRootedAt_iff j f).mp (mem_functionalTreeRootedSet_iff.mp hf)).1
  rw [edgeWeight_def, ← Finset.mul_prod_erase Finset.univ (fun v ↦ B v (f v)) (Finset.mem_univ j),
    hf_root, hBjj, one_mul]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
  simp only [B, Matrix.of_apply, hvj, ↓reduceIte, weightedXMatrix_apply]

/-- For fixed endpoints `(i, j)`, multiplying `A j j` by the `(Finset.univ.erase i)`-partial
derivative of the `{j}ᶜ`-principal minor of the outgoing Laplacian of `weightedXMatrix A` extracts
the sum of `edgeWeight A f` over `functionalPathFromToSet i j`. -/
theorem hamPathPoly_pair_eq_finsetPDeriv [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i j : ι) :
    MvPolynomial.C (∑ f ∈ functionalPathFromToSet i j, edgeWeight A f) =
      MvPolynomial.C (A j j) *
        finsetPDeriv (Finset.univ.erase i)
          ((Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor
            ({j}ᶜ)) := by
  classical
  rw [principalMinor_compl_weightedX_eq_sum_trees A j,
    map_sum (finsetPDeriv (Finset.univ.erase i)), Finset.mul_sum]
  have hcard_eq : #(Finset.univ.erase j) = #(Finset.univ.erase i) := by
    simp [Finset.card_erase_of_mem]
  have hterm : ∀ f ∈ functionalTreeRootedSet j,
      MvPolynomial.C (A j j) *
        finsetPDeriv (Finset.univ.erase i)
          (∏ v ∈ Finset.univ.erase j, (MvPolynomial.C (A v (f v)) * MvPolynomial.X (f v))) =
        if IsFunctionalPathFromTo i j f then MvPolynomial.C (edgeWeight A f) else 0 := by
    intro f hf
    have hf_tree : IsFunctionalTreeRootedAt j f := mem_functionalTreeRootedSet_iff.mp hf
    have hdeg :
        (∑ v ∈ Finset.univ.erase j, Finsupp.single (f v) 1).sum (fun _ k ↦ k) =
          #(Finset.univ.erase i) :=
      (sum_single_apply_weight (Finset.univ.erase j) f).trans hcard_eq
    rw [Finset.prod_mul_distrib, ← map_prod, finsetPDeriv_C_mul, prod_X_apply_eq_monomial,
      finsetPDeriv_monomial_of_isHomogeneous (Finset.univ.erase i) hdeg]
    simp only [← isFunctionalPathFromTo_iff_sum_single_eq hf_tree]
    split_ifs with hpath
    · have hj_fix : f j = j := ((isFunctionalTreeRootedAt_iff j f).mp hf_tree).1
      rw [← map_mul, mul_one, ← map_mul, edgeWeight_def,
        ← Finset.mul_prod_erase Finset.univ (fun v ↦ A v (f v)) (Finset.mem_univ j), hj_fix]
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, map_sum]
  congr 1
  ext f
  simp only [Finset.mem_filter, mem_functionalTreeRootedSet_iff, mem_functionalPathFromToSet_iff]
  exact ⟨fun h ↦ ⟨h.isFunctionalTreeRootedAt, h⟩, And.right⟩

/-- Derivative representation of `hamPathPoly A`: summing the partial-derivative tree-minor
formula over all ordered pairs `(i, j)` recovers `MvPolynomial.C (hamPathPoly A)`. -/
theorem hamPathPoly_eq_sum_finsetPDeriv [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    MvPolynomial.C (hamPathPoly A) =
      ∑ i : ι, ∑ j : ι, MvPolynomial.C (A j j) *
        finsetPDeriv (Finset.univ.erase i)
          ((Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor
            ({j}ᶜ)) := by
  rw [hamPathPoly_eq_sum_pairs, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hamPathPoly_pair_eq_finsetPDeriv A i j

end DerivativeFormula

/-! ### Algebraic Expansion and the Hamiltonian Path Polynomial Identity -/

section AlgebraicExpansion

variable {ι R : Type*}

private lemma finsetPDeriv_principalMinor_diag_weightedX [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {rowSet colSet : Finset ι} (hcard : #rowSet = #colSet) :
    finsetPDeriv colSet ((Matrix.diagonal (weightedXMatrix A *ᵥ 1)).principalMinor rowSet) =
      MvPolynomial.C (rectPermanent A rowSet colSet) := by
  classical
  rw [principalMinor_diagonal, ← Finset.prod_coe_sort rowSet]
  have hexp_prod :
      (∏ u : ↥rowSet, (weightedXMatrix A *ᵥ 1) u.1) =
        ∑ φ : ↥rowSet → ι,
          MvPolynomial.C (∏ u : ↥rowSet, A u.1 (φ u)) *
            ∏ u : ↥rowSet, (MvPolynomial.X (φ u) : MvPolynomial ι R) := by
    simp_rw [weightedXMatrix_mulVec_one]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hexp_prod, map_sum]
  have hterm : ∀ φ : ↥rowSet → ι,
      finsetPDeriv colSet
        (MvPolynomial.C (∏ u : ↥rowSet, A u.1 (φ u)) *
          ∏ u : ↥rowSet, (MvPolynomial.X (φ u) : MvPolynomial ι R)) =
        if (∑ u : ↥rowSet, Finsupp.single (φ u) 1) = ∑ w ∈ colSet, Finsupp.single w 1 then
          MvPolynomial.C (∏ u : ↥rowSet, A u.1 (φ u))
        else 0 := by
    intro φ
    have hdeg : (∑ u : ↥rowSet, Finsupp.single (φ u) 1).sum (fun _ k ↦ k) = #colSet := by
      rw [sum_single_apply_weight]
      simpa using hcard
    rw [finsetPDeriv_C_mul, prod_X_apply_eq_monomial,
      finsetPDeriv_monomial_of_isHomogeneous colSet hdeg]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ, ← Finset.sum_filter, rectPermanent_def, map_sum]
  symm
  refine Finset.sum_bij
    (fun (b : ↥rowSet ≃ ↥colSet) _ ↦ fun u : ↥rowSet ↦ (b u).1)
    (fun b _ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Finset.sum_coe_sort colSet]
      exact Equiv.sum_comp b (fun w : ↥colSet ↦ Finsupp.single w.1 1))
    (fun b₁ _ b₂ _ h ↦ Equiv.ext fun u ↦ Subtype.ext (congrFun h u))
    (fun φ hφ ↦ ?_)
    (fun _ _ ↦ rfl)
  have hsum : (∑ u : ↥rowSet, Finsupp.single (φ u) 1) = ∑ w ∈ colSet, Finsupp.single w 1 :=
    (Finset.mem_filter.mp hφ).2
  have hmem_col : ∀ u : ↥rowSet, φ u ∈ colSet := fun u ↦ by
    have hu := congrArg (fun m : ι →₀ ℕ ↦ m (φ u)) hsum
    rw [sum_single_eq_card_filter, sum_single_eq_card_filter] at hu
    have hpos : 0 < #((Finset.univ : Finset ↥rowSet).filter fun x ↦ φ x = φ u) :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    rw [hu] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact (Finset.mem_filter.mp hw).2 ▸ (Finset.mem_filter.mp hw).1
  let ψ : ↥rowSet → ↥colSet := fun u ↦ ⟨φ u, hmem_col u⟩
  have hsurj : Function.Surjective ψ := by
    rintro ⟨w, hw⟩
    have hcw := congrArg (fun m : ι →₀ ℕ ↦ m w) hsum
    rw [sum_single_eq_card_filter, sum_single_eq_card_filter] at hcw
    have hpos : 0 < #(colSet.filter fun z ↦ z = w) :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    rw [← hcw] at hpos
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, Subtype.ext (Finset.mem_filter.mp hu).2⟩
  have hcard_coe : Fintype.card ↥rowSet = Fintype.card ↥colSet := by simpa using hcard
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hsurj, hcard_coe⟩
  exact ⟨Equiv.ofBijective ψ hbij, Finset.mem_univ _, rfl⟩

private lemma finsetPDeriv_laplacian_minor_eq_sum_compl [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i j : ι) :
    finsetPDeriv (Finset.univ.erase i)
        ((Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({j}ᶜ)) =
      MvPolynomial.C
        (∑ S : Finset ι with i ∉ S ∧ j ∉ S,
          (-A).principalMinor S *
            rectPermanent A ((Finset.univ.erase j) \ S) ((Finset.univ.erase i) \ S)) := by
  have hcompl_j : ({j}ᶜ : Finset ι) = Finset.univ.erase j := by
    ext x; simp
  have hsub_eq :
      Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A =
        -weightedXMatrix A + Matrix.diagonal (weightedXMatrix A *ᵥ 1) :=
    sub_eq_neg_add _ _
  rw [hcompl_j, hsub_eq, principalMinor_add_diagonal, map_sum]
  have dinner : ∀ S ∈ (Finset.univ.erase j).powerset,
      finsetPDeriv (Finset.univ.erase i)
          ((-weightedXMatrix A).principalMinor S *
            (Matrix.diagonal (weightedXMatrix A *ᵥ 1)).principalMinor
              ((Finset.univ.erase j) \ S)) =
        if S ∈ (Finset.univ.erase i).powerset then
          MvPolynomial.C
            ((-A).principalMinor S *
              rectPermanent A ((Finset.univ.erase j) \ S) ((Finset.univ.erase i) \ S))
        else 0 := by
    intro S hSj
    have hSj_sub : S ⊆ Finset.univ.erase j := Finset.mem_powerset.mp hSj
    rw [multivariable_product_rule (Finset.univ.erase i)]
    have hvanish : ∀ T ∈ (Finset.univ.erase i).powerset, T ≠ S →
        finsetPDeriv T ((-weightedXMatrix A).principalMinor S) *
          finsetPDeriv ((Finset.univ.erase i) \ T)
            ((Matrix.diagonal (weightedXMatrix A *ᵥ 1)).principalMinor
              ((Finset.univ.erase j) \ S)) =
          0 := by
      intro T hTi hTS_ne
      by_cases hTS : T ⊆ S
      · have hTi_sub : T ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hTi
        have hlt_TS : #T < #S :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hTS_ne⟩)
        have hcard_ij : #(Finset.univ.erase j) = #(Finset.univ.erase i) := by
          simp [Finset.card_erase_of_mem]
        have hS_le : #S ≤ #(Finset.univ.erase j) := Finset.card_le_card hSj_sub
        have hdeg_lt : #((Finset.univ.erase j) \ S) < #((Finset.univ.erase i) \ T) := by
          rw [Finset.card_sdiff_of_subset hSj_sub, Finset.card_sdiff_of_subset hTi_sub]
          omega
        have hhom := isHomogeneous_principalMinor_diag_weightedX A ((Finset.univ.erase j) \ S)
        rw [finsetPDeriv_eq_zero_of_isHomogeneous_lt hhom hdeg_lt, mul_zero]
      · rw [neg_weightedXMatrix_principalMinor, finsetPDeriv_C_mul, finsetPDeriv_prod_X_eq_ite,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hTS), mul_zero, zero_mul]
    by_cases hSi : S ∈ (Finset.univ.erase i).powerset
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hSi h), Finset.sum_eq_single S]
      · have hSi_sub : S ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hSi
        have hcard_rc : #((Finset.univ.erase j) \ S) = #((Finset.univ.erase i) \ S) := by
          rw [Finset.card_sdiff_of_subset hSj_sub, Finset.card_sdiff_of_subset hSi_sub]
          simp [Finset.card_erase_of_mem]
        rw [neg_weightedXMatrix_principalMinor, finsetPDeriv_C_mul, finsetPDeriv_prod_X_self,
          mul_one, finsetPDeriv_principalMinor_diag_weightedX A hcard_rc, map_mul]
      · exact hvanish
      · exact fun h ↦ absurd hSi h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSi)]
      exact Finset.sum_eq_zero fun T hT ↦ hvanish T hT (fun hTS ↦ hSi (hTS ▸ hT))
  rw [Finset.sum_congr rfl dinner, ← Finset.sum_filter, map_sum]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase, Finset.subset_univ,
    Finset.mem_univ, true_and]
  exact and_comm

/-- **Pairwise Hamiltonian Path Identity**: for any fixed ordered pair `(i, j)`, the total weight
of `functionalPathFromToSet i j` equals
`∑ T : Finset ι with i ∈ T ∧ j ∈ T, A j j * (-A).principalMinor Tᶜ *`
`rectPermanent A (T.erase j) (T.erase i)`. -/
theorem hamPathIdentity_pair [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i j : ι) :
    (∑ f ∈ functionalPathFromToSet i j, edgeWeight A f) =
      ∑ T : Finset ι with i ∈ T ∧ j ∈ T,
        A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i) := by
  have hC := hamPathPoly_pair_eq_finsetPDeriv A i j
  rw [finsetPDeriv_laplacian_minor_eq_sum_compl A i j, ← map_mul, Finset.mul_sum] at hC
  have hval :
      (∑ f ∈ functionalPathFromToSet i j, edgeWeight A f) =
        ∑ S : Finset ι with i ∉ S ∧ j ∉ S,
          A j j * ((-A).principalMinor S *
            rectPermanent A ((Finset.univ.erase j) \ S) ((Finset.univ.erase i) \ S)) := by
    simpa using congrArg MvPolynomial.constantCoeff hC
  rw [hval]
  refine Finset.sum_bij (fun S _ ↦ Sᶜ)
    (fun S hS ↦ by
      have h := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr h.1,
        Finset.mem_compl.mpr h.2⟩)
    (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
    (fun T hT ↦ by
      have h := (Finset.mem_filter.mp hT).2
      refine ⟨Tᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, compl_compl T⟩
      · simpa using h.1
      · simpa using h.2)
    (fun S _ ↦ ?_)
  have herase : ∀ x : ι, (Finset.univ.erase x) \ S = Sᶜ.erase x := fun x ↦ by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
  rw [compl_compl, herase j, herase i, mul_assoc]

/-- **Hamiltonian Path Polynomial Identity**:
`hamPathPoly A = ∑ i : ι, ∑ j : ι, ∑ T : Finset ι with i ∈ T ∧ j ∈ T,`
`A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i)`. -/
theorem hamPathIdentity [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    hamPathPoly A =
      ∑ i : ι, ∑ j : ι, ∑ T : Finset ι with i ∈ T ∧ j ∈ T,
        A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i) := by
  rw [hamPathPoly_eq_sum_pairs]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ hamPathIdentity_pair A i j

/-- Set-outer formulation of the Hamiltonian Path Polynomial Identity, summing first over subsets
`T : Finset ι` and then over ordered pairs `i ∈ T` and `j ∈ T`. -/
theorem hamPathIdentity_sum_sets [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    hamPathPoly A =
      ∑ T : Finset ι, ∑ i ∈ T, ∑ j ∈ T,
        A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i) := by
  rw [hamPathIdentity]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hinner : ∀ i : ι,
      (∑ j : ι,
        if i ∈ T ∧ j ∈ T then
          A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i)
        else 0) =
      if i ∈ T then
        ∑ j ∈ T, A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i)
      else 0 := fun i ↦ by
    by_cases hi : i ∈ T
    · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    · simp [hi]
  simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- On a nontrivial vertex type `ι`, the diagonal `(i, i)` slice of the Hamiltonian path sum
vanishes identically because no functional `(i, i)`-path exists when `|ι| ≥ 2`. -/
theorem hamPathIdentity_diag_eq_zero [Fintype ι] [DecidableEq ι] [Nontrivial ι] [CommRing R]
    (A : Matrix ι ι R) (i : ι) :
    (∑ T : Finset ι with i ∈ T,
      A i i * (-A).principalMinor Tᶜ * rectPermanent A (T.erase i) (T.erase i)) = 0 := by
  have hpair := hamPathIdentity_pair A i i
  have hempty : functionalPathFromToSet i i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hpath := mem_functionalPathFromToSet_iff.mp hf
    exact hpath.not_exists_apply_eq i ((isFunctionalPathFromTo_iff i i f).mp hpath).1
  rw [hempty, Finset.sum_empty] at hpair
  simpa using hpair.symm

/-- On a nontrivial vertex type `ι`, the Hamiltonian Path Polynomial Identity needs only sum over
distinct ordered endpoint pairs `i ≠ j`. -/
theorem hamPathIdentity_nontrivial [Fintype ι] [DecidableEq ι] [Nontrivial ι] [CommRing R]
    (A : Matrix ι ι R) :
    hamPathPoly A =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ∑ T : Finset ι with i ∈ T ∧ j ∈ T,
        A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i) := by
  rw [hamPathIdentity]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag :
      (∑ T : Finset ι with i ∈ T ∧ i ∈ T,
        A i i * (-A).principalMinor Tᶜ * rectPermanent A (T.erase i) (T.erase i)) = 0 := by
    simpa using hamPathIdentity_diag_eq_zero A i
  rw [hdiag, zero_add]

/-- Specialization of the Hamiltonian Path Polynomial Identity to `Fin n` for every `n : ℕ`. -/
theorem hamPathIdentity_fin [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    hamPathPoly A =
      ∑ i : Fin n, ∑ j : Fin n, ∑ T : Finset (Fin n) with i ∈ T ∧ j ∈ T,
        A j j * (-A).principalMinor Tᶜ * rectPermanent A (T.erase j) (T.erase i) :=
  hamPathIdentity A

end AlgebraicExpansion

end Papers.arxiv_2510_02473
