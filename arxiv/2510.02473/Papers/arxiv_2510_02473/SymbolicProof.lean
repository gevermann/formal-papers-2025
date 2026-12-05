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
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symbolic Proof of the Hamiltonian Cycle Identity

Formalizes Section 3 (`\label{s:sproof}`, first half, lines 448–615) of Sawczuk and Gnang,
*Two Proofs of the Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`), under standard Lean axioms:

1. **Differential Representation of the Hamiltonian Cycle Polynomial**:
   Defines the unicyclic graph generating polynomial `unicyclicTildePoly` and the rooted unicyclic
   polynomial `unicyclicRootPoly A r` over `weightedXMatrix A`. Using Tutte's Directed Matrix-Tree
   Theorem (`treePoly_rooted_eq_det_submatrix`), the in-degree homogeneity criterion
   `finsetPDeriv_prod_X_comp_eq_ite`, and the explicit bijection `hamCycleEquivRootedTreeUpdate`
   between spanning cycles and bijective root-updated functional trees, proves
   `finsetPDeriv_unicyclicRootPoly`, `finsetPDeriv_unicyclicRootPoly_fin`, and
   `finsetPDeriv_sum_unicyclicRootPoly`, along with the explicit `Fin 2` illustration
   `unicyclic_fin_two_example`.
2. **Symbolic Proof of the Hamiltonian Cycle Identity**:
   Applies `principalMinor_add_diagonal` and `multivariable_product_rule_univ` to
   `unicyclicRootPoly A v₀`, shows via variable-support and homogeneity degree bounds that only
   `T = S` survives, restricts the complementary product-sum to variables in `Sᶜ` to identify the
   submatrix permanent, and deduces `hamCycleIdentity_symbolic` and `hamCycleIdentity_symbolic_fin`.

## Main declarations

- `Papers.arxiv_2510_02473.unicyclicTildePoly`,
  `Papers.arxiv_2510_02473.unicyclicRootPoly`
- `Papers.arxiv_2510_02473.principalMinor_laplacian_weightedX`,
  `Papers.arxiv_2510_02473.finsetPDeriv_prod_X_comp_eq_ite`,
  `Papers.arxiv_2510_02473.hamCycleEquivRootedTreeUpdate`,
  `Papers.arxiv_2510_02473.finsetPDeriv_unicyclicRootPoly`,
  `Papers.arxiv_2510_02473.finsetPDeriv_unicyclicRootPoly_fin`,
  `Papers.arxiv_2510_02473.finsetPDeriv_sum_unicyclicRootPoly`,
  `Papers.arxiv_2510_02473.unicyclic_fin_two_example`
- `Papers.arxiv_2510_02473.finsetPDeriv_prod_sum_weightedX_restrict`,
  `Papers.arxiv_2510_02473.finsetPDeriv_prod_sum_weightedX_eq_permanent`,
  `Papers.arxiv_2510_02473.hamCycleIdentity_symbolic`,
  `Papers.arxiv_2510_02473.hamCycleIdentity_symbolic_fin`

## Source correspondence

Corresponds to `main.tex` (lines 448–615):
- Lemma `\label{lem:PHn}` and proof (`main.tex:450–473`): `principalMinor_laplacian_weightedX`,
  `unicyclicTildePoly_weightedXMatrix`, `finsetPDeriv_prod_X_comp_eq_ite`,
  `hamCycleEquivRootedTreeUpdate`, `finsetPDeriv_unicyclicRootPoly`,
  `finsetPDeriv_unicyclicRootPoly_fin`, `finsetPDeriv_sum_unicyclicRootPoly`
- Example `n = 2` (`main.tex:473–523`): `unicyclic_fin_two_example`
- Symbolic proof of main theorem (`main.tex:526–615`):
  `permanent_submatrix_diagonal_eq_principalMinor`,
  `finsetPDeriv_prod_sum_weightedX_restrict`, `finsetPDeriv_prod_sum_weightedX_eq_permanent`,
  `hamCycleIdentity_symbolic`, `hamCycleIdentity_symbolic_fin`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02473

open Finset Function
open scoped Matrix

/-! ### Rooted Unicyclic Polynomial -/

section UnicyclicPoly

variable {ι R : Type*}

/-- Unicyclic graph polynomial `\tilde P_{UC_n}(A)` obtained from Tutte's tree polynomial by
replacing each root self-loop `A i i` with `∑ j, A i j`. -/
def unicyclicTildePoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) : R :=
  ∑ i : ι, (∑ j : ι, A i j) * (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({i}ᶜ)

/-- Definitional expansion of `unicyclicTildePoly`. -/
theorem unicyclicTildePoly_def [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    unicyclicTildePoly A =
      ∑ i : ι, (∑ j : ι, A i j) * (Matrix.diagonal (A *ᵥ 1) - A).principalMinor ({i}ᶜ) := by rfl

/-- Rooted unicyclic polynomial at a chosen root `r : ι` in the variables `MvPolynomial.X`,
namely `(∑ j, C (A r j) * X j) * \det(\mathrm{diag}(A x) - A \mathrm{diag}(x))_{\{r\}^c}`. -/
noncomputable def unicyclicRootPoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) : MvPolynomial ι R :=
  (∑ j : ι, MvPolynomial.C (A r j) * MvPolynomial.X j) *
    (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({r}ᶜ)

/-- Definitional expansion of `unicyclicRootPoly`. -/
theorem unicyclicRootPoly_def [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) :
    unicyclicRootPoly A r =
      (∑ j : ι, MvPolynomial.C (A r j) * MvPolynomial.X j) *
        (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({r}ᶜ) := by
  rfl

/-- Evaluating `unicyclicTildePoly` at `weightedXMatrix A` decomposes as the sum of
`unicyclicRootPoly A r` over all roots `r : ι`. -/
theorem unicyclicTildePoly_weightedXMatrix [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    unicyclicTildePoly (weightedXMatrix A) = ∑ r : ι, unicyclicRootPoly A r := by
  rw [unicyclicTildePoly_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [unicyclicRootPoly_def]
  simp only [weightedXMatrix_apply]

end UnicyclicPoly

/-! ### Differential Listing of Hamiltonian Cycles -/

section DifferentialListing

variable {ι R : Type*}

/-- Expanding the `{r}ᶜ`-principal minor of the outgoing Laplacian of `weightedXMatrix A` as a sum
over `functionalTreeRootedSet r` via Tutte's Directed Matrix-Tree Theorem. -/
theorem principalMinor_laplacian_weightedX [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) :
    (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({r}ᶜ) =
      ∑ f ∈ functionalTreeRootedSet r,
        ∏ v ∈ Finset.univ.erase r, (MvPolynomial.C (A v (f v)) * MvPolynomial.X (f v)) := by
  let B : Matrix ι ι (MvPolynomial ι R) :=
    Matrix.of fun u v ↦ if u = r then (if v = r then 1 else 0) else weightedXMatrix A u v
  have hsub :
      (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).submatrix
          (Subtype.val : ↥({r}ᶜ : Finset ι) → ι)
          (Subtype.val : ↥({r}ᶜ : Finset ι) → ι) =
        (Matrix.diagonal (B *ᵥ 1) - B).submatrix Subtype.val Subtype.val := by
    refine Matrix.ext fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    have hur : u ≠ r := Finset.notMem_singleton.mp (Finset.mem_compl.mp hu)
    have hmul : (B *ᵥ 1) u = (weightedXMatrix A *ᵥ 1) u := by
      simp [B, hur, Matrix.mulVec, dotProduct]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply, hmul, B,
      Matrix.of_apply, hur, ↓reduceIte]
  have hminor :
      (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor ({r}ᶜ) =
        B r r * (Matrix.diagonal (B *ᵥ 1) - B).principalMinor ({r}ᶜ) := by
    have hBrr : B r r = 1 := by simp [B]
    rw [hBrr, one_mul, Matrix.principalMinor_def, Matrix.principalMinor_def, hsub]
  rw [hminor, ← treePoly_rooted_eq_det_submatrix B r]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hfr : f r = r :=
    ((isFunctionalTreeRootedAt_iff r f).mp (mem_functionalTreeRootedSet_iff.mp hf)).1
  rw [edgeWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have hroot : B r (f r) = 1 := by simp [B, hfr]
  rw [hroot, one_mul]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
  simp [B, hvr]

/-- Monomial expansion of `unicyclicRootPoly A r` over pairs `(j, f)` with
`f ∈ functionalTreeRootedSet r`. -/
theorem unicyclicRootPoly_eq_sum_functionalTree [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) :
    unicyclicRootPoly A r =
      ∑ j : ι, ∑ f ∈ functionalTreeRootedSet r,
        MvPolynomial.C (edgeWeight A (Function.update f r j)) *
          ∏ v : ι, MvPolynomial.X (Function.update f r j v) := by
  rw [unicyclicRootPoly_def, principalMinor_laplacian_weightedX, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let g := Function.update f r j
  have hprod :
      (MvPolynomial.C (A r j) * MvPolynomial.X j) *
          (∏ v ∈ Finset.univ.erase r, (MvPolynomial.C (A v (f v)) * MvPolynomial.X (f v))) =
        ∏ v : ι, (MvPolynomial.C (A v (g v)) * MvPolynomial.X (g v)) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun v ↦ MvPolynomial.C (A v (g v)) * MvPolynomial.X (g v)) (Finset.mem_univ r)]
    congr 1
    · simp [g]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      simp [g, (Finset.mem_erase.mp hv).1]
  rw [hprod, Finset.prod_mul_distrib, ← map_prod, ← edgeWeight_def]

private lemma prod_X_map_eq_monomial [CommSemiring R] {α : Type*} (s : Finset α) (g : α → ι) :
    (∏ a ∈ s, (MvPolynomial.X (g a) : MvPolynomial ι R)) =
      MvPolynomial.monomial (∑ a ∈ s, Finsupp.single (g a) 1) (1 : R) ∧
      (∑ a ∈ s, Finsupp.single (g a) 1).sum (fun _ k ↦ k) = #s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.sum_insert ha, ih.1, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
    · rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, ih.2, Finset.card_insert_of_notMem ha]
      omega

private lemma sum_single_comp_eq_iff_bijective {α : Type*} [Fintype α]
    (g : α → α) :
    (∑ a : α, Finsupp.single (g a) 1) = (∑ i : α, Finsupp.single i 1) ↔
      Function.Bijective g := by
  classical
  rw [bijective_iff_inDegree_eq_one, Finsupp.ext_iff]
  refine forall_congr' fun w ↦ ?_
  have hL :
      (∑ a : α, Finsupp.single (g a) 1) w = (functionalDigraph g).inDegree w := by
    rw [Digraph.inDegree_eq_card_filter]
    change (Finsupp.applyAddHom w) (∑ a : α, Finsupp.single (g a) 1) = _
    rw [map_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Finsupp.single_apply, eq_comm]
  have hR : (∑ i : α, Finsupp.single i 1) w = 1 := by
    change (Finsupp.applyAddHom w) (∑ i : α, Finsupp.single i 1) = 1
    rw [map_sum, Finset.sum_eq_single w]
    · exact Finsupp.single_eq_same
    · intro i _ hiw; exact Finsupp.single_eq_of_ne hiw.symm
    · intro hw; exact absurd (Finset.mem_univ w) hw
  rw [hL, hR]

/-- Applying `finsetPDeriv Finset.univ` to the in-degree monomial `∏ v, X (g v)` yields `1` if `g`
is bijective (every vertex has in-degree `1`) and `0` otherwise. -/
theorem finsetPDeriv_prod_X_comp_eq_ite [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (g : ι → ι) :
    finsetPDeriv Finset.univ (∏ v : ι, (MvPolynomial.X (g v) : MvPolynomial ι R)) =
      if Function.Bijective g then 1 else 0 := by
  classical
  obtain ⟨hmon, hdeg⟩ := prod_X_map_eq_monomial (R := R) (Finset.univ : Finset ι) g
  rw [hmon, finsetPDeriv_monomial_of_isHomogeneous Finset.univ hdeg, map_one]
  have hiff := sum_single_comp_eq_iff_bijective g
  by_cases hg : Function.Bijective g
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hg) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hg h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hg,
      ite_eq_right_iff.mpr fun h ↦ absurd h hg]

private lemma isFunctionalTreeRootedAt_update_of_isSpanningCycle [DecidableEq ι]
    {σ : Equiv.Perm ι} (hσ : σ.IsSpanningCycle) (r : ι) :
    IsFunctionalTreeRootedAt r (Function.update (σ : ι → ι) r r) := by
  rw [isFunctionalTreeRootedAt_iff]
  refine ⟨Function.update_self r r (σ : ι → ι), fun v ↦ ?_⟩
  have hspan := (Equiv.Perm.isSpanningCycle_def σ).mp hσ
  obtain ⟨m, hm⟩ := hspan.2 v r
  have haux : ∀ n : ℕ, ∀ x : ι, (σ ^ n) x = r →
      ∃ k : ℕ, ((Function.update (σ : ι → ι) r r)^[k]) x = r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact ⟨0, by simpa using hx⟩
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · rw [pow_succ, Equiv.Perm.mul_apply] at hx
        obtain ⟨k, hk⟩ := ih (σ x) hx
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, Function.update_of_ne hxr]
        exact hk
  exact haux m v hm

private lemma isSpanningCycle_of_isFunctionalTreeRootedAt_update [Finite ι] [DecidableEq ι]
    {r j : ι} {f : ι → ι} (hf : IsFunctionalTreeRootedAt r f)
    (hbij : Function.Bijective (Function.update f r j)) :
    Equiv.Perm.IsSpanningCycle (Equiv.ofBijective (Function.update f r j) hbij) := by
  let σ : Equiv.Perm ι := Equiv.ofBijective (Function.update f r j) hbij
  change σ.IsSpanningCycle
  rw [Equiv.Perm.isSpanningCycle_iff]
  have hf' := (isFunctionalTreeRootedAt_iff r f).mp hf
  have hreach : ∀ v : ι, ∃ k : ℕ, (σ ^ k) v = r := by
    have haux : ∀ m : ℕ, ∀ x : ι, (f^[m]) x = r → ∃ k : ℕ, (σ ^ k) x = r := by
      intro m
      induction m with
      | zero =>
        intro x hx
        exact ⟨0, by simpa using hx⟩
      | succ m ih =>
        intro x hx
        by_cases hxr : x = r
        · exact ⟨0, by simpa using hxr⟩
        · rw [Function.iterate_succ_apply] at hx
          have hσx : σ x = f x := by
            change Function.update f r j x = f x
            exact Function.update_of_ne hxr j f
          rw [← hσx] at hx
          obtain ⟨k, hk⟩ := ih (σ x) hx
          refine ⟨k + 1, ?_⟩
          rw [pow_succ, Equiv.Perm.mul_apply]
          exact hk
    intro v
    obtain ⟨m, hm⟩ := hf'.2 v
    exact haux m v hm
  refine ⟨⟨r⟩, fun x y ↦ ?_⟩
  obtain ⟨kx, hkx⟩ := hreach x
  obtain ⟨ky, hky⟩ := hreach y
  have hsx : σ.SameCycle x r := ⟨(kx : ℤ), by simpa using hkx⟩
  have hsy : σ.SameCycle y r := ⟨(ky : ℤ), by simpa using hky⟩
  exact hsx.trans hsy.symm

/-- Explicit equivalence between spanning cycles `σ` on `ι` and pairs `(j, f)` consisting of a
root target `j : ι` and an `r`-rooted functional tree `f : ι → ι` whose root update
`Function.update f r j` is bijective. -/
noncomputable def hamCycleEquivRootedTreeUpdate [Finite ι] [DecidableEq ι] (r : ι) :
    {σ : Equiv.Perm ι // σ.IsSpanningCycle} ≃
      {p : ι × (ι → ι) //
        IsFunctionalTreeRootedAt r p.2 ∧ Function.Bijective (Function.update p.2 r p.1)} where
  toFun σ :=
    ⟨(σ.1 r, Function.update (σ.1 : ι → ι) r r),
      ⟨isFunctionalTreeRootedAt_update_of_isSpanningCycle σ.2 r, by
        rw [Function.update_idem, Function.update_eq_self]
        exact σ.1.bijective⟩⟩
  invFun p :=
    ⟨Equiv.ofBijective (Function.update p.1.2 r p.1.1) p.2.2,
      isSpanningCycle_of_isFunctionalTreeRootedAt_update p.2.1 p.2.2⟩
  left_inv σ := by
    apply Subtype.ext
    ext v
    change Function.update (Function.update (σ.1 : ι → ι) r r) r (σ.1 r) v = σ.1 v
    rw [Function.update_idem, Function.update_eq_self]
  right_inv p := by
    apply Subtype.ext
    have hfr : p.1.2 r = r := ((isFunctionalTreeRootedAt_iff r p.1.2).mp p.2.1).1
    refine Prod.ext ?_ ?_
    · change Function.update p.1.2 r p.1.1 r = p.1.1
      exact Function.update_self r p.1.1 p.1.2
    · change Function.update (Function.update p.1.2 r p.1.1) r r = p.1.2
      rw [Function.update_idem]
      funext v
      by_cases hvr : v = r
      · subst hvr; simp [hfr]
      · simp [hvr]

@[simp]
theorem hamCycleEquivRootedTreeUpdate_apply_fst [Finite ι] [DecidableEq ι] (r : ι)
    (σ : {σ : Equiv.Perm ι // σ.IsSpanningCycle}) :
    (hamCycleEquivRootedTreeUpdate r σ).1.1 = σ.1 r := by rfl

@[simp]
theorem hamCycleEquivRootedTreeUpdate_apply_snd [Finite ι] [DecidableEq ι] (r : ι)
    (σ : {σ : Equiv.Perm ι // σ.IsSpanningCycle}) :
    (hamCycleEquivRootedTreeUpdate r σ).1.2 = Function.update (σ.1 : ι → ι) r r := by rfl

@[simp]
theorem hamCycleEquivRootedTreeUpdate_symm_apply [Finite ι] [DecidableEq ι] (r : ι)
    (p : {p : ι × (ι → ι) //
      IsFunctionalTreeRootedAt r p.2 ∧ Function.Bijective (Function.update p.2 r p.1)})
    (v : ι) :
    ((hamCycleEquivRootedTreeUpdate r).symm p).1 v = Function.update p.1.2 r p.1.1 v := by rfl

/-- **Differential Representation of the Hamiltonian Cycle Polynomial**:
applying `finsetPDeriv Finset.univ` to `unicyclicRootPoly A r` yields `MvPolynomial.C A.cyclicSum`
for any root vertex `r : ι`. -/
theorem finsetPDeriv_unicyclicRootPoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (r : ι) :
    finsetPDeriv Finset.univ (unicyclicRootPoly A r) = MvPolynomial.C A.cyclicSum := by
  classical
  rw [unicyclicRootPoly_eq_sum_functionalTree, map_sum]
  have hstep :
      (∑ j : ι, finsetPDeriv Finset.univ
        (∑ f ∈ functionalTreeRootedSet r,
          MvPolynomial.C (edgeWeight A (Function.update f r j)) *
            ∏ v : ι, MvPolynomial.X (Function.update f r j v))) =
        ∑ p ∈ (Finset.univ : Finset (ι × (ι → ι))).filter
            (fun p ↦ IsFunctionalTreeRootedAt r p.2 ∧
              Function.Bijective (Function.update p.2 r p.1)),
          MvPolynomial.C (edgeWeight A (Function.update p.2 r p.1)) := by
    have hset : functionalTreeRootedSet r = Finset.univ.filter (IsFunctionalTreeRootedAt r) := by
      ext f; simp
    simp_rw [hset, map_sum, finsetPDeriv_C_mul, finsetPDeriv_prod_X_comp_eq_ite, mul_ite, mul_one,
      mul_zero, Finset.sum_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : IsFunctionalTreeRootedAt r f <;>
      by_cases hb : Function.Bijective (Function.update f r j) <;>
      simp only [hf, hb, and_self, and_false, false_and, ↓reduceIte]
  rw [hstep, Matrix.cyclicSum_def, map_sum]
  symm
  refine Finset.sum_bij
    (fun σ hσ ↦ (hamCycleEquivRootedTreeUpdate r ⟨σ, (Finset.mem_filter.mp hσ).2⟩).1)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hamCycleEquivRootedTreeUpdate r ⟨σ, (Finset.mem_filter.mp hσ).2⟩).2⟩)
    (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ congrArg Subtype.val
      ((hamCycleEquivRootedTreeUpdate r).injective (Subtype.ext heq)))
    (fun p hp ↦ by
      let σ := (hamCycleEquivRootedTreeUpdate r).symm ⟨p, (Finset.mem_filter.mp hp).2⟩
      exact ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩,
        congrArg Subtype.val
          ((hamCycleEquivRootedTreeUpdate r).apply_symm_apply ⟨p, (Finset.mem_filter.mp hp).2⟩)⟩)
    (fun σ _ ↦ ?_)
  simp [edgeWeight_def]

/-- Specialization of `\label{lem:PHn}` (`main.tex:450–455`) to `Fin n` (`1 ≤ n`) with root
`⟨n - 1, _⟩` and `[n - 1] = Finset.univ.erase ⟨n - 1, _⟩`. -/
theorem finsetPDeriv_unicyclicRootPoly_fin {n : ℕ} (hn : 1 ≤ n) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    finsetPDeriv Finset.univ
        ((∑ j : Fin n, MvPolynomial.C (A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j) *
            MvPolynomial.X j) *
          (Matrix.diagonal (weightedXMatrix A *ᵥ 1) - weightedXMatrix A).principalMinor
            (Finset.univ.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) =
      MvPolynomial.C A.cyclicSum := by
  let r : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hcompl : (Finset.univ.erase r : Finset (Fin n)) = {r}ᶜ := by
    ext x; simp
  rw [hcompl, ← unicyclicRootPoly_def]
  exact finsetPDeriv_unicyclicRootPoly A r

/-- Summing `finsetPDeriv Finset.univ (unicyclicRootPoly A r)` over all roots `r : ι` counts each
Hamiltonian cycle `Fintype.card ι` times. -/
theorem finsetPDeriv_sum_unicyclicRootPoly [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    finsetPDeriv Finset.univ (∑ r : ι, unicyclicRootPoly A r) =
      MvPolynomial.C ((Fintype.card ι : R) * A.cyclicSum) := by
  rw [map_sum]
  simp [finsetPDeriv_unicyclicRootPoly]

private lemma cyclicSum_fin_two [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.cyclicSum = A 0 1 * A 1 0 := by
  classical
  rw [Matrix.cyclicSum_def]
  have h1 : ¬ (1 : Equiv.Perm (Fin 2)).IsSpanningCycle := by
    intro h
    obtain ⟨k, hk⟩ := ((Equiv.Perm.isSpanningCycle_def _).mp h).2 0 1
    simp at hk
  have hswap : (Equiv.swap (0 : Fin 2) 1).IsSpanningCycle := by
    have heq : Equiv.swap (0 : Fin 2) 1 = finRotate 2 := by decide
    rw [heq]
    exact Equiv.Perm.isSpanningCycle_finRotate (by decide)
  have hfilt : (Finset.univ.filter (Equiv.Perm.IsSpanningCycle (ι := Fin 2))) =
      {Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hσ
      have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by decide +revert
      rcases hcases with rfl | rfl
      · exact absurd hσ h1
      · rfl
    · rintro rfl
      exact hswap
  rw [hfilt, Finset.sum_singleton, Fin.prod_univ_two]
  have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
  have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  rw [hs0, hs1]

/-- Explicit `Fin 2` illustration of the differential Hamiltonian cycle formula: restricting to
root `1 : Fin 2` produces `A 0 1 * A 1 0` with coefficient `1`, whereas summing over both roots
`r ∈ {0, 1}` produces `2 * (A 0 1 * A 1 0)`. -/
theorem unicyclic_fin_two_example [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    finsetPDeriv Finset.univ (unicyclicRootPoly A 1) =
        MvPolynomial.C (A 0 1 * A 1 0) ∧
      finsetPDeriv Finset.univ (∑ r : Fin 2, unicyclicRootPoly A r) =
        MvPolynomial.C (2 * (A 0 1 * A 1 0)) := by
  rw [finsetPDeriv_unicyclicRootPoly, finsetPDeriv_sum_unicyclicRootPoly, cyclicSum_fin_two]
  simp [Fintype.card_fin]

end DifferentialListing

/-! ### Second (Symbolic) Proof of the Hamiltonian Cycle Identity -/

section SymbolicMainProof

variable {ι R : Type*}

/-- For a diagonal matrix `Matrix.diagonal d`, the permanent of its `W`-principal submatrix agrees
with `(Matrix.diagonal d).principalMinor W = ∏ i ∈ W, d i`. -/
theorem permanent_submatrix_diagonal_eq_principalMinor [DecidableEq ι] [CommRing R]
    (d : ι → R) (W : Finset ι) :
    ((Matrix.diagonal d).submatrix (Subtype.val : ↥W → ι) Subtype.val).permanent =
      (Matrix.diagonal d).principalMinor W := by
  rw [principalMinor_diagonal, Matrix.permanent]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ↥W)]
  · simp only [Matrix.submatrix_apply, Equiv.Perm.coe_one, id_eq, Matrix.diagonal_apply_eq]
    exact Finset.prod_coe_sort W d
  · intro σ _ hσ1
    have hex : ∃ x : ↥W, σ x ≠ x := by
      by_contra hall
      push Not at hall
      exact hσ1 (Equiv.ext hall)
    obtain ⟨x, hx⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x)
      (Matrix.diagonal_apply_ne _ (Subtype.val_injective.ne hx))
  · intro h1
    exact absurd (Finset.mem_univ _) h1

private lemma isHomogeneous_prod_linear_weightedX [Fintype ι] [CommSemiring R]
    (A : Matrix ι ι R) (W : Finset ι) :
    (∏ i ∈ W, ∑ k : ι, MvPolynomial.C (A i k) * MvPolynomial.X k).IsHomogeneous #W := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    simpa using MvPolynomial.isHomogeneous_one ι R
  | @insert w W hw ih =>
    rw [Finset.prod_insert hw, Finset.card_insert_of_notMem hw, Nat.add_comm]
    have hlin : (∑ k : ι, MvPolynomial.C (A w k) * MvPolynomial.X k).IsHomogeneous 1 := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
      simpa using (MvPolynomial.isHomogeneous_C ι (A w k)).mul (MvPolynomial.isHomogeneous_X R k)
    exact hlin.mul ih

/-- Restricting the inner variable sum from `k : ι` to `k ∈ W` leaves the `W`-partial derivative
unchanged, because any monomial containing a variable outside `W` has degree strictly less than
`#W` in the variables indexed by `W`. -/
theorem finsetPDeriv_prod_sum_weightedX_restrict [Fintype ι] [CommSemiring R]
    (A : Matrix ι ι R) (W : Finset ι) :
    finsetPDeriv W (∏ i ∈ W, ∑ k : ι, MvPolynomial.C (A i k) * MvPolynomial.X k) =
      finsetPDeriv W (∏ i ∈ W, ∑ k ∈ W, MvPolynomial.C (A i k) * MvPolynomial.X k) := by
  classical
  rw [← Finset.prod_coe_sort W, ← Finset.prod_coe_sort W]
  have hR_inner : ∀ i : ↥W,
      (∑ k ∈ W, MvPolynomial.C (A i.1 k) * MvPolynomial.X k) =
        ∑ k : ↥W, MvPolynomial.C (A i.1 k.1) * MvPolynomial.X k.1 :=
    fun i ↦ (Finset.sum_coe_sort W (fun k ↦ MvPolynomial.C (A i.1 k) * MvPolynomial.X k)).symm
  simp_rw [hR_inner]
  rw [Fintype.prod_sum, Fintype.prod_sum, map_sum, map_sum]
  have hvanish : ∀ g : ↥W → ι, (¬ ∀ i : ↥W, g i ∈ W) →
      finsetPDeriv W (∏ i : ↥W, (MvPolynomial.C (A i.1 (g i)) * MvPolynomial.X (g i))) = 0 := by
    intro g hg
    push Not at hg
    obtain ⟨i₀, hi₀⟩ := hg
    rw [Finset.prod_mul_distrib, ← map_prod, finsetPDeriv_C_mul]
    obtain ⟨hmon, hdeg⟩ := prod_X_map_eq_monomial (R := R) (Finset.univ : Finset ↥W) g
    have hdeg' : (∑ a : ↥W, Finsupp.single (g a) 1).sum (fun _ k ↦ k) = #W := by
      simpa [Fintype.card_coe] using hdeg
    rw [hmon, finsetPDeriv_monomial_of_isHomogeneous W hdeg']
    have hne : (∑ a : ↥W, Finsupp.single (g a) 1) ≠ ∑ w ∈ W, Finsupp.single w 1 := by
      intro heq
      have happ := congrArg (fun m : ι →₀ ℕ ↦ m (g i₀)) heq
      have hpos : 0 < (∑ a : ↥W, Finsupp.single (g a) 1) (g i₀) := by
        change 0 < (Finsupp.applyAddHom (g i₀)) (∑ a : ↥W, Finsupp.single (g a) 1)
        rw [map_sum]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i₀, Finset.mem_univ i₀, by simp⟩
      have hzero : (∑ w ∈ W, Finsupp.single w 1) (g i₀) = 0 := by
        change (Finsupp.applyAddHom (g i₀)) (∑ w ∈ W, Finsupp.single w 1) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun w hw ↦
          Finsupp.single_eq_of_ne fun h ↦ hi₀ (by rw [h]; exact hw)
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  have hkeep : ∀ g ∈ (Finset.univ : Finset (↥W → ι)),
      finsetPDeriv W (∏ i : ↥W, (MvPolynomial.C (A i.1 (g i)) * MvPolynomial.X (g i))) ≠ 0 →
        ∀ i : ↥W, g i ∈ W :=
    fun g _ hne ↦ by by_contra hg; exact hne (hvanish g hg)
  rw [← Finset.sum_filter_of_ne hkeep]
  symm
  refine Finset.sum_bij
    (fun (h : ↥W → ↥W) _ i ↦ (h i).1)
    (fun h _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (h i).2⟩)
    (fun h₁ _ h₂ _ heq ↦ funext fun i ↦ Subtype.ext (congrFun heq i))
    (fun g hg ↦ ⟨fun i ↦ ⟨g i, (Finset.mem_filter.mp hg).2 i⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Principal submatrix permanent of `weightedXMatrix A` on `W` factors out `∏ w ∈ W, X w`. -/
theorem weightedXMatrix_submatrix_permanent [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (W : Finset ι) :
    ((weightedXMatrix A).submatrix (Subtype.val : ↥W → ι) Subtype.val).permanent =
      MvPolynomial.C ((A.submatrix (Subtype.val : ↥W → ι) Subtype.val).permanent) *
        ∏ w ∈ W, MvPolynomial.X w := by
  rw [Matrix.permanent, Matrix.permanent, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.submatrix_apply, weightedXMatrix_apply]
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_coe_sort]

/-- Evaluating `finsetPDeriv W` on `∏ i ∈ W, ∑ k : ι, C (A i k) * X k` extracts the `W`-principal
submatrix permanent `MvPolynomial.C ((A.submatrix Subtype.val Subtype.val).permanent)`. -/
theorem finsetPDeriv_prod_sum_weightedX_eq_permanent [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (W : Finset ι) :
    finsetPDeriv W (∏ i ∈ W, ∑ k : ι, MvPolynomial.C (A i k) * MvPolynomial.X k) =
      MvPolynomial.C ((A.submatrix (Subtype.val : ↥W → ι) Subtype.val).permanent) := by
  rw [finsetPDeriv_prod_sum_weightedX_restrict, ← Finset.prod_coe_sort W]
  have hinner : ∀ i : ↥W,
      (∑ k ∈ W, MvPolynomial.C (A i.1 k) * MvPolynomial.X k) =
        ∑ k : ↥W, MvPolynomial.C (A i.1 k.1) * MvPolynomial.X k.1 :=
    fun i ↦ (Finset.sum_coe_sort W (fun k ↦ MvPolynomial.C (A i.1 k) * MvPolynomial.X k)).symm
  simp_rw [hinner]
  rw [Fintype.prod_sum, map_sum]
  have hterm : ∀ h : ↥W → ↥W,
      finsetPDeriv W (∏ i : ↥W, (MvPolynomial.C (A i.1 (h i).1) * MvPolynomial.X (h i).1)) =
        if Function.Bijective h then
          MvPolynomial.C (∏ i : ↥W, A i.1 (h i).1)
        else 0 := by
    intro h
    rw [Finset.prod_mul_distrib, ← map_prod, finsetPDeriv_C_mul]
    obtain ⟨hmon, hdeg⟩ :=
      prod_X_map_eq_monomial (R := R) (Finset.univ : Finset ↥W) (fun i ↦ (h i).1)
    have hdeg' : (∑ a : ↥W, Finsupp.single (h a).1 1).sum (fun _ k ↦ k) = #W := by
      simpa [Fintype.card_coe] using hdeg
    rw [hmon, finsetPDeriv_monomial_of_isHomogeneous W hdeg', map_one, mul_ite, mul_one, mul_zero]
    have hsub_eq :
        (∑ a : ↥W, Finsupp.single (h a).1 1) = (∑ w ∈ W, Finsupp.single w 1) ↔
          (∑ a : ↥W, Finsupp.single (h a) 1) = (∑ w : ↥W, Finsupp.single w 1) := by
      rw [← Finset.sum_coe_sort W (fun w ↦ Finsupp.single w 1)]
      constructor
      · intro heq
        ext u
        have hu := congrArg (fun m : ι →₀ ℕ ↦ m u.1) heq
        change (Finsupp.applyAddHom u.1) _ = (Finsupp.applyAddHom u.1) _ at hu
        change (Finsupp.applyAddHom u) _ = (Finsupp.applyAddHom u) _
        rw [map_sum, map_sum] at hu ⊢
        have h1 : ∀ x : ↥W, (Finsupp.single x.1 1 : ι →₀ ℕ) u.1 =
            (Finsupp.single x 1 : ↥W →₀ ℕ) u := fun x ↦ by
          by_cases hxu : x = u
          · subst hxu; simp
          · rw [Finsupp.single_eq_of_ne (Subtype.val_injective.ne (Ne.symm hxu)),
              Finsupp.single_eq_of_ne (Ne.symm hxu)]
        simpa only [Finsupp.applyAddHom_apply, h1] using hu
      · intro heq
        ext z
        change (Finsupp.applyAddHom z) _ = (Finsupp.applyAddHom z) _
        rw [map_sum, map_sum]
        by_cases hz : z ∈ W
        · let u : ↥W := ⟨z, hz⟩
          have hu := congrArg (fun m : ↥W →₀ ℕ ↦ m u) heq
          change (Finsupp.applyAddHom u) _ = (Finsupp.applyAddHom u) _ at hu
          rw [map_sum, map_sum] at hu
          have h1 : ∀ x : ↥W, (Finsupp.single x.1 1 : ι →₀ ℕ) z =
              (Finsupp.single x 1 : ↥W →₀ ℕ) u := fun x ↦ by
            by_cases hxu : x = u
            · subst hxu; simp [u]
            · have hzx : z ≠ x.1 := fun h' ↦ hxu (Subtype.ext h'.symm)
              rw [Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne (Ne.symm hxu)]
          simpa only [Finsupp.applyAddHom_apply, h1] using hu
        · simp only [Finsupp.applyAddHom_apply]
          rw [Finset.sum_eq_zero (fun a _ ↦
              Finsupp.single_eq_of_ne fun h' ↦ hz (by rw [h']; exact (h a).2)),
            Finset.sum_eq_zero (fun w _ ↦
              Finsupp.single_eq_of_ne fun h' ↦ hz (by rw [h']; exact w.2))]
    have hiff := hsub_eq.trans (sum_single_comp_eq_iff_bijective h)
    by_cases hh : Function.Bijective h
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hiff.mpr hh) hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd hh hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd (hiff.mp hc) hh,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hh]
  simp_rw [hterm, ← Finset.sum_filter]
  rw [← Matrix.permanent_transpose, Matrix.permanent, map_sum]
  symm
  refine Finset.sum_bij
    (fun (σ : Equiv.Perm ↥W) _ ↦ (σ : ↥W → ↥W))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h)
    (fun h hh ↦ ⟨Equiv.ofBijective h (Finset.mem_filter.mp hh).2, Finset.mem_univ _, rfl⟩)
    (fun σ _ ↦ by simp [Matrix.transpose_apply])

/-- **Hamiltonian Cycle Identity (Symbolic Proof)**:
for any finite index type `ι`, vertex `v₀ : ι`, and matrix `A : Matrix ι ι R` over a commutative
ring, `A.cyclicSum` equals the sum over `S ⊆ Finset.univ.erase v₀` of
`(-A).principalMinor S * (A.submatrix Subtype.val Subtype.val).permanent` on `Sᶜ`. -/
theorem hamCycleIdentity_symbolic [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (v₀ : ι) :
    A.cyclicSum =
      ∑ S ∈ (Finset.univ.erase v₀).powerset,
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset ι) → ι) Subtype.val).permanent := by
  apply MvPolynomial.C_injective
  rw [← finsetPDeriv_unicyclicRootPoly A v₀, unicyclicRootPoly_def]
  let U : Finset ι := Finset.univ.erase v₀
  have hcompl : ({v₀}ᶜ : Finset ι) = U := by
    ext x
    simp [U]
  rw [hcompl, sub_eq_neg_add,
    principalMinor_add_diagonal (-weightedXMatrix A) (weightedXMatrix A *ᵥ 1) U,
    Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hv₀S : v₀ ∉ S := fun hv₀ ↦
    (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hv₀)).1 rfl
  have hv₀US : v₀ ∉ U \ S := fun hv₀ ↦
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv₀).1).1 rfl
  have hinsert : insert v₀ (U \ S) = Sᶜ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_compl, U]
    constructor
    · rintro (rfl | ⟨_, hxS⟩)
      · exact hv₀S
      · exact hxS
    · intro hxS
      by_cases hxv : x = v₀
      · exact Or.inl hxv
      · exact Or.inr ⟨hxv, hxS⟩
  have hQ :
      (∑ j : ι, MvPolynomial.C (A v₀ j) * MvPolynomial.X j) *
          (Matrix.diagonal (weightedXMatrix A *ᵥ 1)).principalMinor (U \ S) =
        ∏ i ∈ Sᶜ, ∑ k : ι, MvPolynomial.C (A i k) * MvPolynomial.X k := by
    rw [principalMinor_diagonal]
    simp only [weightedXMatrix_mulVec_one]
    have hprod := Finset.prod_insert
      (f := fun i ↦ ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j) hv₀US
    rw [← hprod, hinsert]
  have reassoc :
      (∑ j : ι, MvPolynomial.C (A v₀ j) * MvPolynomial.X j) *
          ((-weightedXMatrix A).principalMinor S *
            (Matrix.diagonal (weightedXMatrix A *ᵥ 1)).principalMinor (U \ S)) =
        (-weightedXMatrix A).principalMinor S *
          (∏ i ∈ Sᶜ, ∑ k : ι, MvPolynomial.C (A i k) * MvPolynomial.X k) := by
    rw [← mul_assoc, mul_comm _ ((-weightedXMatrix A).principalMinor S), mul_assoc, hQ]
  rw [reassoc, multivariable_product_rule_univ, Finset.sum_eq_single S]
  · rw [neg_weightedXMatrix_principalMinor, finsetPDeriv_C_mul, finsetPDeriv_prod_X_self, mul_one,
      finsetPDeriv_prod_sum_weightedX_eq_permanent, map_mul]
  · intro T _ hTS
    by_cases hsub : T ⊆ S
    · have hssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hTS⟩
      have hcard : #T < #S := Finset.card_lt_card hssub
      have hcompl_lt : #(Sᶜ) < #(Tᶜ) := by
        have hT := Finset.card_add_card_compl T
        have hSc := Finset.card_add_card_compl S
        omega
      have hQ0 :
          finsetPDeriv Tᶜ (∏ i ∈ Sᶜ, ∑ k : ι, MvPolynomial.C (A i k) * MvPolynomial.X k) = 0 :=
        finsetPDeriv_eq_zero_of_isHomogeneous_lt
          (isHomogeneous_prod_linear_weightedX A Sᶜ) hcompl_lt
      rw [hQ0, mul_zero]
    · rw [neg_weightedXMatrix_principalMinor, finsetPDeriv_C_mul, finsetPDeriv_prod_X_eq_ite,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hsub, mul_zero, zero_mul]
  · intro hSmem
    exact absurd (Finset.mem_univ S) hSmem

/-- Specialization of `hamCycleIdentity_symbolic` to `Fin n` (`1 ≤ n`) with distinguished last
vertex `⟨n - 1, _⟩`. -/
theorem hamCycleIdentity_symbolic_fin {n : ℕ} (hn : 1 ≤ n) [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.cyclicSum =
      ∑ S ∈ (Finset.univ.erase ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).powerset,
        (-A).principalMinor S *
          (A.submatrix (Subtype.val : ↥(Sᶜ : Finset (Fin n)) → Fin n) Subtype.val).permanent :=
  hamCycleIdentity_symbolic A ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

end SymbolicMainProof

end Papers.arxiv_2510_02473
