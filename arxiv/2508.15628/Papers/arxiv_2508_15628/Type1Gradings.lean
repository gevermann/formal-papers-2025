module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.GrassmannConjecture
public import Papers.arxiv_2508_15628.DualityAndTypes

/-!
# Concrete Automorphisms and Homogeneous Gradings of Type 1 in the Grassmann Algebra

This module formalizes Section 3.1 of Alan Guimarães, *Interplay between
$\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey*
(`arXiv:2508.15628`, lines 418–458):

1. **Generator degree assignments and diagonal type 1 automorphisms**:
   - Generator degree assignments `type1DegK` ($\|\cdot\|_k$), `type1DegKStar` ($\|\cdot\|_{k^*}$),
     and `type1DegInfty` ($\|\cdot\|_\infty$) on `ℕ+`, together with the monomial degree
     `monomialDeg deg s = ∑ i ∈ s, deg i`.
   - Diagonal sign automorphisms `type1Aut` sending $e_i \mapsto (-1)^{\mathrm{deg}(i)} e_i$,
     their involutivity (`type1Aut_involutive`), membership in `IsType1` (`type1Aut_isType1`), and
     the induced homogeneous $\mathbb{Z}_2$-grading `gradedOfGeneratorDeg` with its explicit
     monomial span characterization (`gradedOfGeneratorDeg_eq_span`).
2. **Canonical homogeneous Grassmann gradings and classification**:
   - The three canonical homogeneous Grassmann gradings `gradingEk` ($E_k$), `gradingEkStar`
     ($E_{k^*}$), and `gradingEInfty` ($E_\infty$), identifications `gradingEk_zero_eq_canonical`
     ($E_0 = E_{\mathrm{can}}$) and `gradingEkStar_zero_eq_trivial` ($E_{0^*} = E_{\mathrm{triv}}$),
     matching parity involutions (`type1Aut_canonical_eq_parityInvolution`,
     `type1Aut_trivial_eq_refl`), and the classification theorem
     `exists_gradedAlgEquiv_type1_of_isHomogeneous` showing every homogeneous $\mathbb{Z}_2$-grading
     on `ExteriorAlgebra F L` is graded-algebra isomorphic to one of $E_k$, $E_{k^*}$, or
     $E_\infty$.

## Main declarations

- `Papers.arxiv_2508_15628.type1DegK`, `Papers.arxiv_2508_15628.type1DegKStar`,
  `Papers.arxiv_2508_15628.type1DegInfty`, `Papers.arxiv_2508_15628.monomialDeg`: generator
  and monomial degree assignments for homogeneous Grassmann gradings.
- `Papers.arxiv_2508_15628.type1Aut`, `Papers.arxiv_2508_15628.type1Aut_grassmannGen`,
  `Papers.arxiv_2508_15628.type1Aut_involutive`, `Papers.arxiv_2508_15628.type1Aut_isType1`:
  diagonal sign automorphisms of type 1.
- `Papers.arxiv_2508_15628.gradedOfGeneratorDeg`,
  `Papers.arxiv_2508_15628.gradedOfGeneratorDeg_eq_span`,
  `Papers.arxiv_2508_15628.gradingEk`, `Papers.arxiv_2508_15628.gradingEkStar`,
  `Papers.arxiv_2508_15628.gradingEInfty`,
  `Papers.arxiv_2508_15628.gradingEk_zero_eq_canonical`,
  `Papers.arxiv_2508_15628.gradingEkStar_zero_eq_trivial`,
  `Papers.arxiv_2508_15628.exists_gradedAlgEquiv_type1_of_isHomogeneous`: the gradings $E_k$,
  $E_{k^*}$, $E_\infty$ and classification of homogeneous Grassmann gradings up to graded
  isomorphism.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.1 (lines 418–458): generator degree functions $\|\cdot\|_k$, $\|\cdot\|_{k^*}$,
  $\|\cdot\|_\infty$, gradings $E_k$, $E_{k^*}$, $E_\infty$, recovery of $E_{\mathrm{can}}$ and
  trivial grading, classification of homogeneous Grassmann gradings up to isomorphism, and diagonal
  type 1 automorphisms — `type1DegK`, `type1DegKStar`, `type1DegInfty`, `monomialDeg`,
  `type1Aut`, `gradedOfGeneratorDeg`, `gradingEk`, `gradingEkStar`, `gradingEInfty`,
  `gradingEk_zero_eq_canonical`, `gradingEkStar_zero_eq_trivial`,
  `type1Aut_canonical_eq_parityInvolution`, `type1Aut_trivial_eq_refl`,
  `exists_gradedAlgEquiv_type1_of_isHomogeneous`.

## Formalization Notes

None.
-/

public section

open scoped GradedAlgebra

namespace Papers.arxiv_2508_15628

/-! ### Concrete automorphisms and homogeneous gradings of type 1 (Section 3.1) -/

section Type1Gradings

/-- Generator degree assignment $\|\cdot\|_k$ for the grading $E_k$: `0` on `1 ≤ i ≤ k` and `1`
for `i > k`. -/
@[expose] def type1DegK (k : ℕ) (i : ℕ+) : ZMod 2 :=
  if (i : ℕ) ≤ k then 0 else 1

/-- Definitional unfolding of `type1DegK`. -/
theorem type1DegK_def (k : ℕ) (i : ℕ+) :
    type1DegK k i = if (i : ℕ) ≤ k then 0 else 1 := rfl

@[simp, grind =]
theorem type1DegK_of_le {k : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ k) : type1DegK k i = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp, grind =]
theorem type1DegK_of_gt {k : ℕ} {i : ℕ+} (hi : k < (i : ℕ)) : type1DegK k i = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hi)

@[grind =]
theorem type1DegK_zero (i : ℕ+) : type1DegK 0 i = 1 :=
  type1DegK_of_gt i.pos

/-- Generator degree assignment $\|\cdot\|_{k^*}$ for the grading $E_{k^*}$: `1` on `1 ≤ i ≤ k`
and `0` for `i > k`. -/
@[expose] def type1DegKStar (k : ℕ) (i : ℕ+) : ZMod 2 :=
  if (i : ℕ) ≤ k then 1 else 0

/-- Definitional unfolding of `type1DegKStar`. -/
theorem type1DegKStar_def (k : ℕ) (i : ℕ+) :
    type1DegKStar k i = if (i : ℕ) ≤ k then 1 else 0 := rfl

@[simp, grind =]
theorem type1DegKStar_of_le {k : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ k) : type1DegKStar k i = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp, grind =]
theorem type1DegKStar_of_gt {k : ℕ} {i : ℕ+} (hi : k < (i : ℕ)) : type1DegKStar k i = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hi)

@[grind =]
theorem type1DegKStar_zero (i : ℕ+) : type1DegKStar 0 i = 0 :=
  type1DegKStar_of_gt i.pos

/-- Generator degree assignment $\|\cdot\|_\infty$ for the grading $E_\infty$: `0` for even `i`
and `1` for odd `i`. -/
@[expose] def type1DegInfty (i : ℕ+) : ZMod 2 :=
  if Even (i : ℕ) then 0 else 1

/-- Definitional unfolding of `type1DegInfty`. -/
theorem type1DegInfty_def (i : ℕ+) :
    type1DegInfty i = if Even (i : ℕ) then 0 else 1 := rfl

@[simp, grind =]
theorem type1DegInfty_of_even {i : ℕ+} (hi : Even (i : ℕ)) : type1DegInfty i = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp, grind =]
theorem type1DegInfty_of_odd {i : ℕ+} (hi : ¬ Even (i : ℕ)) : type1DegInfty i = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- Total `ZMod 2`-degree $\|e_{i_1} \cdots e_{i_t}\| = \sum_{r=1}^t \|e_{i_r}\|$ of a finite
generator index set `s : Finset ℕ+`. -/
@[expose] def monomialDeg (deg : ℕ+ → ZMod 2) (s : Finset ℕ+) : ZMod 2 :=
  ∑ i ∈ s, deg i

/-- Definitional unfolding of `monomialDeg`. -/
theorem monomialDeg_def (deg : ℕ+ → ZMod 2) (s : Finset ℕ+) :
    monomialDeg deg s = ∑ i ∈ s, deg i := rfl

@[simp, grind =]
theorem monomialDeg_empty (deg : ℕ+ → ZMod 2) : monomialDeg deg ∅ = 0 := rfl

@[simp, grind =]
theorem monomialDeg_singleton (deg : ℕ+ → ZMod 2) (i : ℕ+) : monomialDeg deg {i} = deg i := by
  simp [monomialDeg_def]

theorem monomialDeg_insert {deg : ℕ+ → ZMod 2} {i : ℕ+} {s : Finset ℕ+} (hi : i ∉ s) :
    monomialDeg deg (insert i s) = deg i + monomialDeg deg s := by
  simp [monomialDeg_def, Finset.sum_insert hi]

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

private lemma signGen_antiComm (b : Module.Basis ℕ+ F L) (deg : ℕ+ → ZMod 2) (i j : ℕ+) :
    (if deg i = 0 then grassmannGen b i else -grassmannGen b i) *
      (if deg j = 0 then grassmannGen b j else -grassmannGen b j) +
    (if deg j = 0 then grassmannGen b j else -grassmannGen b j) *
      (if deg i = 0 then grassmannGen b i else -grassmannGen b i) = 0 := by
  by_cases hi : deg i = 0 <;> by_cases hj : deg j = 0 <;> simp only [hi, hj, ↓reduceIte]
  · exact grassmannGen_mul_add b i j
  · rw [mul_neg, neg_mul, ← neg_add, grassmannGen_mul_add b i j, neg_zero]
  · rw [neg_mul, mul_neg, ← neg_add, grassmannGen_mul_add b i j, neg_zero]
  · rw [neg_mul_neg, neg_mul_neg]
    exact grassmannGen_mul_add b i j

private lemma signGen_inv (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) (i : ℕ+) :
    endomorphismOfAntiComm hchar b
      (fun k ↦ if deg k = 0 then grassmannGen b k else -grassmannGen b k)
      (signGen_antiComm b deg)
      (if deg i = 0 then grassmannGen b i else -grassmannGen b i) = grassmannGen b i := by
  by_cases hi : deg i = 0
  · simp [hi]
  · simp [hi]

/-- The diagonal type 1 automorphism of `ExteriorAlgebra F L` associated to a basis
`b : Module.Basis ℕ+ F L` and generator degree map `deg : ℕ+ → ZMod 2`, sending `grassmannGen b i`
to `grassmannGen b i` if `deg i = 0` and `-grassmannGen b i` otherwise. -/
noncomputable def type1Aut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  automorphismOfAntiCommInvolutive hchar b
    (fun i ↦ if deg i = 0 then grassmannGen b i else -grassmannGen b i)
    (signGen_antiComm b deg) (signGen_inv hchar b deg)

@[simp, grind =]
theorem type1Aut_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) (i : ℕ+) :
    type1Aut hchar b deg (grassmannGen b i) =
      if deg i = 0 then grassmannGen b i else -grassmannGen b i :=
  automorphismOfAntiCommInvolutive_grassmannGen hchar b _ _ _ i

@[simp, grind =]
theorem type1Aut_involutive (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) (x : ExteriorAlgebra F L) :
    type1Aut hchar b deg (type1Aut hchar b deg x) = x :=
  automorphismOfAntiCommInvolutive_involutive hchar b _ _ _ x

private lemma list_prod_signGen (b : Module.Basis ℕ+ F L) (deg : ℕ+ → ZMod 2) (l : List ℕ+) :
    (l.map fun i ↦ if deg i = 0 then grassmannGen b i else -grassmannGen b i).prod =
      if (l.map deg).sum = 0 then (l.map (grassmannGen b)).prod
      else -(l.map (grassmannGen b)).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    rcases Superalgebra.eq_zero_or_eq_one (deg i) with h0 | h1 <;>
      rcases Superalgebra.eq_zero_or_eq_one (tl.map deg).sum with t0 | t1
    · simp [h0, t0]
    · simp [h0, t1, mul_neg]
    · simp [h1, t0, neg_mul]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h1, t1, h11]

/-- Action of `type1Aut hchar b deg` on any sorted monomial basis element `monomialBasis b s`. -/
theorem type1Aut_monomialBasis (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) (s : Finset ℕ+) :
    type1Aut hchar b deg (monomialBasis b s) =
      if monomialDeg deg s = 0 then monomialBasis b s else -monomialBasis b s := by
  rw [monomialBasis_eq_prod_sort, map_list_prod, List.map_map]
  have hcomp :
      ((type1Aut hchar b deg : ExteriorAlgebra F L → ExteriorAlgebra F L) ∘ grassmannGen b) =
        fun i ↦ if deg i = 0 then grassmannGen b i else -grassmannGen b i :=
    funext fun i ↦ type1Aut_grassmannGen hchar b deg i
  rw [hcomp, list_prod_signGen b deg (s.sort (· ≤ ·))]
  have hsum : ((s.sort (· ≤ ·)).map deg).sum = monomialDeg deg s := by
    rw [monomialDeg_def, ← List.sum_toFinset deg (s.sort_nodup (· ≤ ·))]
    congr 1
    ext i
    simp
  rw [hsum]

/-- Every diagonal sign automorphism `type1Aut hchar b deg` is of type 1. -/
theorem type1Aut_isType1 (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) : IsType1 (type1Aut hchar b deg) := by
  refine isType1_iff_exists_basis.mpr ⟨b, Set.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
  rw [mem_eigenvectorIndexSet_iff, type1Aut_grassmannGen]
  by_cases hi : deg i = 0
  · exact Or.inl (ite_eq_left_iff.mpr fun h ↦ absurd hi h)
  · exact Or.inr (ite_eq_right_iff.mpr fun h ↦ absurd h hi)

/-- The homogeneous $\mathbb{Z}_2$-grading on `ExteriorAlgebra F L` induced by assigning degrees
`deg : ℕ+ → ZMod 2` to the generators of `b : Module.Basis ℕ+ F L`. -/
@[expose] noncomputable def gradedOfGeneratorDeg (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) : ZMod 2 → Submodule F (ExteriorAlgebra F L) :=
  inducedZ2Grading (type1Aut hchar b deg)

/-- Definitional unfolding of `gradedOfGeneratorDeg`. -/
theorem gradedOfGeneratorDeg_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) :
    gradedOfGeneratorDeg hchar b deg = inducedZ2Grading (type1Aut hchar b deg) := rfl

/-- Internal `GradedAlgebra` structure on `gradedOfGeneratorDeg hchar b deg`. -/
@[instance_reducible]
noncomputable def gradedAlgebraGradedOfGeneratorDeg (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (deg : ℕ+ → ZMod 2) :
    GradedAlgebra (gradedOfGeneratorDeg hchar b deg) :=
  gradedAlgebraInducedZ2Grading hchar (type1Aut_involutive hchar b deg)

/-- Every monomial `monomialBasis b s` belongs to the `monomialDeg deg s`-component of
`gradedOfGeneratorDeg hchar b deg`. -/
theorem gradedOfGeneratorDeg_monomialBasis_mem (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (deg : ℕ+ → ZMod 2) (s : Finset ℕ+) :
    monomialBasis b s ∈ gradedOfGeneratorDeg hchar b deg (monomialDeg deg s) := by
  rw [gradedOfGeneratorDeg_def]
  rcases Superalgebra.eq_zero_or_eq_one (monomialDeg deg s) with h0 | h1
  · rw [h0, mem_inducedZ2Grading_zero_iff, type1Aut_monomialBasis,
      ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  · rw [h1, mem_inducedZ2Grading_one_iff, type1Aut_monomialBasis,
      ite_eq_right_iff.mpr fun h ↦ by rw [h1] at h; exact absurd h (by decide)]

/-- The `d`-th component of `gradedOfGeneratorDeg hchar b deg` equals the `F`-linear span of all
sorted exterior monomials `monomialBasis b s` of total degree `monomialDeg deg s = d`. -/
theorem gradedOfGeneratorDeg_eq_span (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (deg : ℕ+ → ZMod 2) (d : ZMod 2) :
    gradedOfGeneratorDeg hchar b deg d =
      Submodule.span F {x | ∃ s : Finset ℕ+, monomialDeg deg s = d ∧ monomialBasis b s = x} := by
  classical
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hsum :
        x = ∑ s ∈ (b.ExteriorAlgebra.repr x).support,
          (b.ExteriorAlgebra.repr x s) • monomialBasis b s := by
      have hlin := b.ExteriorAlgebra.linearCombination_repr x
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    rw [hsum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hne : b.ExteriorAlgebra.repr x s ≠ 0 := Finsupp.mem_support_iff.mp hs
    refine ⟨s, ?_, rfl⟩
    have hcoeff_sum : ∀ (S : Finset (Finset ℕ+)) (c : Finset ℕ+ → F),
        b.ExteriorAlgebra.repr (∑ t ∈ S, c t • monomialBasis b t) s =
          if s ∈ S then c s else 0 := by
      intro S c
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
          monomialBasis_def, b.ExteriorAlgebra.repr_self, smul_eq_mul, ih]
        by_cases hsa : s = a
        · subst hsa
          simp [ha]
        · simp [hsa]
    have hmap :
        b.ExteriorAlgebra.repr (type1Aut hchar b deg x) s =
          (if monomialDeg deg s = 0 then (1 : F) else -1) * b.ExteriorAlgebra.repr x s := by
      have hval :
          type1Aut hchar b deg x =
            ∑ t ∈ (b.ExteriorAlgebra.repr x).support,
              ((if monomialDeg deg t = 0 then (1 : F) else -1) *
                b.ExteriorAlgebra.repr x t) • monomialBasis b t := by
        conv_lhs => rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_smul, type1Aut_monomialBasis]
        by_cases hdt : monomialDeg deg t = 0
        · simp [hdt]
        · simp [hdt, neg_smul, smul_neg]
      rw [hval, hcoeff_sum, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    rw [gradedOfGeneratorDeg_def] at hx
    rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
    · rw [mem_inducedZ2Grading_zero_iff] at hx
      rw [hx] at hmap
      by_contra hnd
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnd), neg_one_mul] at hmap
      have h2c : (2 : F) * b.ExteriorAlgebra.repr x s = 0 := by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp hmap
      exact hne ((mul_eq_zero.mp h2c).resolve_left htwo)
    · rw [mem_inducedZ2Grading_one_iff] at hx
      rw [hx, map_neg, Finsupp.neg_apply] at hmap
      by_contra hnd
      have hd0 : monomialDeg deg s = 0 :=
        (Superalgebra.eq_zero_or_eq_one (monomialDeg deg s)).resolve_right hnd
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h), one_mul] at hmap
      have h2c : (2 : F) * b.ExteriorAlgebra.repr x s = 0 := by
        rw [two_mul]
        exact eq_neg_iff_add_eq_zero.mp hmap.symm
      exact hne ((mul_eq_zero.mp h2c).resolve_left htwo)
  · rintro _ ⟨s, rfl, rfl⟩
    exact gradedOfGeneratorDeg_monomialBasis_mem hchar b deg s

/-- Every `gradedOfGeneratorDeg hchar b deg` is a homogeneous Grassmann grading. -/
theorem isHomogeneousGrassmannGrading_gradedOfGeneratorDeg (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (deg : ℕ+ → ZMod 2) :
    Superalgebra.IsHomogeneousGrassmannGrading (gradedOfGeneratorDeg hchar b deg) :=
  Superalgebra.IsHomogeneousGrassmannGrading.of_basis b fun i ↦
    ⟨deg i, by
      rw [← grassmannGen_def, ← monomialBasis_singleton, ← monomialDeg_singleton deg i]
      exact gradedOfGeneratorDeg_monomialBasis_mem hchar b deg {i}⟩

/-- The homogeneous Grassmann grading $E_k$ (`type1DegK k`). -/
@[expose] noncomputable def gradingEk (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (k : ℕ) : ZMod 2 → Submodule F (ExteriorAlgebra F L) :=
  gradedOfGeneratorDeg hchar b (type1DegK k)

/-- Definitional unfolding of `gradingEk`. -/
theorem gradingEk_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (k : ℕ) :
    gradingEk hchar b k = gradedOfGeneratorDeg hchar b (type1DegK k) := rfl

/-- Internal `GradedAlgebra` structure on `gradingEk hchar b k`. -/
@[instance_reducible]
noncomputable def gradedAlgebraGradingEk (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (k : ℕ) : GradedAlgebra (gradingEk hchar b k) :=
  gradedAlgebraGradedOfGeneratorDeg hchar b (type1DegK k)

/-- The homogeneous Grassmann grading $E_{k^*}$ (`type1DegKStar k`). -/
@[expose] noncomputable def gradingEkStar (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (k : ℕ) : ZMod 2 → Submodule F (ExteriorAlgebra F L) :=
  gradedOfGeneratorDeg hchar b (type1DegKStar k)

/-- Definitional unfolding of `gradingEkStar`. -/
theorem gradingEkStar_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (k : ℕ) :
    gradingEkStar hchar b k = gradedOfGeneratorDeg hchar b (type1DegKStar k) := rfl

/-- Internal `GradedAlgebra` structure on `gradingEkStar hchar b k`. -/
@[instance_reducible]
noncomputable def gradedAlgebraGradingEkStar (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (k : ℕ) : GradedAlgebra (gradingEkStar hchar b k) :=
  gradedAlgebraGradedOfGeneratorDeg hchar b (type1DegKStar k)

/-- The homogeneous Grassmann grading $E_\infty$ (`type1DegInfty`). -/
@[expose] noncomputable def gradingEInfty (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    ZMod 2 → Submodule F (ExteriorAlgebra F L) :=
  gradedOfGeneratorDeg hchar b type1DegInfty

/-- Definitional unfolding of `gradingEInfty`. -/
theorem gradingEInfty_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    gradingEInfty hchar b = gradedOfGeneratorDeg hchar b type1DegInfty := rfl

/-- Internal `GradedAlgebra` structure on `gradingEInfty hchar b`. -/
@[instance_reducible]
noncomputable def gradedAlgebraGradingEInfty (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    GradedAlgebra (gradingEInfty hchar b) :=
  gradedAlgebraGradedOfGeneratorDeg hchar b type1DegInfty

/-- For `k = 0`, `gradingEk hchar b 0` coincides with `canonicalGrassmannGrading F L`. -/
theorem gradingEk_zero_eq_canonical (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    gradingEk hchar b 0 = canonicalGrassmannGrading F L := by
  funext d
  rw [gradingEk_def, gradedOfGeneratorDeg_eq_span]
  have hdeg : ∀ s : Finset ℕ+, monomialDeg (type1DegK 0) s = (s.card : ZMod 2) := fun s ↦ by
    simp [monomialDeg_def]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · rw [canonicalGrassmannGrading_zero_eq_span b]
    congr 1 with x
    simp only [hdeg, ZMod.natCast_eq_zero_iff, even_iff_two_dvd, monomialBasis_def]
  · rw [canonicalGrassmannGrading_one_eq_span b]
    congr 1 with x
    simp only [hdeg, monomialBasis_def]
    refine exists_congr fun s ↦ and_congr_left fun _ ↦ ?_
    rw [Nat.odd_iff, ← ZMod.natCast_mod s.card 2]
    rcases Nat.mod_two_eq_zero_or_one s.card with h0 | h1
    · simp [h0]
    · simp [h1]

/-- For `k = 0`, `gradingEkStar hchar b 0` coincides with the trivial $\mathbb{Z}_2$-grading
`trivialZ2Grading F (ExteriorAlgebra F L)`. -/
theorem gradingEkStar_zero_eq_trivial (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    gradingEkStar hchar b 0 = trivialZ2Grading F (ExteriorAlgebra F L) := by
  funext d
  rw [gradingEkStar_def, gradedOfGeneratorDeg_eq_span]
  have hdeg : ∀ s : Finset ℕ+, monomialDeg (type1DegKStar 0) s = 0 := fun s ↦ by
    simp [monomialDeg_def]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · rw [trivialZ2Grading_zero_eq_top]
    have hset :
        {x | ∃ s : Finset ℕ+, monomialDeg (type1DegKStar 0) s = 0 ∧ monomialBasis b s = x} =
          Set.range (monomialBasis b) := by
      ext x
      simp [hdeg]
    rw [hset, monomialBasis_isBasis b |>.2.2]
  · rw [trivialZ2Grading_one_eq_bot]
    have hemp :
        {x | ∃ s : Finset ℕ+, monomialDeg (type1DegKStar 0) s = 1 ∧ monomialBasis b s = x} = ∅ := by
      ext x
      simp [hdeg]
    rw [hemp, Submodule.span_empty]

/-- `gradingEk hchar b k` is a homogeneous Grassmann grading. -/
theorem isHomogeneousGrassmannGrading_gradingEk (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (k : ℕ) : Superalgebra.IsHomogeneousGrassmannGrading (gradingEk hchar b k) :=
  isHomogeneousGrassmannGrading_gradedOfGeneratorDeg hchar b (type1DegK k)

/-- `gradingEkStar hchar b k` is a homogeneous Grassmann grading. -/
theorem isHomogeneousGrassmannGrading_gradingEkStar (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (k : ℕ) :
    Superalgebra.IsHomogeneousGrassmannGrading (gradingEkStar hchar b k) :=
  isHomogeneousGrassmannGrading_gradedOfGeneratorDeg hchar b (type1DegKStar k)

/-- `gradingEInfty hchar b` is a homogeneous Grassmann grading. -/
theorem isHomogeneousGrassmannGrading_gradingEInfty (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    Superalgebra.IsHomogeneousGrassmannGrading (gradingEInfty hchar b) :=
  isHomogeneousGrassmannGrading_gradedOfGeneratorDeg hchar b type1DegInfty

/-- The automorphism `type1Aut hchar b (type1DegK 0)` ($e_i \mapsto -e_i$) coincides with the
parity involution of `canonicalGrassmannGrading F L`. -/
theorem type1Aut_canonical_eq_parityInvolution (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    type1Aut hchar b (type1DegK 0) =
      Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading F L) := by
  ext x
  change (type1Aut hchar b (type1DegK 0)).toAlgHom x =
    (Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading F L)).toAlgHom x
  congr 1
  refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
  rw [AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def,
    type1Aut_grassmannGen, type1DegK_zero, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
    Superalgebra.parityInvolutionAlgEquiv_apply,
    Superalgebra.parityInvolution_of_mem_one _ (grassmannGen_mem_canonical_one b i)]

/-- The automorphism `type1Aut hchar b (type1DegKStar 0)` ($e_i \mapsto e_i$) coincides with the
identity automorphism `AlgEquiv.refl`. -/
theorem type1Aut_trivial_eq_refl (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    type1Aut hchar b (type1DegKStar 0) = AlgEquiv.refl := by
  ext x
  change (type1Aut hchar b (type1DegKStar 0)).toAlgHom x =
    (AlgEquiv.refl : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L).toAlgHom x
  congr 1
  refine ExteriorAlgebra.hom_ext_basis b fun i ↦ ?_
  rw [AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def,
    type1Aut_grassmannGen, type1DegKStar_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rfl

/-! #### Classification of homogeneous Grassmann gradings (Section 3.1, line 450) -/

private def gradedAlgEquivOfEq {𝒜 ℬ₀ ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L)}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ₀] [GradedAlgebra ℬ]
    (hEq : 𝒜 = ℬ₀) (e : ℬ₀ ≃ₐᵍ[F] ℬ) : 𝒜 ≃ₐᵍ[F] ℬ :=
  { e.toAlgEquiv, e.toAlgHom with
    map_mem := fun {_ _} hx ↦ e.map_mem (hEq ▸ hx) }

private lemma grading_eq_gradedOfGeneratorDeg_of_basis (hchar : ringChar F ≠ 2)
    (c : Module.Basis ℕ+ F L) (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) [GradedAlgebra 𝒜]
    (deg : ℕ+ → ZMod 2) (hdeg : ∀ i : ℕ+, grassmannGen c i ∈ 𝒜 (deg i)) :
    𝒜 = gradedOfGeneratorDeg hchar c deg := by
  have hhom := homogeneous_grading_to_automorphism_pm hchar c 𝒜 fun i ↦ ⟨deg i, hdeg i⟩
  have hφ : Superalgebra.parityInvolutionAlgEquiv 𝒜 = type1Aut hchar c deg := by
    ext x
    change (Superalgebra.parityInvolutionAlgEquiv 𝒜).toAlgHom x =
      (type1Aut hchar c deg).toAlgHom x
    congr 1
    refine ExteriorAlgebra.hom_ext_basis c fun i ↦ ?_
    rw [AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def,
      type1Aut_grassmannGen, Superalgebra.parityInvolutionAlgEquiv_apply]
    rcases Superalgebra.eq_zero_or_eq_one (deg i) with h0 | h1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
      exact Superalgebra.parityInvolution_of_mem_zero 𝒜 (h0 ▸ hdeg i)
    · rw [ite_eq_right_iff.mpr fun h ↦ by rw [h1] at h; exact absurd h (by decide)]
      exact Superalgebra.parityInvolution_of_mem_one 𝒜 (h1 ▸ hdeg i)
  rw [← hhom.2.1, hφ, gradedOfGeneratorDeg_def]

private noncomputable def gradedAlgEquiv_of_deg_perm (hchar : ringChar F ≠ 2)
    (c b : Module.Basis ℕ+ F L) (deg deg' : ℕ+ → ZMod 2) (σ : Equiv.Perm ℕ+)
    (hσ : ∀ i : ℕ+, deg' (σ i) = deg i) :
    let _ := gradedAlgebraGradedOfGeneratorDeg hchar c deg
    let _ := gradedAlgebraGradedOfGeneratorDeg hchar b deg'
    gradedOfGeneratorDeg hchar c deg ≃ₐᵍ[F] gradedOfGeneratorDeg hchar b deg' := by
  let eL : L ≃ₗ[F] L := c.equiv b σ
  let E : ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
    Superalgebra.exteriorAlgEquivOfLinearEquiv eL
  have hconj : ∀ x, type1Aut hchar b deg' (E x) = E (type1Aut hchar c deg x) := by
    intro x
    change ((type1Aut hchar b deg').toAlgHom.comp E.toAlgHom) x =
      (E.toAlgHom.comp (type1Aut hchar c deg).toAlgHom) x
    congr 1
    refine ExteriorAlgebra.hom_ext_basis c fun i ↦ ?_
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def]
    have hEi : E (grassmannGen c i) = grassmannGen b (σ i) := by
      rw [grassmannGen_def, Superalgebra.exteriorAlgEquivOfLinearEquiv_ι,
        Module.Basis.equiv_apply, grassmannGen_def]
    rw [hEi, type1Aut_grassmannGen, type1Aut_grassmannGen, hσ i]
    by_cases hi : deg i = 0
    · simp [hi, hEi]
    · simp [hi, hEi, map_neg]
  exact gradedAlgEquivOfConj hchar (type1Aut_involutive hchar c deg)
    (type1Aut_involutive hchar b deg') E hconj

private noncomputable def denumerableEquivOfInfiniteSets (S T : Set ℕ+)
    (hS : S.Infinite) (hT : T.Infinite) : ↥S ≃ ↥T := by
  classical
  have : Encodable ↥S := Encodable.ofCountable ↥S
  have : Encodable ↥T := Encodable.ofCountable ↥T
  have : Infinite ↥S := Set.infinite_coe_iff.mpr hS
  have : Infinite ↥T := Set.infinite_coe_iff.mpr hT
  have : Denumerable ↥S := Denumerable.ofEncodableOfInfinite ↥S
  have : Denumerable ↥T := Denumerable.ofEncodableOfInfinite ↥T
  exact (Denumerable.eqv ↥S).trans (Denumerable.eqv ↥T).symm

private lemma infinite_gt_nat (k : ℕ) : ({i : ℕ+ | k < (i : ℕ)} : Set ℕ+).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ Nat.succPNat (k + m)) ?_ ?_
  · intro m₁ m₂ h
    have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    dsimp only at hval
    rw [Nat.succPNat_coe, Nat.succPNat_coe] at hval
    omega
  · intro m
    change k < (Nat.succPNat (k + m) : ℕ)
    rw [Nat.succPNat_coe]
    omega

private lemma infinite_even_pnat : ({i : ℕ+ | Even (i : ℕ)} : Set ℕ+).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ Nat.succPNat (2 * m + 1)) ?_ ?_
  · intro m₁ m₂ h
    have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    dsimp only at hval
    rw [Nat.succPNat_coe, Nat.succPNat_coe] at hval
    omega
  · intro m
    change Even (Nat.succPNat (2 * m + 1) : ℕ)
    rw [Nat.succPNat_coe]
    exact ⟨m + 1, by omega⟩

private lemma infinite_odd_pnat : ({i : ℕ+ | ¬ Even (i : ℕ)} : Set ℕ+).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ Nat.succPNat (2 * m)) ?_ ?_
  · intro m₁ m₂ h
    have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    dsimp only at hval
    rw [Nat.succPNat_coe, Nat.succPNat_coe] at hval
    omega
  · intro m
    change ¬ Even (Nat.succPNat (2 * m) : ℕ)
    rw [Nat.succPNat_coe, Nat.not_even_iff_odd]
    exact ⟨m, rfl⟩

private def equivFinLePNat (k : ℕ) : Fin k ≃ ↥({i : ℕ+ | (i : ℕ) ≤ k} : Set ℕ+) where
  toFun m := ⟨Nat.succPNat m.1, by
    change (Nat.succPNat m.1 : ℕ) ≤ k
    rw [Nat.succPNat_coe]
    exact Nat.succ_le_of_lt m.2⟩
  invFun i := ⟨(i.1 : ℕ) - 1, by
    have hp : 1 ≤ (i.1 : ℕ) := i.1.pos
    have hle : (i.1 : ℕ) ≤ k := i.2
    omega⟩
  left_inv m := Fin.ext (by
    dsimp only
    rw [Nat.succPNat_coe]
    omega)
  right_inv i := Subtype.ext (PNat.eq (by
    change (Nat.succPNat ((i.1 : ℕ) - 1) : ℕ) = (i.1 : ℕ)
    rw [Nat.succPNat_coe]
    have hp : 1 ≤ (i.1 : ℕ) := i.1.pos
    omega))

private noncomputable def permOfPreds (P Q : Set ℕ+) (e₀ : ↥P ≃ ↥Q) (e₁ : ↥Pᶜ ≃ ↥Qᶜ) :
    Equiv.Perm ℕ+ := by
  classical
  exact (Equiv.Set.sumCompl P).symm.trans ((e₀.sumCongr e₁).trans (Equiv.Set.sumCompl Q))

private lemma permOfPreds_mem_iff (P Q : Set ℕ+) (e₀ : ↥P ≃ ↥Q) (e₁ : ↥Pᶜ ≃ ↥Qᶜ) (i : ℕ+) :
    permOfPreds P Q e₀ e₁ i ∈ Q ↔ i ∈ P := by
  classical
  by_cases hi : i ∈ P
  · have hsum : (Equiv.Set.sumCompl P).symm i = Sum.inl ⟨i, hi⟩ :=
      (Equiv.Set.sumCompl P).symm_apply_eq.mpr rfl
    simp [permOfPreds, hsum, hi]
  · have hsum : (Equiv.Set.sumCompl P).symm i = Sum.inr ⟨i, hi⟩ :=
      (Equiv.Set.sumCompl P).symm_apply_eq.mpr rfl
    have hnotQ : ((e₁ ⟨i, hi⟩ : ↥Qᶜ) : ℕ+) ∉ Q := (e₁ ⟨i, hi⟩).2
    simp [permOfPreds, hsum, hi, hnotQ]

private lemma exists_type1_deg_perm (deg : ℕ+ → ZMod 2) :
    ∃ deg' : ℕ+ → ZMod 2,
      ((∃ k : ℕ, deg' = type1DegK k) ∨ (∃ k : ℕ, deg' = type1DegKStar k) ∨
        deg' = type1DegInfty) ∧
      ∃ σ : Equiv.Perm ℕ+, ∀ i : ℕ+, deg' (σ i) = deg i := by
  classical
  let S₀ : Set ℕ+ := {i : ℕ+ | deg i = 0}
  by_cases hS₀ : S₀.Finite
  · have hS₀c_inf : S₀ᶜ.Infinite := hS₀.infinite_compl
    have : Fintype ↥S₀ := hS₀.fintype
    let k : ℕ := Fintype.card ↥S₀
    let T₀ : Set ℕ+ := {i : ℕ+ | (i : ℕ) ≤ k}
    have : Fintype ↥T₀ := Fintype.ofEquiv (Fin k) (equivFinLePNat k)
    have hcard : Fintype.card ↥S₀ = Fintype.card ↥T₀ := by
      rw [← Fintype.card_congr (equivFinLePNat k), Fintype.card_fin]
    have hT₀c_eq : T₀ᶜ = {i : ℕ+ | k < (i : ℕ)} := by
      ext i
      simp [T₀]
    have hT₀c_inf : T₀ᶜ.Infinite := by
      rw [hT₀c_eq]
      exact infinite_gt_nat k
    let σ := permOfPreds S₀ T₀ (Fintype.equivOfCardEq hcard)
      (denumerableEquivOfInfiniteSets S₀ᶜ T₀ᶜ hS₀c_inf hT₀c_inf)
    refine ⟨type1DegK k, Or.inl ⟨k, rfl⟩, σ, fun i ↦ ?_⟩
    by_cases hi : deg i = 0
    · have hσi : σ i ∈ T₀ := (permOfPreds_mem_iff S₀ T₀ _ _ i).mpr hi
      rw [hi, type1DegK_of_le hσi]
    · have hσi : σ i ∉ T₀ := fun h ↦ hi ((permOfPreds_mem_iff S₀ T₀ _ _ i).mp h)
      have hgt : k < (σ i : ℕ) := not_le.mp hσi
      rw [type1DegK_of_gt hgt, (Superalgebra.eq_zero_or_eq_one (deg i)).resolve_left hi]
  · let S₁ : Set ℕ+ := {i : ℕ+ | deg i = 1}
    have hS₁_eq : S₁ = S₀ᶜ := by
      ext i
      simp only [S₁, S₀, Set.mem_compl_iff]
      rcases Superalgebra.eq_zero_or_eq_one (deg i) with h0 | h1
      · simp [h0]
      · simp [h1]
    by_cases hS₁ : S₁.Finite
    · have hS₀_inf : S₀.Infinite := hS₀
      have : Fintype ↥S₁ := hS₁.fintype
      let k : ℕ := Fintype.card ↥S₁
      let T₁ : Set ℕ+ := {i : ℕ+ | (i : ℕ) ≤ k}
      have : Fintype ↥T₁ := Fintype.ofEquiv (Fin k) (equivFinLePNat k)
      have hcard : Fintype.card ↥S₁ = Fintype.card ↥T₁ := by
        rw [← Fintype.card_congr (equivFinLePNat k), Fintype.card_fin]
      have hS₁c_inf : S₁ᶜ.Infinite := by
        rw [hS₁_eq, compl_compl]
        exact hS₀_inf
      have hT₁c_eq : T₁ᶜ = {i : ℕ+ | k < (i : ℕ)} := by
        ext i
        simp [T₁]
      have hT₁c_inf : T₁ᶜ.Infinite := by
        rw [hT₁c_eq]
        exact infinite_gt_nat k
      let σ := permOfPreds S₁ T₁ (Fintype.equivOfCardEq hcard)
        (denumerableEquivOfInfiniteSets S₁ᶜ T₁ᶜ hS₁c_inf hT₁c_inf)
      refine ⟨type1DegKStar k, Or.inr (Or.inl ⟨k, rfl⟩), σ, fun i ↦ ?_⟩
      by_cases hi : deg i = 1
      · have hσi : σ i ∈ T₁ := (permOfPreds_mem_iff S₁ T₁ _ _ i).mpr hi
        rw [hi, type1DegKStar_of_le hσi]
      · have hσi : σ i ∉ T₁ := fun h ↦ hi ((permOfPreds_mem_iff S₁ T₁ _ _ i).mp h)
        have hgt : k < (σ i : ℕ) := not_le.mp hσi
        rw [type1DegKStar_of_gt hgt, (Superalgebra.eq_zero_or_eq_one (deg i)).resolve_right hi]
    · have hS₀_inf : S₀.Infinite := hS₀
      have hS₀c_inf : S₀ᶜ.Infinite := by
        rw [← hS₁_eq]
        exact hS₁
      let T₀ : Set ℕ+ := {i : ℕ+ | Even (i : ℕ)}
      have hT₀_inf : T₀.Infinite := infinite_even_pnat
      have hT₀c_inf : T₀ᶜ.Infinite := infinite_odd_pnat
      let σ := permOfPreds S₀ T₀
        (denumerableEquivOfInfiniteSets S₀ T₀ hS₀_inf hT₀_inf)
        (denumerableEquivOfInfiniteSets S₀ᶜ T₀ᶜ hS₀c_inf hT₀c_inf)
      refine ⟨type1DegInfty, Or.inr (Or.inr rfl), σ, fun i ↦ ?_⟩
      by_cases hi : deg i = 0
      · have hσi : σ i ∈ T₀ := (permOfPreds_mem_iff S₀ T₀ _ _ i).mpr hi
        rw [hi, type1DegInfty_of_even hσi]
      · have hσi : σ i ∉ T₀ := fun h ↦ hi ((permOfPreds_mem_iff S₀ T₀ _ _ i).mp h)
        rw [type1DegInfty_of_odd hσi, (Superalgebra.eq_zero_or_eq_one (deg i)).resolve_left hi]

/-- **Classification of homogeneous Grassmann gradings (Section 3.1, line 450)**: over a field `F`
with `ringChar F ≠ 2` and any `ℕ+`-indexed basis `b : Module.Basis ℕ+ F L`, every homogeneous
`ZMod 2`-graded algebra `𝒜` on `ExteriorAlgebra F L` is graded-algebra isomorphic to one of the
model gradings `gradingEk hchar b k`, `gradingEkStar hchar b k`, or `gradingEInfty hchar b`. -/
theorem exists_gradedAlgEquiv_type1_of_isHomogeneous (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L)
    (𝒜 : ZMod 2 → Submodule F (ExteriorAlgebra F L)) [GradedAlgebra 𝒜]
    (h𝒜 : Superalgebra.IsHomogeneousGrassmannGrading 𝒜) :
    ∃ (ℬ : ZMod 2 → Submodule F (ExteriorAlgebra F L)) (_ : GradedAlgebra ℬ),
      ((∃ k : ℕ, ℬ = gradingEk hchar b k) ∨
        (∃ k : ℕ, ℬ = gradingEkStar hchar b k) ∨
        ℬ = gradingEInfty hchar b) ∧
      Nonempty (𝒜 ≃ₐᵍ[F] ℬ) := by
  obtain ⟨ι, c₀, hc₀⟩ := (Superalgebra.isHomogeneousGrassmannGrading_iff_exists_basis 𝒜).mp h𝒜
  let e₀ := c₀.indexEquiv b
  let c : Module.Basis ℕ+ F L := c₀.reindex e₀
  have hc : ∀ i : ℕ+, ∃ d : ZMod 2, grassmannGen c i ∈ 𝒜 d := fun i ↦ by
    rw [grassmannGen_def, Module.Basis.reindex_apply]
    exact hc₀ (e₀.symm i)
  let deg : ℕ+ → ZMod 2 := fun i ↦ Classical.choose (hc i)
  have hdeg : ∀ i : ℕ+, grassmannGen c i ∈ 𝒜 (deg i) := fun i ↦ Classical.choose_spec (hc i)
  have hEq : 𝒜 = gradedOfGeneratorDeg hchar c deg :=
    grading_eq_gradedOfGeneratorDeg_of_basis hchar c 𝒜 deg hdeg
  obtain ⟨deg', hform, σ, hσ⟩ := exists_type1_deg_perm deg
  let _ := gradedAlgebraGradedOfGeneratorDeg hchar c deg
  let _ := gradedAlgebraGradedOfGeneratorDeg hchar b deg'
  refine ⟨gradedOfGeneratorDeg hchar b deg', inferInstance, ?_,
    ⟨gradedAlgEquivOfEq hEq (gradedAlgEquiv_of_deg_perm hchar c b deg deg' σ hσ)⟩⟩
  rcases hform with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr (Or.inl ⟨k, rfl⟩)
  · exact Or.inr (Or.inr rfl)

end Type1Gradings

end Papers.arxiv_2508_15628
