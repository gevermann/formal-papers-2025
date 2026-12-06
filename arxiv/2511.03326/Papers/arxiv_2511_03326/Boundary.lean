module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjay Mishra, "Simplicial Homology Groups", arXiv:2511.03326, https://arxiv.org/abs/2511.03326.
Original paper copyright (c) 2025 Sanjay Mishra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Boundary
public import Papers.arxiv_2511_03326.Chains

/-!
# Oriented Boundary Operator (`arXiv:2511.03326`, Section 4)

Formalization of Section 4 (*Boundary Operator*) of Sanjay Mishra, *Simplicial Homology Groups*
(`5HomologyGroups.tex`, `arXiv:2511.03326`). Develops the
alternating-sum boundary operator `∂_p` (`p ≥ 1`) and its trivial extension for `p ≤ 0`, proves
ordering-independence, antisymmetry `∂_p(-σ) = -∂_p(σ)`, and the homomorphism property, verifies
the explicit formulas on `1`-, `2`-, and `3`-simplices, proves `∂_{p-1} ∘ ∂_p = 0`, and verifies
`∂_2(∂_3([a₀, a₁, a₂, a₃])) = 0` by explicit face cancellation.

## Main declarations

- **Boundary operator definition, `p ≤ 0` convention, and homomorphism theorem**:
  - `Papers.arxiv_2511_03326.boundaryOperator_elementaryChain_ofOrdering`,
    `Papers.arxiv_2511_03326.boundaryOperator_elementaryChain_ofTuple`,
    `Papers.arxiv_2511_03326.boundaryOperatorInt_zero_eq_zero`,
    `Papers.arxiv_2511_03326.boundaryOperatorInt_neg_eq_zero`,
    `Papers.arxiv_2511_03326.boundaryOperatorInt_nonpos_eq_zero`,
    `Papers.arxiv_2511_03326.boundaryOperator_ordering_independent`,
    `Papers.arxiv_2511_03326.boundaryOperator_antisymmetric`,
    `Papers.arxiv_2511_03326.boundaryOperator_homomorphism`.
- **Worked `1`-, `2`-, and `3`-simplex boundary computations**:
  - `Papers.arxiv_2511_03326.oneSimplexV0`, `Papers.arxiv_2511_03326.oneSimplexV1`,
    `Papers.arxiv_2511_03326.boundary_oneSimplex_general`,
    `Papers.arxiv_2511_03326.boundary_oneSimplexComplex_01`,
    `Papers.arxiv_2511_03326.boundary_oneSimplexComplex_10`.
  - `Papers.arxiv_2511_03326.filledTriE01`, `Papers.arxiv_2511_03326.filledTriE12`,
    `Papers.arxiv_2511_03326.filledTriE02`,
    `Papers.arxiv_2511_03326.boundary_twoSimplex_general`,
    `Papers.arxiv_2511_03326.boundary_filledTriangle_012`,
    `Papers.arxiv_2511_03326.boundary_filledTriangle_021`.
  - `Papers.arxiv_2511_03326.boundary_threeSimplex_general`,
    `Papers.arxiv_2511_03326.boundary_tetrahedron_0123`,
    `Papers.arxiv_2511_03326.boundary_tetrahedron_0123_opposite`.
- **Boundary of a boundary is zero**:
  - `Papers.arxiv_2511_03326.boundary_comp_boundary_eq_zero`,
    `Papers.arxiv_2511_03326.boundary_boundary_eq_zero`,
    `Papers.arxiv_2511_03326.boundaryInt_comp_boundaryInt_eq_zero`,
    `Papers.arxiv_2511_03326.boundaryInt_boundaryInt_eq_zero`,
    `Papers.arxiv_2511_03326.boundary_boundary_threeSimplex_explicit`,
    `Papers.arxiv_2511_03326.boundary_boundary_tetrahedron_0123`.

## Source correspondence

- `5HomologyGroups.tex`
  (Section 4, *Boundary Operator*, lines 830–1096):
  - Definition 4.1 (*Boundary Operator*, lines 833–843):
    `boundaryOperator_elementaryChain_ofOrdering`,
    `boundaryOperator_elementaryChain_ofTuple`.
  - Remark 4.2 items (1)–(2) and Question/Answer on $p \le 0$ (lines 844–871):
    `boundaryOperatorInt_zero_eq_zero`, `boundaryOperatorInt_neg_eq_zero`,
    `boundaryOperatorInt_nonpos_eq_zero`.
  - Theorem 4.3 (*Boundary Operator as Homomorphism*, lines 873–904):
    `boundaryOperator_ordering_independent`, `boundaryOperator_antisymmetric`,
    `boundaryOperator_homomorphism`.
  - Example 4.1 (*Computation of Boundary Operator for 1-simplex*, lines 906–924):
    `oneSimplexV0`, `oneSimplexV1`, `boundary_oneSimplex_general`,
    `boundary_oneSimplexComplex_01`, `boundary_oneSimplexComplex_10`.
  - Example 4.2 (*Computation of Boundary Operator for 2-simplex*, lines 926–966):
    `filledTriE01`, `filledTriE12`, `filledTriE02`, `boundary_twoSimplex_general`,
    `boundary_filledTriangle_012`, `boundary_filledTriangle_021`.
  - Example 4.3 (*Computation of Boundary Operator for 3-simplex*, lines 968–1010):
    `boundary_threeSimplex_general`, `boundary_tetrahedron_0123`,
    `boundary_tetrahedron_0123_opposite`.
  - Lemma 4.4 (*Boundary of a Boundary is Zero*, lines 1014–1063):
    `boundary_comp_boundary_eq_zero`, `boundary_boundary_eq_zero`,
    `boundaryInt_comp_boundaryInt_eq_zero`, `boundaryInt_boundaryInt_eq_zero`.
  - Example 4.4 (*Verification of $\partial_2 \circ \partial_3 = 0$ for a 3-simplex*, lines
    1065–1096):
    `boundary_boundary_threeSimplex_explicit`, `boundary_boundary_tetrahedron_0123`.
-/

public section

namespace Papers.arxiv_2511_03326

open AbstractSimplicialComplex

universe u

/-! ### Private helpers -/

private lemma image_fin1_mem {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (a : ι) : Finset.univ.image (fun _ : Fin 1 ↦ a) ∈ K := by
  have hset : Finset.univ.image (fun _ : Fin 1 ↦ a) = {a} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  rw [hset]
  exact K.singleton_mem a

private lemma image_fin_mem {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {n : ℕ} {s : Finset ι} (hs : s ∈ K) {g : Fin (n + 1) → ι} (hg : ∀ i, g i ∈ s) :
    Finset.univ.image g ∈ K :=
  K.isRelLowerSet_faces.mem_of_le hs
    (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hg i)
    (Finset.univ_nonempty.image _)

private lemma image_fin2_mem {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {s : Finset ι} (hs : s ∈ K) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) :
    Finset.univ.image ![a, b] ∈ K :=
  image_fin_mem K hs fun i ↦ by fin_cases i <;> assumption

private lemma image_fin3_mem {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {s : Finset ι} (hs : s ∈ K) {a b c : ι} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    Finset.univ.image ![a, b, c] ∈ K :=
  image_fin_mem K hs fun i ↦ by fin_cases i <;> assumption

private lemma image_fin4_mem {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {s : Finset ι} (hs : s ∈ K) {a b c d : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    Finset.univ.image ![a, b, c, d] ∈ K :=
  image_fin_mem K hs fun i ↦ by fin_cases i <;> assumption

private lemma subface_of_mem {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {m n : ℕ} {g : Fin (n + 1) → ι} {s : Finset ι} (hs : s ∈ K)
    (hsub : ∀ j : Fin (n + 1), g j ∈ s) (k : Fin (m + 1) → Fin (n + 1)) :
    Finset.univ.image (g ∘ k) ∈ K :=
  K.isRelLowerSet_faces.mem_of_le hs
    (fun _ hx ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact hsub (k j))
    (Finset.univ_nonempty.image _)

private lemma ofTuple_comp_eq {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {p : ℕ} {g₁ g₂ : Fin (p + 1) → ι}
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hK₁ : Finset.univ.image g₁ ∈ K) (hK₂ : Finset.univ.image g₂ ∈ K)
    (h : ∀ i : Fin (p + 1), g₁ i = g₂ i) :
    OrientedSimplex.ofTuple K g₁ hg₁ hK₁ = OrientedSimplex.ofTuple K g₂ hg₂ hK₂ :=
  (OrientedSimplex.ofTuple_eq_ofTuple_iff K hg₁ hg₂ hK₁ hK₂).mpr
    ⟨1, Subgroup.one_mem _, funext h⟩

private lemma ofTuple_zero_eq_of_face_eq {ι : Type u} {K : AbstractSimplicialComplex ι}
    {σ₀ : K.OrientedSimplex 0} {v : ι} (hv : σ₀.face.1.1 = {v})
    [DecidableEq ι] (g : Fin 1 → ι) (hg : Function.Injective g)
    (hK : Finset.univ.image g ∈ K) (hg0 : g 0 = v) :
    OrientedSimplex.ofTuple K g hg hK = σ₀ := by
  let σ : K.OrientedSimplex 0 := OrientedSimplex.ofTuple K g hg hK
  have hface : σ.face = σ₀.face := by
    apply RealizationCell.ext
    change (OrientedSimplex.ofTuple K g hg hK).face.1.1 = σ₀.face.1.1
    rw [OrientedSimplex.ofTuple_face, hv]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i, hg0] at hi; exact hi.symm,
      fun h ↦ ⟨0, by rw [hg0, h]⟩⟩
  change σ = σ₀
  obtain ⟨c, ω⟩ := σ
  obtain ⟨c₀, ω₀⟩ := σ₀
  dsimp only at hface
  subst hface
  exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω₀)

private lemma ofTuple_pair_face {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {x y : ι} (inj : Function.Injective ![x, y]) (hm : Finset.univ.image ![x, y] ∈ K) :
    (OrientedSimplex.ofTuple K ![x, y] inj hm).face.1.1 = {x, y} := by
  rw [OrientedSimplex.ofTuple_face]
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], fun hu ↦ ?_⟩
  rcases hu with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private lemma ofTuple_triple_face {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {x y z : ι} (inj : Function.Injective ![x, y, z]) (hm : Finset.univ.image ![x, y, z] ∈ K) :
    (OrientedSimplex.ofTuple K ![x, y, z] inj hm).face.1.1 = {x, y, z} := by
  rw [OrientedSimplex.ofTuple_face]
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], fun hu ↦ ?_⟩
  rcases hu with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma ofTuple_quad_face {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {a b c d : ι} (inj : Function.Injective ![a, b, c, d])
    (hm : Finset.univ.image ![a, b, c, d] ∈ K) :
    (OrientedSimplex.ofTuple K ![a, b, c, d] inj hm).face.1.1 = {a, b, c, d} := by
  rw [OrientedSimplex.ofTuple_face]
  ext u
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    fun hu ↦ by
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩

/-! ### 1. Definition, non-positive degrees (`p ≤ 0`), and homomorphism theorem -/

section DefinitionAndHomomorphism

variable {ι : Type u}

/-- Explicit alternating-sum formula for `orientedBoundary K p` on an elementary `(p + 1)`-chain
presented by a vertex ordering `o`. -/
theorem boundaryOperator_elementaryChain_ofOrdering (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (o : SimplexOrdering c.1.1 (p + 1)) :
    orientedBoundary K p (elementaryChain (OrientedSimplex.ofOrdering K c o)) =
      ∑ i : Fin (p + 2),
        (-1 : ℤ) ^ (i : ℕ) • elementaryChain (OrientedSimplex.faceDelete K c o i) :=
  orientedBoundary_elementaryChain_ofOrdering K c o

/-- Explicit alternating-sum formula for `orientedBoundary K p` on an elementary `(p + 1)`-chain
presented by an injective vertex tuple `g : Fin (p + 2) → ι`. -/
theorem boundaryOperator_elementaryChain_ofTuple [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p : ℕ}
    (g : Fin (p + 2) → ι) (hg : Function.Injective g) (hK : Finset.univ.image g ∈ K)
    (hKi : ∀ i : Fin (p + 2), Finset.univ.image (g ∘ i.succAbove) ∈ K) :
    orientedBoundary K p (elementaryChain (OrientedSimplex.ofTuple K g hg hK)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        elementaryChain
          (OrientedSimplex.ofTuple K (g ∘ i.succAbove)
            (hg.comp Fin.succAbove_right_injective) (hKi i)) :=
  orientedBoundary_elementaryChain_ofTuple K g hg hK hKi

/-- In degree `p = 0`, the codomain `K.OrientedChainInt (-1)` is trivial (`Subsingleton`), so
`∂_0 : C_0(K) →+ C_{-1}(K)` is the zero homomorphism. -/
theorem boundaryOperatorInt_zero_eq_zero (K : AbstractSimplicialComplex ι) :
    Subsingleton (K.OrientedChainInt (-1)) ∧
      orientedBoundaryInt K 0 = 0 ∧
      ∀ c : K.OrientedChainInt 0, orientedBoundaryInt K 0 c = 0 :=
  ⟨subsingleton_orientedChainInt_of_neg (by omega),
   orientedBoundaryInt_eq_zero_of_nonpos K (le_refl 0),
   fun c ↦ by rw [orientedBoundaryInt_eq_zero_of_nonpos K (le_refl 0), AddMonoidHom.zero_apply]⟩

/-- For negative integer degrees `p < 0`, both `K.OrientedChainInt p` and
`K.OrientedChainInt (p - 1)` are trivial (`Subsingleton`), and `∂_p = 0`. -/
theorem boundaryOperatorInt_neg_eq_zero (K : AbstractSimplicialComplex ι) {p : ℤ}
    (hp : p < 0) :
    Subsingleton (K.OrientedChainInt p) ∧
      Subsingleton (K.OrientedChainInt (p - 1)) ∧
      orientedBoundaryInt K p = 0 :=
  ⟨subsingleton_orientedChainInt_of_neg hp,
   subsingleton_orientedChainInt_of_neg (by omega),
   orientedBoundaryInt_eq_zero_of_nonpos K hp.le⟩

/-- For every non-positive integer degree `p ≤ 0`, `orientedBoundaryInt K p` is the zero
homomorphism. -/
theorem boundaryOperatorInt_nonpos_eq_zero (K : AbstractSimplicialComplex ι) {p : ℤ}
    (hp : p ≤ 0) : orientedBoundaryInt K p = 0 :=
  orientedBoundaryInt_eq_zero_of_nonpos K hp

/-- Orientation-equivalent vertex orderings produce the exact same alternating boundary chain,
establishing well-definedness of `∂_{p+1}` on oriented `(p + 1)`-simplices. -/
theorem boundaryOperator_ordering_independent (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) {o₁ o₂ : SimplexOrdering c.1.1 (p + 1)} (h : o₁.Equiv o₂) :
    orientedBoundaryOrdering c o₁ = orientedBoundaryOrdering c o₂ :=
  orientedBoundaryOrdering_of_equiv c h

/-- Antisymmetry of the boundary operator: reversing orientation negates the boundary of an
elementary `(p + 1)`-chain. -/
theorem boundaryOperator_antisymmetric (K : AbstractSimplicialComplex ι) {p : ℕ}
    (σ : K.OrientedSimplex (p + 1)) :
    orientedBoundary K p (elementaryChain (σ.opposite (by omega))) =
      -orientedBoundary K p (elementaryChain σ) :=
  orientedBoundary_elementaryChain_opposite σ

/-- Well-definedness as a group homomorphism: for every degree `p : ℕ` (i.e. `p + 1 ≥ 1`),
`orientedBoundary K p : K.OrientedChain (p + 1) →+ K.OrientedChain p` preserves addition, zero,
and negation, and satisfies `∂(-σ) = -∂(σ)` on oriented `(p + 1)`-simplices. -/
theorem boundaryOperator_homomorphism (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (∀ c₁ c₂ : K.OrientedChain (p + 1),
      orientedBoundary K p (c₁ + c₂) = orientedBoundary K p c₁ + orientedBoundary K p c₂) ∧
    (orientedBoundary K p 0 = 0) ∧
    (∀ c : K.OrientedChain (p + 1), orientedBoundary K p (-c) = -orientedBoundary K p c) ∧
    (∀ σ : K.OrientedSimplex (p + 1),
      orientedBoundary K p (elementaryChain (σ.opposite (by omega))) =
        -orientedBoundary K p (elementaryChain σ)) :=
  ⟨fun c₁ c₂ ↦ (orientedBoundary K p).map_add c₁ c₂,
   (orientedBoundary K p).map_zero,
   fun c ↦ (orientedBoundary K p).map_neg c,
   fun σ ↦ orientedBoundary_elementaryChain_opposite σ⟩

end DefinitionAndHomomorphism

/-! ### 2. Worked boundary computations for `1`-, `2`-, and `3`-simplices -/

section ConcreteSimplexBoundaries

/-- Oriented `0`-simplex `[0]` on `oneSimplexComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def oneSimplexV0 : oneSimplexComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple oneSimplexComplex ![0] (by decide)
    (by rw [mem_oneSimplexComplex_iff]; decide)

/-- Definitional equation for `oneSimplexV0`. -/
theorem oneSimplexV0_def :
    oneSimplexV0 =
      OrientedSimplex.ofTuple oneSimplexComplex ![0] (by decide)
        (by rw [mem_oneSimplexComplex_iff]; decide) := by rfl

/-- The underlying vertex set of `oneSimplexV0` is `{0}`. -/
@[simp]
theorem oneSimplexV0_face : oneSimplexV0.face.1.1 = {0} := by
  rw [oneSimplexV0_def, OrientedSimplex.ofTuple_face]
  decide

/-- Oriented `0`-simplex `[1]` on `oneSimplexComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def oneSimplexV1 : oneSimplexComplex.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple oneSimplexComplex ![1] (by decide)
    (by rw [mem_oneSimplexComplex_iff]; decide)

/-- Definitional equation for `oneSimplexV1`. -/
theorem oneSimplexV1_def :
    oneSimplexV1 =
      OrientedSimplex.ofTuple oneSimplexComplex ![1] (by decide)
        (by rw [mem_oneSimplexComplex_iff]; decide) := by rfl

/-- The underlying vertex set of `oneSimplexV1` is `{1}`. -/
@[simp]
theorem oneSimplexV1_face : oneSimplexV1.face.1.1 = {1} := by
  rw [oneSimplexV1_def, OrientedSimplex.ofTuple_face]
  decide

/-- General boundary computation for an oriented `1`-simplex `[a₀, a₁]` in any complex `K`:
`∂₁([a₀, a₁]) = [a₁] - [a₀]` and `∂₁([a₁, a₀]) = [a₀] - [a₁] = -∂₁([a₀, a₁])`. -/
theorem boundary_oneSimplex_general {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (a₀ a₁ : ι) (hne : a₀ ≠ a₁)
    (hK : ({a₀, a₁} : Finset ι) ∈ K) :
    ∃ (e01 e10 : K.OrientedSimplex 1) (v₀ v₁ : K.OrientedSimplex 0),
      e01.face.1.1 = {a₀, a₁} ∧
      e10 = e01.opposite (by omega) ∧
      v₀.face.1.1 = {a₀} ∧
      v₁.face.1.1 = {a₁} ∧
      orientedBoundary K 0 (elementaryChain e01) = elementaryChain v₁ - elementaryChain v₀ ∧
      orientedBoundary K 0 (elementaryChain e10) = elementaryChain v₀ - elementaryChain v₁ ∧
      orientedBoundary K 0 (elementaryChain e10) =
        -orientedBoundary K 0 (elementaryChain e01) := by
  have h01 : Finset.univ.image ![a₀, a₁] ∈ K :=
    image_fin2_mem K hK (Finset.mem_insert_self a₀ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁))
  have h10 : Finset.univ.image ![a₁, a₀] ∈ K :=
    image_fin2_mem K hK (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁))
      (Finset.mem_insert_self a₀ _)
  have inj01 : Function.Injective ![a₀, a₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have inj10 : Function.Injective ![a₁, a₀] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hne.symm]
  have injConst : ∀ x : ι, Function.Injective (fun _ : Fin 1 ↦ x) :=
    fun _ _ _ _ ↦ Fin.ext (by omega)
  let e01 := OrientedSimplex.ofTuple K ![a₀, a₁] inj01 h01
  let e10 := OrientedSimplex.ofTuple K ![a₁, a₀] inj10 h10
  let v₀ := OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ a₀) (injConst a₀) (image_fin1_mem K a₀)
  let v₁ := OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ a₁) (injConst a₁) (image_fin1_mem K a₁)
  have he01_face : e01.face.1.1 = {a₀, a₁} := ofTuple_pair_face K inj01 h01
  have hv₀_face : v₀.face.1.1 = {a₀} := by
    rw [OrientedSimplex.ofTuple_face]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hv₁_face : v₁.face.1.1 = {a₁} := by
    rw [OrientedSimplex.ofTuple_face]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hopp : e10 = e01.opposite (by omega) := by
    dsimp only [e10, e01]
    rw [OrientedSimplex.opposite_ofTuple]
    exact ofTuple_comp_eq K _ _ _ _ fun i ↦ by fin_cases i <;> rfl
  have hbd01 : orientedBoundary K 0 (elementaryChain e01) =
      elementaryChain v₁ - elementaryChain v₀ := by
    dsimp only [e01]
    rw [orientedBoundary_elementaryChain_zero_succ K ![a₀, a₁] inj01 h01
        (image_fin1_mem K a₁) (image_fin1_mem K a₀)]
    rfl
  have hbd10 : orientedBoundary K 0 (elementaryChain e10) =
      elementaryChain v₀ - elementaryChain v₁ := by
    dsimp only [e10]
    rw [orientedBoundary_elementaryChain_zero_succ K ![a₁, a₀] inj10 h10
        (image_fin1_mem K a₀) (image_fin1_mem K a₁)]
    rfl
  refine ⟨e01, e10, v₀, v₁, he01_face, hopp, hv₀_face, hv₁_face, hbd01, hbd10, ?_⟩
  rw [hbd01, hbd10, neg_sub]

/-- On `oneSimplexComplex`, `∂₁([0, 1]) = [1] - [0]`. -/
theorem boundary_oneSimplexComplex_01 :
    orientedBoundary oneSimplexComplex 0 (elementaryChain orientedEdge01) =
      elementaryChain oneSimplexV1 - elementaryChain oneSimplexV0 := by
  rw [orientedEdge01_def, orientedBoundary_elementaryChain_zero_succ]
  · congr 1
    · exact congrArg elementaryChain (ofTuple_zero_eq_of_face_eq oneSimplexV1_face _ _ _ rfl)
    · exact congrArg elementaryChain (ofTuple_zero_eq_of_face_eq oneSimplexV0_face _ _ _ rfl)
  · exact image_fin1_mem oneSimplexComplex 1
  · exact image_fin1_mem oneSimplexComplex 0

/-- On `oneSimplexComplex`, `∂₁([1, 0]) = [0] - [1] = -∂₁([0, 1])`. -/
theorem boundary_oneSimplexComplex_10 :
    orientedBoundary oneSimplexComplex 0 (elementaryChain orientedEdge10) =
      elementaryChain oneSimplexV0 - elementaryChain oneSimplexV1 ∧
    orientedBoundary oneSimplexComplex 0 (elementaryChain orientedEdge10) =
      -orientedBoundary oneSimplexComplex 0 (elementaryChain orientedEdge01) := by
  have h10 : orientedBoundary oneSimplexComplex 0 (elementaryChain orientedEdge10) =
      elementaryChain oneSimplexV0 - elementaryChain oneSimplexV1 := by
    rw [orientedEdge10_def, orientedBoundary_elementaryChain_zero_succ]
    · congr 1
      · exact congrArg elementaryChain (ofTuple_zero_eq_of_face_eq oneSimplexV0_face _ _ _ rfl)
      · exact congrArg elementaryChain (ofTuple_zero_eq_of_face_eq oneSimplexV1_face _ _ _ rfl)
    · exact image_fin1_mem oneSimplexComplex 0
    · exact image_fin1_mem oneSimplexComplex 1
  exact ⟨h10, by rw [h10, boundary_oneSimplexComplex_01, neg_sub]⟩

/-- Oriented `1`-simplex `[0, 1]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def filledTriE01 : filledTriangleComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![0, 1] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `filledTriE01`. -/
theorem filledTriE01_def :
    filledTriE01 =
      OrientedSimplex.ofTuple filledTriangleComplex ![0, 1] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- Oriented `1`-simplex `[1, 2]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def filledTriE12 : filledTriangleComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![1, 2] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `filledTriE12`. -/
theorem filledTriE12_def :
    filledTriE12 =
      OrientedSimplex.ofTuple filledTriangleComplex ![1, 2] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- Oriented `1`-simplex `[0, 2]` on `filledTriangleComplex`. -/
@[nolint defsWithUnderscore]
noncomputable def filledTriE02 : filledTriangleComplex.OrientedSimplex 1 :=
  OrientedSimplex.ofTuple filledTriangleComplex ![0, 2] (by decide)
    (by rw [mem_filledTriangleComplex_iff]; decide)

/-- Definitional equation for `filledTriE02`. -/
theorem filledTriE02_def :
    filledTriE02 =
      OrientedSimplex.ofTuple filledTriangleComplex ![0, 2] (by decide)
        (by rw [mem_filledTriangleComplex_iff]; decide) := by rfl

/-- General boundary computation for an oriented `2`-simplex `[a₀, a₁, a₂]` and its opposite
`[a₀, a₂, a₁]` in any complex `K`:
`∂₂([a₀, a₁, a₂]) = [a₁, a₂] - [a₀, a₂] + [a₀, a₁]` and
`∂₂([a₀, a₂, a₁]) = [a₂, a₁] - [a₀, a₁] + [a₀, a₂] = -∂₂([a₀, a₁, a₂])`. -/
theorem boundary_twoSimplex_general {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (a₀ a₁ a₂ : ι)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (hK : ({a₀, a₁, a₂} : Finset ι) ∈ K) :
    let h012 : Finset.univ.image ![a₀, a₁, a₂] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h021 : Finset.univ.image ![a₀, a₂, a₁] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h12m : Finset.univ.image ![a₁, a₂] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h02m : Finset.univ.image ![a₀, a₂] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h01m : Finset.univ.image ![a₀, a₁] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h21m : Finset.univ.image ![a₂, a₁] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let inj012 : Function.Injective ![a₀, a₁, a₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h02.symm, h12.symm]
    let inj021 : Function.Injective ![a₀, a₂, a₁] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h02.symm, h12.symm]
    let inj12 : Function.Injective ![a₁, a₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h12.symm]
    let inj02 : Function.Injective ![a₀, a₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h02.symm]
    let inj01 : Function.Injective ![a₀, a₁] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm]
    let inj21 : Function.Injective ![a₂, a₁] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h12.symm]
    let t012 := OrientedSimplex.ofTuple K ![a₀, a₁, a₂] inj012 h012
    let t021 := OrientedSimplex.ofTuple K ![a₀, a₂, a₁] inj021 h021
    let e12 := OrientedSimplex.ofTuple K ![a₁, a₂] inj12 h12m
    let e02 := OrientedSimplex.ofTuple K ![a₀, a₂] inj02 h02m
    let e01 := OrientedSimplex.ofTuple K ![a₀, a₁] inj01 h01m
    let e21 := OrientedSimplex.ofTuple K ![a₂, a₁] inj21 h21m
    t021 = t012.opposite (by omega) ∧
    e21 = e12.opposite (by omega) ∧
    orientedBoundary K 1 (elementaryChain t012) =
      elementaryChain e12 - elementaryChain e02 + elementaryChain e01 ∧
    orientedBoundary K 1 (elementaryChain t021) =
      elementaryChain e21 - elementaryChain e01 + elementaryChain e02 ∧
    orientedBoundary K 1 (elementaryChain t021) =
      -orientedBoundary K 1 (elementaryChain t012) := by
  intro h012 h021 h12m h02m h01m h21m inj012 inj021 inj12 inj02 inj01 inj21
    t012 t021 e12 e02 e01 e21
  have ha0 : a₀ ∈ ({a₀, a₁, a₂} : Finset ι) := Finset.mem_insert_self a₀ _
  have ha1 : a₁ ∈ ({a₀, a₁, a₂} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)
  have ha2 : a₂ ∈ ({a₀, a₁, a₂} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
  have hKi1 : ∀ i : Fin 3, Finset.univ.image (![a₀, a₁, a₂] ∘ i.succAbove) ∈ K :=
    fun i ↦ subface_of_mem K hK (fun j ↦ by fin_cases j <;> assumption) i.succAbove
  have hKi2 : ∀ i : Fin 3, Finset.univ.image (![a₀, a₂, a₁] ∘ i.succAbove) ∈ K :=
    fun i ↦ subface_of_mem K hK (fun j ↦ by fin_cases j <;> assumption) i.succAbove
  have hfwd : orientedBoundary K 1 (elementaryChain t012) =
      elementaryChain e12 - elementaryChain e02 + elementaryChain e01 := by
    dsimp only [t012]
    rw [orientedBoundary_elementaryChain_ofTuple K ![a₀, a₁, a₂] inj012 h012 hKi1,
      Fin.sum_univ_three]
    rw [show OrientedSimplex.ofTuple K (![a₀, a₁, a₂] ∘ (0 : Fin 3).succAbove) _ (hKi1 0) = e12
        from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₁, a₂] ∘ (1 : Fin 3).succAbove) _ (hKi1 1) = e02
        from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₁, a₂] ∘ (2 : Fin 3).succAbove) _ (hKi1 2) = e01
        from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow]
    abel
  have hrev : orientedBoundary K 1 (elementaryChain t021) =
      elementaryChain e21 - elementaryChain e01 + elementaryChain e02 := by
    dsimp only [t021]
    rw [orientedBoundary_elementaryChain_ofTuple K ![a₀, a₂, a₁] inj021 h021 hKi2,
      Fin.sum_univ_three]
    rw [show OrientedSimplex.ofTuple K (![a₀, a₂, a₁] ∘ (0 : Fin 3).succAbove) _ (hKi2 0) = e21
        from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₂, a₁] ∘ (1 : Fin 3).succAbove) _ (hKi2 1) = e01
        from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₂, a₁] ∘ (2 : Fin 3).succAbove) _ (hKi2 2) = e02
        from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow]
    abel
  have ht_opp : t021 = t012.opposite (by omega) := by
    dsimp only [t021, t012]
    rw [OrientedSimplex.opposite_ofTuple]
    refine (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ?_
    refine ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2, ?_, funext fun i ↦ ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
      decide
    · fin_cases i <;> rfl
  have he21_opp : e21 = e12.opposite (by omega) := by
    dsimp only [e21, e12]
    rw [OrientedSimplex.opposite_ofTuple]
    exact ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl
  exact ⟨ht_opp, he21_opp, hfwd, hrev,
    by rw [ht_opp, orientedBoundary_elementaryChain_opposite]⟩

/-- On `filledTriangleComplex`, `∂₂([0, 1, 2]) = [1, 2] - [0, 2] + [0, 1]`. -/
theorem boundary_filledTriangle_012 :
    orientedBoundary filledTriangleComplex 1 (elementaryChain orientedTriangle012) =
      elementaryChain filledTriE12 - elementaryChain filledTriE02 +
        elementaryChain filledTriE01 := by
  have hKi : ∀ i : Fin 3,
      Finset.univ.image ((![0, 1, 2] : Fin 3 → Fin 3) ∘ i.succAbove) ∈ filledTriangleComplex :=
    fun _ ↦ by rw [mem_filledTriangleComplex_iff]; exact Finset.univ_nonempty.image _
  rw [orientedTriangle012_def,
    orientedBoundary_elementaryChain_ofTuple filledTriangleComplex ![0, 1, 2] (by decide) _ hKi,
    Fin.sum_univ_three]
  rw [show OrientedSimplex.ofTuple filledTriangleComplex
        (![0, 1, 2] ∘ (0 : Fin 3).succAbove) _ (hKi 0) = filledTriE12 from by
      rw [filledTriE12_def]; exact ofTuple_comp_eq filledTriangleComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple filledTriangleComplex
        (![0, 1, 2] ∘ (1 : Fin 3).succAbove) _ (hKi 1) = filledTriE02 from by
      rw [filledTriE02_def]; exact ofTuple_comp_eq filledTriangleComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple filledTriangleComplex
        (![0, 1, 2] ∘ (2 : Fin 3).succAbove) _ (hKi 2) = filledTriE01 from by
      rw [filledTriE01_def]; exact ofTuple_comp_eq filledTriangleComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

/-- On `filledTriangleComplex`, reversing the `2`-simplex negates its boundary:
`∂₂([0, 2, 1]) = -∂₂([0, 1, 2])`. -/
theorem boundary_filledTriangle_021 :
    orientedBoundary filledTriangleComplex 1 (elementaryChain orientedTriangle021) =
      -orientedBoundary filledTriangleComplex 1 (elementaryChain orientedTriangle012) := by
  rw [orientedTriangle021_eq_opposite, orientedBoundary_elementaryChain_opposite]

/-- General boundary computation for an oriented `3`-simplex `[a₀, a₁, a₂, a₃]` and its
opposite orientation in any complex `K`:
`∂₃([a₀, a₁, a₂, a₃]) = [a₁, a₂, a₃] - [a₀, a₂, a₃] + [a₀, a₁, a₃] - [a₀, a₁, a₂]`,
and `∂₃(-[a₀, a₁, a₂, a₃]) = -[a₁, a₂, a₃] + [a₀, a₂, a₃] - [a₀, a₁, a₃] + [a₀, a₁, a₂]`. -/
theorem boundary_threeSimplex_general {ι : Type u} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (a₀ a₁ a₂ a₃ : ι)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hK : ({a₀, a₁, a₂, a₃} : Finset ι) ∈ K) :
    let h0123 : Finset.univ.image ![a₀, a₁, a₂, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h123 : Finset.univ.image ![a₁, a₂, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h023 : Finset.univ.image ![a₀, a₂, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h013 : Finset.univ.image ![a₀, a₁, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h012 : Finset.univ.image ![a₀, a₁, a₂] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let inj0123 : Function.Injective ![a₀, a₁, a₂, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    let inj123 : Function.Injective ![a₁, a₂, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h12.symm, h13.symm, h23.symm]
    let inj023 : Function.Injective ![a₀, a₂, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h02.symm, h03.symm, h23.symm]
    let inj013 : Function.Injective ![a₀, a₁, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h03.symm, h13.symm]
    let inj012 : Function.Injective ![a₀, a₁, a₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h02.symm, h12.symm]
    let s := OrientedSimplex.ofTuple K ![a₀, a₁, a₂, a₃] inj0123 h0123
    let f123 := OrientedSimplex.ofTuple K ![a₁, a₂, a₃] inj123 h123
    let f023 := OrientedSimplex.ofTuple K ![a₀, a₂, a₃] inj023 h023
    let f013 := OrientedSimplex.ofTuple K ![a₀, a₁, a₃] inj013 h013
    let f012 := OrientedSimplex.ofTuple K ![a₀, a₁, a₂] inj012 h012
    orientedBoundary K 2 (elementaryChain s) =
      elementaryChain f123 - elementaryChain f023 +
        elementaryChain f013 - elementaryChain f012 ∧
    orientedBoundary K 2 (elementaryChain (s.opposite (by omega))) =
      -elementaryChain f123 + elementaryChain f023 -
        elementaryChain f013 + elementaryChain f012 := by
  intro h0123 h123 h023 h013 h012 inj0123 inj123 inj023 inj013 inj012 s f123 f023 f013 f012
  have ha0 : a₀ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) := Finset.mem_insert_self a₀ _
  have ha1 : a₁ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)
  have ha2 : a₂ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _))
  have ha3 : a₃ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self a₃)))
  have hKi : ∀ i : Fin 4, Finset.univ.image (![a₀, a₁, a₂, a₃] ∘ i.succAbove) ∈ K :=
    fun i ↦ subface_of_mem K hK (fun j ↦ by fin_cases j <;> assumption) i.succAbove
  have hfwd : orientedBoundary K 2 (elementaryChain s) =
      elementaryChain f123 - elementaryChain f023 +
        elementaryChain f013 - elementaryChain f012 := by
    dsimp only [s]
    rw [orientedBoundary_elementaryChain_ofTuple K ![a₀, a₁, a₂, a₃] inj0123 h0123 hKi,
      Fin.sum_univ_four]
    rw [show OrientedSimplex.ofTuple K (![a₀, a₁, a₂, a₃] ∘ (0 : Fin 4).succAbove) _ (hKi 0) =
          f123 from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₁, a₂, a₃] ∘ (1 : Fin 4).succAbove) _ (hKi 1) =
          f023 from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₁, a₂, a₃] ∘ (2 : Fin 4).succAbove) _ (hKi 2) =
          f013 from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl,
      show OrientedSimplex.ofTuple K (![a₀, a₁, a₂, a₃] ∘ (3 : Fin 4).succAbove) _ (hKi 3) =
          f012 from ofTuple_comp_eq K _ _ _ _ fun j ↦ by fin_cases j <;> rfl]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow]
    rw [show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 by decide, neg_one_smul]
    abel
  have hrev : orientedBoundary K 2 (elementaryChain (s.opposite (by omega))) =
      -elementaryChain f123 + elementaryChain f023 -
        elementaryChain f013 + elementaryChain f012 := by
    rw [orientedBoundary_elementaryChain_opposite, hfwd]
    abel
  exact ⟨hfwd, hrev⟩

/-- On `tetrahedronComplex`,
`∂₃([0, 1, 2, 3]) = [1, 2, 3] - [0, 2, 3] + [0, 1, 3] - [0, 1, 2]`. -/
theorem boundary_tetrahedron_0123 :
    orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123) =
      elementaryChain tetF123 - elementaryChain tetF023 +
        elementaryChain tetF013 - elementaryChain tetF012 := by
  have hKi : ∀ i : Fin 4,
      Finset.univ.image ((![0, 1, 2, 3] : Fin 4 → Fin 4) ∘ i.succAbove) ∈ tetrahedronComplex :=
    fun _ ↦ by rw [mem_tetrahedronComplex_iff]; exact Finset.univ_nonempty.image _
  rw [tetS0123_def,
    orientedBoundary_elementaryChain_ofTuple tetrahedronComplex ![0, 1, 2, 3] (by decide) _ hKi,
    Fin.sum_univ_four]
  rw [show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2, 3] ∘ (0 : Fin 4).succAbove) _ (hKi 0) = tetF123 from by
      rw [tetF123_def]; exact ofTuple_comp_eq tetrahedronComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2, 3] ∘ (1 : Fin 4).succAbove) _ (hKi 1) = tetF023 from by
      rw [tetF023_def]; exact ofTuple_comp_eq tetrahedronComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2, 3] ∘ (2 : Fin 4).succAbove) _ (hKi 2) = tetF013 from by
      rw [tetF013_def]; exact ofTuple_comp_eq tetrahedronComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl,
    show OrientedSimplex.ofTuple tetrahedronComplex
        (![0, 1, 2, 3] ∘ (3 : Fin 4).succAbove) _ (hKi 3) = tetF012 from by
      rw [tetF012_def]; exact ofTuple_comp_eq tetrahedronComplex _ _ _ _
        fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  rw [show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 by decide, neg_one_smul]
  abel

/-- On `tetrahedronComplex`, reversing `[0, 1, 2, 3]` negates every sign in `∂₃`. -/
theorem boundary_tetrahedron_0123_opposite :
    orientedBoundary tetrahedronComplex 2 (elementaryChain (tetS0123.opposite (by omega))) =
      -elementaryChain tetF123 + elementaryChain tetF023 -
        elementaryChain tetF013 + elementaryChain tetF012 := by
  rw [orientedBoundary_elementaryChain_opposite, boundary_tetrahedron_0123]
  abel

end ConcreteSimplexBoundaries

/-! ### 3. Boundary of a boundary is zero -/

section BoundarySquaredZero

variable {ι : Type u}

/-- Chain-complex identity `∂_{p+1} ∘ ∂_{p+2} = 0` on `K.OrientedChain (p + 2)` (`ℕ`-graded). -/
theorem boundary_comp_boundary_eq_zero (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (orientedBoundary K p).comp (orientedBoundary K (p + 1)) = 0 :=
  orientedBoundary_comp_orientedBoundary K p

/-- For every `p : ℕ` and `(p + 2)`-chain `c`, `∂_{p+1}(∂_{p+2}(c)) = 0`. -/
theorem boundary_boundary_eq_zero (K : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain (p + 2)) :
    orientedBoundary K p (orientedBoundary K (p + 1) c) = 0 :=
  orientedBoundary_orientedBoundary K p c

/-- `ℤ`-graded chain-complex identity `∂_{p-1} ∘ ∂_p = 0` for all `p : ℤ` (covering `p ≤ 1` via
`∂_{p-1} = 0` as well as `p ≥ 2`). -/
theorem boundaryInt_comp_boundaryInt_eq_zero (K : AbstractSimplicialComplex ι) (p : ℤ) :
    (orientedBoundaryInt K (p - 1)).comp (orientedBoundaryInt K p) = 0 :=
  orientedBoundaryInt_comp_orientedBoundaryInt K p

/-- Pointwise `ℤ`-graded vanishing `∂_{p-1}(∂_p(c)) = 0` for all `p : ℤ`. -/
theorem boundaryInt_boundaryInt_eq_zero (K : AbstractSimplicialComplex ι) (p : ℤ)
    (c : K.OrientedChainInt p) :
    orientedBoundaryInt K (p - 1) (orientedBoundaryInt K p c) = 0 :=
  orientedBoundaryInt_orientedBoundaryInt K p c

private lemma boundary_twoSimplex_tuple [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {x y z : ι} (injxyz : Function.Injective ![x, y, z]) (hxyz : Finset.univ.image ![x, y, z] ∈ K)
    (injyz : Function.Injective ![y, z]) (hyz : Finset.univ.image ![y, z] ∈ K)
    (injxz : Function.Injective ![x, z]) (hxz : Finset.univ.image ![x, z] ∈ K)
    (injxy : Function.Injective ![x, y]) (hxy : Finset.univ.image ![x, y] ∈ K) :
    orientedBoundary K 1 (elementaryChain (OrientedSimplex.ofTuple K ![x, y, z] injxyz hxyz)) =
      elementaryChain (OrientedSimplex.ofTuple K ![y, z] injyz hyz) -
        elementaryChain (OrientedSimplex.ofTuple K ![x, z] injxz hxz) +
        elementaryChain (OrientedSimplex.ofTuple K ![x, y] injxy hxy) := by
  have hKi : ∀ i : Fin 3, Finset.univ.image (![x, y, z] ∘ i.succAbove) ∈ K := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      have h0 : ![x, y, z] ∘ (0 : Fin 3).succAbove = ![y, z] :=
        funext fun j ↦ by fin_cases j <;> rfl
      change Finset.univ.image (![x, y, z] ∘ (0 : Fin 3).succAbove) ∈ K
      rw [h0]; exact hyz
    | 1, _ =>
      have h1 : ![x, y, z] ∘ (1 : Fin 3).succAbove = ![x, z] :=
        funext fun j ↦ by fin_cases j <;> rfl
      change Finset.univ.image (![x, y, z] ∘ (1 : Fin 3).succAbove) ∈ K
      rw [h1]; exact hxz
    | 2, _ =>
      have h2 : ![x, y, z] ∘ (2 : Fin 3).succAbove = ![x, y] :=
        funext fun j ↦ by fin_cases j <;> rfl
      change Finset.univ.image (![x, y, z] ∘ (2 : Fin 3).succAbove) ∈ K
      rw [h2]; exact hxy
  rw [orientedBoundary_elementaryChain_ofTuple K ![x, y, z] injxyz hxyz hKi, Fin.sum_univ_three]
  rw [ofTuple_comp_eq K _ injyz (hKi 0) hyz fun j ↦ by fin_cases j <;> rfl,
    ofTuple_comp_eq K _ injxz (hKi 1) hxz fun j ↦ by fin_cases j <;> rfl,
    ofTuple_comp_eq K _ injxy (hKi 2) hxy fun j ↦ by fin_cases j <;> rfl]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    even_two, Even.neg_pow, one_pow]
  abel

/-- Explicit term-by-term verification of `∂₂(∂₃([a₀, a₁, a₂, a₃])) = 0` for an arbitrary
`3`-simplex in `K`, displaying the four `2`-simplex boundaries and pairwise cancellation of the
six edges. -/
theorem boundary_boundary_threeSimplex_explicit [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (a₀ a₁ a₂ a₃ : ι)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hK : ({a₀, a₁, a₂, a₃} : Finset ι) ∈ K) :
    let h0123 : Finset.univ.image ![a₀, a₁, a₂, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h23m : Finset.univ.image ![a₂, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h13m : Finset.univ.image ![a₁, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h12m : Finset.univ.image ![a₁, a₂] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h03m : Finset.univ.image ![a₀, a₃] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h02m : Finset.univ.image ![a₀, a₂] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let h01m : Finset.univ.image ![a₀, a₁] ∈ K :=
      K.isRelLowerSet_faces.mem_of_le hK
        (fun _ hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; fin_cases i <;> simp)
        (Finset.univ_nonempty.image _)
    let inj0123 : Function.Injective ![a₀, a₁, a₂, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
    let inj23 : Function.Injective ![a₂, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h23.symm]
    let inj13 : Function.Injective ![a₁, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h13.symm]
    let inj12 : Function.Injective ![a₁, a₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h12.symm]
    let inj03 : Function.Injective ![a₀, a₃] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h03.symm]
    let inj02 : Function.Injective ![a₀, a₂] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h02.symm]
    let inj01 : Function.Injective ![a₀, a₁] := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [h01.symm]
    let s := OrientedSimplex.ofTuple K ![a₀, a₁, a₂, a₃] inj0123 h0123
    let e23 := OrientedSimplex.ofTuple K ![a₂, a₃] inj23 h23m
    let e13 := OrientedSimplex.ofTuple K ![a₁, a₃] inj13 h13m
    let e12 := OrientedSimplex.ofTuple K ![a₁, a₂] inj12 h12m
    let e03 := OrientedSimplex.ofTuple K ![a₀, a₃] inj03 h03m
    let e02 := OrientedSimplex.ofTuple K ![a₀, a₂] inj02 h02m
    let e01 := OrientedSimplex.ofTuple K ![a₀, a₁] inj01 h01m
    orientedBoundary K 1 (orientedBoundary K 2 (elementaryChain s)) =
      (elementaryChain e23 - elementaryChain e13 + elementaryChain e12) -
      (elementaryChain e23 - elementaryChain e03 + elementaryChain e02) +
      (elementaryChain e13 - elementaryChain e03 + elementaryChain e01) -
      (elementaryChain e12 - elementaryChain e02 + elementaryChain e01) ∧
    orientedBoundary K 1 (orientedBoundary K 2 (elementaryChain s)) = 0 := by
  intro h0123 h23m h13m h12m h03m h02m h01m
    inj0123 inj23 inj13 inj12 inj03 inj02 inj01 s e23 e13 e12 e03 e02 e01
  have ha0 : a₀ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) := Finset.mem_insert_self a₀ _
  have ha1 : a₁ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self a₁ _)
  have ha2 : a₂ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self a₂ _))
  have ha3 : a₃ ∈ ({a₀, a₁, a₂, a₃} : Finset ι) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self a₃)))
  have h123 : Finset.univ.image ![a₁, a₂, a₃] ∈ K := image_fin3_mem K hK ha1 ha2 ha3
  have h023 : Finset.univ.image ![a₀, a₂, a₃] ∈ K := image_fin3_mem K hK ha0 ha2 ha3
  have h013 : Finset.univ.image ![a₀, a₁, a₃] ∈ K := image_fin3_mem K hK ha0 ha1 ha3
  have h012 : Finset.univ.image ![a₀, a₁, a₂] ∈ K := image_fin3_mem K hK ha0 ha1 ha2
  have inj123 : Function.Injective ![a₁, a₂, a₃] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [h12.symm, h13.symm, h23.symm]
  have inj023 : Function.Injective ![a₀, a₂, a₃] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [h02.symm, h03.symm, h23.symm]
  have inj013 : Function.Injective ![a₀, a₁, a₃] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h03.symm, h13.symm]
  have inj012 : Function.Injective ![a₀, a₁, a₂] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h02.symm, h12.symm]
  have hKi : ∀ i : Fin 4, Finset.univ.image (![a₀, a₁, a₂, a₃] ∘ i.succAbove) ∈ K :=
    fun i ↦ subface_of_mem K hK (fun j ↦ by fin_cases j <;> assumption) i.succAbove
  have h3 : orientedBoundary K 2 (elementaryChain s) =
      elementaryChain (OrientedSimplex.ofTuple K ![a₁, a₂, a₃] inj123 h123) -
        elementaryChain (OrientedSimplex.ofTuple K ![a₀, a₂, a₃] inj023 h023) +
        elementaryChain (OrientedSimplex.ofTuple K ![a₀, a₁, a₃] inj013 h013) -
        elementaryChain (OrientedSimplex.ofTuple K ![a₀, a₁, a₂] inj012 h012) := by
    dsimp only [s]
    rw [orientedBoundary_elementaryChain_ofTuple K ![a₀, a₁, a₂, a₃] inj0123 h0123 hKi,
      Fin.sum_univ_four]
    rw [ofTuple_comp_eq K _ inj123 (hKi 0) h123 fun j ↦ by fin_cases j <;> rfl,
      ofTuple_comp_eq K _ inj023 (hKi 1) h023 fun j ↦ by fin_cases j <;> rfl,
      ofTuple_comp_eq K _ inj013 (hKi 2) h013 fun j ↦ by fin_cases j <;> rfl,
      ofTuple_comp_eq K _ inj012 (hKi 3) h012 fun j ↦ by fin_cases j <;> rfl]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      even_two, Even.neg_pow, one_pow]
    rw [show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 by decide, neg_one_smul]
    abel
  have hexp : orientedBoundary K 1 (orientedBoundary K 2 (elementaryChain s)) =
      (elementaryChain e23 - elementaryChain e13 + elementaryChain e12) -
      (elementaryChain e23 - elementaryChain e03 + elementaryChain e02) +
      (elementaryChain e13 - elementaryChain e03 + elementaryChain e01) -
      (elementaryChain e12 - elementaryChain e02 + elementaryChain e01) := by
    rw [h3, map_sub, map_add, map_sub,
      boundary_twoSimplex_tuple K inj123 h123 inj23 h23m inj13 h13m inj12 h12m,
      boundary_twoSimplex_tuple K inj023 h023 inj23 h23m inj03 h03m inj02 h02m,
      boundary_twoSimplex_tuple K inj013 h013 inj13 h13m inj03 h03m inj01 h01m,
      boundary_twoSimplex_tuple K inj012 h012 inj12 h12m inj02 h02m inj01 h01m]
  exact ⟨hexp, by rw [hexp]; abel⟩

/-- Explicit verification of `∂₂(∂₃([0, 1, 2, 3])) = 0` on `tetrahedronComplex`. -/
theorem boundary_boundary_tetrahedron_0123 :
    orientedBoundary tetrahedronComplex 1
        (orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123)) =
      (elementaryChain tetE23 - elementaryChain tetE13 + elementaryChain tetE12) -
      (elementaryChain tetE23 - elementaryChain tetE03 + elementaryChain tetE02) +
      (elementaryChain tetE13 - elementaryChain tetE03 + elementaryChain tetE01) -
      (elementaryChain tetE12 - elementaryChain tetE02 + elementaryChain tetE01) ∧
    orientedBoundary tetrahedronComplex 1
        (orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123)) = 0 := by
  have hm : ∀ s : Finset (Fin 4), s.Nonempty → s ∈ tetrahedronComplex := fun _ hs ↦ hs
  have hexp : orientedBoundary tetrahedronComplex 1
      (orientedBoundary tetrahedronComplex 2 (elementaryChain tetS0123)) =
      (elementaryChain tetE23 - elementaryChain tetE13 + elementaryChain tetE12) -
      (elementaryChain tetE23 - elementaryChain tetE03 + elementaryChain tetE02) +
      (elementaryChain tetE13 - elementaryChain tetE03 + elementaryChain tetE01) -
      (elementaryChain tetE12 - elementaryChain tetE02 + elementaryChain tetE01) := by
    rw [boundary_tetrahedron_0123, map_sub, map_add, map_sub, tetF123_def, tetF023_def,
      tetF013_def, tetF012_def,
      boundary_twoSimplex_tuple tetrahedronComplex (by decide) _ (by decide)
        (hm _ (Finset.univ_nonempty.image _)) (by decide) (hm _ (Finset.univ_nonempty.image _))
        (by decide) (hm _ (Finset.univ_nonempty.image _)),
      boundary_twoSimplex_tuple tetrahedronComplex (by decide) _ (by decide)
        (hm _ (Finset.univ_nonempty.image _)) (by decide) (hm _ (Finset.univ_nonempty.image _))
        (by decide) (hm _ (Finset.univ_nonempty.image _)),
      boundary_twoSimplex_tuple tetrahedronComplex (by decide) _ (by decide)
        (hm _ (Finset.univ_nonempty.image _)) (by decide) (hm _ (Finset.univ_nonempty.image _))
        (by decide) (hm _ (Finset.univ_nonempty.image _)),
      boundary_twoSimplex_tuple tetrahedronComplex (by decide) _ (by decide)
        (hm _ (Finset.univ_nonempty.image _)) (by decide) (hm _ (Finset.univ_nonempty.image _))
        (by decide) (hm _ (Finset.univ_nonempty.image _)),
      ← tetE23_def, ← tetE13_def, ← tetE12_def, ← tetE03_def, ← tetE02_def, ← tetE01_def]
  refine ⟨hexp, ?_⟩
  rw [hexp]
  abel

end BoundarySquaredZero

end Papers.arxiv_2511_03326
