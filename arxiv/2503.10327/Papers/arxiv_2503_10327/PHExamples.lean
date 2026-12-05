module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import Papers.arxiv_2503_10327.PrincipalHomogeneous
public import Papers.arxiv_2503_10327.YBMGarsideFamily

/-!
# Examples of Structure Groupoids in the Principal Homogeneous Case

Formalization of Section 7.2 of Davide Ferri and Youichi Shibukawa, *Structure groupoids of
quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`): the involutive non-degenerate principal
homogeneous braiding `abelianGroupPHBraiding A` on the pair groupoid `Codiscrete A` of any abelian
group `A`, its explicit complementation `⋆` and bounded Garside-family length (`≤ |A|`, hence
`E ≠ ⊤`) for finite `A`, and the two concrete families `A = ZMod 3` (`\label{ex:Z3}`, with
explicit relations, complementation, all six expressions for the loop `Δ_a`, exact enumeration of
`ybmGarsideFamily`, and identification with `Div_L(Δ_a)`) and `A = Fin n → ZMod 2` (Kronecker-delta
formula, relations, complementation, vertex count `2 ^ n`, and bounded Garside length) under
standard Lean axioms. All declarations live inside `namespace Papers.arxiv_2503_10327`.

## Main declarations

* **Abelian group PH braided groupoids**: `codiscreteArrow`, `codiscretePath1`, `codiscretePath2`,
  `codiscretePath3`, `codiscreteGpdPath1`, `codiscreteGpdPath2`, `codiscreteStarEquiv`,
  `codiscreteStarFintype`, `card_star_codiscrete`, `abelianGroupPHBraiding`,
  `abelianGroupPHBraiding_zmod3`, `abelianGroupPHBraiding_isPreBraiding`,
  `abelianGroupPHBraiding_isInvolutive`, `abelianGroupPHBraiding_isBraiding`,
  `abelianGroupPHBraiding_isYangBaxterMap`, `abelianGroupPHBraiding_isNondegenerate`,
  `ybmStarTotal_abelianGroupPH`, `abelianGroupPH_isRightCompl`, `abelianGroupPH_structCat_rel`,
  `abelianGroupPH_structGroupoid_rel`, `structCatLength_le_card_of_mem_ybmGarsideFamily`,
  `selfLoopPow`, `structCatLength_selfLoopPow`, `exists_not_mem_ybmGarsideFamily_abelianGroupPH`,
  `ybmGarsideFamily_abelianGroupPH_ne_top`.
* **Example `ex:Z3` (`A = ZMod 3`)**: `codiscreteZMod3Braiding_apply_abb`,
  `codiscreteZMod3Braiding_apply_aab`, `codiscreteZMod3Braiding_apply_aba`,
  `codiscreteZMod3Braiding_apply_distinct`, `zmod3_structCat_rel_abb`, `zmod3_structCat_rel_aba`,
  `zmod3_structGroupoid_rel_abb`, `zmod3_structGroupoid_rel_aba`, `zmod3_two_mul_sub_ne_iff`,
  `ybmStarTotal_zmod3`, `zmod3_isRightCompl`, `zmod3_sub_add_eq_of_distinct`, `zmod3Delta`,
  `zmod3Delta_target`, `zmod3DeltaLoop`, `zmod3DeltaLoop_eq_paths`, `ybmGarsideFamily_zmod3_iff`,
  `ybmGarsideFamily_zmod3_iff_leftDiv_delta`.
* **Example `A = Fin n → ZMod 2`**: `kroneckerVec`, `onesVec`, `zmod2Vec_sub_add_eq`,
  `zmod2VecBraiding_midVertex`, `zmod2VecBraiding_apply`, `zmod2Vec_structCat_rel`,
  `zmod2Vec_structGroupoid_rel`, `ybmStarTotal_zmod2Vec`, `zmod2Vec_isRightCompl`,
  `card_zmod2Vec`, `structCatLength_le_two_pow_of_mem_ybmGarsideFamily_zmod2Vec`,
  `ybmGarsideFamily_zmod2Vec_ne_top`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`, Section 7.2):
  - General abelian group PH braiding, star cardinality, and bounded length (`E ⊊ 𝒞(σ)`).
  - `\label{ex:Z3}`: `A = ℤ/3ℤ` action, relations, non-redundancy, `⋆`, `Δ_a`, and
    `E = ⋃ Div_L(Δ_a)`.
  - `A = (ℤ/2ℤ)^n`: Kronecker-delta formula, relations, `⋆`, `2^n` vertices, and bounded length.

## Formalization notes

None.
-/

public section

universe u

namespace Papers.arxiv_2503_10327

open CategoryTheory CategoryTheory.Garside Quiver

/-! ### 1. General Abelian Group Principal Homogeneous Braided Groupoids -/

section AbelianGroupPH

/-- The unique arrow from `Codiscrete.mk a` to `Codiscrete.mk b` in `Codiscrete X`. -/
abbrev codiscreteArrow {X : Type u} (a b : X) : Codiscrete.mk a ⟶ Codiscrete.mk b := PUnit.unit

/-- Equivalence class `[[a, b]]` of a length-`1` path in `StructCat σ` on `Codiscrete X`. -/
def codiscretePath1 {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b : X) :
    (StructCat.of σ).obj ⟨a⟩ ⟶ (StructCat.of σ).obj ⟨b⟩ :=
  (StructCat.of σ).map (codiscreteArrow a b)

theorem codiscretePath1_def {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b : X) :
    codiscretePath1 σ a b = (StructCat.of σ).map (codiscreteArrow a b) := by rfl

/-- Equivalence class `[[a, b, c]]` of a length-`2` path in `StructCat σ` on `Codiscrete X`. -/
def codiscretePath2 {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b c : X) :
    (StructCat.of σ).obj ⟨a⟩ ⟶ (StructCat.of σ).obj ⟨c⟩ :=
  codiscretePath1 σ a b ≫ codiscretePath1 σ b c

theorem codiscretePath2_def {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b c : X) :
    codiscretePath2 σ a b c = codiscretePath1 σ a b ≫ codiscretePath1 σ b c := by rfl

/-- Equivalence class `[[a, b, c, d]]` of a length-`3` path in `StructCat σ` on `Codiscrete X`. -/
def codiscretePath3 {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b c d : X) :
    (StructCat.of σ).obj ⟨a⟩ ⟶ (StructCat.of σ).obj ⟨d⟩ :=
  codiscretePath1 σ a b ≫ codiscretePath1 σ b c ≫ codiscretePath1 σ c d

theorem codiscretePath3_def {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b c d : X) :
    codiscretePath3 σ a b c d =
      codiscretePath1 σ a b ≫ codiscretePath1 σ b c ≫ codiscretePath1 σ c d := by rfl

/-- Equivalence class `[[a, b]]` of a length-`1` path in `StructGroupoid σ` on `Codiscrete X`. -/
def codiscreteGpdPath1 {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b : X) :
    (StructGroupoid.of σ).obj ⟨a⟩ ⟶ (StructGroupoid.of σ).obj ⟨b⟩ :=
  (StructGroupoid.of σ).map (codiscreteArrow a b)

theorem codiscreteGpdPath1_def {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b : X) :
    codiscreteGpdPath1 σ a b = (StructGroupoid.of σ).map (codiscreteArrow a b) := by rfl

/-- Equivalence class `[[a, b, c]]` of a length-`2` path in `StructGroupoid σ` on `Codiscrete X`. -/
def codiscreteGpdPath2 {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b c : X) :
    (StructGroupoid.of σ).obj ⟨a⟩ ⟶ (StructGroupoid.of σ).obj ⟨c⟩ :=
  codiscreteGpdPath1 σ a b ≫ codiscreteGpdPath1 σ b c

theorem codiscreteGpdPath2_def {X : Type u} (σ : TensorEndo (Codiscrete X)) (a b c : X) :
    codiscreteGpdPath2 σ a b c = codiscreteGpdPath1 σ a b ≫ codiscreteGpdPath1 σ b c := by rfl

@[simp] theorem structCatLength_codiscretePath1 {X : Type u} {σ : TensorEndo (Codiscrete X)}
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) (a b : X) :
    structCatLength hInv hLND (codiscretePath1 σ a b) = 1 :=
  structCatLength_of_map hInv hLND (codiscreteArrow a b)

@[simp] theorem structCatLength_codiscretePath2 {X : Type u} {σ : TensorEndo (Codiscrete X)}
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) (a b c : X) :
    structCatLength hInv hLND (codiscretePath2 σ a b c) = 2 := by
  rw [codiscretePath2_def, structCatLength_comp, structCatLength_codiscretePath1,
    structCatLength_codiscretePath1]

@[simp] theorem structCatLength_codiscretePath3 {X : Type u} {σ : TensorEndo (Codiscrete X)}
    (hInv : IsInvolutive σ) (hLND : IsLeftNondegenerate σ) (a b c d : X) :
    structCatLength hInv hLND (codiscretePath3 σ a b c d) = 3 := by
  rw [codiscretePath3_def, structCatLength_comp, structCatLength_comp,
    structCatLength_codiscretePath1, structCatLength_codiscretePath1,
    structCatLength_codiscretePath1]

/-- Bijection between the outgoing star `Quiver.Star a` in `Codiscrete X` and `X`. -/
def codiscreteStarEquiv {X : Type u} (a : Codiscrete X) : Quiver.Star a ≃ X where
  toFun s := s.1.as
  invFun b := ⟨Codiscrete.mk b, ()⟩
  left_inv := fun ⟨⟨_⟩, ⟨⟩⟩ ↦ rfl
  right_inv _ := rfl

theorem codiscreteStarEquiv_def {X : Type u} (a : Codiscrete X) :
    (codiscreteStarEquiv a : Quiver.Star a → X) = fun s ↦ s.1.as := by rfl

@[simp, grind =] theorem codiscreteStarEquiv_apply {X : Type u} (a : Codiscrete X)
    (s : Quiver.Star a) : codiscreteStarEquiv a s = s.1.as := by rfl

@[simp, grind =] theorem codiscreteStarEquiv_symm_apply {X : Type u} (a : Codiscrete X) (b : X) :
    (codiscreteStarEquiv a).symm b = ⟨Codiscrete.mk b, ()⟩ := by rfl

/-- Computable `Fintype` structure on `Quiver.Star a` for `a : Codiscrete X` when `X` is finite. -/
@[instance_reducible]
def codiscreteStarFintype {X : Type u} [Fintype X] (a : Codiscrete X) :
    Fintype (Quiver.Star a) :=
  Fintype.ofEquiv X (codiscreteStarEquiv a).symm

/-- For every vertex `a` of `Codiscrete X`, the out-degree `|Quiver.Star a|` equals `|X|`. -/
theorem card_star_codiscrete {X : Type u} [Fintype X] (a : Codiscrete X)
    [Fintype (Quiver.Star a)] : Fintype.card (Quiver.Star a) = Fintype.card X :=
  Fintype.card_congr (codiscreteStarEquiv a)

/-- Principal homogeneous involutive braiding on `Codiscrete A` associated to an abelian group `A`
via the abelian heap operation `⟨a, b, c⟩ = a - b + c`. -/
def abelianGroupPHBraiding (A : Type u) [AddCommGroup A] : TensorEndo (Codiscrete A) :=
  codiscreteFixedHomOfTernary (@Ternar.br A (Heap.ofAddGroup A).toTernar)

theorem abelianGroupPHBraiding_def (A : Type u) [AddCommGroup A] :
    abelianGroupPHBraiding A =
      codiscreteFixedHomOfTernary (@Ternar.br A (Heap.ofAddGroup A).toTernar) := by rfl

@[simp, grind =] theorem abelianGroupPHBraiding_apply (A : Type u) [AddCommGroup A]
    {a c : Codiscrete A}
    (t : TensorHom (inferInstance : Quiver (Codiscrete A)) inferInstance a c) :
    abelianGroupPHBraiding A t = ⟨⟨a.as - t.mid.as + c.as⟩, (), ()⟩ := by
  rw [abelianGroupPHBraiding_def, codiscreteFixedHomOfTernary_apply, Heap.ofAddGroup_br]

@[simp, grind =] theorem abelianGroupPHBraiding_midVertex (A : Type u) [AddCommGroup A]
    {a b c : Codiscrete A} (x : a ⟶ b) (y : b ⟶ c) :
    midVertex (abelianGroupPHBraiding A) x y = Codiscrete.mk (a.as - b.as + c.as) := by
  rw [midVertex_def, abelianGroupPHBraiding_apply]

@[simp, grind =] theorem ternaryOfCodiscreteFixedHom_abelianGroupPHBraiding (A : Type u)
    [AddCommGroup A] (a b c : A) :
    ternaryOfCodiscreteFixedHom (abelianGroupPHBraiding A) a b c = a - b + c := by
  rw [abelianGroupPHBraiding_def, ternaryOfCodiscreteFixedHom_codiscreteFixedHomOfTernary,
    Heap.ofAddGroup_br]

/-- `abelianGroupPHBraiding (ZMod 3)` coincides definitionally with `codiscreteZMod3Braiding`. -/
theorem abelianGroupPHBraiding_zmod3 :
    abelianGroupPHBraiding (ZMod 3) = codiscreteZMod3Braiding := by
  ext ⟨a⟩ ⟨c⟩ ⟨⟨b⟩, ⟨⟩, ⟨⟩⟩
  change abelianGroupPHBraiding (ZMod 3)
    (⟨⟨b⟩, (), ()⟩ :
      TensorHom (inferInstance : Quiver (Codiscrete (ZMod 3))) inferInstance ⟨a⟩ ⟨c⟩) = _
  rw [abelianGroupPHBraiding_apply]
  change (⟨⟨a - b + c⟩, (), ()⟩ :
      TensorHom (inferInstance : Quiver (Codiscrete (ZMod 3))) inferInstance ⟨a⟩ ⟨c⟩) =
    ⟨⟨@Ternar.br (ZMod 3) (Heap.ofAddGroup (ZMod 3)).toTernar a b c⟩, (), ()⟩
  rw [Heap.ofAddGroup_br]

/-- `abelianGroupPHBraiding A` is a pre-braiding on `Codiscrete A`. -/
theorem abelianGroupPHBraiding_isPreBraiding (A : Type u) [AddCommGroup A] :
    IsPreBraiding (abelianGroupPHBraiding A) := by
  rw [abelianGroupPHBraiding_def, isPreBraiding_codiscreteFixedHomOfTernary_iff]
  exact @Heap.isHeapOp A (Heap.ofAddGroup A)

/-- `abelianGroupPHBraiding A` is involutive. -/
theorem abelianGroupPHBraiding_isInvolutive (A : Type u) [AddCommGroup A] :
    IsInvolutive (abelianGroupPHBraiding A) := by
  rw [abelianGroupPHBraiding_def, isInvolutive_codiscreteFixedHomOfTernary_iff]
  intro a b c
  simp only [Heap.ofAddGroup_br]
  abel

/-- `abelianGroupPHBraiding A` is a braiding on `Codiscrete A`. -/
theorem abelianGroupPHBraiding_isBraiding (A : Type u) [AddCommGroup A] :
    IsBraiding (abelianGroupPHBraiding A) :=
  (abelianGroupPHBraiding_isPreBraiding A).isBraiding_of_isInvolutive
    (abelianGroupPHBraiding_isInvolutive A)

/-- `abelianGroupPHBraiding A` satisfies the quiver-theoretic Yang--Baxter equation. -/
theorem abelianGroupPHBraiding_isYangBaxterMap (A : Type u) [AddCommGroup A] :
    IsYangBaxterMap (abelianGroupPHBraiding A) :=
  (abelianGroupPHBraiding_isPreBraiding A).isYangBaxterMap

/-- `abelianGroupPHBraiding A` is non-degenerate. -/
theorem abelianGroupPHBraiding_isNondegenerate (A : Type u) [AddCommGroup A] :
    IsNondegenerate (abelianGroupPHBraiding A) :=
  (abelianGroupPHBraiding_isPreBraiding A).isNondegenerate

/-- Defining quadratic relation `[[a, b, c]] = [[a, a - b + c, c]]` in `StructCat` for an abelian
group PH braiding. -/
theorem abelianGroupPH_structCat_rel (A : Type u) [AddCommGroup A] (a b c : A) :
    codiscretePath2 (abelianGroupPHBraiding A) a b c =
      codiscretePath2 (abelianGroupPHBraiding A) a (a - b + c) c := by
  rw [codiscretePath2_def, codiscretePath2_def, codiscretePath1_def, codiscretePath1_def,
    codiscretePath1_def, codiscretePath1_def]
  have h := StructCat.sound_step (abelianGroupPHBraiding A)
    (codiscreteArrow a b) (codiscreteArrow b c)
  have hm : midVertex (abelianGroupPHBraiding A) (codiscreteArrow a b) (codiscreteArrow b c) =
      Codiscrete.mk (a - b + c) :=
    abelianGroupPHBraiding_midVertex A (codiscreteArrow a b) (codiscreteArrow b c)
  have hcast : ∀ (m : Codiscrete A) (u : Codiscrete.mk a ⟶ m) (v : m ⟶ Codiscrete.mk c),
      m = Codiscrete.mk (a - b + c) →
      (StructCat.of (abelianGroupPHBraiding A)).map u ≫
          (StructCat.of (abelianGroupPHBraiding A)).map v =
        (StructCat.of (abelianGroupPHBraiding A)).map (codiscreteArrow a (a - b + c)) ≫
          (StructCat.of (abelianGroupPHBraiding A)).map (codiscreteArrow (a - b + c) c) := by
    rintro _ ⟨⟩ ⟨⟩ rfl; rfl
  exact h.trans (hcast _ _ _ hm)

/-- Defining quadratic relation `[[a, b, c]] = [[a, a - b + c, c]]` in `StructGroupoid` for an
abelian group PH braiding. -/
theorem abelianGroupPH_structGroupoid_rel (A : Type u) [AddCommGroup A] (a b c : A) :
    codiscreteGpdPath2 (abelianGroupPHBraiding A) a b c =
      codiscreteGpdPath2 (abelianGroupPHBraiding A) a (a - b + c) c := by
  rw [codiscreteGpdPath2_def, codiscreteGpdPath2_def, codiscreteGpdPath1_def,
    codiscreteGpdPath1_def, codiscreteGpdPath1_def, codiscreteGpdPath1_def]
  have h := StructGroupoid.sound_step (abelianGroupPHBraiding A)
    (codiscreteArrow a b) (codiscreteArrow b c)
  have hm : midVertex (abelianGroupPHBraiding A) (codiscreteArrow a b) (codiscreteArrow b c) =
      Codiscrete.mk (a - b + c) :=
    abelianGroupPHBraiding_midVertex A (codiscreteArrow a b) (codiscreteArrow b c)
  have hcast : ∀ (m : Codiscrete A) (u : Codiscrete.mk a ⟶ m) (v : m ⟶ Codiscrete.mk c),
      m = Codiscrete.mk (a - b + c) →
      (StructGroupoid.of (abelianGroupPHBraiding A)).map u ≫
          (StructGroupoid.of (abelianGroupPHBraiding A)).map v =
        (StructGroupoid.of (abelianGroupPHBraiding A)).map (codiscreteArrow a (a - b + c)) ≫
          (StructGroupoid.of (abelianGroupPHBraiding A)).map (codiscreteArrow (a - b + c) c) := by
    rintro _ ⟨⟩ ⟨⟩ rfl; rfl
  exact h.trans (hcast _ _ _ hm)

/-- Explicit formula for the star operation `⋆` of `abelianGroupPHBraiding A`:
`[a, b] ⋆ [a, c] = [b, b - a + c]`. -/
theorem ybmStarTotal_abelianGroupPH (A : Type u) [AddCommGroup A] (a b c : A)
    (x : Codiscrete.mk a ⟶ Codiscrete.mk b) (y : Codiscrete.mk a ⟶ Codiscrete.mk c) :
    ybmStarTotal (abelianGroupPHBraiding_isNondegenerate A).1 x y =
      ⟨Codiscrete.mk (b - a + c), codiscreteArrow b (b - a + c)⟩ := by
  rw [ybmStarTotal_eq_iff]
  have hm : midVertex (abelianGroupPHBraiding A) x (codiscreteArrow b (b - a + c)) =
      Codiscrete.mk c := by
    rw [abelianGroupPHBraiding_midVertex]
    exact congrArg Codiscrete.mk (by simp only [sub_eq_add_neg]; abel)
  rw [leftActMap_apply]
  refine Sigma.ext hm ?_
  have hsub : ∀ {m₁ m₂ : Codiscrete A} (h : m₁ = m₂) (f : Codiscrete.mk a ⟶ m₁)
      (g : Codiscrete.mk a ⟶ m₂), f ≍ g := by
    rintro _ _ rfl ⟨⟩ ⟨⟩; exact HEq.rfl
  exact hsub hm _ _

/-- Categorical right-complement formula `[[a, b]] ⋆ [[a, c]] = [[b, b - a + c]]` in `StructCat`
for `b ≠ c`. -/
theorem abelianGroupPH_isRightCompl (A : Type u) [AddCommGroup A] {a b c : A} (hbc : b ≠ c) :
    IsRightCompl (codiscretePath1 (abelianGroupPHBraiding A) a b)
      (codiscretePath1 (abelianGroupPHBraiding A) a c)
      (codiscretePath1 (abelianGroupPHBraiding A) b (b - a + c)) := by
  have hne : Quiver.Star.mk (codiscreteArrow a b) ≠ Quiver.Star.mk (codiscreteArrow a c) :=
    fun h ↦ hbc (congrArg (fun s : Quiver.Star (Codiscrete.mk a) ↦ s.1.as) h)
  have hrc := isRightCompl_structCat_of_ne (abelianGroupPHBraiding_isYangBaxterMap A)
    (abelianGroupPHBraiding_isInvolutive A) (abelianGroupPHBraiding_isNondegenerate A).1
    (codiscreteArrow a b) (codiscreteArrow a c) hne
  have hstar := ybmStarTotal_abelianGroupPH A a b c (codiscreteArrow a b) (codiscreteArrow a c)
  have hcast : ∀ (s : Quiver.Star (Codiscrete.mk b)),
      s = ⟨Codiscrete.mk (b - a + c), codiscreteArrow b (b - a + c)⟩ →
      IsRightCompl ((StructCat.of (abelianGroupPHBraiding A)).map (codiscreteArrow a b))
        ((StructCat.of (abelianGroupPHBraiding A)).map (codiscreteArrow a c))
        ((StructCat.of (abelianGroupPHBraiding A)).map s.2) →
      IsRightCompl (codiscretePath1 (abelianGroupPHBraiding A) a b)
        (codiscretePath1 (abelianGroupPHBraiding A) a c)
        (codiscretePath1 (abelianGroupPHBraiding A) b (b - a + c)) := by
    rintro _ rfl h; exact h
  exact hcast _ hstar hrc

/-- Bounded length of the minimal Garside family for a finite abelian group `A`: every morphism in
`ybmGarsideFamily (abelianGroupPHBraiding A)` has length at most `Fintype.card A`. -/
theorem structCatLength_le_card_of_mem_ybmGarsideFamily (A : Type u) [AddCommGroup A] [Fintype A]
    {X Y : StructCat (abelianGroupPHBraiding A)} {f : X ⟶ Y}
    (hf : ybmGarsideFamily (abelianGroupPHBraiding A) f) :
    structCatLength (abelianGroupPHBraiding_isInvolutive A)
      (abelianGroupPHBraiding_isNondegenerate A).1 f ≤ Fintype.card A := by
  obtain ⟨I, hI⟩ := (ybmGarsideFamily_iff_exists_finset
    (abelianGroupPHBraiding_isYangBaxterMap A) (abelianGroupPHBraiding_isInvolutive A)
    (abelianGroupPHBraiding_isNondegenerate A).1 f).mp hf
  have hlen : structCatLength (abelianGroupPHBraiding_isInvolutive A)
      (abelianGroupPHBraiding_isNondegenerate A).1 f = I.card := by
    have hcast : ∀ {Z₁ Z₂ : StructCat (abelianGroupPHBraiding A)} {u : X ⟶ Z₁} {v : X ⟶ Z₂},
        Quiver.Star.mk u = Quiver.Star.mk v →
        structCatLength (abelianGroupPHBraiding_isInvolutive A)
          (abelianGroupPHBraiding_isNondegenerate A).1 u =
        structCatLength (abelianGroupPHBraiding_isInvolutive A)
          (abelianGroupPHBraiding_isNondegenerate A).1 v := by
      rintro _ _ _ _ h
      obtain ⟨rfl, hu⟩ := Sigma.mk.inj h
      rw [eq_of_heq hu]
    exact (hcast hI).trans (structCatLength_ybmDelta (abelianGroupPHBraiding_isYangBaxterMap A)
      (abelianGroupPHBraiding_isInvolutive A) (abelianGroupPHBraiding_isNondegenerate A).1 I)
  rw [hlen]
  let a : Codiscrete A := (X.as : Codiscrete A)
  let _ : Fintype (@Quiver.Star (Codiscrete A) _ a) := codiscreteStarFintype a
  calc I.card ≤ Fintype.card (@Quiver.Star (Codiscrete A) _ a) := Finset.card_le_univ I
    _ = Fintype.card A := card_star_codiscrete a

/-- Iterated self-loop `[[a, a]]^n` in `StructCat (abelianGroupPHBraiding A)`. -/
def selfLoopPow (A : Type u) [AddCommGroup A] (a : A) :
    ℕ → ((StructCat.of (abelianGroupPHBraiding A)).obj ⟨a⟩ ⟶
      (StructCat.of (abelianGroupPHBraiding A)).obj ⟨a⟩)
  | 0 => 𝟙 _
  | n + 1 => selfLoopPow A a n ≫ codiscretePath1 (abelianGroupPHBraiding A) a a

@[simp] theorem selfLoopPow_zero (A : Type u) [AddCommGroup A] (a : A) :
    selfLoopPow A a 0 = 𝟙 ((StructCat.of (abelianGroupPHBraiding A)).obj ⟨a⟩) := by rfl

@[simp] theorem selfLoopPow_succ (A : Type u) [AddCommGroup A] (a : A) (n : ℕ) :
    selfLoopPow A a (n + 1) =
      selfLoopPow A a n ≫ codiscretePath1 (abelianGroupPHBraiding A) a a := by rfl

/-- The iterated self-loop `selfLoopPow A a n` has homogeneous length `n`. -/
@[simp] theorem structCatLength_selfLoopPow (A : Type u) [AddCommGroup A] (a : A) (n : ℕ) :
    structCatLength (abelianGroupPHBraiding_isInvolutive A)
      (abelianGroupPHBraiding_isNondegenerate A).1 (selfLoopPow A a n) = n := by
  induction n with
  | zero => exact structCatLength_id _ _ _
  | succ n ih =>
    rw [selfLoopPow_succ, structCatLength_comp, ih, structCatLength_codiscretePath1]

/-- For every finite abelian group `A`, there exists a morphism of `StructCat` outside
`ybmGarsideFamily (abelianGroupPHBraiding A)`. -/
theorem exists_not_mem_ybmGarsideFamily_abelianGroupPH (A : Type u) [AddCommGroup A] [Finite A] :
    ∃ (X Y : StructCat (abelianGroupPHBraiding A)) (f : X ⟶ Y),
      ¬ ybmGarsideFamily (abelianGroupPHBraiding A) f := by
  let _ : Fintype A := Fintype.ofFinite A
  refine ⟨(StructCat.of (abelianGroupPHBraiding A)).obj ⟨0⟩,
    (StructCat.of (abelianGroupPHBraiding A)).obj ⟨0⟩,
    selfLoopPow A 0 (Fintype.card A + 1), fun hf ↦ ?_⟩
  have hle := structCatLength_le_card_of_mem_ybmGarsideFamily A hf
  rw [structCatLength_selfLoopPow] at hle
  omega

/-- For every finite abelian group `A`, `ybmGarsideFamily (abelianGroupPHBraiding A)` is a proper
subfamily of `StructCat (abelianGroupPHBraiding A)`. -/
theorem ybmGarsideFamily_abelianGroupPH_ne_top (A : Type u) [AddCommGroup A] [Finite A] :
    ybmGarsideFamily (abelianGroupPHBraiding A) ≠ ⊤ := by
  intro htop
  obtain ⟨X, Y, f, hf⟩ := exists_not_mem_ybmGarsideFamily_abelianGroupPH A
  exact hf (by rw [htop]; trivial)

end AbelianGroupPH

/-! ### 2. Example `ex:Z3`: `A = ℤ/3ℤ` -/

section ExampleZMod3

private lemma zmod3_distinct_arith :
    ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → a - b + c = b := by decide

private lemma zmod3_distinct_two_mul_sub :
    ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → 2 * a - b = c := by decide

private lemma zmod3_ne_add_one : ∀ a : ZMod 3, a ≠ a + 1 := by decide

private lemma zmod3_add_one_ne_add_two : ∀ a : ZMod 3, a + 1 ≠ a + 2 := by decide

private lemma zmod3_ne_add_two : ∀ a : ZMod 3, a ≠ a + 2 := by decide

private lemma zmod3_three_cases : ∀ a w : ZMod 3, w = a ∨ w = a + 1 ∨ w = a + 2 := by decide

private lemma zmod3_distinct_of_ne_pair_aux : ∀ x y : ZMod 3, x ≠ y → x ≠ 2 * x - y := by decide

private lemma zmod3_triple_distinct_mem :
    ∀ a b c w : ZMod 3, a ≠ b → b ≠ c → a ≠ c → w = b ∨ w = a ∨ w = c := by decide

/-- Action of `codiscreteZMod3Braiding` on `[a, b, b]`: `[a, b, b] ↦ [a, a, b]`. -/
theorem codiscreteZMod3Braiding_apply_abb (a b : ZMod 3) :
    codiscreteZMod3Braiding ⟨⟨b⟩, codiscreteArrow a b, codiscreteArrow b b⟩ =
      ⟨⟨a⟩, codiscreteArrow a a, codiscreteArrow a b⟩ := by
  rw [← abelianGroupPHBraiding_zmod3, abelianGroupPHBraiding_apply]
  have h : a - b + b = a := by abel
  rw [h]

/-- Action of `codiscreteZMod3Braiding` on `[a, a, b]`: `[a, a, b] ↦ [a, b, b]`. -/
theorem codiscreteZMod3Braiding_apply_aab (a b : ZMod 3) :
    codiscreteZMod3Braiding ⟨⟨a⟩, codiscreteArrow a a, codiscreteArrow a b⟩ =
      ⟨⟨b⟩, codiscreteArrow a b, codiscreteArrow b b⟩ := by
  rw [← abelianGroupPHBraiding_zmod3, abelianGroupPHBraiding_apply]
  have h : a - a + b = b := by abel
  rw [h]

/-- Action of `codiscreteZMod3Braiding` on `[a, b, a]`: `[a, b, a] ↦ [a, 2 * a - b, a]`. -/
theorem codiscreteZMod3Braiding_apply_aba (a b : ZMod 3) :
    codiscreteZMod3Braiding ⟨⟨b⟩, codiscreteArrow a b, codiscreteArrow b a⟩ =
      ⟨⟨2 * a - b⟩, codiscreteArrow a (2 * a - b), codiscreteArrow (2 * a - b) a⟩ := by
  rw [← abelianGroupPHBraiding_zmod3, abelianGroupPHBraiding_apply]
  have h : a - b + a = 2 * a - b := by ring
  rw [h]

/-- Action of `codiscreteZMod3Braiding` on `[a, b, c]` for pairwise distinct `a, b, c : ZMod 3`:
`[a, b, c] ↦ [a, b, c]`. -/
theorem codiscreteZMod3Braiding_apply_distinct {a b c : ZMod 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    codiscreteZMod3Braiding ⟨⟨b⟩, codiscreteArrow a b, codiscreteArrow b c⟩ =
      ⟨⟨b⟩, codiscreteArrow a b, codiscreteArrow b c⟩ := by
  rw [← abelianGroupPHBraiding_zmod3, abelianGroupPHBraiding_apply]
  rw [zmod3_distinct_arith a b c hab hbc hac]

/-- Relation `[[a, b, b]] = [[a, a, b]]` in `StructCat codiscreteZMod3Braiding`. -/
theorem zmod3_structCat_rel_abb (a b : ZMod 3) :
    codiscretePath2 codiscreteZMod3Braiding a b b =
      codiscretePath2 codiscreteZMod3Braiding a a b := by
  rw [← abelianGroupPHBraiding_zmod3]
  simpa [sub_add_cancel] using abelianGroupPH_structCat_rel (ZMod 3) a b b

/-- Relation `[[a, b, a]] = [[a, 2 * a - b, a]]` in `StructCat codiscreteZMod3Braiding`. -/
theorem zmod3_structCat_rel_aba (a b : ZMod 3) :
    codiscretePath2 codiscreteZMod3Braiding a b a =
      codiscretePath2 codiscreteZMod3Braiding a (2 * a - b) a := by
  rw [← abelianGroupPHBraiding_zmod3]
  have h : a - b + a = 2 * a - b := by ring
  simpa [h] using abelianGroupPH_structCat_rel (ZMod 3) a b a

/-- Relation `[[a, b, b]] = [[a, a, b]]` in `StructGroupoid codiscreteZMod3Braiding`. -/
theorem zmod3_structGroupoid_rel_abb (a b : ZMod 3) :
    codiscreteGpdPath2 codiscreteZMod3Braiding a b b =
      codiscreteGpdPath2 codiscreteZMod3Braiding a a b := by
  rw [← abelianGroupPHBraiding_zmod3]
  simpa [sub_add_cancel] using abelianGroupPH_structGroupoid_rel (ZMod 3) a b b

/-- Relation `[[a, b, a]] = [[a, 2 * a - b, a]]` in `StructGroupoid codiscreteZMod3Braiding`. -/
theorem zmod3_structGroupoid_rel_aba (a b : ZMod 3) :
    codiscreteGpdPath2 codiscreteZMod3Braiding a b a =
      codiscreteGpdPath2 codiscreteZMod3Braiding a (2 * a - b) a := by
  rw [← abelianGroupPHBraiding_zmod3]
  have h : a - b + a = 2 * a - b := by ring
  simpa [h] using abelianGroupPH_structGroupoid_rel (ZMod 3) a b a

/-- Non-redundancy of the second family of relations on `ZMod 3`: `2 * a - b ≠ b ↔ a ≠ b`. -/
theorem zmod3_two_mul_sub_ne_iff : ∀ a b : ZMod 3, 2 * a - b ≠ b ↔ a ≠ b := by decide

/-- Explicit star operation on `ZMod 3`: `[a, b] ⋆ [a, c] = [b, b - a + c]`. -/
theorem ybmStarTotal_zmod3 (a b c : ZMod 3) (x : Codiscrete.mk a ⟶ Codiscrete.mk b)
    (y : Codiscrete.mk a ⟶ Codiscrete.mk c) :
    ybmStarTotal codiscreteZMod3Braiding_witness.2.2.2.1 x y =
      ⟨Codiscrete.mk (b - a + c), codiscreteArrow b (b - a + c)⟩ := by
  have h : ∀ (σ₁ σ₂ : TensorEndo (Codiscrete (ZMod 3))) (hσ : σ₁ = σ₂)
      (h₁ : IsLeftNondegenerate σ₁) (h₂ : IsLeftNondegenerate σ₂),
      ybmStarTotal h₁ x y = ybmStarTotal h₂ x y := by
    rintro _ _ rfl _ _; rfl
  rw [h _ _ abelianGroupPHBraiding_zmod3.symm _ (abelianGroupPHBraiding_isNondegenerate (ZMod 3)).1]
  exact ybmStarTotal_abelianGroupPH (ZMod 3) a b c x y

/-- Explicit categorical complementation on `ZMod 3`: `[[a, b]] ⋆ [[a, c]] = [[b, b - a + c]]`
whenever `b ≠ c`. -/
theorem zmod3_isRightCompl {a b c : ZMod 3} (hbc : b ≠ c) :
    IsRightCompl (codiscretePath1 codiscreteZMod3Braiding a b)
      (codiscretePath1 codiscreteZMod3Braiding a c)
      (codiscretePath1 codiscreteZMod3Braiding b (b - a + c)) := by
  rw [← abelianGroupPHBraiding_zmod3]
  exact abelianGroupPH_isRightCompl (ZMod 3) hbc

/-- For pairwise distinct `a, b, c : ZMod 3`, `b - a + c = a`. -/
theorem zmod3_sub_add_eq_of_distinct :
    ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → b - a + c = a := by decide

/-- Right-LCM `Δ_a` of all three outgoing arrows from `a : Codiscrete (ZMod 3)` in
`StructCat codiscreteZMod3Braiding`. -/
noncomputable def zmod3Delta (a : Codiscrete (ZMod 3)) :
    Quiver.Star ((StructCat.of codiscreteZMod3Braiding).obj a) :=
  ybmDelta codiscreteZMod3Braiding_witness.2.2.1 codiscreteZMod3Braiding_witness.2.1
    codiscreteZMod3Braiding_witness.2.2.2.1
    (@Finset.univ (Quiver.Star a) (codiscreteStarFintype a))

theorem zmod3Delta_def (a : Codiscrete (ZMod 3)) :
    zmod3Delta a =
      ybmDelta codiscreteZMod3Braiding_witness.2.2.1 codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1
        (@Finset.univ (Quiver.Star a) (codiscreteStarFintype a)) := by rfl

private lemma structCat_qmap_comp {V : Type u} [Quiver V]
    (σ : FixedHom (tensor (inferInstance : Quiver V) inferInstance)
      (tensor (inferInstance : Quiver V) inferInstance))
    {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (CategoryTheory.Quotient.functor (structRel σ)).map
        ((p.comp q : Quiver.Path a c) : (Paths.of V).obj a ⟶ (Paths.of V).obj c) =
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) ≫
      (CategoryTheory.Quotient.functor (structRel σ)).map
        (q : (Paths.of V).obj b ⟶ (Paths.of V).obj c) :=
  (CategoryTheory.Quotient.functor (structRel σ)).map_comp
    (p : (Paths.of V).obj a ⟶ _) (q : (Paths.of V).obj b ⟶ _)

private lemma deltaPath_zmod3_pair (a b c : ZMod 3) :
    let _ := isWeakRC_ybmStar codiscreteZMod3Braiding_witness.2.2.1
      codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
    let xs : Fin 2 → Quiver.Star (Codiscrete.mk a) :=
      ![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨c⟩, codiscreteArrow a c⟩]
    deltaPath (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1) xs =
      some ⟨⟨b - a + c⟩,
        (codiscreteArrow a b).toPath.comp (codiscreteArrow b (b - a + c)).toPath⟩ := by
  intro _ xs
  have hinit : Fin.init xs =
      (fun _ : Fin 1 ↦ (⟨⟨b⟩, codiscreteArrow a b⟩ : Quiver.Star (Codiscrete.mk a))) := by
    funext i; rw [Fin.eq_zero i]; rfl
  rw [deltaPath_succ]
  have hinit_dp : deltaPath (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1) (Fin.init xs) =
      some ⟨⟨b⟩, (codiscreteArrow a b).toPath⟩ := by
    rw [hinit]; exact deltaPath_one _ _
  rw [hinit_dp, Option.bind_some]
  dsimp only [xs, Matrix.cons_val_one]
  rw [pathStar_toPath, ybmStar_apply, ybmStarTotal_zmod3]
  rfl

private lemma omega_zmod3_triple {a b c : ZMod 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    let xs : Fin 3 → Quiver.Star (Codiscrete.mk a) :=
      ![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨a⟩, codiscreteArrow a a⟩, ⟨⟨c⟩, codiscreteArrow a c⟩]
    omega (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1) xs =
      some (Quiver.Total.mk (Codiscrete.mk b) (Codiscrete.mk a) (codiscreteArrow b a)) := by
  intro xs
  have hinit : Fin.init xs =
      (![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨a⟩, codiscreteArrow a a⟩] :
        Fin 2 → Quiver.Star (Codiscrete.mk a)) := by
    funext i; fin_cases i <;> rfl
  have hdrop : dropPenult xs =
      (![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨c⟩, codiscreteArrow a c⟩] :
        Fin 2 → Quiver.Star (Codiscrete.mk a)) := by
    funext i
    induction i using Fin.lastCases with
    | last => rw [dropPenult_last]; rfl
    | cast j => rw [dropPenult_castSucc, Fin.eq_zero j]; rfl
  have hcond : b - a + c = a := zmod3_sub_add_eq_of_distinct a b c hab hbc hac
  have hcond1 : b - a + a = b := by rw [sub_add_cancel]
  have hcond2 : b - b + (b - a + c) = a := by
    rw [sub_self, zero_add, hcond]
  rw [omega_succ, hinit, hdrop, omega_one, omega_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ybmStar_apply, ybmStarTotal_zmod3,
    Option.map_some, ↓reduceDIte]
  rw [hcond1, hcond2]

private lemma deltaPath_zmod3_triple {a b c : ZMod 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    let _ := isWeakRC_ybmStar codiscreteZMod3Braiding_witness.2.2.1
      codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
    let xs : Fin 3 → Quiver.Star (Codiscrete.mk a) :=
      ![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨a⟩, codiscreteArrow a a⟩, ⟨⟨c⟩, codiscreteArrow a c⟩]
    deltaPath (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1) xs =
      some ⟨⟨a⟩, ((codiscreteArrow a b).toPath.comp (codiscreteArrow b b).toPath).comp
        (codiscreteArrow b a).toPath⟩ := by
  intro _ xs
  have hinit_eq : Fin.init xs =
      (![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨a⟩, codiscreteArrow a a⟩] :
        Fin 2 → Quiver.Star (Codiscrete.mk a)) := by
    funext i; fin_cases i <;> rfl
  have hinit : deltaPath (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1) (Fin.init xs) =
      some ⟨⟨b⟩, (codiscreteArrow a b).toPath.comp (codiscreteArrow b b).toPath⟩ := by
    have hp := deltaPath_zmod3_pair a b a
    rw [sub_add_cancel] at hp
    exact (congrArg (deltaPath (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1)) hinit_eq).trans hp
  obtain ⟨e, _, _, hdel⟩ :=
    deltaPath_eq_some_of_omega (ybmStar codiscreteZMod3Braiding_witness.2.2.2.1) hinit
      (omega_zmod3_triple hab hbc hac)
  have he : e = codiscreteArrow b a := rfl
  simpa [he] using hdel

private lemma zmod3Delta_eq_abba_star {a b c : ZMod 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    zmod3Delta ⟨a⟩ = Quiver.Star.mk (codiscretePath3 codiscreteZMod3Braiding a b b a) := by
  let _ := isWeakRC_ybmStar codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  let xs : Fin 3 → Quiver.Star (Codiscrete.mk a) :=
    ![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨a⟩, codiscreteArrow a a⟩, ⟨⟨c⟩, codiscreteArrow a c⟩]
  have hxs : Function.Injective xs := by
    intro i j hij
    have hval := congrArg (fun s : Quiver.Star (Codiscrete.mk a) ↦ s.1.as) hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hval.symm hab
    · exact absurd hval hbc
    · exact absurd hval hab
    · rfl
    · exact absurd hval hac
    · exact absurd hval.symm hbc
    · exact absurd hval.symm hac
    · rfl
  have himg : ∀ z : Quiver.Star (Codiscrete.mk a),
      z ∈ (@Finset.univ (Quiver.Star (Codiscrete.mk a)) (codiscreteStarFintype ⟨a⟩)) ↔
        z ∈ Set.range xs := by
    rintro ⟨⟨w⟩, ⟨⟩⟩
    simp only [Finset.mem_univ, true_iff, Set.mem_range]
    have hcases : w = b ∨ w = a ∨ w = c := zmod3_triple_distinct_mem a b c w hab hbc hac
    rcases hcases with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hdel := (ybmDelta_eq_of_injective codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 hxs himg
    (deltaPath_zmod3_triple hab hbc hac)).2
  rw [zmod3Delta_def, hdel]
  refine congrArg Quiver.Star.mk ?_
  rw [structCat_qmap_comp, structCat_qmap_comp, Category.assoc, codiscretePath3_def,
    codiscretePath1_def, codiscretePath1_def, codiscretePath1_def]
  rfl

/-- `Δ_a` has target `a` (so `Δ_a` is an endomorphism / loop at `a`) for every `a : ZMod 3`. -/
theorem zmod3Delta_target (a : Codiscrete (ZMod 3)) :
    (zmod3Delta a).1 = (StructCat.of codiscreteZMod3Braiding).obj a := by
  rcases a with ⟨a⟩
  rw [zmod3Delta_eq_abba_star (zmod3_ne_add_one a) (zmod3_add_one_ne_add_two a)
    (zmod3_ne_add_two a)]

/-- The loop morphism `Δ_a : a ⟶ a` in `StructCat codiscreteZMod3Braiding`. -/
noncomputable def zmod3DeltaLoop (a : Codiscrete (ZMod 3)) :
    (StructCat.of codiscreteZMod3Braiding).obj a ⟶
      (StructCat.of codiscreteZMod3Braiding).obj a :=
  Quiver.homOfEq (zmod3Delta a).2 rfl (zmod3Delta_target a)

theorem zmod3DeltaLoop_def (a : Codiscrete (ZMod 3)) :
    zmod3DeltaLoop a = Quiver.homOfEq (zmod3Delta a).2 rfl (zmod3Delta_target a) := by rfl

private lemma star_mk_zmod3DeltaLoop (a : Codiscrete (ZMod 3)) :
    Quiver.Star.mk (zmod3DeltaLoop a) = zmod3Delta a := by
  rw [zmod3DeltaLoop_def]
  have hcast : ∀ {X : StructCat codiscreteZMod3Braiding} (s : Quiver.Star X) (h : s.1 = X),
      Quiver.Star.mk (Quiver.homOfEq s.2 rfl h) = s := by
    intro X s h
    rcases s with ⟨Y, f⟩
    dsimp at h
    subst h
    rfl
  exact hcast (zmod3Delta a) (zmod3Delta_target a)

/-- All six path expressions for `Δ_a` from Example `ex:Z3`: for pairwise distinct `a, b, c` in
`ZMod 3`, `Δ_a` equals `[[a, b, b, a]]`, `[[a, a, b, a]]`, `[[a, a, c, a]]`, `[[a, c, c, a]]`,
`[[a, b, a, a]]`, and `[[a, c, a, a]]`. -/
theorem zmod3DeltaLoop_eq_paths {a b c : ZMod 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a b b a ∧
    zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a a b a ∧
    zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a a c a ∧
    zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a c c a ∧
    zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a b a a ∧
    zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a c a a := by
  have h1 : zmod3DeltaLoop ⟨a⟩ = codiscretePath3 codiscreteZMod3Braiding a b b a :=
    eq_of_heq (Sigma.mk.inj ((star_mk_zmod3DeltaLoop ⟨a⟩).trans
      (zmod3Delta_eq_abba_star hab hbc hac))).2
  have h2 : codiscretePath3 codiscreteZMod3Braiding a b b a =
      codiscretePath3 codiscreteZMod3Braiding a a b a := by
    rw [codiscretePath3_def, codiscretePath3_def, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ codiscretePath1 codiscreteZMod3Braiding b a) (zmod3_structCat_rel_abb a b)
  have h3 : codiscretePath3 codiscreteZMod3Braiding a a b a =
      codiscretePath3 codiscreteZMod3Braiding a a c a := by
    rw [codiscretePath3_def, codiscretePath3_def]
    have hrel := zmod3_structCat_rel_aba a b
    rw [zmod3_distinct_two_mul_sub a b c hab hbc hac] at hrel
    exact congrArg (codiscretePath1 codiscreteZMod3Braiding a a ≫ ·) hrel
  have h4 : codiscretePath3 codiscreteZMod3Braiding a a c a =
      codiscretePath3 codiscreteZMod3Braiding a c c a := by
    rw [codiscretePath3_def, codiscretePath3_def, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ codiscretePath1 codiscreteZMod3Braiding c a)
      (zmod3_structCat_rel_abb a c).symm
  have h5 : codiscretePath3 codiscreteZMod3Braiding a b b a =
      codiscretePath3 codiscreteZMod3Braiding a b a a := by
    rw [codiscretePath3_def, codiscretePath3_def]
    exact congrArg (codiscretePath1 codiscreteZMod3Braiding a b ≫ ·)
      (zmod3_structCat_rel_abb b a).symm
  have h6 : codiscretePath3 codiscreteZMod3Braiding a c c a =
      codiscretePath3 codiscreteZMod3Braiding a c a a := by
    rw [codiscretePath3_def, codiscretePath3_def]
    exact congrArg (codiscretePath1 codiscreteZMod3Braiding a c ≫ ·)
      (zmod3_structCat_rel_abb c a).symm
  exact ⟨h1, h1.trans h2, h1.trans (h2.trans h3), h1.trans (h2.trans (h3.trans h4)),
    h1.trans h5, h1.trans (h2.trans (h3.trans (h4.trans h6)))⟩

private lemma ybmDelta_zmod3_pair {a b c : ZMod 3} (hbc : b ≠ c) :
    let I : Finset (Quiver.Star (Codiscrete.mk a)) :=
      {⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨c⟩, codiscreteArrow a c⟩}
    ybmDelta codiscreteZMod3Braiding_witness.2.2.1 codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 I =
      Quiver.Star.mk (codiscretePath2 codiscreteZMod3Braiding a b (b - a + c)) := by
  intro I
  let _ := isWeakRC_ybmStar codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  let xs : Fin 2 → Quiver.Star (Codiscrete.mk a) :=
    ![⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨c⟩, codiscreteArrow a c⟩]
  have hxs : Function.Injective xs := by
    intro i j hij
    have hval := congrArg (fun s : Quiver.Star (Codiscrete.mk a) ↦ s.1.as) hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hval hbc
    · exact absurd hval.symm hbc
    · rfl
  have himg : ∀ z : Quiver.Star (Codiscrete.mk a), z ∈ I ↔ z ∈ Set.range xs := by
    intro z
    simp only [I, Finset.mem_insert, Finset.mem_singleton, Set.mem_range]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hdel := (ybmDelta_eq_of_injective codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 hxs himg
    (deltaPath_zmod3_pair a b c)).2
  rw [hdel]
  refine congrArg Quiver.Star.mk ?_
  rw [structCat_qmap_comp, codiscretePath2_def, codiscretePath1_def, codiscretePath1_def]
  rfl

private lemma ybmGarsideFamily_of_star_eq_zmod3 {X Y Z : StructCat codiscreteZMod3Braiding}
    {f : X ⟶ Y} {g : X ⟶ Z} (h : Quiver.Star.mk f = Quiver.Star.mk g)
    (hg : ybmGarsideFamily codiscreteZMod3Braiding g) :
    ybmGarsideFamily codiscreteZMod3Braiding f := by
  obtain ⟨rfl, hf⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hf
  exact hg

private lemma zmod3_leftDiv_of_subset {a : Codiscrete (ZMod 3)}
    (I : Finset (Quiver.Star a)) :
    LeftDiv (ybmDelta codiscreteZMod3Braiding_witness.2.2.1 codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1 I).2 (zmod3Delta a).2 := by
  classical
  let _ := codiscreteStarFintype a
  have hI := isFinsetRightLcm_ybmDelta codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 I
  have hU := isFinsetRightLcm_ybmDelta codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
    (@Finset.univ (Quiver.Star a) (codiscreteStarFintype a))
  rw [zmod3Delta_def]
  refine hI.2 _ fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
  exact hU.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))

/-- Exact enumeration of the Garside family `E = ybmGarsideFamily codiscreteZMod3Braiding` from
Example `ex:Z3`: a morphism `f` out of `X` (with vertex `a = X.as.as`) belongs to `E` if and only
if it is `𝟙 a`, `[[a, a]]`, `[[a, b]]`, `[[a, a, b]]`, `[[a, b, a]]`, or `[[a, a, b, a]]` for some
`b ≠ a`. -/
theorem ybmGarsideFamily_zmod3_iff {X Y : StructCat codiscreteZMod3Braiding} (f : X ⟶ Y) :
    ybmGarsideFamily codiscreteZMod3Braiding f ↔
      let a : ZMod 3 := X.as.as
      Quiver.Star.mk f = Quiver.Star.mk (𝟙 X) ∨
      Quiver.Star.mk f = Quiver.Star.mk (codiscretePath1 codiscreteZMod3Braiding a a) ∨
      (∃ b : ZMod 3, a ≠ b ∧
        Quiver.Star.mk f = Quiver.Star.mk (codiscretePath1 codiscreteZMod3Braiding a b)) ∨
      (∃ b : ZMod 3, a ≠ b ∧
        Quiver.Star.mk f = Quiver.Star.mk (codiscretePath2 codiscreteZMod3Braiding a a b)) ∨
      (∃ b : ZMod 3, a ≠ b ∧
        Quiver.Star.mk f = Quiver.Star.mk (codiscretePath2 codiscreteZMod3Braiding a b a)) ∨
      (∃ b : ZMod 3, a ≠ b ∧
        Quiver.Star.mk f = Quiver.Star.mk (codiscretePath3 codiscreteZMod3Braiding a a b a)) := by
  let a : ZMod 3 := X.as.as
  have hXeq : X = (StructCat.of codiscreteZMod3Braiding).obj (Codiscrete.mk a) := rfl
  change ybmGarsideFamily codiscreteZMod3Braiding f ↔
    Quiver.Star.mk f = Quiver.Star.mk (𝟙 X) ∨
    Quiver.Star.mk f = Quiver.Star.mk (codiscretePath1 codiscreteZMod3Braiding a a) ∨
    (∃ b : ZMod 3, a ≠ b ∧
      Quiver.Star.mk f = Quiver.Star.mk (codiscretePath1 codiscreteZMod3Braiding a b)) ∨
    (∃ b : ZMod 3, a ≠ b ∧
      Quiver.Star.mk f = Quiver.Star.mk (codiscretePath2 codiscreteZMod3Braiding a a b)) ∨
    (∃ b : ZMod 3, a ≠ b ∧
      Quiver.Star.mk f = Quiver.Star.mk (codiscretePath2 codiscreteZMod3Braiding a b a)) ∨
    (∃ b : ZMod 3, a ≠ b ∧
      Quiver.Star.mk f = Quiver.Star.mk (codiscretePath3 codiscreteZMod3Braiding a a b a))
  rw [ybmGarsideFamily_iff_exists_finset codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 f]
  change (∃ I : Finset (Quiver.Star (Codiscrete.mk a)),
      Quiver.Star.mk f = ybmDelta codiscreteZMod3Braiding_witness.2.2.1
        codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 I) ↔ _
  constructor
  · rintro ⟨I, hI⟩
    let sa : Quiver.Star (Codiscrete.mk a) := ⟨⟨a⟩, codiscreteArrow a a⟩
    let sb : Quiver.Star (Codiscrete.mk a) := ⟨⟨a + 1⟩, codiscreteArrow a (a + 1)⟩
    let sc : Quiver.Star (Codiscrete.mk a) := ⟨⟨a + 2⟩, codiscreteArrow a (a + 2)⟩
    have hab : a ≠ a + 1 := zmod3_ne_add_one a
    have hbc : a + 1 ≠ a + 2 := zmod3_add_one_ne_add_two a
    have hac : a ≠ a + 2 := zmod3_ne_add_two a
    have hall : ∀ z : Quiver.Star (Codiscrete.mk a), z = sa ∨ z = sb ∨ z = sc := by
      rintro ⟨⟨w⟩, ⟨⟩⟩
      rcases zmod3_three_cases a w with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    by_cases ha : sa ∈ I <;> by_cases hb : sb ∈ I <;> by_cases hc : sc ∈ I
    · have hIeq : I = @Finset.univ (Quiver.Star (Codiscrete.mk a)) (codiscreteStarFintype ⟨a⟩) := by
        ext z; simp only [Finset.mem_univ, iff_true]
        rcases hall z with rfl | rfl | rfl <;> assumption
      rw [hIeq, ← zmod3Delta_def, ← star_mk_zmod3DeltaLoop,
        (zmod3DeltaLoop_eq_paths hab hbc hac).2.1] at hI
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a + 1, hab, hI⟩))))
    · have hIeq : I = {sa, sb} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        rcases hall z with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hz hc
      rw [hIeq] at hI
      have hpair := ybmDelta_zmod3_pair (a := a) hab
      rw [sub_self, zero_add] at hpair
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a + 1, hab, hI.trans hpair⟩)))
    · have hIeq : I = {sa, sc} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        rcases hall z with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hz hb
        · exact Or.inr rfl
      rw [hIeq] at hI
      have hpair := ybmDelta_zmod3_pair (a := a) hac
      rw [sub_self, zero_add] at hpair
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a + 2, hac, hI.trans hpair⟩)))
    · have hIeq : I = {sa} := by
        ext z; simp only [Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact ha⟩
        rcases hall z with rfl | rfl | rfl
        · rfl
        · exact absurd hz hb
        · exact absurd hz hc
      rw [hIeq, ybmDelta_singleton] at hI
      exact Or.inr (Or.inl hI)
    · have hIeq : I = {sb, sc} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        rcases hall z with rfl | rfl | rfl
        · exact absurd hz ha
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [hIeq] at hI
      have hpair := ybmDelta_zmod3_pair (a := a) hbc
      rw [zmod3_sub_add_eq_of_distinct a (a + 1) (a + 2) hab hbc hac] at hpair
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a + 1, hab, hI.trans hpair⟩))))
    · have hIeq : I = {sb} := by
        ext z; simp only [Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact hb⟩
        rcases hall z with rfl | rfl | rfl
        · exact absurd hz ha
        · rfl
        · exact absurd hz hc
      rw [hIeq, ybmDelta_singleton] at hI
      exact Or.inr (Or.inr (Or.inl ⟨a + 1, hab, hI⟩))
    · have hIeq : I = {sc} := by
        ext z; simp only [Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact hc⟩
        rcases hall z with rfl | rfl | rfl
        · exact absurd hz ha
        · exact absurd hz hb
        · rfl
      rw [hIeq, ybmDelta_singleton] at hI
      exact Or.inr (Or.inr (Or.inl ⟨a + 2, hac, hI⟩))
    · have hIeq : I = ∅ := by
        ext z; simp only [Finset.notMem_empty, iff_false]
        intro hz
        rcases hall z with rfl | rfl | rfl <;> contradiction
      rw [hIeq, ybmDelta_empty] at hI
      exact Or.inl hI
  · rintro (h | h | ⟨b, hab, h⟩ | ⟨b, hab, h⟩ | ⟨b, hab, h⟩ | ⟨b, hab, h⟩)
    · exact ⟨∅, h.trans (ybmDelta_empty codiscreteZMod3Braiding_witness.2.2.1
        codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 ⟨a⟩).symm⟩
    · refine ⟨{⟨⟨a⟩, codiscreteArrow a a⟩}, ?_⟩
      have hs := (ybmDelta_singleton codiscreteZMod3Braiding_witness.2.2.1
        codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
        (codiscreteArrow a a)).symm
      exact h.trans hs
    · refine ⟨{⟨⟨b⟩, codiscreteArrow a b⟩}, ?_⟩
      have hs := (ybmDelta_singleton codiscreteZMod3Braiding_witness.2.2.1
        codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
        (codiscreteArrow a b)).symm
      exact h.trans hs
    · refine ⟨{⟨⟨a⟩, codiscreteArrow a a⟩, ⟨⟨b⟩, codiscreteArrow a b⟩}, ?_⟩
      have hpair := ybmDelta_zmod3_pair (a := a) hab
      rw [sub_self, zero_add] at hpair
      exact h.trans hpair.symm
    · let c : ZMod 3 := 2 * a - b
      have hbc : b ≠ c := by
        intro h'
        have hne : 2 * a - b ≠ b := (zmod3_two_mul_sub_ne_iff a b).mpr hab
        exact hne h'.symm
      have hac : a ≠ c := zmod3_distinct_of_ne_pair_aux a b hab
      refine ⟨{⟨⟨b⟩, codiscreteArrow a b⟩, ⟨⟨c⟩, codiscreteArrow a c⟩}, ?_⟩
      have hpair := ybmDelta_zmod3_pair (a := a) hbc
      rw [zmod3_sub_add_eq_of_distinct a b c hab hbc hac] at hpair
      exact h.trans hpair.symm
    · let c : ZMod 3 := 2 * a - b
      have hbc : b ≠ c := by
        intro h'
        have hne : 2 * a - b ≠ b := (zmod3_two_mul_sub_ne_iff a b).mpr hab
        exact hne h'.symm
      have hac : a ≠ c := zmod3_distinct_of_ne_pair_aux a b hab
      refine ⟨@Finset.univ (Quiver.Star (Codiscrete.mk a)) (codiscreteStarFintype ⟨a⟩), ?_⟩
      rw [← zmod3Delta_def, ← star_mk_zmod3DeltaLoop,
        (zmod3DeltaLoop_eq_paths hab hbc hac).2.1]
      exact h

private lemma zmod3_path_eq_of_length_one {a b : ZMod 3}
    (p : Quiver.Path (Codiscrete.mk a) (Codiscrete.mk b)) (hp : p.length = 1) :
    (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
        (p : (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩ ⟶
          (Paths.of (Codiscrete (ZMod 3))).obj ⟨b⟩) =
      codiscretePath1 codiscreteZMod3Braiding a b := by
  cases p with
  | nil => simp at hp
  | cons p₁ e =>
    cases p₁ with
    | nil =>
      change (StructCat.of codiscreteZMod3Braiding).map e =
        (StructCat.of codiscreteZMod3Braiding).map (codiscreteArrow a b)
      rfl
    | cons _ _ => simp at hp

private lemma zmod3_path_eq_of_length_two {a c : ZMod 3}
    (p : Quiver.Path (Codiscrete.mk a) (Codiscrete.mk c)) (hp : p.length = 2) :
    ∃ b : ZMod 3,
      (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
          (p : (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩ ⟶
            (Paths.of (Codiscrete (ZMod 3))).obj ⟨c⟩) =
        codiscretePath2 codiscreteZMod3Braiding a b c := by
  cases p with
  | nil => simp at hp
  | cons p₁ e₂ =>
    cases p₁ with
    | nil => simp at hp
    | cons p₀ e₁ =>
      cases p₀ with
      | nil =>
        rename_i mid
        rcases mid with ⟨b⟩
        refine ⟨b, ?_⟩
        rw [← Quiver.Path.comp_toPath_eq_cons, structCat_qmap_comp, codiscretePath2_def,
          codiscretePath1_def, codiscretePath1_def]
        rfl
      | cons _ _ => simp at hp

private lemma zmod3_structCatLength_qmap_aux {a : ZMod 3} {B : Codiscrete (ZMod 3)}
    (p : Quiver.Path (Codiscrete.mk a) B) :
    structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1
      ((CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
        (p : (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩ ⟶ (Paths.of (Codiscrete (ZMod 3))).obj B)) =
      p.length := by
  induction p with
  | nil =>
    exact structCatLength_id codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1 _
  | cons p e ih =>
    rw [← Quiver.Path.comp_toPath_eq_cons, structCat_qmap_comp, structCatLength_comp, ih,
      Quiver.Path.length_comp, Quiver.Path.length_toPath]
    exact congrArg (p.length + ·)
      (structCatLength_of_map codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 e)

private lemma zmod3_structCatLength_qmap {a b : ZMod 3}
    (p : Quiver.Path (Codiscrete.mk a) (Codiscrete.mk b)) :
    structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1
      ((CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
        (p : (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩ ⟶
          (Paths.of (Codiscrete (ZMod 3))).obj ⟨b⟩)) = p.length :=
  zmod3_structCatLength_qmap_aux p

private lemma zmod3_ne_of_leftDiv_len2 {a b c : ZMod 3} (hbc : b ≠ c) (hba : b ≠ a) (hca : c ≠ a) :
    codiscretePath2 codiscreteZMod3Braiding a a a ≠
      codiscretePath2 codiscreteZMod3Braiding a b a ∧
    codiscretePath2 codiscreteZMod3Braiding b c a ≠
      codiscretePath2 codiscreteZMod3Braiding b b a := by
  let _ := hasNoNontrivialIso_structCat codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  let _ := isLeftCancellative_structCat codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  have hab : a ≠ b := hba.symm
  have h1 : codiscretePath2 codiscreteZMod3Braiding a a a ≠
      codiscretePath2 codiscreteZMod3Braiding a b a := by
    intro heq
    have hrc := zmod3_isRightCompl (a := a) hab
    rw [sub_self, zero_add] at hrc
    have hdiv1 : LeftDiv (codiscretePath1 codiscreteZMod3Braiding a a)
        (codiscretePath2 codiscreteZMod3Braiding a a a) := ⟨_, rfl⟩
    have hdiv2 : LeftDiv (codiscretePath1 codiscreteZMod3Braiding a b)
        (codiscretePath2 codiscreteZMod3Braiding a a a) := ⟨_, heq.symm⟩
    obtain ⟨k, hk⟩ := ((isRightCompl_iff _ _ _).mp hrc).2 _ ⟨hdiv1, hdiv2⟩
    have hlen : structCatLength codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 k = 0 := by
      have h0 := congrArg (structCatLength codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1) hk
      rw [structCatLength_comp, structCatLength_comp, structCatLength_codiscretePath1,
        structCatLength_codiscretePath1, structCatLength_codiscretePath2] at h0
      omega
    have hiso : IsIso k := (structCatLength_eq_zero_iff_isIso
      codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 k).mp hlen
    have hst := HasNoNontrivialIso.eq_id_of_isIso k hiso
    exact hba (congrArg (fun X : StructCat codiscreteZMod3Braiding ↦ X.as.as)
      (congrArg Sigma.fst hst).symm)
  have h2 : codiscretePath2 codiscreteZMod3Braiding b c a ≠
      codiscretePath2 codiscreteZMod3Braiding b b a := by
    intro heq
    have hrc := zmod3_isRightCompl (a := b) hbc
    rw [sub_self, zero_add] at hrc
    have hdiv1 : LeftDiv (codiscretePath1 codiscreteZMod3Braiding b b)
        (codiscretePath2 codiscreteZMod3Braiding b b a) := ⟨_, rfl⟩
    have hdiv2 : LeftDiv (codiscretePath1 codiscreteZMod3Braiding b c)
        (codiscretePath2 codiscreteZMod3Braiding b b a) := ⟨_, heq⟩
    obtain ⟨k, hk⟩ := ((isRightCompl_iff _ _ _).mp hrc).2 _ ⟨hdiv1, hdiv2⟩
    have hlen : structCatLength codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 k = 0 := by
      have h0 := congrArg (structCatLength codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1) hk
      rw [structCatLength_comp, structCatLength_comp, structCatLength_codiscretePath1,
        structCatLength_codiscretePath1, structCatLength_codiscretePath2] at h0
      omega
    have hiso : IsIso k := (structCatLength_eq_zero_iff_isIso
      codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1 k).mp hlen
    have hst := HasNoNontrivialIso.eq_id_of_isIso k hiso
    exact hca (congrArg (fun X : StructCat codiscreteZMod3Braiding ↦ X.as.as)
      (congrArg Sigma.fst hst).symm)
  exact ⟨h1, h2⟩

private lemma ybmGarsideFamily_zmod3_of_leftDiv_delta {a v : ZMod 3}
    (f : (StructCat.of codiscreteZMod3Braiding).obj ⟨a⟩ ⟶
      (StructCat.of codiscreteZMod3Braiding).obj ⟨v⟩)
    (hdiv : LeftDiv f (zmod3DeltaLoop ⟨a⟩)) :
    ybmGarsideFamily codiscreteZMod3Braiding f := by
  let _ := hasNoNontrivialIso_structCat codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  let _ := isLeftCancellative_structCat codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  rcases hdiv with ⟨g, hfg⟩
  have hlen_delta : structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1 (zmod3DeltaLoop ⟨a⟩) = 3 := by
    rw [(zmod3DeltaLoop_eq_paths (zmod3_ne_add_one a) (zmod3_add_one_ne_add_two a)
      (zmod3_ne_add_two a)).1, structCatLength_codiscretePath3]
  have hcomp := structCatLength_comp codiscreteZMod3Braiding_witness.2.1
    codiscreteZMod3Braiding_witness.2.2.2.1 f g
  have hsum : structCatLength codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 f +
      structCatLength codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 g = 3 :=
    (hcomp.symm.trans (congrArg (structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1) hfg)).trans hlen_delta
  obtain ⟨pf, hpf_eq⟩ :=
    (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map_surjective
      (f : (StructCat.of codiscreteZMod3Braiding).obj ⟨a⟩ ⟶
        (StructCat.of codiscreteZMod3Braiding).obj ⟨v⟩)
  obtain ⟨pg, hpg_eq⟩ :=
    (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map_surjective
      (g : (StructCat.of codiscreteZMod3Braiding).obj ⟨v⟩ ⟶
        (StructCat.of codiscreteZMod3Braiding).obj ⟨a⟩)
  have hpf_len : structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1 f = pf.length :=
    (congrArg (structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1) hpf_eq.symm).trans (zmod3_structCatLength_qmap pf)
  have hpg_len : structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1 g = pg.length :=
    (congrArg (structCatLength codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1) hpg_eq.symm).trans (zmod3_structCatLength_qmap pg)
  have hsum' : pf.length + pg.length = 3 := by
    rw [← hpf_len, ← hpg_len]; exact hsum
  have hpf_map : f = (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
      (pf : (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩ ⟶
        (Paths.of (Codiscrete (ZMod 3))).obj ⟨v⟩) := hpf_eq.symm
  have hpg_map : g = (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
      (pg : (Paths.of (Codiscrete (ZMod 3))).obj ⟨v⟩ ⟶
        (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩) := hpg_eq.symm
  have hfg_paths : (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
        (pf : (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩ ⟶
          (Paths.of (Codiscrete (ZMod 3))).obj ⟨v⟩) ≫
      (CategoryTheory.Quotient.functor (structRel codiscreteZMod3Braiding)).map
        (pg : (Paths.of (Codiscrete (ZMod 3))).obj ⟨v⟩ ⟶
          (Paths.of (Codiscrete (ZMod 3))).obj ⟨a⟩) = zmod3DeltaLoop ⟨a⟩ := by
    rw [← hpf_map, ← hpg_map]; exact hfg
  have hcases : pf.length = 0 ∨ pf.length = 1 ∨ pf.length = 2 ∨ pf.length = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hiso : IsIso f :=
      (structCatLength_eq_zero_iff_isIso codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 f).mp (hpf_len.trans h0)
    exact (ybmGarsideFamily_zmod3_iff f).mpr (Or.inl (HasNoNontrivialIso.eq_id_of_isIso _ hiso))
  · have hpf1 := hpf_map.trans (zmod3_path_eq_of_length_one pf h1)
    by_cases hav : a = v
    · subst v
      exact ybmGarsideFamily_of_star_eq_zmod3 (congrArg Quiver.Star.mk hpf1)
        ((ybmGarsideFamily_zmod3_iff (codiscretePath1 codiscreteZMod3Braiding a a)).mpr
          (Or.inr (Or.inl rfl)))
    · exact ybmGarsideFamily_of_star_eq_zmod3 (congrArg Quiver.Star.mk hpf1)
        ((ybmGarsideFamily_zmod3_iff (codiscretePath1 codiscreteZMod3Braiding a v)).mpr
          (Or.inr (Or.inr (Or.inl ⟨v, hav, rfl⟩))))
  · obtain ⟨u, hpf⟩ := zmod3_path_eq_of_length_two pf h2
    have hpg1 : pg.length = 1 := by omega
    have hpg := zmod3_path_eq_of_length_one pg hpg1
    have hf_eq : f = codiscretePath2 codiscreteZMod3Braiding a u v := hpf_map.trans hpf
    have hfg2 : codiscretePath2 codiscreteZMod3Braiding a u v ≫
        codiscretePath1 codiscreteZMod3Braiding v a = zmod3DeltaLoop ⟨a⟩ := by
      rw [← hpf, ← hpg]; exact hfg_paths
    by_cases hau : a = u
    · subst u
      by_cases hav : a = v
      · subst v
        exfalso
        have hab : a ≠ a + 1 := zmod3_ne_add_one a
        have hbc : a + 1 ≠ a + 2 := zmod3_add_one_ne_add_two a
        have hac : a ≠ a + 2 := zmod3_ne_add_two a
        rw [(zmod3DeltaLoop_eq_paths hab hbc hac).2.1, codiscretePath3_def,
          codiscretePath2_def, Category.assoc] at hfg2
        have hcancel := IsLeftCancellative.cancel_left
          (codiscretePath1 codiscreteZMod3Braiding a a) hfg2
        exact (zmod3_ne_of_leftDiv_len2 hbc hab.symm hac.symm).1 hcancel
      · exact ybmGarsideFamily_of_star_eq_zmod3 (congrArg Quiver.Star.mk hf_eq)
          ((ybmGarsideFamily_zmod3_iff (codiscretePath2 codiscreteZMod3Braiding a a v)).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, hav, rfl⟩)))))
    · by_cases hav : a = v
      · subst v
        exact ybmGarsideFamily_of_star_eq_zmod3 (congrArg Quiver.Star.mk hf_eq)
          ((ybmGarsideFamily_zmod3_iff (codiscretePath2 codiscreteZMod3Braiding a u a)).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hau, rfl⟩))))))
      · by_cases huv : u = v
        · subst v
          exact ybmGarsideFamily_of_star_eq_zmod3
            (congrArg Quiver.Star.mk (hf_eq.trans (zmod3_structCat_rel_abb a u)))
            ((ybmGarsideFamily_zmod3_iff (codiscretePath2 codiscreteZMod3Braiding a a u)).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hau, rfl⟩)))))
        · exfalso
          rw [(zmod3DeltaLoop_eq_paths hau huv hav).1, codiscretePath3_def,
            codiscretePath2_def, Category.assoc] at hfg2
          have hcancel := IsLeftCancellative.cancel_left
            (codiscretePath1 codiscreteZMod3Braiding a u) hfg2
          exact (zmod3_ne_of_leftDiv_len2 huv (Ne.symm hau) (Ne.symm hav)).2 hcancel
  · have hpg0 : pg.length = 0 := by omega
    have hiso : IsIso g :=
      (structCatLength_eq_zero_iff_isIso codiscreteZMod3Braiding_witness.2.1
        codiscreteZMod3Braiding_witness.2.2.2.1 g).mp (hpg_len.trans hpg0)
    have hst := HasNoNontrivialIso.eq_id_of_isIso _ hiso
    have hva : v = a := congrArg (fun Z : StructCat codiscreteZMod3Braiding ↦ Z.as.as)
      (congrArg Sigma.fst hst).symm
    subst v
    have hg_id : g = 𝟙 ((StructCat.of codiscreteZMod3Braiding).obj ⟨a⟩) :=
      eq_of_heq (Sigma.mk.inj hst).2
    rw [hg_id, Category.comp_id] at hfg
    have hab : a ≠ a + 1 := zmod3_ne_add_one a
    have hbc : a + 1 ≠ a + 2 := zmod3_add_one_ne_add_two a
    have hac : a ≠ a + 2 := zmod3_ne_add_two a
    have hf3 := hfg.trans (zmod3DeltaLoop_eq_paths hab hbc hac).2.1
    exact ybmGarsideFamily_of_star_eq_zmod3 (congrArg Quiver.Star.mk hf3)
      ((ybmGarsideFamily_zmod3_iff (codiscretePath3 codiscreteZMod3Braiding a a (a + 1) a)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a + 1, hab, rfl⟩))))))

/-- Identification of the Garside family `ybmGarsideFamily codiscreteZMod3Braiding` with the union
of the left-divisors `Div_L(Δ_a)` over all vertices `a : ZMod 3`. -/
theorem ybmGarsideFamily_zmod3_iff_leftDiv_delta {X Y : StructCat codiscreteZMod3Braiding}
    (f : X ⟶ Y) :
    ybmGarsideFamily codiscreteZMod3Braiding f ↔ LeftDiv f (zmod3DeltaLoop X.as) := by
  let _ := hasNoNontrivialIso_structCat codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  let _ := isLeftCancellative_structCat codiscreteZMod3Braiding_witness.2.2.1
    codiscreteZMod3Braiding_witness.2.1 codiscreteZMod3Braiding_witness.2.2.2.1
  constructor
  · intro hf
    obtain ⟨I, hI⟩ := (ybmGarsideFamily_iff_exists_finset
      codiscreteZMod3Braiding_witness.2.2.1 codiscreteZMod3Braiding_witness.2.1
      codiscreteZMod3Braiding_witness.2.2.2.1 f).mp hf
    have hdiv := zmod3_leftDiv_of_subset I
    have hcast : ∀ {Z₁ Z₂ W₁ W₂ : StructCat codiscreteZMod3Braiding}
        {u₁ : X ⟶ Z₁} {u₂ : X ⟶ Z₂} {v₁ : X ⟶ W₁} {v₂ : X ⟶ W₂},
        Quiver.Star.mk u₁ = Quiver.Star.mk u₂ → Quiver.Star.mk v₁ = Quiver.Star.mk v₂ →
        LeftDiv u₂ v₂ → LeftDiv u₁ v₁ := by
      rintro _ _ _ _ _ _ _ _ hu hv h
      obtain ⟨rfl, hu'⟩ := Sigma.mk.inj hu; obtain rfl := eq_of_heq hu'
      obtain ⟨rfl, hv'⟩ := Sigma.mk.inj hv; obtain rfl := eq_of_heq hv'
      exact h
    exact hcast hI (star_mk_zmod3DeltaLoop X.as) hdiv
  · exact ybmGarsideFamily_zmod3_of_leftDiv_delta f

end ExampleZMod3

/-! ### 3. Example `A = (ℤ/2ℤ)^n` -/

section ExampleZMod2Vec

/-- Componentwise Kronecker delta vector `δ_{a, b}` in `Fin n → ZMod 2`. -/
def kroneckerVec {n : ℕ} (a b : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if a i = b i then 1 else 0

theorem kroneckerVec_def {n : ℕ} (a b : Fin n → ZMod 2) :
    kroneckerVec a b = fun i ↦ if a i = b i then 1 else 0 := by rfl

@[simp, grind =] theorem kroneckerVec_apply {n : ℕ} (a b : Fin n → ZMod 2) (i : Fin n) :
    kroneckerVec a b i = if a i = b i then 1 else 0 := by rfl

/-- The all-ones vector `𝟏 = (1, …, 1)` in `Fin n → ZMod 2`. -/
def onesVec (n : ℕ) : Fin n → ZMod 2 := fun _ ↦ 1

theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

private lemma zmod2_sub_add_eq_kronecker :
    ∀ x y z : ZMod 2, x - y + z = y + 1 + if x = z then 1 else 0 := by decide

/-- Heap-operation identity on `(ℤ/2ℤ)^n`: `a - b + c = b + 𝟏 + δ_{a, c}`. -/
theorem zmod2Vec_sub_add_eq {n : ℕ} (a b c : Fin n → ZMod 2) :
    a - b + c = b + onesVec n + kroneckerVec a c := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, onesVec_apply, kroneckerVec_apply]
  exact zmod2_sub_add_eq_kronecker (a i) (b i) (c i)

/-- Middle-vertex formula for `abelianGroupPHBraiding (Fin n → ZMod 2)`. -/
theorem zmod2VecBraiding_midVertex {n : ℕ} (a b c : Fin n → ZMod 2)
    (x : Codiscrete.mk a ⟶ Codiscrete.mk b) (y : Codiscrete.mk b ⟶ Codiscrete.mk c) :
    midVertex (abelianGroupPHBraiding (Fin n → ZMod 2)) x y =
      Codiscrete.mk (b + onesVec n + kroneckerVec a c) := by
  rw [abelianGroupPHBraiding_midVertex, zmod2Vec_sub_add_eq]

/-- Explicit action of `abelianGroupPHBraiding (Fin n → ZMod 2)` on `[a, b, c]`:
`σ([a, b, c]) = [a, b + 𝟏 + δ_{a, c}, c]`. -/
theorem zmod2VecBraiding_apply {n : ℕ} (a b c : Fin n → ZMod 2) :
    abelianGroupPHBraiding (Fin n → ZMod 2) ⟨⟨b⟩, codiscreteArrow a b, codiscreteArrow b c⟩ =
      ⟨⟨b + onesVec n + kroneckerVec a c⟩,
        codiscreteArrow a (b + onesVec n + kroneckerVec a c),
        codiscreteArrow (b + onesVec n + kroneckerVec a c) c⟩ := by
  rw [abelianGroupPHBraiding_apply, zmod2Vec_sub_add_eq]

/-- Defining relation `[[a, b, c]] = [[a, b + 𝟏 + δ_{a, c}, c]]` in
`StructCat (abelianGroupPHBraiding (Fin n → ZMod 2))`. -/
theorem zmod2Vec_structCat_rel {n : ℕ} (a b c : Fin n → ZMod 2) :
    codiscretePath2 (abelianGroupPHBraiding (Fin n → ZMod 2)) a b c =
      codiscretePath2 (abelianGroupPHBraiding (Fin n → ZMod 2))
        a (b + onesVec n + kroneckerVec a c) c := by
  rw [← zmod2Vec_sub_add_eq]
  exact abelianGroupPH_structCat_rel (Fin n → ZMod 2) a b c

/-- Defining relation `[[a, b, c]] = [[a, b + 𝟏 + δ_{a, c}, c]]` in
`StructGroupoid (abelianGroupPHBraiding (Fin n → ZMod 2))`. -/
theorem zmod2Vec_structGroupoid_rel {n : ℕ} (a b c : Fin n → ZMod 2) :
    codiscreteGpdPath2 (abelianGroupPHBraiding (Fin n → ZMod 2)) a b c =
      codiscreteGpdPath2 (abelianGroupPHBraiding (Fin n → ZMod 2))
        a (b + onesVec n + kroneckerVec a c) c := by
  rw [← zmod2Vec_sub_add_eq]
  exact abelianGroupPH_structGroupoid_rel (Fin n → ZMod 2) a b c

/-- Explicit star operation on `(ℤ/2ℤ)^n`: `[a, b] ⋆ [a, c] = [b, a + 𝟏 + δ_{b, c}]`. -/
theorem ybmStarTotal_zmod2Vec {n : ℕ} (a b c : Fin n → ZMod 2)
    (x : Codiscrete.mk a ⟶ Codiscrete.mk b) (y : Codiscrete.mk a ⟶ Codiscrete.mk c) :
    ybmStarTotal (abelianGroupPHBraiding_isNondegenerate (Fin n → ZMod 2)).1 x y =
      ⟨Codiscrete.mk (a + onesVec n + kroneckerVec b c),
        codiscreteArrow b (a + onesVec n + kroneckerVec b c)⟩ := by
  rw [ybmStarTotal_abelianGroupPH, zmod2Vec_sub_add_eq]

/-- Categorical complementation `[[a, b]] ⋆ [[a, c]] = [[b, a + 𝟏 + δ_{b, c}]]` for `b ≠ c` in
`StructCat (abelianGroupPHBraiding (Fin n → ZMod 2))`. -/
theorem zmod2Vec_isRightCompl {n : ℕ} {a b c : Fin n → ZMod 2} (hbc : b ≠ c) :
    IsRightCompl (codiscretePath1 (abelianGroupPHBraiding (Fin n → ZMod 2)) a b)
      (codiscretePath1 (abelianGroupPHBraiding (Fin n → ZMod 2)) a c)
      (codiscretePath1 (abelianGroupPHBraiding (Fin n → ZMod 2)) b
        (a + onesVec n + kroneckerVec b c)) := by
  rw [← zmod2Vec_sub_add_eq]
  exact abelianGroupPH_isRightCompl (Fin n → ZMod 2) hbc

/-- Vertex cardinality `|(ℤ/2ℤ)^n| = 2 ^ n`. -/
theorem card_zmod2Vec (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

/-- Bounded length of the minimal Garside family for `(ℤ/2ℤ)^n`: every element has length at most
`2 ^ n`. -/
theorem structCatLength_le_two_pow_of_mem_ybmGarsideFamily_zmod2Vec (n : ℕ)
    {X Y : StructCat (abelianGroupPHBraiding (Fin n → ZMod 2))} {f : X ⟶ Y}
    (hf : ybmGarsideFamily (abelianGroupPHBraiding (Fin n → ZMod 2)) f) :
    structCatLength (abelianGroupPHBraiding_isInvolutive (Fin n → ZMod 2))
      (abelianGroupPHBraiding_isNondegenerate (Fin n → ZMod 2)).1 f ≤ 2 ^ n := by
  simpa [card_zmod2Vec n] using
    structCatLength_le_card_of_mem_ybmGarsideFamily (Fin n → ZMod 2) hf

/-- Proper inclusion `E ≠ ⊤` for `(ℤ/2ℤ)^n`. -/
theorem ybmGarsideFamily_zmod2Vec_ne_top (n : ℕ) :
    ybmGarsideFamily (abelianGroupPHBraiding (Fin n → ZMod 2)) ≠ ⊤ :=
  ybmGarsideFamily_abelianGroupPH_ne_top (Fin n → ZMod 2)

end ExampleZMod2Vec

end Papers.arxiv_2503_10327
