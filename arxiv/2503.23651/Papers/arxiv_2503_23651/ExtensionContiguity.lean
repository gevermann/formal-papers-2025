module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville, P.
   Christopher Staecker, "The Face Group of a Simplicial Complex", arXiv:2503.23651,
   https://arxiv.org/abs/2503.23651v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gregory Lupton, Nicholas A. Scoville,
and P. Christopher Staecker, "The Face Group of a Simplicial Complex",
arXiv:2503.23651 (v2, 2025-05-21), https://arxiv.org/abs/2503.23651v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2503_23651/README.md.
-/

public import Papers.arxiv_2503_23651.ContiguityPatching

/-!
# Trivial Extension and Extension-Contiguity Equivalence of Face Spheres

This module completes the formalization of Section 3 of Lupton, Scoville, and Staecker
(`arXiv:2503.23651v2`) under standard Lean axioms (re-exporting
`Papers.arxiv_2503_23651.ContiguityPatching`): interval-shrinking maps `α_i`, `α_I`, and
`α_i^r`, row/column extensions and trivial extensions of face spheres, contiguity equivalence of
arbitrary shrinking sequences and different row/column doublings, and the extension-contiguity
equivalence relation `f ≈ g` across face spheres of all rectangular sizes.

## Main declarations

- `Papers.arxiv_2503_23651.intervalShrink`, `Papers.arxiv_2503_23651.IntervalShrinkSeq`,
  `Papers.arxiv_2503_23651.intervalShrinkIter`, `Papers.arxiv_2503_23651.rectProdMap`:
  elementary (`α_i`), composite (`α_I`), and iterated (`α_i^r`) interval-shrinking maps and their
  rectangular products.
- `Papers.arxiv_2503_23651.FaceSphere.compShrinkSeq`,
  `Papers.arxiv_2503_23651.FaceSphere.extend`,
  `Papers.arxiv_2503_23651.FaceSphere.trivialExt`,
  `Papers.arxiv_2503_23651.FaceSphere.trivialExt_apply`:
  row/column extensions and trivial extensions of face spheres and their piecewise evaluation.
- `Papers.arxiv_2503_23651.areContiguousPair_intervalShrink_succ`,
  `Papers.arxiv_2503_23651.sameContiguityClassPair_intervalShrink`,
  `Papers.arxiv_2503_23651.sameContiguityClassPair_prodMap_intervalShrinkSeq`,
  `Papers.arxiv_2503_23651.sameContiguityClass_comp_intervalShrinkIter`,
  `Papers.arxiv_2503_23651.FaceSphere.contiguityEquiv_extend`:
  contiguity equivalence of shrinking sequences and of different row/column doublings.
- `Papers.arxiv_2503_23651.SigmaFaceSphere`, `Papers.arxiv_2503_23651.ExtContiguityEquiv`,
  `Papers.arxiv_2503_23651.extContiguityEquiv_iff_exists_max`,
  `Papers.arxiv_2503_23651.extContiguityEquiv_equivalence`,
  `Papers.arxiv_2503_23651.faceSphereSetoid`:
  extension-contiguity equivalence `f ≈ g` across all rectangle sizes and its setoid structure.

## Source correspondence

- `\label{def: extensions}` (`main.tex`, lines 437–468):
  `intervalShrink`, `IntervalShrinkSeq`, `intervalShrinkIter`, `FaceSphere.extend`,
  `FaceSphere.trivialExt`, `FaceSphere.trivialExt_apply`.
- `\label{prop: contiguity results2}`, `\label{cor: different doublings}`
  (`main.tex`, lines 471–521):
  `areContiguousPair_intervalShrink_succ`, `sameContiguityClassPair_intervalShrink`,
  `sameContiguityClassPair_prodMap_intervalShrinkSeq`,
  `sameContiguityClass_comp_intervalShrinkIter`, `FaceSphere.contiguityEquiv_extend`.
- `\label{thm: extn-cont equiv}` (`main.tex`, lines 525–563):
  `SigmaFaceSphere`, `ExtContiguityEquiv`, `extContiguityEquiv_iff_exists_max`,
  `extContiguityEquiv_equivalence`, `faceSphereSetoid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

private theorem mapsSubcomplex_prodBoundary {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {K₁ L₁ : PreAbstractSimplicialComplex α} {K₂ L₂ : PreAbstractSimplicialComplex β}
    {P₁ Q₁ : PreAbstractSimplicialComplex γ} {P₂ Q₂ : PreAbstractSimplicialComplex δ}
    {f : SimplicialMap K₁ P₁} {g : SimplicialMap K₂ P₂}
    (hf : f.MapsSubcomplex L₁ Q₁) (hg : g.MapsSubcomplex L₂ Q₂) :
    (SimplicialMap.prodMap f g).MapsSubcomplex
      (L₁.categoricalProd K₂ ⊔ K₁.categoricalProd L₂)
      (Q₁.categoricalProd P₂ ⊔ P₁.categoricalProd Q₂) := by
  rw [SimplicialMap.mapsSubcomplex_iff]
  intro σ hσ
  rcases hσ with hσ | hσ
  · left
    rw [PreAbstractSimplicialComplex.categoricalProd_def] at hσ ⊢
    exact ⟨by simpa [Finset.image_image, Function.comp_def] using hf.map_face hσ.1,
      by simpa [Finset.image_image, Function.comp_def] using g.map_face hσ.2⟩
  · right
    rw [PreAbstractSimplicialComplex.categoricalProd_def] at hσ ⊢
    exact ⟨by simpa [Finset.image_image, Function.comp_def] using f.map_face hσ.1,
      by simpa [Finset.image_image, Function.comp_def] using hg.map_face hσ.2⟩

private theorem areContiguousPair_prodBoundary {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {K₁ L₁ : PreAbstractSimplicialComplex α} {K₂ L₂ : PreAbstractSimplicialComplex β}
    {P₁ Q₁ : PreAbstractSimplicialComplex γ} {P₂ Q₂ : PreAbstractSimplicialComplex δ}
    {f₁ f₂ : SimplicialMap K₁ P₁} {g₁ g₂ : SimplicialMap K₂ P₂}
    (hf : AreContiguousPair L₁ Q₁ f₁ f₂) (hg : AreContiguousPair L₂ Q₂ g₁ g₂) :
    AreContiguousPair
      (L₁.categoricalProd K₂ ⊔ K₁.categoricalProd L₂)
      (Q₁.categoricalProd P₂ ⊔ P₁.categoricalProd Q₂)
      (SimplicialMap.prodMap f₁ g₁) (SimplicialMap.prodMap f₂ g₂) := by
  refine ⟨mapsSubcomplex_prodBoundary hf.1 hg.1, mapsSubcomplex_prodBoundary hf.2.1 hg.2.1,
    areContiguous_prodMap hf.2.2.1 hg.2.2.1, fun σ hσ ↦ ?_⟩
  rcases hσ with hσ | hσ
  · left
    rw [PreAbstractSimplicialComplex.categoricalProd_def] at hσ ⊢
    exact ⟨by simpa [Finset.image_union, Finset.image_image, Function.comp_def] using
        hf.2.2.2 hσ.1,
      by simpa [Finset.image_union, Finset.image_image, Function.comp_def] using
        hg.2.2.1 hσ.2⟩
  · right
    rw [PreAbstractSimplicialComplex.categoricalProd_def] at hσ ⊢
    exact ⟨by simpa [Finset.image_union, Finset.image_image, Function.comp_def] using
        hf.2.2.1 hσ.1,
      by simpa [Finset.image_union, Finset.image_image, Function.comp_def] using
        hg.2.2.2 hσ.2⟩

private theorem sameContiguityClassPair_prodBoundary {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    {K₁ L₁ : PreAbstractSimplicialComplex α} {K₂ L₂ : PreAbstractSimplicialComplex β}
    {P₁ Q₁ : PreAbstractSimplicialComplex γ} {P₂ Q₂ : PreAbstractSimplicialComplex δ}
    {f₁ f₂ : SimplicialMap K₁ P₁} {g₁ g₂ : SimplicialMap K₂ P₂}
    (hf : SameContiguityClassPair L₁ Q₁ f₁ f₂) (hg : SameContiguityClassPair L₂ Q₂ g₁ g₂) :
    SameContiguityClassPair
      (L₁.categoricalProd K₂ ⊔ K₁.categoricalProd L₂)
      (Q₁.categoricalProd P₂ ⊔ P₁.categoricalProd Q₂)
      (SimplicialMap.prodMap f₁ g₁) (SimplicialMap.prodMap f₂ g₂) := by
  have h₁ := Relation.ReflTransGen.lift (fun f : SimplicialMap K₁ P₁ ↦ SimplicialMap.prodMap f g₁)
    (fun _ _ hab ↦ areContiguousPair_prodBoundary hab (.refl hg.mapsSubcomplex_left)) f₁ f₂ hf.2
  have h₂ := Relation.ReflTransGen.lift (fun g : SimplicialMap K₂ P₂ ↦ SimplicialMap.prodMap f₂ g)
    (fun _ _ hab ↦ areContiguousPair_prodBoundary (.refl hf.mapsSubcomplex_right) hab) g₁ g₂ hg.2
  exact ⟨mapsSubcomplex_prodBoundary hf.1 hg.1, h₁.trans h₂⟩

/-! ### 1. Interval-Shrinking Maps, Extensions, and Trivial Extensions -/

/-- The elementary interval-shrinking simplicial map `α_i : I_{m + 1} → I_m` sending `s ↦ s` for
`s ≤ i` and `s ↦ s - 1` for `s > i` (so precomposing a path with `α_i` repeats its `i`-th
vertex). -/
def intervalShrink (m : ℕ) (i : Fin (m + 1)) :
    SimplicialMap (intervalComplex (m + 1)) (intervalComplex m) where
  toFun s := ⟨if s.val ≤ i.val then s.val else s.val - 1, by
    have := s.isLt; have := i.isLt; split_ifs <;> omega⟩
  map_face' σ hσ := by
    obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hσ
    refine mem_intervalComplex.mpr ⟨hne.image _, fun x hx y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have h := hstep a ha b hb
    simp only; split_ifs <;> omega

@[simp, grind =] theorem val_intervalShrink_apply (m : ℕ) (i : Fin (m + 1)) (s : Fin (m + 2)) :
    (intervalShrink m i s : ℕ) = if s.val ≤ i.val then s.val else s.val - 1 := by rfl
@[simp] theorem intervalShrink_zero (m : ℕ) (i : Fin (m + 1)) : intervalShrink m i 0 = 0 :=
  Fin.ext (by simp)
@[simp] theorem intervalShrink_last (m : ℕ) (i : Fin (m + 1)) :
    intervalShrink m i (Fin.last (m + 1)) = Fin.last m :=
  Fin.ext (by have := i.isLt; simp; omega)

/-- Every interval-shrinking map `α_i : I_{m + 1} → I_m` maps `∂I_{m + 1}` into `∂I_m`. -/
theorem mapsSubcomplex_intervalBoundary_intervalShrink (m : ℕ) (i : Fin (m + 1)) :
    (intervalShrink m i).MapsSubcomplex (intervalBoundary (m + 1)) (intervalBoundary m) := by
  rw [SimplicialMap.mapsSubcomplex_iff]
  intro σ hσ; rcases mem_intervalBoundary.mp hσ with rfl | rfl <;> simp

/-- A sequence `I = (i_1, …, i_r)` of shrinking indices (`0 ≤ i_t ≤ m + t - 1`) defining a
composite shrinking map `α_I = α_{i_1} ∘ ⋯ ∘ α_{i_r} : I_{m + r} → I_m`. -/
inductive IntervalShrinkSeq (m : ℕ) : ℕ → Type
  | nil : IntervalShrinkSeq m 0
  | snoc {r : ℕ} (seq : IntervalShrinkSeq m r) (i : Fin (m + r + 1)) :
      IntervalShrinkSeq m (r + 1)

namespace IntervalShrinkSeq

/-- The composite simplicial map `α_I = α_{i_1} ∘ ⋯ ∘ α_{i_r} : I_{m + r} → I_m` associated to a
shrinking index sequence `I : IntervalShrinkSeq m r`. -/
def toSimplicialMap {m : ℕ} : {r : ℕ} → IntervalShrinkSeq m r →
    SimplicialMap (intervalComplex (m + r)) (intervalComplex m)
  | 0, .nil => SimplicialMap.id (intervalComplex m)
  | r + 1, .snoc seq i => seq.toSimplicialMap.comp (intervalShrink (m + r) i)

@[simp] theorem toSimplicialMap_nil (m : ℕ) :
    (IntervalShrinkSeq.nil (m := m)).toSimplicialMap = SimplicialMap.id (intervalComplex m) := by
  rfl
@[simp] theorem toSimplicialMap_snoc {m r : ℕ} (seq : IntervalShrinkSeq m r)
    (i : Fin (m + r + 1)) :
    (seq.snoc i).toSimplicialMap = seq.toSimplicialMap.comp (intervalShrink (m + r) i) := by rfl

@[simp] theorem toSimplicialMap_zero {m r : ℕ} (seq : IntervalShrinkSeq m r) :
    seq.toSimplicialMap 0 = 0 := by
  induction seq with
  | nil => simp
  | snoc seq i ih => simp [ih]

@[simp] theorem toSimplicialMap_last {m r : ℕ} (seq : IntervalShrinkSeq m r) :
    seq.toSimplicialMap (Fin.last (m + r)) = Fin.last m := by
  induction seq with
  | nil => simp
  | @snoc r seq i ih =>
    change (seq.toSimplicialMap.comp (intervalShrink (m + r) i)) (Fin.last ((m + r) + 1)) =
      Fin.last m
    rw [SimplicialMap.comp_apply, intervalShrink_last, ih]

/-- Every composite shrinking map `α_I : I_{m + r} → I_m` maps `∂I_{m + r}` into `∂I_m`. -/
theorem mapsSubcomplex_intervalBoundary {m r : ℕ} (seq : IntervalShrinkSeq m r) :
    seq.toSimplicialMap.MapsSubcomplex (intervalBoundary (m + r)) (intervalBoundary m) := by
  induction seq with
  | nil => exact SimplicialMap.MapsSubcomplex.id _ _
  | @snoc r seq i ih => exact ih.comp (mapsSubcomplex_intervalBoundary_intervalShrink (m + r) i)

/-- Concatenate `seq₁ : IntervalShrinkSeq m r₁` (`I_{m + r₁} → I_m`) with
`seq₂ : IntervalShrinkSeq (m + r₁) r₂` (`I_{m + r₁ + r₂} → I_{m + r₁}`) to obtain an
`IntervalShrinkSeq m (r₁ + r₂)` representing `α_{seq₁} ∘ α_{seq₂}`. -/
def append {m r₁ : ℕ} (seq₁ : IntervalShrinkSeq m r₁) :
    {r₂ : ℕ} → IntervalShrinkSeq (m + r₁) r₂ → IntervalShrinkSeq m (r₁ + r₂)
  | 0, .nil => seq₁
  | _ + 1, .snoc seq₂ i => (seq₁.append seq₂).snoc (i.cast (by omega))

@[simp] theorem toSimplicialMap_append_apply {m r₁ r₂ : ℕ}
    (seq₁ : IntervalShrinkSeq m r₁) (seq₂ : IntervalShrinkSeq (m + r₁) r₂)
    (s : Fin (m + (r₁ + r₂) + 1)) :
    (seq₁.append seq₂).toSimplicialMap s =
      seq₁.toSimplicialMap (seq₂.toSimplicialMap (s.cast (by omega))) := by
  induction seq₂ with
  | nil => simp [append]
  | @snoc r₂ seq₂ i ih =>
    simp only [append, toSimplicialMap_snoc, SimplicialMap.comp_apply]
    rw [ih]; congr 2

/-- The constant shrinking sequence `(i, …, i)` of length `r` at a fixed vertex `i : Fin (m + 1)`.
-/
def iter (m : ℕ) (i : Fin (m + 1)) : (r : ℕ) → IntervalShrinkSeq m r
  | 0 => .nil
  | r + 1 => (iter m i r).snoc ⟨i.val, by have := i.isLt; omega⟩

end IntervalShrinkSeq

/-- The `r`-fold iterated interval-shrinking map `α_i^r : I_{m + r} → I_m` (repeating the `i`-th
vertex `r` times under precomposition, with `α_i^0 = id`). -/
def intervalShrinkIter (m : ℕ) (i : Fin (m + 1)) (r : ℕ) :
    SimplicialMap (intervalComplex (m + r)) (intervalComplex m) :=
  (IntervalShrinkSeq.iter m i r).toSimplicialMap

theorem intervalShrinkIter_def (m : ℕ) (i : Fin (m + 1)) (r : ℕ) :
    intervalShrinkIter m i r = (IntervalShrinkSeq.iter m i r).toSimplicialMap := by rfl
@[simp] theorem intervalShrinkIter_zero (m : ℕ) (i : Fin (m + 1)) :
    intervalShrinkIter m i 0 = SimplicialMap.id (intervalComplex m) := by rfl
theorem intervalShrinkIter_succ (m : ℕ) (i : Fin (m + 1)) (r : ℕ) :
    intervalShrinkIter m i (r + 1) =
      (intervalShrinkIter m i r).comp
        (intervalShrink (m + r) ⟨i.val, by have := i.isLt; omega⟩) := by rfl
@[simp] theorem intervalShrinkIter_one (m : ℕ) (i : Fin (m + 1)) :
    intervalShrinkIter m i 1 = intervalShrink m i := SimplicialMap.id_comp _

/-- Explicit closed-form vertex formula for the iterated shrinking map `α_i^r : I_{m + r} → I_m`.
-/
@[simp, grind =] theorem val_intervalShrinkIter_apply (m : ℕ) (i : Fin (m + 1)) (r : ℕ)
    (s : Fin (m + r + 1)) :
    (intervalShrinkIter m i r s : ℕ) =
      if s.val ≤ i.val then s.val
      else if s.val ≤ i.val + r then i.val
      else s.val - r := by
  induction r with
  | zero => simp; omega
  | succ r ih =>
    rw [intervalShrinkIter_succ, SimplicialMap.comp_apply, ih]
    simp only [val_intervalShrink_apply]; split_ifs <;> omega

@[simp] theorem intervalShrinkIter_apply_zero (m : ℕ) (i : Fin (m + 1)) (r : ℕ) :
    intervalShrinkIter m i r 0 = 0 := (IntervalShrinkSeq.iter m i r).toSimplicialMap_zero
@[simp] theorem intervalShrinkIter_apply_last (m : ℕ) (i : Fin (m + 1)) (r : ℕ) :
    intervalShrinkIter m i r (Fin.last (m + r)) = Fin.last m :=
  (IntervalShrinkSeq.iter m i r).toSimplicialMap_last

/-- Every iterated shrinking map `α_i^r` preserves the interval boundary. -/
theorem mapsSubcomplex_intervalBoundary_intervalShrinkIter (m : ℕ) (i : Fin (m + 1)) (r : ℕ) :
    (intervalShrinkIter m i r).MapsSubcomplex (intervalBoundary (m + r)) (intervalBoundary m) :=
  (IntervalShrinkSeq.iter m i r).mapsSubcomplex_intervalBoundary

/-- Closed-form vertex formula for the right-endpoint shrinking map `α_m^r : I_{m + r} → I_m`. -/
theorem val_intervalShrinkIter_last_apply (m r : ℕ) (s : Fin (m + r + 1)) :
    (intervalShrinkIter m (Fin.last m) r s : ℕ) = if s.val ≤ m then s.val else m := by
  have hs := s.isLt
  rw [val_intervalShrinkIter_apply]; simp only [Fin.val_last]; split_ifs <;> omega

/-- Composing `α_i^{r₁}` with `α_i^{r₂}` yields `α_i^{r₁ + r₂}` (up to `Fin.cast` along
associativity). -/
theorem intervalShrinkIter_comp_apply (m : ℕ) (i : Fin (m + 1)) (r₁ r₂ : ℕ)
    (s : Fin (m + (r₁ + r₂) + 1)) :
    intervalShrinkIter m i r₁
      (intervalShrinkIter (m + r₁) ⟨i.val, by have := i.isLt; omega⟩ r₂ (s.cast (by omega))) =
      intervalShrinkIter m i (r₁ + r₂) s := by
  apply Fin.ext; simp only [val_intervalShrinkIter_apply, Fin.val_cast]; split_ifs <;> omega

/-- Composing right-endpoint shrinking maps `α_m^{r₁} ∘ α_{m + r₁}^{r₂}` yields `α_m^{r₁ + r₂}`
(up to `Fin.cast` along associativity). -/
theorem intervalShrinkIter_last_comp_last_apply (m r₁ r₂ : ℕ)
    (s : Fin (m + (r₁ + r₂) + 1)) :
    intervalShrinkIter m (Fin.last m) r₁
      (intervalShrinkIter (m + r₁) (Fin.last (m + r₁)) r₂ (s.cast (by omega))) =
      intervalShrinkIter m (Fin.last m) (r₁ + r₂) s := by
  apply Fin.ext; simp only [val_intervalShrinkIter_last_apply, Fin.val_cast]; split_ifs <;> omega

/-- Coordinatewise product of two interval simplicial maps viewed directly on
`(rectComplex m' n').toPreAbstractSimplicialComplex →
(rectComplex m n).toPreAbstractSimplicialComplex`. -/
def rectProdMap {m n m' n' : ℕ}
    (φ : SimplicialMap (intervalComplex m') (intervalComplex m))
    (ψ : SimplicialMap (intervalComplex n') (intervalComplex n)) :
    SimplicialMap (rectComplex m' n').toPreAbstractSimplicialComplex
      (rectComplex m n).toPreAbstractSimplicialComplex where
  toFun p := (φ p.1, ψ p.2)
  map_face' σ hσ := by
    have hσ' : σ ∈ (intervalComplex m').categoricalProd (intervalComplex n') := by
      rwa [← toPreAbstractSimplicialComplex_rectComplex]
    have himg := (SimplicialMap.prodMap φ ψ).map_face hσ'
    rwa [SimplicialMap.coe_prodMap, Prod.map_def,
      ← toPreAbstractSimplicialComplex_rectComplex] at himg

@[simp] theorem coe_rectProdMap {m n m' n' : ℕ}
    (φ : SimplicialMap (intervalComplex m') (intervalComplex m))
    (ψ : SimplicialMap (intervalComplex n') (intervalComplex n)) :
    ⇑(rectProdMap φ ψ) = Prod.map φ ψ := by rfl

@[simp, grind =] theorem rectProdMap_apply {m n m' n' : ℕ}
    (φ : SimplicialMap (intervalComplex m') (intervalComplex m))
    (ψ : SimplicialMap (intervalComplex n') (intervalComplex n))
    (p : Fin (m' + 1) × Fin (n' + 1)) : rectProdMap φ ψ p = (φ p.1, ψ p.2) := by rfl

@[simp] theorem rectProdMap_id (m n : ℕ) :
    rectProdMap (SimplicialMap.id (intervalComplex m)) (SimplicialMap.id (intervalComplex n)) =
      SimplicialMap.id (rectComplex m n).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp

theorem rectProdMap_comp {m n m' n' m'' n'' : ℕ}
    (φ₂ : SimplicialMap (intervalComplex m') (intervalComplex m))
    (ψ₂ : SimplicialMap (intervalComplex n') (intervalComplex n))
    (φ₁ : SimplicialMap (intervalComplex m'') (intervalComplex m'))
    (ψ₁ : SimplicialMap (intervalComplex n'') (intervalComplex n')) :
    (rectProdMap φ₂ ψ₂).comp (rectProdMap φ₁ ψ₁) = rectProdMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) :=
  DFunLike.ext _ _ fun ⟨_, _⟩ ↦ by simp

/-- If `φ` and `ψ` preserve interval boundaries, then `rectProdMap φ ψ` preserves `rectBoundary`.
-/
theorem mapsSubcomplex_rectBoundary_rectProdMap {m n m' n' : ℕ}
    {φ : SimplicialMap (intervalComplex m') (intervalComplex m)}
    {ψ : SimplicialMap (intervalComplex n') (intervalComplex n)}
    (hφ : φ.MapsSubcomplex (intervalBoundary m') (intervalBoundary m))
    (hψ : ψ.MapsSubcomplex (intervalBoundary n') (intervalBoundary n)) :
    (rectProdMap φ ψ).MapsSubcomplex (rectBoundary m' n') (rectBoundary m n) := by
  rw [SimplicialMap.mapsSubcomplex_iff, rectBoundary_def, rectBoundary_def]
  intro σ hσ
  simpa [coe_rectProdMap] using (mapsSubcomplex_prodBoundary hφ hψ).map_face hσ

namespace FaceSphere

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}
variable {m n : ℕ}

/-- Precompose a face sphere `f : FaceSphere X x₀ m n` with arbitrary shrinking sequences
`I : IntervalShrinkSeq m r` and `J : IntervalShrinkSeq n s` (`f ∘ (α_I × α_J)`). -/
def compShrinkSeq (f : FaceSphere X x₀ m n) {r s : ℕ}
    (I : IntervalShrinkSeq m r) (J : IntervalShrinkSeq n s) : FaceSphere X x₀ (m + r) (n + s) :=
  ofMapsSubcomplex
    (f.toSimplicialMap.comp (rectProdMap I.toSimplicialMap J.toSimplicialMap))
    (f.mapsSubcomplex_rectBoundary.comp
      (mapsSubcomplex_rectBoundary_rectProdMap
        I.mapsSubcomplex_intervalBoundary J.mapsSubcomplex_intervalBoundary))

@[simp] theorem toSimplicialMap_compShrinkSeq (f : FaceSphere X x₀ m n) {r s : ℕ}
    (I : IntervalShrinkSeq m r) (J : IntervalShrinkSeq n s) :
    (f.compShrinkSeq I J).toSimplicialMap =
      f.toSimplicialMap.comp (rectProdMap I.toSimplicialMap J.toSimplicialMap) := by
  dsimp only [compShrinkSeq]; exact toSimplicialMap_ofMapsSubcomplex _ _

@[simp, grind =] theorem compShrinkSeq_apply (f : FaceSphere X x₀ m n) {r s : ℕ}
    (I : IntervalShrinkSeq m r) (J : IntervalShrinkSeq n s)
    (p : Fin (m + r + 1) × Fin (n + s + 1)) :
    f.compShrinkSeq I J p = f (I.toSimplicialMap p.1, J.toSimplicialMap p.2) := by
  dsimp only [compShrinkSeq]
  rw [ofMapsSubcomplex_apply, SimplicialMap.comp_apply, rectProdMap_apply, toSimplicialMap_apply]

/-- Extend a face sphere `f : FaceSphere X x₀ m n` by repeating column `i` `r` times and row `j`
`s` times (`f ∘ (α_i^r × α_j^s)`). -/
def extend (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    FaceSphere X x₀ (m + r) (n + s) :=
  f.compShrinkSeq (.iter m i r) (.iter n j s)

theorem extend_def (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) (r : ℕ)
    (j : Fin (n + 1)) (s : ℕ) :
    f.extend i r j s = f.compShrinkSeq (.iter m i r) (.iter n j s) := by rfl

@[simp] theorem toSimplicialMap_extend (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) (r : ℕ)
    (j : Fin (n + 1)) (s : ℕ) :
    (f.extend i r j s).toSimplicialMap =
      f.toSimplicialMap.comp
        (rectProdMap (intervalShrinkIter m i r) (intervalShrinkIter n j s)) := by
  rw [extend_def, toSimplicialMap_compShrinkSeq]; rfl

@[simp, grind =] theorem extend_apply (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) (r : ℕ)
    (j : Fin (n + 1)) (s : ℕ) (p : Fin (m + r + 1) × Fin (n + s + 1)) :
    f.extend i r j s p = f (intervalShrinkIter m i r p.1, intervalShrinkIter n j s p.2) := by
  rw [extend_def, compShrinkSeq_apply]; rfl

@[simp] theorem extend_zero_zero (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    f.extend i 0 j 0 = f := by
  ext p; rw [extend_apply (r := 0) (s := 0)]; simp

/-- The **trivial extension** `f̄ = f ∘ (α_m^r × α_n^s) : FaceSphere X x₀ (m + r) (n + s)` of a
face sphere `f`, padding `r` right columns and `s` top rows with the basepoint `x₀`. -/
def trivialExt (f : FaceSphere X x₀ m n) (r s : ℕ) : FaceSphere X x₀ (m + r) (n + s) :=
  f.extend (Fin.last m) r (Fin.last n) s

theorem trivialExt_def (f : FaceSphere X x₀ m n) (r s : ℕ) :
    f.trivialExt r s = f.extend (Fin.last m) r (Fin.last n) s := by rfl

@[simp] theorem toSimplicialMap_trivialExt (f : FaceSphere X x₀ m n) (r s : ℕ) :
    (f.trivialExt r s).toSimplicialMap =
      f.toSimplicialMap.comp
        (rectProdMap (intervalShrinkIter m (Fin.last m) r)
          (intervalShrinkIter n (Fin.last n) s)) := by
  rw [trivialExt_def, toSimplicialMap_extend]

/-- Piecewise array-style vertex formula for a trivial extension `f.trivialExt r s`: equal to
`f(i, j)` on `[0, m] × [0, n]` and `x₀` outside. -/
theorem trivialExt_apply (f : FaceSphere X x₀ m n) (r s : ℕ)
    (p : Fin (m + r + 1) × Fin (n + s + 1)) :
    f.trivialExt r s p =
      if h : p.1.val ≤ m ∧ p.2.val ≤ n then
        f (⟨p.1.val, Nat.lt_succ_of_le h.1⟩, ⟨p.2.val, Nat.lt_succ_of_le h.2⟩)
      else x₀ := by
  rw [trivialExt_def, extend_apply]
  split_ifs with h
  · apply congrArg f
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [val_intervalShrinkIter_last_apply]; have := h.1; split_ifs; rfl
    · rw [val_intervalShrinkIter_last_apply]; have := h.2; split_ifs; rfl
  · by_cases h₁ : p.1.val ≤ m
    · have h₂ : ¬ p.2.val ≤ n := fun h₂ ↦ h ⟨h₁, h₂⟩
      have heq₂ : intervalShrinkIter n (Fin.last n) s p.2 = Fin.last n := by
        apply Fin.ext; rw [val_intervalShrinkIter_last_apply]; split_ifs; rfl
      rw [heq₂, f.apply_last_right]
    · have heq₁ : intervalShrinkIter m (Fin.last m) r p.1 = Fin.last m := by
        apply Fin.ext; rw [val_intervalShrinkIter_last_apply]; split_ifs; rfl
      rw [heq₁, f.apply_last_left]

@[simp] theorem trivialExt_zero_zero (f : FaceSphere X x₀ m n) : f.trivialExt 0 0 = f :=
  f.extend_zero_zero (Fin.last m) (Fin.last n)

@[simp] theorem const_extend (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ)
    (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    (const X x₀ m n).extend i r j s = const X x₀ (m + r) (n + s) := by ext p; simp

@[simp] theorem const_trivialExt (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n r s : ℕ) :
    (const X x₀ m n).trivialExt r s = const X x₀ (m + r) (n + s) :=
  const_extend X x₀ m n (Fin.last m) r (Fin.last n) s

/-- Postcomposition with a based simplicial map commutes with `FaceSphere.extend`. -/
theorem comp_extend (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    (f.extend i r j s).comp φ hφ = (f.comp φ hφ).extend i r j s := by ext p; simp

/-- Postcomposition with a based simplicial map commutes with `FaceSphere.trivialExt`. -/
theorem comp_trivialExt (f : FaceSphere X x₀ m n)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) (r s : ℕ) :
    (f.trivialExt r s).comp φ hφ = (f.comp φ hφ).trivialExt r s :=
  f.comp_extend φ hφ (Fin.last m) r (Fin.last n) s

/-- Dimension casts commute with `FaceSphere.trivialExt`. -/
theorem cast_trivialExt {m' n' : ℕ} (hm : m = m') (hn : n = n')
    (f : FaceSphere X x₀ m n) (r s : ℕ) :
    (f.cast hm hn).trivialExt r s =
      (f.trivialExt r s).cast (congrArg (· + r) hm) (congrArg (· + s) hn) := by
  subst hm; subst hn; simp

/-- Congruence of `FaceSphere.trivialExt` in the extension amounts `(r, s)` up to dimension cast.
-/
theorem trivialExt_congr {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (f : FaceSphere X x₀ m n) :
    f.trivialExt r₁ s₁ =
      (f.trivialExt r₂ s₂).cast (congrArg (m + ·) hr.symm) (congrArg (n + ·) hs.symm) := by
  subst hr; subst hs; simp

/-- Iterating `trivialExt` with `(r₁, s₁)` and then `(r₂, s₂)` equals `trivialExt (r₁ + r₂)
(s₁ + s₂)` up to dimension associativity cast. -/
theorem trivialExt_trivialExt (f : FaceSphere X x₀ m n) (r₁ s₁ r₂ s₂ : ℕ) :
    (f.trivialExt r₁ s₁).trivialExt r₂ s₂ =
      (f.trivialExt (r₁ + r₂) (s₁ + s₂)).cast
        (Nat.add_assoc m r₁ r₂).symm (Nat.add_assoc n s₁ s₂).symm := by
  ext p
  rw [cast_apply, trivialExt_def, extend_apply, trivialExt_def, extend_apply,
    trivialExt_def, extend_apply]
  apply congrArg f
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
    (simp only [val_intervalShrinkIter_last_apply, Fin.val_cast]; split_ifs <;> omega)

/-- Contiguity of face spheres is preserved under `FaceSphere.extend`. -/
theorem AreContiguous.extend {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g)
    (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    (f.extend i r j s).AreContiguous (g.extend i r j s) := by
  rw [areContiguous_def] at h ⊢
  rw [toSimplicialMap_extend, toSimplicialMap_extend]
  exact PreAbstractSimplicialComplex.AreContiguous.comp_right h _

/-- Contiguity equivalence of face spheres is preserved under `FaceSphere.extend`. -/
theorem ContiguityEquiv.extend {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g)
    (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    (f.extend i r j s).ContiguityEquiv (g.extend i r j s) := by
  rw [contiguityEquiv_def] at h ⊢
  exact Relation.ReflTransGen.lift (fun k : FaceSphere X x₀ m n ↦ k.extend i r j s)
    (fun _ _ hab ↦ hab.extend i r j s) f g h

/-- Contiguity of face spheres is preserved under `FaceSphere.trivialExt`. -/
theorem AreContiguous.trivialExt {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) (r s : ℕ) :
    (f.trivialExt r s).AreContiguous (g.trivialExt r s) :=
  h.extend (Fin.last m) r (Fin.last n) s

/-- Contiguity equivalence of face spheres is preserved under `FaceSphere.trivialExt`. -/
theorem ContiguityEquiv.trivialExt {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g)
    (r s : ℕ) : (f.trivialExt r s).ContiguityEquiv (g.trivialExt r s) :=
  h.extend (Fin.last m) r (Fin.last n) s

end FaceSphere

/-! ### 2. Contiguity Equivalence of Different Shrinking Sequences and Doublings -/

/-- Adjacent interval-shrinking maps `α_i` and `α_{i + 1}` (`0 ≤ i < m`) are contiguous as pair
maps `(I_{m + 1}, ∂I_{m + 1}) → (I_m, ∂I_m)`. -/
theorem areContiguousPair_intervalShrink_succ (m : ℕ) (i : Fin m) :
    AreContiguousPair (intervalBoundary (m + 1)) (intervalBoundary m)
      (intervalShrink m i.castSucc) (intervalShrink m i.succ) := by
  refine ⟨mapsSubcomplex_intervalBoundary_intervalShrink m i.castSucc,
    mapsSubcomplex_intervalBoundary_intervalShrink m i.succ, ?_, fun σ hσ ↦ ?_⟩
  · intro σ hσ
    obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hσ
    refine mem_intervalComplex.mpr
      ⟨(hne.image _).mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy <;>
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have h := hstep a ha b hb
      simp only [val_intervalShrink_apply, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
  · rcases mem_intervalBoundary.mp hσ with rfl | rfl <;> simp

/-- Adjacent interval-shrinking maps `α_i` and `α_{i + 1}` (`0 ≤ i < m`) are contiguous. -/
theorem areContiguous_intervalShrink_succ (m : ℕ) (i : Fin m) :
    AreContiguous (intervalShrink m i.castSucc) (intervalShrink m i.succ) :=
  (areContiguousPair_intervalShrink_succ m i).2.2.1

private theorem sameContiguityClassPair_intervalShrink_zero_left (m : ℕ) :
    ∀ (k : ℕ) (hk : k < m + 1),
      SameContiguityClassPair (intervalBoundary (m + 1)) (intervalBoundary m)
        (intervalShrink m 0) (intervalShrink m ⟨k, hk⟩)
  | 0, _ => .refl (mapsSubcomplex_intervalBoundary_intervalShrink m 0)
  | k + 1, hk =>
    (sameContiguityClassPair_intervalShrink_zero_left m k (by omega)).trans
      (.of_areContiguousPair (areContiguousPair_intervalShrink_succ m ⟨k, by omega⟩))

/-- Any two interval-shrinking maps `α_i, α_j : I_{m + 1} → I_m` are contiguity equivalent
relative to `(∂I_{m + 1}, ∂I_m)`. -/
theorem sameContiguityClassPair_intervalShrink (m : ℕ) (i j : Fin (m + 1)) :
    SameContiguityClassPair (intervalBoundary (m + 1)) (intervalBoundary m)
      (intervalShrink m i) (intervalShrink m j) :=
  (sameContiguityClassPair_intervalShrink_zero_left m i.val i.isLt).symm.trans
    (sameContiguityClassPair_intervalShrink_zero_left m j.val j.isLt)

/-- Any two interval-shrinking maps `α_i, α_j : I_{m + 1} → I_m` lie in the same contiguity class.
-/
theorem sameContiguityClass_intervalShrink (m : ℕ) (i j : Fin (m + 1)) :
    SameContiguityClass (intervalShrink m i) (intervalShrink m j) :=
  (sameContiguityClassPair_intervalShrink m i j).sameContiguityClass

/-- Any two composite interval-shrinking maps `α_I, α_J : I_{m + r} → I_m` of the same length `r`
are contiguity equivalent relative to `(∂I_{m + r}, ∂I_m)`. -/
theorem sameContiguityClassPair_intervalShrinkSeq {m r : ℕ} (I J : IntervalShrinkSeq m r) :
    SameContiguityClassPair (intervalBoundary (m + r)) (intervalBoundary m)
      I.toSimplicialMap J.toSimplicialMap := by
  induction r with
  | zero => cases I; cases J; exact .refl (SimplicialMap.MapsSubcomplex.id _ _)
  | succ r ih =>
    cases I with | snoc I₀ i =>
    cases J with | snoc J₀ j =>
    exact (ih I₀ J₀).comp (sameContiguityClassPair_intervalShrink (m + r) i j)

/-- Any two composite interval-shrinking maps `α_I, α_J : I_{m + r} → I_m` of the same length `r`
lie in the same contiguity class. -/
theorem sameContiguityClass_intervalShrinkSeq {m r : ℕ} (I J : IntervalShrinkSeq m r) :
    SameContiguityClass I.toSimplicialMap J.toSimplicialMap :=
  (sameContiguityClassPair_intervalShrinkSeq I J).sameContiguityClass

/-- Products `α_I × α_{I'}` and `α_J × α_{J'}` of shrinking sequences of matching lengths `(r, s)`
are contiguity equivalent relative to `(rectBoundary (m + r) (n + s), rectBoundary m n)`. -/
theorem sameContiguityClassPair_prodMap_intervalShrinkSeq {m r n s : ℕ}
    (I J : IntervalShrinkSeq m r) (I' J' : IntervalShrinkSeq n s) :
    SameContiguityClassPair (rectBoundary (m + r) (n + s)) (rectBoundary m n)
      (SimplicialMap.prodMap I.toSimplicialMap I'.toSimplicialMap)
      (SimplicialMap.prodMap J.toSimplicialMap J'.toSimplicialMap) := by
  rw [rectBoundary_def, rectBoundary_def]
  exact sameContiguityClassPair_prodBoundary
    (sameContiguityClassPair_intervalShrinkSeq I J)
    (sameContiguityClassPair_intervalShrinkSeq I' J')

/-- Products `α_I × α_{I'}` and `α_J × α_{J'}` of shrinking sequences of matching lengths `(r, s)`
lie in the same contiguity class. -/
theorem sameContiguityClass_prodMap_intervalShrinkSeq {m r n s : ℕ}
    (I J : IntervalShrinkSeq m r) (I' J' : IntervalShrinkSeq n s) :
    SameContiguityClass
      (SimplicialMap.prodMap I.toSimplicialMap I'.toSimplicialMap)
      (SimplicialMap.prodMap J.toSimplicialMap J'.toSimplicialMap) :=
  (sameContiguityClassPair_prodMap_intervalShrinkSeq I J I' J').sameContiguityClass

private theorem areContiguousPair_rectProdMap_of_prodMap {m n m' n' : ℕ}
    {f₁ f₂ : SimplicialMap (intervalComplex m') (intervalComplex m)}
    {g₁ g₂ : SimplicialMap (intervalComplex n') (intervalComplex n)}
    (h : AreContiguousPair (rectBoundary m' n') (rectBoundary m n)
      (SimplicialMap.prodMap f₁ g₁) (SimplicialMap.prodMap f₂ g₂)) :
    AreContiguousPair (rectBoundary m' n') (rectBoundary m n)
      (rectProdMap f₁ g₁) (rectProdMap f₂ g₂) := by
  have hcoe₁ : ⇑(rectProdMap f₁ g₁) = ⇑(SimplicialMap.prodMap f₁ g₁) := by
    rw [coe_rectProdMap, SimplicialMap.coe_prodMap]
  have hcoe₂ : ⇑(rectProdMap f₂ g₂) = ⇑(SimplicialMap.prodMap f₂ g₂) := by
    rw [coe_rectProdMap, SimplicialMap.coe_prodMap]
  refine ⟨SimplicialMap.mapsSubcomplex_iff.mpr fun σ hσ ↦ by rw [hcoe₁]; exact h.1.map_face hσ,
    SimplicialMap.mapsSubcomplex_iff.mpr fun σ hσ ↦ by rw [hcoe₂]; exact h.2.1.map_face hσ,
    fun σ hσ ↦ ?_, fun σ hσ ↦ by rw [hcoe₁, hcoe₂]; exact h.2.2.2 hσ⟩
  rw [hcoe₁, hcoe₂]
  change σ ∈ (rectComplex m' n').toPreAbstractSimplicialComplex.faces at hσ
  change _ ∈ (rectComplex m n).toPreAbstractSimplicialComplex.faces
  rw [toPreAbstractSimplicialComplex_rectComplex] at hσ ⊢
  exact h.2.2.1 hσ

/-- Products `rectProdMap α_I α_{I'}` and `rectProdMap α_J α_{J'}` on `rectComplex` are contiguity
equivalent relative to `(rectBoundary (m + r) (n + s), rectBoundary m n)`. -/
theorem sameContiguityClassPair_rectProdMap_intervalShrinkSeq {m r n s : ℕ}
    (I J : IntervalShrinkSeq m r) (I' J' : IntervalShrinkSeq n s) :
    SameContiguityClassPair (rectBoundary (m + r) (n + s)) (rectBoundary m n)
      (rectProdMap I.toSimplicialMap I'.toSimplicialMap)
      (rectProdMap J.toSimplicialMap J'.toSimplicialMap) := by
  have h₁ := Relation.ReflTransGen.lift (fun φ ↦ rectProdMap φ I'.toSimplicialMap)
    (fun _ _ hab ↦ areContiguousPair_rectProdMap_of_prodMap <| by
      rw [rectBoundary_def, rectBoundary_def]
      exact areContiguousPair_prodBoundary hab (.refl I'.mapsSubcomplex_intervalBoundary))
    _ _ (sameContiguityClassPair_intervalShrinkSeq I J).2
  have h₂ := Relation.ReflTransGen.lift (fun ψ ↦ rectProdMap J.toSimplicialMap ψ)
    (fun _ _ hab ↦ areContiguousPair_rectProdMap_of_prodMap <| by
      rw [rectBoundary_def, rectBoundary_def]
      exact areContiguousPair_prodBoundary (.refl J.mapsSubcomplex_intervalBoundary) hab)
    _ _ (sameContiguityClassPair_intervalShrinkSeq I' J').2
  exact ⟨mapsSubcomplex_rectBoundary_rectProdMap
    I.mapsSubcomplex_intervalBoundary I'.mapsSubcomplex_intervalBoundary, h₁.trans h₂⟩

/-- For any simplicial map `f : I_m × I_n → L`, repeating different columns the same number of
times `r` and different rows the same number of times `s` yields contiguity-equivalent maps
`f ∘ (α_i^r × α_j^s) ≃ f ∘ (α_k^r × α_l^s)`. -/
theorem sameContiguityClass_comp_intervalShrinkIter {ι : Type*} [DecidableEq ι]
    {L : PreAbstractSimplicialComplex ι} {m n : ℕ}
    (f : SimplicialMap (rectComplex m n).toPreAbstractSimplicialComplex L)
    (i k : Fin (m + 1)) (r : ℕ) (j l : Fin (n + 1)) (s : ℕ) :
    SameContiguityClass
      (f.comp (rectProdMap (intervalShrinkIter m i r) (intervalShrinkIter n j s)))
      (f.comp (rectProdMap (intervalShrinkIter m k r) (intervalShrinkIter n l s))) :=
  (sameContiguityClassPair_rectProdMap_intervalShrinkSeq
    (.iter m i r) (.iter m k r) (.iter n j s) (.iter n l s)).sameContiguityClass.comp_left f

/-- Precomposing a face sphere `f` with any two shrinking sequence pairs `(I, I')` and `(J, J')`
of matching lengths `(r, s)` produces contiguity-equivalent face spheres. -/
theorem FaceSphere.contiguityEquiv_compShrinkSeq {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (I J : IntervalShrinkSeq m r) (I' J' : IntervalShrinkSeq n s) :
    (f.compShrinkSeq I I').ContiguityEquiv (f.compShrinkSeq J J') := by
  rw [FaceSphere.contiguityEquiv_iff_sameContiguityClassPair,
    FaceSphere.toSimplicialMap_compShrinkSeq, FaceSphere.toSimplicialMap_compShrinkSeq]
  exact (sameContiguityClassPair_rectProdMap_intervalShrinkSeq I J I' J').comp_left
    f.mapsSubcomplex_rectBoundary

/-- Repeating different columns `i, k` the same number of times `r` and different rows `j, l` the
same number of times `s` in a face sphere `f` yields contiguity-equivalent face spheres (relative
to `∂(I_{m + r} × I_{n + s})`). -/
theorem FaceSphere.contiguityEquiv_extend {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (i k : Fin (m + 1)) (r : ℕ) (j l : Fin (n + 1)) (s : ℕ) :
    (f.extend i r j s).ContiguityEquiv (f.extend k r l s) :=
  f.contiguityEquiv_compShrinkSeq (.iter m i r) (.iter m k r) (.iter n j s) (.iter n l s)

/-- Every row/column extension `f.extend i r j s` of a face sphere `f` is contiguity equivalent to
its trivial extension `f.trivialExt r s`. -/
theorem FaceSphere.contiguityEquiv_extend_trivialExt {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    (f.extend i r j s).ContiguityEquiv (f.trivialExt r s) :=
  f.contiguityEquiv_extend i (Fin.last m) r j (Fin.last n) s

/-! ### 3. Extension-Contiguity Equivalence Across All Rectangle Sizes -/

/-- The sigma type of all face spheres `(I_m × I_n, ∂(I_m × I_n)) → (X, x₀)` across all
rectangular dimensions `m, n : ℕ`. -/
abbrev SigmaFaceSphere {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι) :=
  Σ m n : ℕ, FaceSphere X x₀ m n

/-- Two face spheres `f : FaceSphere X x₀ m n` and `g : FaceSphere X x₀ m' n'` are
**extension-contiguity equivalent** (`f ≈ g`) when some trivial extensions of `f` and `g` to a
common rectangle size are contiguity equivalent relative to the boundary. -/
def ExtContiguityEquiv {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m n m' n' : ℕ} (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ m' n') : Prop :=
  ∃ (r₁ r₂ s₁ s₂ : ℕ) (hm : m + r₁ = m' + r₂) (hn : n + s₁ = n' + s₂),
    ((f.trivialExt r₁ s₁).cast hm hn).ContiguityEquiv (g.trivialExt r₂ s₂)

theorem extContiguityEquiv_def {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι}
    {x₀ : ι} {m n m' n' : ℕ} {f : FaceSphere X x₀ m n} {g : FaceSphere X x₀ m' n'} :
    ExtContiguityEquiv f g ↔
      ∃ (r₁ r₂ s₁ s₂ : ℕ) (hm : m + r₁ = m' + r₂) (hn : n + s₁ = n' + s₂),
        ((f.trivialExt r₁ s₁).cast hm hn).ContiguityEquiv (g.trivialExt r₂ s₂) := by rfl

/-- Characterization of `ExtContiguityEquiv f g` via existence of common dimensions
`M ≥ max m m'` and `N ≥ max n n'` on which the trivial extensions of `f` and `g` are contiguity
equivalent. -/
theorem extContiguityEquiv_iff_exists_max {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n m' n' : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ m' n') :
    ExtContiguityEquiv f g ↔
      ∃ (M : ℕ) (hM : max m m' ≤ M) (N : ℕ) (hN : max n n' ≤ N),
        ((f.trivialExt (M - m) (N - n)).cast (m' := M) (n' := N)
          (by have := le_max_left m m'; omega)
          (by have := le_max_left n n'; omega)).ContiguityEquiv
        ((g.trivialExt (M - m') (N - n')).cast (m' := M) (n' := N)
          (by have := le_max_right m m'; omega)
          (by have := le_max_right n n'; omega)) := by
  refine ⟨fun ⟨r₁, r₂, s₁, s₂, hm, hn, hcont⟩ ↦ ?_, fun ⟨M, hM, N, hN, hcont⟩ ↦ ?_⟩
  · refine ⟨m + r₁, by omega, n + s₁, by omega, ?_⟩
    have hf_eq :
        ((f.trivialExt ((m + r₁) - m) ((n + s₁) - n)).cast
          (m' := m + r₁) (n' := n + s₁) (by omega) (by omega)) = f.trivialExt r₁ s₁ := by
      rw [FaceSphere.trivialExt_congr (show (m + r₁) - m = r₁ by omega)
        (show (n + s₁) - n = s₁ by omega), FaceSphere.cast_cast, FaceSphere.cast_rfl]
    have hg_eq :
        ((g.trivialExt ((m + r₁) - m') ((n + s₁) - n')).cast
          (m' := m + r₁) (n' := n + s₁) (by omega) (by omega)) =
        (g.trivialExt r₂ s₂).cast hm.symm hn.symm := by
      rw [FaceSphere.trivialExt_congr (show (m + r₁) - m' = r₂ by omega)
        (show (n + s₁) - n' = s₂ by omega), FaceSphere.cast_cast]
    rw [hf_eq, hg_eq]
    have hcont' := hcont.cast hm.symm hn.symm
    rwa [FaceSphere.cast_cast, FaceSphere.cast_rfl] at hcont'
  · have hm : m + (M - m) = m' + (M - m') := by
      have := le_max_left m m'; have := le_max_right m m'; omega
    have hn : n + (N - n) = n' + (N - n') := by
      have := le_max_left n n'; have := le_max_right n n'; omega
    refine ⟨M - m, M - m', N - n, N - n', hm, hn, ?_⟩
    have hcont' := hcont.cast
      (show M = m' + (M - m') by have := le_max_right m m'; omega)
      (show N = n' + (N - n') by have := le_max_right n n'; omega)
    rwa [FaceSphere.cast_cast, FaceSphere.cast_cast, FaceSphere.cast_rfl] at hcont'

namespace ExtContiguityEquiv

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {X : AbstractSimplicialComplex ι} {x₀ : ι}
variable {Y : AbstractSimplicialComplex κ} {y₀ : κ}

/-- Contiguity equivalence of same-sized face spheres implies extension-contiguity equivalence. -/
theorem of_contiguityEquiv {m n : ℕ} {f g : FaceSphere X x₀ m n} (h : f.ContiguityEquiv g) :
    ExtContiguityEquiv f g := ⟨0, 0, 0, 0, rfl, rfl, by simpa using h⟩

/-- Contiguity of same-sized face spheres implies extension-contiguity equivalence. -/
theorem of_areContiguous {m n : ℕ} {f g : FaceSphere X x₀ m n} (h : f.AreContiguous g) :
    ExtContiguityEquiv f g := of_contiguityEquiv (.of_areContiguous h)

@[simp] theorem refl {m n : ℕ} (f : FaceSphere X x₀ m n) : ExtContiguityEquiv f f :=
  of_contiguityEquiv (.refl f)

theorem symm {m n m' n' : ℕ} {f : FaceSphere X x₀ m n} {g : FaceSphere X x₀ m' n'}
    (h : ExtContiguityEquiv f g) : ExtContiguityEquiv g f := by
  obtain ⟨r₁, r₂, s₁, s₂, hm, hn, hcont⟩ := h
  refine ⟨r₂, r₁, s₂, s₁, hm.symm, hn.symm, ?_⟩
  have hsym := hcont.symm.cast hm.symm hn.symm
  rwa [FaceSphere.cast_cast, FaceSphere.cast_rfl] at hsym

theorem trans {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    {f₁ : FaceSphere X x₀ m₁ n₁} {f₂ : FaceSphere X x₀ m₂ n₂} {f₃ : FaceSphere X x₀ m₃ n₃}
    (h₁₂ : ExtContiguityEquiv f₁ f₂) (h₂₃ : ExtContiguityEquiv f₂ f₃) :
    ExtContiguityEquiv f₁ f₃ := by
  obtain ⟨r₁, r₂, s₁, s₂, hm₁₂, hn₁₂, hc₁₂⟩ := h₁₂
  obtain ⟨r₂', r₃, s₂', s₃, hm₂₃, hn₂₃, hc₂₃⟩ := h₂₃
  have hm₁₃ : m₁ + (r₁ + r₂') = m₃ + (r₃ + r₂) := by omega
  have hn₁₃ : n₁ + (s₁ + s₂') = n₃ + (s₃ + s₂) := by omega
  refine ⟨r₁ + r₂', r₃ + r₂, s₁ + s₂', s₃ + s₂, hm₁₃, hn₁₃, ?_⟩
  have hA := (hc₁₂.trivialExt r₂' s₂').cast
    (show (m₂ + r₂) + r₂' = m₃ + (r₃ + r₂) by omega)
    (show (n₂ + s₂) + s₂' = n₃ + (s₃ + s₂) by omega)
  have hB := (hc₂₃.trivialExt r₂ s₂).cast
    (Nat.add_assoc m₃ r₃ r₂) (Nat.add_assoc n₃ s₃ s₂)
  rw [FaceSphere.cast_trivialExt, FaceSphere.trivialExt_trivialExt, FaceSphere.cast_cast,
    FaceSphere.cast_cast, FaceSphere.trivialExt_trivialExt, FaceSphere.cast_cast] at hA
  rw [FaceSphere.cast_trivialExt, FaceSphere.trivialExt_trivialExt, FaceSphere.cast_cast,
    FaceSphere.cast_cast, FaceSphere.trivialExt_congr (Nat.add_comm r₂' r₂) (Nat.add_comm s₂' s₂),
    FaceSphere.cast_cast, FaceSphere.trivialExt_trivialExt, FaceSphere.cast_cast,
    FaceSphere.cast_rfl] at hB
  exact hA.trans hB

/-- Every trivial extension `f.trivialExt r s` is extension-contiguity equivalent to `f`. -/
theorem of_trivialExt {m n : ℕ} (f : FaceSphere X x₀ m n) (r s : ℕ) :
    ExtContiguityEquiv (f.trivialExt r s) f := ⟨0, r, 0, s, rfl, rfl, by simp⟩

/-- Precomposing `f` with any shrinking sequences `I` and `J` yields a face sphere
extension-contiguity equivalent to `f`. -/
theorem of_compShrinkSeq {m n r s : ℕ} (f : FaceSphere X x₀ m n)
    (I : IntervalShrinkSeq m r) (J : IntervalShrinkSeq n s) :
    ExtContiguityEquiv (f.compShrinkSeq I J) f :=
  (of_contiguityEquiv
    (f.contiguityEquiv_compShrinkSeq I (.iter m (Fin.last m) r) J (.iter n (Fin.last n) s))).trans
    (of_trivialExt f r s)

/-- Every row/column extension `f.extend i r j s` is extension-contiguity equivalent to `f`. -/
theorem of_extend {m n : ℕ} (f : FaceSphere X x₀ m n)
    (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    ExtContiguityEquiv (f.extend i r j s) f :=
  of_compShrinkSeq f (.iter m i r) (.iter n j s)

/-- Dimension-casting `f` produces an extension-contiguity equivalent face sphere. -/
theorem of_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (f : FaceSphere X x₀ m n) :
    ExtContiguityEquiv (f.cast hm hn) f := by
  subst hm; subst hn; simp

/-- Dimension casts on both sides preserve `ExtContiguityEquiv`. -/
theorem cast {m₁ n₁ m₁' n₁' m₂ n₂ m₂' n₂' : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂')
    {f : FaceSphere X x₀ m₁ n₁} {g : FaceSphere X x₀ m₂ n₂}
    (h : ExtContiguityEquiv f g) : ExtContiguityEquiv (f.cast hm₁ hn₁) (g.cast hm₂ hn₂) := by
  subst hm₁; subst hn₁; subst hm₂; subst hn₂; simpa only [FaceSphere.cast_rfl] using h

/-- Postcomposing extension-contiguity equivalent face spheres with a based simplicial map yields
extension-contiguity equivalent face spheres. -/
theorem comp {m n m' n' : ℕ} {f : FaceSphere X x₀ m n} {g : FaceSphere X x₀ m' n'}
    (h : ExtContiguityEquiv f g)
    (φ : SimplicialMap X.toPreAbstractSimplicialComplex Y.toPreAbstractSimplicialComplex)
    (hφ : φ x₀ = y₀) : ExtContiguityEquiv (f.comp φ hφ) (g.comp φ hφ) := by
  obtain ⟨r₁, r₂, s₁, s₂, hm, hn, hcont⟩ := h
  refine ⟨r₁, r₂, s₁, s₂, hm, hn, ?_⟩
  have hcomp := hcont.comp φ hφ
  rwa [FaceSphere.cast_comp, FaceSphere.comp_trivialExt, FaceSphere.comp_trivialExt] at hcomp

end ExtContiguityEquiv

@[simp] theorem extContiguityEquiv_cast_left {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n m₁ n₁ m' n' : ℕ}
    (hm : m = m₁) (hn : n = n₁)
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ m' n') :
    ExtContiguityEquiv (f.cast hm hn) g ↔ ExtContiguityEquiv f g := by
  subst hm; subst hn; simp only [FaceSphere.cast_rfl]

@[simp] theorem extContiguityEquiv_cast_right {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n m' n' m₂ n₂ : ℕ}
    (hm : m' = m₂) (hn : n' = n₂)
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ m' n') :
    ExtContiguityEquiv f (g.cast hm hn) ↔ ExtContiguityEquiv f g := by
  subst hm; subst hn; simp only [FaceSphere.cast_rfl]

/-- Any two constant face spheres (of possibly different dimensions) are extension-contiguity
equivalent. -/
theorem extContiguityEquiv_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n m' n' : ℕ) :
    ExtContiguityEquiv (FaceSphere.const X x₀ m n) (FaceSphere.const X x₀ m' n') := by
  have h₀ : ∀ a b : ℕ,
      ExtContiguityEquiv (FaceSphere.const X x₀ a b) (FaceSphere.const X x₀ 0 0) :=
    fun a b ↦ by
      have heq : ((FaceSphere.const X x₀ 0 0).trivialExt a b).cast
          (Nat.zero_add a) (Nat.zero_add b) = FaceSphere.const X x₀ a b := by ext p; simp
      rw [← heq, extContiguityEquiv_cast_left]
      exact ExtContiguityEquiv.of_trivialExt _ a b
  exact (h₀ m n).trans (h₀ m' n').symm

/-- Extension-contiguity equivalence is an equivalence relation on the collection
`SigmaFaceSphere X x₀` of face spheres of all rectangular sizes. -/
theorem extContiguityEquiv_equivalence {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) :
    Equivalence (fun a b : SigmaFaceSphere X x₀ ↦ ExtContiguityEquiv a.2.2 b.2.2) :=
  ⟨fun a ↦ ExtContiguityEquiv.refl a.2.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The setoid on `SigmaFaceSphere X x₀` induced by extension-contiguity equivalence `f ≈ g`. -/
def faceSphereSetoid {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) : Setoid (SigmaFaceSphere X x₀) where
  r a b := ExtContiguityEquiv a.2.2 b.2.2
  iseqv := extContiguityEquiv_equivalence X x₀

@[simp] theorem faceSphereSetoid_rel {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} (a b : SigmaFaceSphere X x₀) :
    (faceSphereSetoid X x₀).r a b ↔ ExtContiguityEquiv a.2.2 b.2.2 := by rfl

theorem faceSphereSetoid_equiv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} (a b : SigmaFaceSphere X x₀) :
    @HasEquiv.Equiv (SigmaFaceSphere X x₀) (@instHasEquivOfSetoid _ (faceSphereSetoid X x₀)) a b ↔
      ExtContiguityEquiv a.2.2 b.2.2 := by rfl

end Papers.arxiv_2503_23651
