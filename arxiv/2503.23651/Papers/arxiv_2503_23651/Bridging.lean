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

public import Papers.arxiv_2503_23651.ExtensionContiguity
public import Papers.arxiv_2503_23651.SimplicialApproximation

/-!
# Bridging Between Triangulated Spheres on `I_{m, n}` and Face Spheres on `I_m × I_n`

This module formalizes Section 7 (`\label{sec: Imn vs. ImxIn}`,
`main.tex`, lines 1254–1988) of Lupton, Scoville, and Staecker
(`arXiv:2503.23651v2`) under standard Lean axioms: commutation of `E : I_{m, n} → I_m × I_n` with
grid subdivision `ρ_k` up to trivial extension and contiguity equivalence, the row/column-doubling
simplicial map `γ : I_{2m + 1, 2n + 1} → I_{m, n}` and its boundary-relative homotopy `|g ∘ γ| ≃
|g|`, the digitalization map `D_f : (I_{2m + 1} × I_{2n + 1}, ∂) → (X, x₀)` associated to a
triangulated sphere `f : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`, the contiguity `f ∘ γ ~ D_f ∘ E`, the
extension-contiguity equivalence `D_{g ∘ E} ≈ g`, and preservation of contiguity and contiguity
equivalence under `f ↦ D_f`.

## Main declarations

- `Papers.arxiv_2503_23651.subdivideShrinkSeq`,
  `Papers.arxiv_2503_23651.sameContiguityClassPair_rectBridgeMap_comp_subdivisionMap`,
  `Papers.arxiv_2503_23651.FaceSphere.contiguityEquiv_subdivide_toTriangulatedSphere`:
  Lemma 7.1 (`E ∘ ρ_k ≃ (α_m^{m(k - 1)} × α_n^{n(k - 1)}) ∘ E`).
- `Papers.arxiv_2503_23651.gammaMap`,
  `Papers.arxiv_2503_23651.TriangulatedSphere.compGamma`,
  `Papers.arxiv_2503_23651.homotopic_toGenLoop_compGamma`:
  Definition 7.2 (`γ : I_{2m + 1, 2n + 1} → I_{m, n}`) and Lemma 7.3 (`|g ∘ γ| ≃ |g|` rel `∂I²`).
- `Papers.arxiv_2503_23651.IsAdjustedCoord`,
  `Papers.arxiv_2503_23651.digitalizeVertex`,
  `Papers.arxiv_2503_23651.exists_mem_rectTriangulation_image_digitalizeVertex_subset`,
  `Papers.arxiv_2503_23651.digitalize`,
  `Papers.arxiv_2503_23651.digitalize_const`:
  Proposition 7.4 (`D_f` is a based simplicial map on `I_{2m + 1} × I_{2n + 1}`) and Lemma 7.5
  (`D_{c_{x₀}} = c_{x₀}`).
- `Papers.arxiv_2503_23651.areContiguous_compGamma_digitalize`:
  Proposition 7.6 (`f ∘ γ ~ D_f ∘ E`).
- `Papers.arxiv_2503_23651.doubleShrinkSeq`,
  `Papers.arxiv_2503_23651.extContiguityEquiv_digitalize_toTriangulatedSphere`:
  Proposition 7.7 (`D_{g ∘ E} ≈ g`).
- `Papers.arxiv_2503_23651.TriangulatedSphere.AreContiguous.digitalize`,
  `Papers.arxiv_2503_23651.TriangulatedSphere.ContiguityEquiv.digitalize`:
  Lemma 7.8 (`g ~ g' ⟹ D_g ~ D_{g'}` and `g ≃ g' ⟹ D_g ≃ D_{g'}`).

## Source correspondence

- `\label{lem: switching E}` (`main.tex`, lines 1269–1325):
  `subdivideMulEq`, `subdivideShrinkSeq`,
  `sameContiguityClassPair_rectBridgeMap_comp_subdivisionMap`,
  `FaceSphere.contiguityEquiv_subdivide_toTriangulatedSphere`.
- `\label{def: gamma2}`, `\label{lem: g-gamma and g homotopic}`
  (`main.tex`, lines 1330–1362):
  `gammaMap`, `TriangulatedSphere.compGamma`, `homotopic_toGenLoop_compGamma`.
- `\label{prop: Df simplicial}`, `\label{lem: D constant}`
  (`main.tex`, lines 1373–1404):
  `IsAdjustedCoord`, `digitalizeVertex`, `digitalize`, `digitalize_const`.
- `\label{prop: digital f}` (`main.tex`, lines 1557–1617):
  `areContiguous_compGamma_digitalize`.
- `\label{prop: E then D_f}` (`main.tex`, lines 1634–1757):
  `doubleMulEq`, `doubleShrinkSeq`, `areContiguous_digitalize_toTriangulatedSphere_compShrinkSeq`,
  `contiguityEquiv_digitalize_toTriangulatedSphere_trivialExt`,
  `extContiguityEquiv_digitalize_toTriangulatedSphere`.
- `\label{lem: extension of contiguity}`
  (`main.tex`, lines 1761–1983):
  `TriangulatedSphere.AreContiguous.digitalize`, `TriangulatedSphere.ContiguityEquiv.digitalize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Switching `E` and `ρ_k` Up to Trivial Extension (Lemma 7.1) -/

/-- Dimension identity `m + m * (k - 1) = k * m` for `0 < k`. -/
theorem subdivideMulEq (k m : ℕ) (hk : 0 < k) : m + m * (k - 1) = k * m := by
  calc
    m + m * (k - 1) = m * 1 + m * (k - 1) := by rw [Nat.mul_one]
    _ = m * (1 + (k - 1)) := (Nat.mul_add m 1 (k - 1)).symm
    _ = m * k := by rw [Nat.add_sub_of_le hk]
    _ = k * m := Nat.mul_comm m k

/-- Simplicial isomorphism `I_m → I_{m'}` induced by a dimension equality `h : m = m'`. -/
def intervalCast {m m' : ℕ} (h : m = m') :
    SimplicialMap (intervalComplex m) (intervalComplex m') where
  toFun s := s.cast (congrArg (· + 1) h)
  map_face' τ hτ := by subst h; simpa using hτ

@[simp]
theorem intervalCast_apply {m m' : ℕ} (h : m = m') (s : Fin (m + 1)) :
    intervalCast h s = s.cast (congrArg (· + 1) h) := by rfl

/-- `intervalCast h` preserves interval boundaries. -/
theorem mapsSubcomplex_intervalBoundary_intervalCast {m m' : ℕ} (h : m = m') :
    (intervalCast h).MapsSubcomplex (intervalBoundary m) (intervalBoundary m') := by
  subst h
  rw [SimplicialMap.mapsSubcomplex_iff]
  intro τ hτ
  simpa [show ⇑(intervalCast (rfl : m = m)) = _root_.id from funext fun _ ↦ rfl] using hτ

namespace IntervalShrinkSeq

/-- Lift a shrinking sequence `I_{m + r} → I_m` to `I_{(m + 1) + r} → I_{m + 1}` with the same
numeric shrinking indices. -/
def liftSucc {m : ℕ} : {r : ℕ} → IntervalShrinkSeq m r → IntervalShrinkSeq (m + 1) r
  | 0, .nil => .nil
  | _ + 1, .snoc seq i => (liftSucc seq).snoc ⟨i.val, by have := i.isLt; omega⟩

/-- Cast the length index of an `IntervalShrinkSeq m r₁` along `r₁ = r₂`. -/
def castLen {m r₁ r₂ : ℕ} (h : r₁ = r₂) (seq : IntervalShrinkSeq m r₁) : IntervalShrinkSeq m r₂ :=
  h ▸ seq

@[simp]
theorem val_toSimplicialMap_castLen {m r₁ r₂ : ℕ} (h : r₁ = r₂) (seq : IntervalShrinkSeq m r₁)
    (s : Fin (m + r₂ + 1)) :
    ((seq.castLen h).toSimplicialMap s : ℕ) = (seq.toSimplicialMap (s.cast (by omega)) : ℕ) := by
  subst h; rfl

theorem val_toSimplicialMap_liftSucc_of_le {m r : ℕ} (seq : IntervalShrinkSeq m r)
    (s : Fin ((m + 1) + r + 1)) (hs : s.val ≤ m + r) :
    (seq.liftSucc.toSimplicialMap s : ℕ) = (seq.toSimplicialMap ⟨s.val, by omega⟩ : ℕ) := by
  induction seq with
  | nil => simp [liftSucc]
  | @snoc r seq i ih =>
    have hi := i.isLt
    simp only [liftSucc, toSimplicialMap_snoc, SimplicialMap.comp_apply]
    have hle : (intervalShrink ((m + 1) + r) ⟨i.val, by omega⟩ s : ℕ) ≤ m + r := by
      simp only [val_intervalShrink_apply]; split_ifs <;> omega
    rw [ih _ hle]
    congr 2; apply Fin.ext
    simp only [val_intervalShrink_apply]

end IntervalShrinkSeq

/-- Explicit shrinking sequence `α_0^{k - 1} ∘ α_k^{k - 1} ∘ ⋯ ∘ α_{(m - 1)k}^{k - 1}` of length
`m * (k - 1)` mapping `I_{m + m(k - 1)} ≅ I_{km}` onto `I_m` via `a ↦ ⌊a / k⌋` (`0 < k`). -/
def subdivideShrinkSeq (k : ℕ) : (m : ℕ) → (hk : 0 < k) → IntervalShrinkSeq m (m * (k - 1))
  | 0, _ => IntervalShrinkSeq.nil.castLen (Nat.zero_mul (k - 1)).symm
  | m + 1, hk =>
    ((subdivideShrinkSeq k m hk).liftSucc.append
      (IntervalShrinkSeq.iter ((m + 1) + m * (k - 1))
        ⟨k * m, by have := subdivideMulEq k m hk; omega⟩ (k - 1))).castLen
      (Nat.succ_mul m (k - 1)).symm

/-- Every vertex `a : Fin (m + m * (k - 1) + 1)` is mapped by `subdivideShrinkSeq k m hk` to
`a.val / k`. -/
@[simp]
theorem val_toSimplicialMap_subdivideShrinkSeq (k m : ℕ) (hk : 0 < k)
    (a : Fin (m + m * (k - 1) + 1)) :
    ((subdivideShrinkSeq k m hk).toSimplicialMap a : ℕ) = a.val / k := by
  induction m with
  | zero =>
    have h0 : 0 * (k - 1) = 0 := Nat.zero_mul _
    have ha : a.val = 0 := by have := a.isLt; omega
    rw [subdivideShrinkSeq, IntervalShrinkSeq.val_toSimplicialMap_castLen]
    simp [ha]
  | succ m ih =>
    have hkm := subdivideMulEq k m hk
    have hmul : (m + 1) * (k - 1) = m * (k - 1) + (k - 1) := Nat.succ_mul m (k - 1)
    have hkm1 : k * (m + 1) = k * m + k := Nat.mul_succ k m
    rw [subdivideShrinkSeq, IntervalShrinkSeq.val_toSimplicialMap_castLen]
    have happ := IntervalShrinkSeq.toSimplicialMap_append_apply
      (subdivideShrinkSeq k m hk).liftSucc
      (IntervalShrinkSeq.iter ((m + 1) + m * (k - 1)) ⟨k * m, by omega⟩ (k - 1))
      (a.cast (by omega))
    rw [congrArg Fin.val happ]
    simp only [Fin.cast_cast]
    set y := (IntervalShrinkSeq.iter ((m + 1) + m * (k - 1)) ⟨k * m, by omega⟩
      (k - 1)).toSimplicialMap (a.cast (by omega)) with hy_def
    have hy_val : (y : ℕ) =
        if a.val ≤ k * m then a.val
        else if a.val ≤ k * m + (k - 1) then k * m
        else a.val - (k - 1) := by
      rw [hy_def, ← intervalShrinkIter_def, val_intervalShrinkIter_apply]; rfl
    have ha_lt := a.isLt
    by_cases h₁ : a.val ≤ k * m
    · have hy_eq : y.val = a.val := by simp [hy_val, h₁]
      have hy_le : y.val ≤ m + m * (k - 1) := by omega
      rw [(subdivideShrinkSeq k m hk).val_toSimplicialMap_liftSucc_of_le y hy_le, ih]
      simp [hy_eq]
    · by_cases h₂ : a.val ≤ k * m + (k - 1)
      · have hy_eq : y.val = k * m := by simp [hy_val, h₁, h₂]
        have hy_le : y.val ≤ m + m * (k - 1) := by omega
        rw [(subdivideShrinkSeq k m hk).val_toSimplicialMap_liftSucc_of_le y hy_le, ih]
        simp only [hy_eq, Nat.mul_div_cancel_left m hk]
        symm
        refine Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) ?_
        rw [Nat.mul_comm (m + 1) k, hkm1]; omega
      · have ha_top : a.val = k * (m + 1) := by omega
        have hy_last : y = Fin.last ((m + 1) + m * (k - 1)) := by
          apply Fin.ext; simp only [Fin.val_last, hy_val, h₁, h₂, ↓reduceIte]; omega
        rw [hy_last, IntervalShrinkSeq.toSimplicialMap_last, Fin.val_last, ha_top,
          Nat.mul_div_cancel_left (m + 1) hk]

/-- `E ∘ ρ_k` is contiguity equivalent as a pair map `(I_{km, kn}, ∂I_{km, kn}) →
(I_m × I_n, ∂(I_m × I_n))` to `(α_m^{m(k - 1)} × α_n^{n(k - 1)}) ∘ E` (up to the canonical
dimension identification `m + m(k - 1) = km`). -/
theorem sameContiguityClassPair_rectBridgeMap_comp_subdivisionMap (k m n : ℕ) (hk : 0 < k) :
    SameContiguityClassPair (rectBoundary (k * m) (k * n)) (rectBoundary m n)
      ((rectBridgeMap m n).comp (subdivisionMap k m n hk))
      ((rectProdMap
          (intervalShrinkIter m (Fin.last m) (m * (k - 1)))
          (intervalShrinkIter n (Fin.last n) (n * (k - 1)))).comp
        ((rectProdMap
            (intervalCast (subdivideMulEq k m hk).symm)
            (intervalCast (subdivideMulEq k n hk).symm)).comp
          (rectBridgeMap (k * m) (k * n)))) := by
  let ψ := (rectProdMap
      (intervalCast (subdivideMulEq k m hk).symm)
      (intervalCast (subdivideMulEq k n hk).symm)).comp
    (rectBridgeMap (k * m) (k * n))
  have hψ : ψ.MapsSubcomplex (rectBoundary (k * m) (k * n))
      (rectBoundary (m + m * (k - 1)) (n + n * (k - 1))) :=
    (mapsSubcomplex_rectBoundary_rectProdMap
      (mapsSubcomplex_intervalBoundary_intervalCast _)
      (mapsSubcomplex_intervalBoundary_intervalCast _)).comp
      (mapsSubcomplex_rectBoundary_rectBridgeMap (k * m) (k * n))
  have hcont := (sameContiguityClassPair_rectProdMap_intervalShrinkSeq
    (subdivideShrinkSeq k m hk) (.iter m (Fin.last m) (m * (k - 1)))
    (subdivideShrinkSeq k n hk) (.iter n (Fin.last n) (n * (k - 1)))).comp_right hψ
  have heq : (rectProdMap (subdivideShrinkSeq k m hk).toSimplicialMap
      (subdivideShrinkSeq k n hk).toSimplicialMap).comp ψ =
      (rectBridgeMap m n).comp (subdivisionMap k m n hk) := by
    refine DFunLike.ext _ _ fun p ↦ Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [ψ]
  rwa [heq, ← intervalShrinkIter_def, ← intervalShrinkIter_def] at hcont

/-- For any face sphere `g : FaceSphere X x₀ m n` and `0 < k`, the subdivided triangulated sphere
`(g ∘ E) ∘ ρ_k` is contiguity equivalent to `ḡ ∘ E`, where `ḡ` is the trivial extension of `g`
to `I_{km} × I_{kn}`. -/
theorem FaceSphere.contiguityEquiv_subdivide_toTriangulatedSphere {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : FaceSphere X x₀ m n) (k : ℕ) (hk : 0 < k) :
    (g.toTriangulatedSphere.subdivide k hk).ContiguityEquiv
      (((g.trivialExt (m * (k - 1)) (n * (k - 1))).cast
        (subdivideMulEq k m hk) (subdivideMulEq k n hk)).toTriangulatedSphere) := by
  rw [TriangulatedSphere.contiguityEquiv_iff_sameContiguityClassPair]
  have hpair := (sameContiguityClassPair_rectBridgeMap_comp_subdivisionMap k m n hk).comp_left
    g.mapsSubcomplex_rectBoundary
  have hLHS : g.toSimplicialMap.comp ((rectBridgeMap m n).comp (subdivisionMap k m n hk)) =
      (g.toTriangulatedSphere.subdivide k hk).toSimplicialMap :=
    DFunLike.ext _ _ fun p ↦ by simp
  have hRHS : g.toSimplicialMap.comp
      ((rectProdMap
          (intervalShrinkIter m (Fin.last m) (m * (k - 1)))
          (intervalShrinkIter n (Fin.last n) (n * (k - 1)))).comp
        ((rectProdMap
            (intervalCast (subdivideMulEq k m hk).symm)
            (intervalCast (subdivideMulEq k n hk).symm)).comp
          (rectBridgeMap (k * m) (k * n)))) =
      (((g.trivialExt (m * (k - 1)) (n * (k - 1))).cast
        (subdivideMulEq k m hk) (subdivideMulEq k n hk)).toTriangulatedSphere).toSimplicialMap :=
    DFunLike.ext _ _ fun p ↦ by simp [FaceSphere.trivialExt_def]
  rwa [hLHS, hRHS] at hpair

/-! ### 2. The Doubling Map `γ : I_{2m + 1, 2n + 1} → I_{m, n}` and Homotopy -/

/-- One-dimensional doubling simplicial map `I_{2m + 1} → I_m` sending `a ↦ ⌊a / 2⌋`. -/
def intervalGamma (m : ℕ) : SimplicialMap (intervalComplex (2 * m + 1)) (intervalComplex m) where
  toFun a := ⟨a.val / 2, by have := a.isLt; omega⟩
  map_face' τ hτ := by
    obtain ⟨hne, hstep⟩ := mem_intervalComplex.mp hτ
    refine mem_intervalComplex.mpr ⟨hne.image _, ?_⟩
    simp only [Finset.forall_mem_image]
    intro a ha b hb
    have hab := hstep a ha b hb
    omega

@[simp]
theorem val_intervalGamma (m : ℕ) (a : Fin (2 * m + 2)) : (intervalGamma m a : ℕ) = a.val / 2 := by
  rfl

/-- `intervalGamma m` is monotone. -/
theorem monotone_intervalGamma (m : ℕ) : Monotone (intervalGamma m) :=
  fun _ _ hab ↦ Fin.le_def.mpr (Nat.div_le_div_right (Fin.le_def.mp hab))

/-- The row/column-doubling simplicial map `γ : I_{2m + 1, 2n + 1} → I_{m, n}` sending
`(a, b) ↦ (⌊a / 2⌋, ⌊b / 2⌋)`. -/
def gammaMap (m n : ℕ) :
    SimplicialMap
      (rectTriangulation (2 * m + 1) (2 * n + 1)).toPreAbstractSimplicialComplex
      (rectTriangulation m n).toPreAbstractSimplicialComplex where
  toFun p := (intervalGamma m p.1, intervalGamma n p.2)
  map_face' τ hτ := by
    rw [toPreAbstractSimplicialComplex_rectTriangulation] at hτ ⊢
    simpa using (SimplicialMap.orderedProdMap (intervalGamma m) (intervalGamma n)
      (monotone_intervalGamma m) (monotone_intervalGamma n)).map_face hτ

@[simp, grind =]
theorem gammaMap_apply (m n : ℕ) (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    gammaMap m n p =
      (⟨p.1.val / 2, by have := p.1.isLt; omega⟩,
        ⟨p.2.val / 2, by have := p.2.isLt; omega⟩) :=
  Prod.ext (Fin.ext (val_intervalGamma m p.1)) (Fin.ext (val_intervalGamma n p.2))

/-- Evaluation of `gammaMap m n` on `2 × 2` blocks `(2k + ε₁, 2l + ε₂)` (`ε₁, ε₂ ∈ {0, 1}`). -/
theorem gammaMap_two_mul_add {m n k l ε₁ ε₂ : ℕ} (hk : k ≤ m) (hl : l ≤ n)
    (hε₁ : ε₁ ≤ 1) (hε₂ : ε₂ ≤ 1) :
    gammaMap m n (⟨2 * k + ε₁, by omega⟩, ⟨2 * l + ε₂, by omega⟩) =
      (⟨k, by omega⟩, ⟨l, by omega⟩) := by
  ext <;> simp <;> omega

/-- `gammaMap m n` maps `rectBoundary (2 * m + 1) (2 * n + 1)` into `rectBoundary m n`. -/
theorem mapsSubcomplex_rectBoundary_gammaMap (m n : ℕ) :
    (gammaMap m n).MapsSubcomplex
      (rectBoundary (2 * m + 1) (2 * n + 1)) (rectBoundary m n) := by
  rw [SimplicialMap.mapsSubcomplex_iff]
  intro τ hτ
  have hstep := (mem_rectTriangulation.mp ((gammaMap m n).map_face
    (rectBoundary_le_rectTriangulation (2 * m + 1) (2 * n + 1) hτ))).1.2
  obtain ⟨hne, hbd⟩ := mem_rectBoundary.mp hτ
  refine mem_rectBoundary.mpr ⟨hne.image _, ?_⟩
  rcases hbd with ⟨h0last, _⟩ | ⟨_, h0last⟩
  · left; refine ⟨?_, fun p hp q hq ↦ (hstep p hp q hq).2⟩
    rcases h0last with h0 | hlast
    · left; simp only [Finset.forall_mem_image]; exact fun p hp ↦ Fin.ext (by simp [h0 p hp])
    · right; simp only [Finset.forall_mem_image]
      exact fun p hp ↦ Fin.ext (by simp [hlast p hp]; omega)
  · right; refine ⟨fun p hp q hq ↦ (hstep p hp q hq).1, ?_⟩
    rcases h0last with h0 | hlast
    · left; simp only [Finset.forall_mem_image]; exact fun p hp ↦ Fin.ext (by simp [h0 p hp])
    · right; simp only [Finset.forall_mem_image]
      exact fun p hp ↦ Fin.ext (by simp [hlast p hp]; omega)

/-- Precompose a triangulated sphere `g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)` with `γ` (`g ∘ γ`). -/
def TriangulatedSphere.compGamma {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : TriangulatedSphere X x₀ m n) :
    TriangulatedSphere X x₀ (2 * m + 1) (2 * n + 1) :=
  TriangulatedSphere.ofMapsSubcomplex
    (g.toSimplicialMap.comp (gammaMap m n))
    (g.mapsSubcomplex_rectBoundary.comp (mapsSubcomplex_rectBoundary_gammaMap m n))

@[simp]
theorem TriangulatedSphere.toSimplicialMap_compGamma {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : TriangulatedSphere X x₀ m n) :
    g.compGamma.toSimplicialMap = g.toSimplicialMap.comp (gammaMap m n) := by
  simp [TriangulatedSphere.compGamma]

@[simp, grind =]
theorem TriangulatedSphere.compGamma_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : TriangulatedSphere X x₀ m n) (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    g.compGamma p = g (gammaMap m n p) := by
  simp [TriangulatedSphere.compGamma]

@[simp]
theorem TriangulatedSphere.compGamma_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    (TriangulatedSphere.const X x₀ m n).compGamma =
      TriangulatedSphere.const X x₀ (2 * m + 1) (2 * n + 1) := by
  ext p; simp

section GammaHomotopy

open scoped unitInterval Topology
open Topology.Homotopy

noncomputable section

private lemma unitToIntervalRealization_eq_vertex_zero (M : ℕ) :
    unitToIntervalRealization (M + 1) 0 = (intervalAsc (M + 1)).vertex 0 := by
  have hM : 0 < M + 1 := Nat.succ_pos M
  apply (intervalRealizationHomeomorph hM).injective
  rw [intervalRealizationHomeomorph_unitToIntervalRealization hM,
    intervalRealizationHomeomorph_vertex_zero hM]

private lemma unitToIntervalRealization_eq_vertex_last (M : ℕ) :
    unitToIntervalRealization (M + 1) 1 = (intervalAsc (M + 1)).vertex (Fin.last (M + 1)) := by
  have hM : 0 < M + 1 := Nat.succ_pos M
  apply (intervalRealizationHomeomorph hM).injective
  rw [intervalRealizationHomeomorph_unitToIntervalRealization hM,
    intervalRealizationHomeomorph_vertex_last hM]

private lemma gammaCube_preserve_side {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (y : I^(Fin 2))
    (i : Fin 2) (b : unitInterval) (hb : b = 0 ∨ b = 1) (hy : y i = b) :
    rectTriangulationHomeomorph hm hn
      ((gammaMap m n).realizationMap (cubeToRectTriangulation (2 * m + 1) (2 * n + 1) y)) i =
      b := by
  let z := cubeToRectTriangulation (2 * m + 1) (2 * n + 1) y
  set w := (gammaMap m n).realizationMap z
  have hw_supp : w.1.support = z.1.support.image (gammaMap m n) :=
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap (gammaMap m n) z
  have hzfst : z.1.support.image Prod.fst =
      (unitToIntervalRealization (2 * m + 1) (y 0)).1.support := by
    rw [← support_fst_rectTriangulationProdHomeomorph,
      rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  have hzsnd : z.1.support.image Prod.snd =
      (unitToIntervalRealization (2 * n + 1) (y 1)).1.support := by
    rw [← support_snd_rectTriangulationProdHomeomorph,
      rectTriangulationProdHomeomorph_cubeToRectTriangulation]
  have hw_sum : ∑ q : Fin (m + 1) × Fin (n + 1), w.1 q = 1 := by
    have hs := Realization.sum_eq_one (rectTriangulation m n) w
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
  have hcoord {M : ℕ} (hM : 0 < M) (c : Fin (m + 1) × Fin (n + 1) → ℕ)
      (hc0 : b = 0 → ∀ q ∈ w.1.support, c q = 0)
      (hcM : b = 1 → ∀ q ∈ w.1.support, c q = M) :
      ∑ q : Fin (m + 1) × Fin (n + 1), w.1 q * ((c q : ℝ) / M) = (b : ℝ) := by
    rcases hb with rfl | rfl
    · simp only [Set.Icc.coe_zero]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq : q ∈ w.1.support
      · rw [hc0 rfl q hq, Nat.cast_zero, zero_div, mul_zero]
      · rw [Finsupp.notMem_support_iff.mp hq, zero_mul]
    · simp only [Set.Icc.coe_one]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans hw_sum
      by_cases hq : q ∈ w.1.support
      · rw [hcM rfl q hq, div_self hM_ne, mul_one]
      · rw [Finsupp.notMem_support_iff.mp hq, zero_mul]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · refine Subtype.ext ((rectTriangulationHomeomorph_apply_zero_coe hm hn w).trans ?_)
    refine hcoord hm (fun q ↦ q.1.val) (fun hb0 q hq ↦ ?_) (fun hb1 q hq ↦ ?_) <;>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hw_supp ▸ hq) <;>
      have hp1 := Finset.mem_image_of_mem Prod.fst hp
    · rw [hzfst, hy, hb0, unitToIntervalRealization_eq_vertex_zero (2 * m), support_vertex,
        Finset.mem_singleton] at hp1
      simp [hp1]
    · rw [hzfst, hy, hb1, unitToIntervalRealization_eq_vertex_last (2 * m), support_vertex,
        Finset.mem_singleton] at hp1
      simp [hp1]; omega
  · refine Subtype.ext ((rectTriangulationHomeomorph_apply_one_coe hm hn w).trans ?_)
    refine hcoord hn (fun q ↦ q.2.val) (fun hb0 q hq ↦ ?_) (fun hb1 q hq ↦ ?_) <;>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hw_supp ▸ hq) <;>
      have hp2 := Finset.mem_image_of_mem Prod.snd hp
    · rw [hzsnd, hy, hb0, unitToIntervalRealization_eq_vertex_zero (2 * n), support_vertex,
        Finset.mem_singleton] at hp2
      simp [hp2]
    · rw [hzsnd, hy, hb1, unitToIntervalRealization_eq_vertex_last (2 * n), support_vertex,
        Finset.mem_singleton] at hp2
      simp [hp2]; omega

/-- For any triangulated sphere `g : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`, the spatial realizations
`|g ∘ γ|` and `|g|` are homotopic relative to `∂I²`. -/
theorem homotopic_toGenLoop_compGamma {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : TriangulatedSphere X x₀ m n) :
    GenLoop.Homotopic g.compGamma.toGenLoop g.toGenLoop := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [g.eq_const_of_zero_left, TriangulatedSphere.compGamma_const,
      TriangulatedSphere.toGenLoop_const, TriangulatedSphere.toGenLoop_const]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [g.eq_const_of_zero_right, TriangulatedSphere.compGamma_const,
      TriangulatedSphere.toGenLoop_const, TriangulatedSphere.toGenLoop_const]
  let γCube : C(I^(Fin 2), I^(Fin 2)) :=
    (rectTriangulationHomeomorph hm hn : C(_, _)).comp
      ((gammaMap m n).realizationMap.comp (cubeToRectTriangulation (2 * m + 1) (2 * n + 1)))
  have hline_mem : ∀ (t : unitInterval) (u v : unitInterval),
      (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ∈ unitInterval := fun t u v ↦
    ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1) (mul_nonneg t.2.1 v.2.1),
      calc
        (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ≤
            (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.mpr t.2.2))
            (mul_le_mul_of_nonneg_left v.2.2 t.2.1)
        _ = 1 := by ring⟩
  let HCube : C(unitInterval × I^(Fin 2), I^(Fin 2)) :=
    { toFun := fun p i ↦
        ⟨(1 - (p.1 : ℝ)) * (γCube p.2 i : ℝ) + (p.1 : ℝ) * (p.2 i : ℝ),
          hline_mem p.1 (γCube p.2 i) (p.2 i)⟩
      continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp
            (γCube.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))) _ }
  refine ⟨{
    toContinuousMap := g.toGenLoop.1.comp HCube
    map_zero_left := fun y ↦ by
      have h0 : HCube (0, y) = γCube y := funext fun i ↦ Subtype.ext (by simp [HCube])
      change g.toGenLoop (HCube (0, y)) = g.compGamma.toGenLoop y
      rw [h0, TriangulatedSphere.toGenLoop_apply, TriangulatedSphere.toGenLoop_apply,
        TriangulatedSphere.toSimplicialMap_compGamma, SimplicialMap.realizationMap_comp]
      simp [γCube]
    map_one_left := fun y ↦ by
      have h1 : HCube (1, y) = y := funext fun i ↦ Subtype.ext (by simp [HCube])
      change g.toGenLoop (HCube (1, y)) = g.toGenLoop y
      rw [h1]
    prop' := fun t y hy ↦ by
      obtain ⟨i, hi⟩ := hy
      have hbd : HCube (t, y) ∈ Cube.boundary (Fin 2) := by
        refine ⟨i, ?_⟩
        rcases hi with hi0 | hi1
        · left
          have hγ0 : γCube y i = 0 := gammaCube_preserve_side hm hn y i 0 (Or.inl rfl) hi0
          exact Subtype.ext (by simp [HCube, hi0, hγ0])
        · right
          have hγ1 : γCube y i = 1 := gammaCube_preserve_side hm hn y i 1 (Or.inr rfl) hi1
          exact Subtype.ext (by simp [HCube, hi1, hγ1])
      change g.toGenLoop (HCube (t, y)) = g.compGamma.toGenLoop y
      rw [GenLoop.boundary g.toGenLoop (HCube (t, y)) hbd,
        GenLoop.boundary g.compGamma.toGenLoop y ⟨i, hi⟩] }⟩

end
end GammaHomotopy

/-! ### 3. Digitalization `D_f` and Preservation of Contiguity (Prop 7.4, Lem 7.5, Lem 7.8) -/

/-- Predicate identifying the isolated interior vertices `(i, j) = (2k + 1, 2l)` with
`1 ≤ k ≤ m - 2` (`k + 2 ≤ m`) and `2 ≤ l ≤ n - 1` (`l + 1 ≤ n`) at which `D_f` adjusts
`f ∘ γ ∘ E⁻¹`. -/
def IsAdjustedCoord (m n i j : ℕ) : Prop :=
  i % 2 = 1 ∧ j % 2 = 0 ∧ 1 ≤ i / 2 ∧ i / 2 + 2 ≤ m ∧ 2 ≤ j / 2 ∧ j / 2 + 1 ≤ n

theorem isAdjustedCoord_iff (m n i j : ℕ) :
    IsAdjustedCoord m n i j ↔
      i % 2 = 1 ∧ j % 2 = 0 ∧ 1 ≤ i / 2 ∧ i / 2 + 2 ≤ m ∧ 2 ≤ j / 2 ∧ j / 2 + 1 ≤ n := by rfl

instance instDecidableIsAdjustedCoord (m n i j : ℕ) : Decidable (IsAdjustedCoord m n i j) :=
  decidable_of_iff _ (isAdjustedCoord_iff m n i j).symm

/-- Coarse coordinate lookup `(i, j) ↦ (⌊i / 2⌋, ⌊j / 2⌋ - 1)` at adjusted vertices and
`gammaMap m n` elsewhere. -/
def digitalizeCoord (m n : ℕ) (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    Fin (m + 1) × Fin (n + 1) :=
  if h : IsAdjustedCoord m n p.1.val p.2.val then
    (⟨p.1.val / 2, by have := h.2.2.2.1; omega⟩,
      ⟨p.2.val / 2 - 1, by have := h.2.2.2.2.2; omega⟩)
  else
    gammaMap m n p

/-- Vertex map `D_f` on `Fin (2 * m + 2) × Fin (2 * n + 2)` associated to a triangulated sphere
`f : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`. -/
def digitalizeVertex {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m n : ℕ} (f : TriangulatedSphere X x₀ m n)
    (p : Fin (2 * m + 2) × Fin (2 * n + 2)) : ι :=
  if h : IsAdjustedCoord m n p.1.val p.2.val then
    f (⟨p.1.val / 2, by have := h.2.2.2.1; omega⟩,
      ⟨p.2.val / 2 - 1, by have := h.2.2.2.2.2; omega⟩)
  else
    f (gammaMap m n p)

private lemma digitalizeVertex_eq_apply_digitalizeCoord {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : TriangulatedSphere X x₀ m n) (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    digitalizeVertex f p = f (digitalizeCoord m n p) := by
  dsimp only [digitalizeVertex, digitalizeCoord]
  split_ifs <;> rfl

private lemma val_fst_digitalizeCoord (m n : ℕ) (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    (digitalizeCoord m n p).1.val = p.1.val / 2 := by
  dsimp only [digitalizeCoord]; split_ifs <;> simp

private lemma val_snd_digitalizeCoord (m n : ℕ) (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    (digitalizeCoord m n p).2.val =
      if IsAdjustedCoord m n p.1.val p.2.val then p.2.val / 2 - 1 else p.2.val / 2 := by
  dsimp only [digitalizeCoord]; split_ifs <;> simp

private lemma digitalizeVertex_eq_basepoint_of_strip {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : TriangulatedSphere X x₀ m n) (p : Fin (2 * m + 2) × Fin (2 * n + 2))
    (hp : p.1.val ≤ 1 ∨ 2 * m ≤ p.1.val ∨ p.2.val ≤ 1 ∨ 2 * n ≤ p.2.val) :
    digitalizeVertex f p = x₀ := by
  have hna : ¬ IsAdjustedCoord m n p.1.val p.2.val := by rw [isAdjustedCoord_iff]; omega
  simp only [digitalizeVertex, hna, ↓reduceDIte]
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  rcases hp with h | h | h | h
  · have h0 : gammaMap m n p = (0, (gammaMap m n p).2) := Prod.ext (Fin.ext (by simp; omega)) rfl
    rw [h0]; exact f.apply_zero_left _
  · have hm' : gammaMap m n p = (Fin.last m, (gammaMap m n p).2) :=
      Prod.ext (Fin.ext (by simp; omega)) rfl
    rw [hm']; exact f.apply_last_left _
  · have h0 : gammaMap m n p = ((gammaMap m n p).1, 0) := Prod.ext rfl (Fin.ext (by simp; omega))
    rw [h0]; exact f.apply_zero_right _
  · have hn' : gammaMap m n p = ((gammaMap m n p).1, Fin.last n) :=
      Prod.ext rfl (Fin.ext (by simp; omega))
    rw [hn']; exact f.apply_last_right _

private lemma mem_rectUpperTriangle_of_bounds {m n : ℕ} {i₀ : Fin (m + 1)} {j₀ : Fin (n + 1)}
    {q : Fin (m + 1) × Fin (n + 1)}
    (hb : i₀.val ≤ q.1.val ∧ q.1.val ≤ i₀.val + 1 ∧
      j₀.val ≤ q.2.val ∧ q.2.val ≤ j₀.val + 1 ∧
      ¬ (q.1.val = i₀.val + 1 ∧ q.2.val = j₀.val)) :
    q ∈ rectUpperTriangle m n i₀ j₀ := by
  have hq1 := q.1.isLt; have hq2 := q.2.isLt
  rw [mem_rectUpperTriangle]
  rcases (show (q.1.val = i₀.val ∧ q.2.val = j₀.val) ∨
      (q.1.val = i₀.val ∧ q.2.val = j₀.val + 1) ∨
      (q.1.val = i₀.val + 1 ∧ q.2.val = j₀.val + 1) by omega) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
  · exact Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext (by simp [val_clampSucc]; omega))))
  · exact Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [val_clampSucc]; omega))
      (Fin.ext (by simp [val_clampSucc]; omega))))

/-- **Master simplex-containment lemma for `digitalizeVertex`**: for every grid coordinate
`(a, b)` of `I_{2m + 1} × I_{2n + 1}`, there exists a **map-independent** face
`τ ∈ rectTriangulation m n` such that for **every** triangulated sphere
`f : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`, the image of the `2 × 2` block
`rectUnitBlock (2 * m + 1) (2 * n + 1) a b` under `digitalizeVertex f` is contained in
`τ.image f`. -/
theorem exists_mem_rectTriangulation_image_digitalizeVertex_subset
    {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    (m n : ℕ) (a : Fin (2 * m + 2)) (b : Fin (2 * n + 2)) :
    ∃ τ ∈ rectTriangulation m n, ∀ f : TriangulatedSphere X x₀ m n,
      (rectUnitBlock (2 * m + 1) (2 * n + 1) a b).image (digitalizeVertex f) ⊆ τ.image f := by
  by_cases hbd : a.val = 0 ∨ 2 * m ≤ a.val ∨ b.val = 0 ∨ 2 * n ≤ b.val
  · refine ⟨{(0, 0)}, (rectTriangulation m n).singleton_mem (0, 0), fun f v hv ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hp_strip : p.1.val ≤ 1 ∨ 2 * m ≤ p.1.val ∨ p.2.val ≤ 1 ∨ 2 * n ≤ p.2.val := by
      rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;>
        simp only [val_clampSucc] <;> omega
    rw [digitalizeVertex_eq_basepoint_of_strip f p hp_strip, Finset.image_singleton,
      Finset.mem_singleton, f.apply_zero_left 0]
  · push Not at hbd
    obtain ⟨ha0, ham, hb0, hbn⟩ := hbd
    have ha_clamp : clampSucc (2 * m + 1) a = ⟨a.val + 1, by omega⟩ :=
      Fin.ext (by simp [val_clampSucc]; omega)
    have hb_clamp : clampSucc (2 * n + 1) b = ⟨b.val + 1, by omega⟩ :=
      Fin.ext (by simp [val_clampSucc]; omega)
    by_cases hodd : a.val % 2 = 1 ∧ b.val % 2 = 1
    · -- Case (2k + 1, 2l₀ + 1) with 0 ≤ k < m, 0 ≤ l₀ < n
      let k := a.val / 2
      let l₀ := b.val / 2
      let i₀ : Fin (m + 1) := ⟨k, by omega⟩
      let j₀ : Fin (n + 1) := ⟨l₀, by omega⟩
      have hi_clamp : clampSucc m i₀ = ⟨k + 1, by omega⟩ :=
        Fin.ext (by simp [val_clampSucc, i₀]; omega)
      have hj_clamp : clampSucc n j₀ = ⟨l₀ + 1, by omega⟩ :=
        Fin.ext (by simp [val_clampSucc, j₀]; omega)
      have hc00 : digitalizeCoord m n (a, b) = (i₀, j₀) := by
        have hna : ¬ IsAdjustedCoord m n a.val b.val := by rw [isAdjustedCoord_iff]; omega
        ext <;> simp [digitalizeCoord, hna, i₀, j₀, k, l₀]
      have hc10 : digitalizeCoord m n (⟨a.val + 1, by omega⟩, b) = (clampSucc m i₀, j₀) := by
        have hna : ¬ IsAdjustedCoord m n (a.val + 1) b.val := by rw [isAdjustedCoord_iff]; omega
        ext <;> simp [digitalizeCoord, hna, hi_clamp, j₀, k, l₀]; omega
      have hc11 : digitalizeCoord m n (⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩) =
          (clampSucc m i₀, clampSucc n j₀) := by
        have hna : ¬ IsAdjustedCoord m n (a.val + 1) (b.val + 1) := by
          rw [isAdjustedCoord_iff]; omega
        ext <;> simp [digitalizeCoord, hna, hi_clamp, hj_clamp, k, l₀] <;> omega
      by_cases hadj : IsAdjustedCoord m n a.val (b.val + 1)
      · have hc01 : digitalizeCoord m n (a, ⟨b.val + 1, by omega⟩) = (i₀, j₀) := by
          ext <;> simp [digitalizeCoord, hadj, i₀, j₀, k, l₀]; omega
        refine ⟨rectLowerTriangle m n i₀ j₀, rectLowerTriangle_mem_rectTriangulation m n i₀ j₀,
          fun f v hv ↦ ?_⟩
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
        rw [digitalizeVertex_eq_apply_digitalizeCoord]
        rw [mem_rectUnitBlock, ha_clamp, hb_clamp] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [hc00]; exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inl rfl))
        · rw [hc10]
          exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inl rfl)))
        · rw [hc01]; exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inl rfl))
        · rw [hc11]
          exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inr rfl)))
      · have hc01 : digitalizeCoord m n (a, ⟨b.val + 1, by omega⟩) = (i₀, clampSucc n j₀) := by
          ext <;> simp [digitalizeCoord, hadj, i₀, hj_clamp, k, l₀]; omega
        have hcases : k = 0 ∨ k + 1 = m ∨ l₀ = 0 ∨ l₀ + 1 = n := by
          rw [isAdjustedCoord_iff] at hadj; omega
        rcases hcases with hk0 | hkm | hl0 | hln
        · refine ⟨rectLowerTriangle m n i₀ j₀,
            rectLowerTriangle_mem_rectTriangulation m n i₀ j₀, fun f v hv ↦ ?_⟩
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          rw [digitalizeVertex_eq_apply_digitalizeCoord]
          rw [mem_rectUnitBlock, ha_clamp, hb_clamp] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · rw [hc00]; exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inl rfl))
          · rw [hc10]
            exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inl rfl)))
          · have hi0 : i₀ = 0 := Fin.ext hk0
            rw [hc01, show f (i₀, clampSucc n j₀) = f (i₀, j₀) by rw [hi0]; simp]
            exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inl rfl))
          · rw [hc11]
            exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inr rfl)))
        · refine ⟨rectUpperTriangle m n i₀ j₀,
            rectUpperTriangle_mem_rectTriangulation m n i₀ j₀, fun f v hv ↦ ?_⟩
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          rw [digitalizeVertex_eq_apply_digitalizeCoord]
          rw [mem_rectUnitBlock, ha_clamp, hb_clamp] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · rw [hc00]; exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inl rfl))
          · have hilast : clampSucc m i₀ = Fin.last m := Fin.ext (by rw [hi_clamp]; exact hkm)
            rw [hc10, show f (clampSucc m i₀, j₀) = f (clampSucc m i₀, clampSucc n j₀) by
              rw [hilast]; simp]
            exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inr (Or.inr rfl)))
          · rw [hc01]
            exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inr (Or.inl rfl)))
          · rw [hc11]
            exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inr (Or.inr rfl)))
        · refine ⟨rectUpperTriangle m n i₀ j₀,
            rectUpperTriangle_mem_rectTriangulation m n i₀ j₀, fun f v hv ↦ ?_⟩
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          rw [digitalizeVertex_eq_apply_digitalizeCoord]
          rw [mem_rectUnitBlock, ha_clamp, hb_clamp] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · rw [hc00]; exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inl rfl))
          · have hj0 : j₀ = 0 := Fin.ext hl0
            rw [hc10, show f (clampSucc m i₀, j₀) = f (i₀, j₀) by rw [hj0]; simp]
            exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inl rfl))
          · rw [hc01]
            exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inr (Or.inl rfl)))
          · rw [hc11]
            exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inr (Or.inr rfl)))
        · refine ⟨rectLowerTriangle m n i₀ j₀,
            rectLowerTriangle_mem_rectTriangulation m n i₀ j₀, fun f v hv ↦ ?_⟩
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          rw [digitalizeVertex_eq_apply_digitalizeCoord]
          rw [mem_rectUnitBlock, ha_clamp, hb_clamp] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · rw [hc00]; exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inl rfl))
          · rw [hc10]
            exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inl rfl)))
          · have hjlast : clampSucc n j₀ = Fin.last n := Fin.ext (by rw [hj_clamp]; exact hln)
            rw [hc01, show f (i₀, clampSucc n j₀) = f (clampSucc m i₀, clampSucc n j₀) by
              rw [hjlast]; simp]
            exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inr rfl)))
          · rw [hc11]
            exact Finset.mem_image_of_mem f (mem_rectLowerTriangle.mpr (Or.inr (Or.inr rfl)))
    · -- Cases (2k, 2l), (2k, 2l₀ + 1), and (2k + 1, 2l) handled uniformly by rectUpperTriangle
      let i₀ : Fin (m + 1) := ⟨a.val / 2, by omega⟩
      let j₀ : Fin (n + 1) := ⟨(b.val - 1) / 2, by omega⟩
      refine ⟨rectUpperTriangle m n i₀ j₀, rectUpperTriangle_mem_rectTriangulation m n i₀ j₀,
        fun f v hv ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      rw [digitalizeVertex_eq_apply_digitalizeCoord]
      refine Finset.mem_image_of_mem f (mem_rectUpperTriangle_of_bounds ?_)
      rw [val_fst_digitalizeCoord, val_snd_digitalizeCoord]
      have hp_ab : (p.1.val = a.val ∨ p.1.val = a.val + 1) ∧
          (p.2.val = b.val ∨ p.2.val = b.val + 1) := by
        rw [mem_rectUnitBlock, ha_clamp, hb_clamp] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp
      dsimp only [i₀, j₀]
      split_ifs with hadj
      · rw [isAdjustedCoord_iff] at hadj; omega
      · omega

/-- The digitalization `D_f : (I_{2m + 1} × I_{2n + 1}, ∂(I_{2m + 1} × I_{2n + 1})) → (X, x₀)`
associated to a triangulated sphere `f : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`. -/
def digitalize {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m n : ℕ} (f : TriangulatedSphere X x₀ m n) :
    FaceSphere X x₀ (2 * m + 1) (2 * n + 1) :=
  FaceSphere.ofBlocks (digitalizeVertex f)
    (fun a b ↦ by
      obtain ⟨τ, hτ, hsub⟩ :=
        exists_mem_rectTriangulation_image_digitalizeVertex_subset (X := X) (x₀ := x₀) m n a b
      exact (X.isRelLowerSet_faces (f.map_face hτ)).2 (hsub f)
        ((rectUnitBlock_nonempty (2 * m + 1) (2 * n + 1) a b).image _))
    (fun p hp ↦ by
      refine digitalizeVertex_eq_basepoint_of_strip f p ?_
      rcases mem_vertices_rectBoundary.mp hp with (h | h) | (h | h)
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr (Or.inl (by simp [h])))
      · exact Or.inr (Or.inr (Or.inr (by simp [h]))))

@[simp, grind =]
theorem digitalize_apply {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m n : ℕ} (f : TriangulatedSphere X x₀ m n)
    (p : Fin (2 * m + 2) × Fin (2 * n + 2)) :
    digitalize f p = digitalizeVertex f p :=
  FaceSphere.ofBlocks_apply _ _ _ p

/-- Digitalizing the constant triangulated sphere at `x₀` yields the constant face sphere at
`x₀`. -/
@[simp]
theorem digitalize_const {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) (m n : ℕ) :
    digitalize (TriangulatedSphere.const X x₀ m n) =
      FaceSphere.const X x₀ (2 * m + 1) (2 * n + 1) := by
  ext p
  rw [digitalize_apply, FaceSphere.const_apply]
  dsimp only [digitalizeVertex]
  split_ifs <;> simp

/-- Contiguous triangulated spheres `g ~ g'` on `I_{m, n}` digitalize to contiguous face spheres
`D_g ~ D_{g'}` on `I_{2m + 1} × I_{2n + 1}`. -/
theorem TriangulatedSphere.AreContiguous.digitalize {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {g g' : TriangulatedSphere X x₀ m n} (h : g.AreContiguous g') :
    (Papers.arxiv_2503_23651.digitalize g).AreContiguous
      (Papers.arxiv_2503_23651.digitalize g') := by
  rw [FaceSphere.areContiguous_iff_rectUnitBlock]
  intro a b
  obtain ⟨τ, hτ, hsub⟩ :=
    exists_mem_rectTriangulation_image_digitalizeVertex_subset (X := X) (x₀ := x₀) m n a b
  have hτ_mem : τ.image g ∪ τ.image g' ∈ X := by
    simpa using (TriangulatedSphere.areContiguous_def.mp h) hτ
  have hne : ((rectUnitBlock (2 * m + 1) (2 * n + 1) a b).image
      (Papers.arxiv_2503_23651.digitalize g) ∪
      (rectUnitBlock (2 * m + 1) (2 * n + 1) a b).image
        (Papers.arxiv_2503_23651.digitalize g')).Nonempty :=
    ((rectUnitBlock_nonempty (2 * m + 1) (2 * n + 1) a b).image _).mono Finset.subset_union_left
  refine (X.isRelLowerSet_faces hτ_mem).2 (Finset.union_subset_union ?_ ?_) hne
  · simpa [Finset.image_congr fun p _ ↦ digitalize_apply g p] using hsub g
  · simpa [Finset.image_congr fun p _ ↦ digitalize_apply g' p] using hsub g'

/-- Contiguity-equivalent triangulated spheres `g ≃ g'` on `I_{m, n}` digitalize to
contiguity-equivalent face spheres `D_g ≃ D_{g'}` on `I_{2m + 1} × I_{2n + 1}`. -/
theorem TriangulatedSphere.ContiguityEquiv.digitalize {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    {g g' : TriangulatedSphere X x₀ m n} (h : g.ContiguityEquiv g') :
    (Papers.arxiv_2503_23651.digitalize g).ContiguityEquiv
      (Papers.arxiv_2503_23651.digitalize g') := by
  rw [TriangulatedSphere.contiguityEquiv_def] at h
  rw [FaceSphere.contiguityEquiv_def]
  exact Relation.ReflTransGen.lift Papers.arxiv_2503_23651.digitalize
    (fun _ _ hab ↦ TriangulatedSphere.AreContiguous.digitalize hab) g g' h

/-! ### 4. Contiguity `f ∘ γ ~ D_f ∘ E` -/

/-- For every triangulated sphere `f : (I_{m, n}, ∂I_{m, n}) → (X, x₀)`, the maps `f ∘ γ` and
`D_f ∘ E` on `(I_{2m + 1, 2n + 1}, ∂I_{2m + 1, 2n + 1})` are contiguous. -/
theorem areContiguous_compGamma_digitalize {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : TriangulatedSphere X x₀ m n) :
    f.compGamma.AreContiguous (digitalize f).toTriangulatedSphere := by
  rw [TriangulatedSphere.areContiguous_def, PreAbstractSimplicialComplex.areContiguous_iff]
  intro τ hτ
  change τ ∈ rectTriangulation (2 * m + 1) (2 * n + 1) at hτ
  by_cases hex : ∃ p₀ ∈ τ, IsAdjustedCoord m n p₀.1.val p₀.2.val
  · obtain ⟨p₀, hp₀, hadj⟩ := hex
    obtain ⟨hp1_odd, hp2_even, hk_lo, hk_hi, hl_lo, hl_hi⟩ := (isAdjustedCoord_iff _ _ _ _).mp hadj
    let i₀ : Fin (m + 1) := ⟨p₀.1.val / 2, by omega⟩
    let j₀ : Fin (n + 1) := ⟨p₀.2.val / 2 - 1, by omega⟩
    obtain ⟨⟨hne, hstep⟩, hchain⟩ := mem_rectTriangulation.mp hτ
    have hgamma_mem : ∀ q ∈ τ, gammaMap m n q ∈ rectUpperTriangle m n i₀ j₀ := by
      intro q hq
      have hqp := hstep q hq p₀ hp₀
      refine mem_rectUpperTriangle_of_bounds ?_
      rcases eq_or_ne q p₀ with rfl | hne_qp
      · simp [i₀, j₀]; omega
      · rcases hchain hq hp₀ hne_qp with hle | hge
        · have h1 := Fin.le_def.mp hle.1; have h2 := Fin.le_def.mp hle.2
          simp [i₀, j₀]; omega
        · have h1 := Fin.le_def.mp hge.1; have h2 := Fin.le_def.mp hge.2
          simp [i₀, j₀]; omega
    have hsub : τ.image f.compGamma.toSimplicialMap ∪
        τ.image (digitalize f).toTriangulatedSphere.toSimplicialMap ⊆
        (rectUpperTriangle m n i₀ j₀).image f := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        simpa using Finset.mem_image_of_mem f (hgamma_mem q hq)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        rcases eq_or_ne q p₀ with rfl | hne_qp
        · simp only [TriangulatedSphere.toSimplicialMap_apply,
            FaceSphere.toTriangulatedSphere_apply, digitalize_apply, digitalizeVertex, hadj,
            ↓reduceDIte]
          exact Finset.mem_image_of_mem f (mem_rectUpperTriangle.mpr (Or.inl rfl))
        · have hqp := hstep q hq p₀ hp₀
          have hna : ¬ IsAdjustedCoord m n q.1.val q.2.val := by
            rw [isAdjustedCoord_iff]; intro _; apply hne_qp; ext <;> omega
          simpa [digitalizeVertex, hna] using Finset.mem_image_of_mem f (hgamma_mem q hq)
    exact (X.isRelLowerSet_faces
      (f.map_face (rectUpperTriangle_mem_rectTriangulation m n i₀ j₀))).2 hsub
      ((hne.image _).mono Finset.subset_union_left)
  · push Not at hex
    have heq : τ.image (digitalize f).toTriangulatedSphere.toSimplicialMap =
        τ.image f.compGamma.toSimplicialMap :=
      Finset.image_congr fun q hq ↦ by simp [digitalizeVertex, hex q hq]
    rw [heq, Finset.union_idempotent]
    exact f.compGamma.map_face hτ

/-! ### 5. Extension-Contiguity Equivalence `D_{g ∘ E} ≈ g` -/

/-- Dimension identity `m + (m + 1) = 2 * m + 1`. -/
theorem doubleMulEq (m : ℕ) : m + (m + 1) = 2 * m + 1 := by omega

/-- Shrinking sequence `α_0 ∘ α_2 ∘ ⋯ ∘ α_{2m} : I_{m + (m + 1)} → I_m` sending `a ↦ ⌊a / 2⌋`. -/
def doubleShrinkSeq (m : ℕ) : IntervalShrinkSeq m (m + 1) :=
  ((subdivideShrinkSeq 2 m Nat.zero_lt_two).castLen (Nat.mul_one m)).snoc (Fin.last (m + m))

@[simp]
theorem val_toSimplicialMap_doubleShrinkSeq (m : ℕ) (a : Fin (m + (m + 1) + 1)) :
    ((doubleShrinkSeq m).toSimplicialMap a : ℕ) = a.val / 2 := by
  have ha := a.isLt
  rw [doubleShrinkSeq, IntervalShrinkSeq.toSimplicialMap_snoc, SimplicialMap.comp_apply,
    IntervalShrinkSeq.val_toSimplicialMap_castLen, val_toSimplicialMap_subdivideShrinkSeq]
  simp only [Fin.val_cast, val_intervalShrink_apply, Fin.val_last]
  split_ifs <;> omega

/-- Contiguity `D_{g ∘ E} ~ g ∘ (α_I × α_J)` on `I_{2m + 1} × I_{2n + 1}` where `α_I` and `α_J`
double every column and row via `doubleShrinkSeq`. -/
theorem areContiguous_digitalize_toTriangulatedSphere_compShrinkSeq
    {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : FaceSphere X x₀ m n) :
    (digitalize g.toTriangulatedSphere).AreContiguous
      ((g.compShrinkSeq (doubleShrinkSeq m) (doubleShrinkSeq n)).cast
        (doubleMulEq m) (doubleMulEq n)) := by
  let gDouble := (g.compShrinkSeq (doubleShrinkSeq m) (doubleShrinkSeq n)).cast
    (doubleMulEq m) (doubleMulEq n)
  have hgDouble : ∀ q : Fin (2 * m + 2) × Fin (2 * n + 2), gDouble q = g (gammaMap m n q) := by
    intro q
    simp only [gDouble, FaceSphere.cast_apply, FaceSphere.compShrinkSeq_apply]
    exact congrArg g (by ext <;> simp)
  rw [FaceSphere.areContiguous_iff_rectUnitBlock]
  intro a b
  let B := rectUnitBlock (2 * m + 1) (2 * n + 1) a b
  by_cases hex : ∃ p₀ ∈ B, IsAdjustedCoord m n p₀.1.val p₀.2.val
  · obtain ⟨p₀, hp₀, hadj⟩ := hex
    obtain ⟨hp1_odd, hp2_even, hk_lo, hk_hi, hl_lo, hl_hi⟩ := (isAdjustedCoord_iff _ _ _ _).mp hadj
    let k := p₀.1.val / 2
    let l := p₀.2.val / 2
    let i₀ : Fin (m + 1) := ⟨k, by omega⟩
    let j₀ : Fin (n + 1) := ⟨l - 1, by omega⟩
    have hi_clamp : clampSucc m i₀ = ⟨k + 1, by omega⟩ :=
      Fin.ext (by simp [val_clampSucc, i₀]; omega)
    have hj_clamp : clampSucc n j₀ = ⟨l, by omega⟩ :=
      Fin.ext (by simp [val_clampSucc, j₀]; omega)
    obtain ⟨hne, hstep⟩ := mem_rectComplex.mp (rectUnitBlock_mem_rectComplex _ _ a b)
    have hgamma_mem : ∀ q ∈ B, gammaMap m n q ∈ rectUnitBlock m n i₀ j₀ := by
      intro q hq
      have hqp := hstep q hq p₀ hp₀
      rw [mem_rectUnitBlock]
      rcases (show q.1.val / 2 = k ∨ q.1.val / 2 = k + 1 by omega) with h1 | h1 <;>
        rcases (show q.2.val / 2 = l - 1 ∨ q.2.val / 2 = l by omega) with h2 | h2
      · exact Or.inl (by ext <;> simp [i₀, j₀, h1, h2])
      · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [i₀, hj_clamp, h1, h2])))
      · exact Or.inr (Or.inl (by ext <;> simp [hi_clamp, j₀, h1, h2]))
      · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [hi_clamp, hj_clamp, h1, h2])))
    have hsub : B.image (digitalize g.toTriangulatedSphere) ∪ B.image gDouble ⊆
        (rectUnitBlock m n i₀ j₀).image g := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        rcases eq_or_ne q p₀ with rfl | hne_qp
        · simp only [digitalize_apply, digitalizeVertex, hadj, ↓reduceDIte,
            FaceSphere.toTriangulatedSphere_apply]
          exact Finset.mem_image_of_mem g (mem_rectUnitBlock.mpr (Or.inl rfl))
        · have hqp := hstep q hq p₀ hp₀
          have hna : ¬ IsAdjustedCoord m n q.1.val q.2.val := by
            rw [isAdjustedCoord_iff]; intro _; apply hne_qp; ext <;> omega
          simpa [digitalizeVertex, hna] using Finset.mem_image_of_mem g (hgamma_mem q hq)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        rw [hgDouble q]
        exact Finset.mem_image_of_mem g (hgamma_mem q hq)
    exact (X.isRelLowerSet_faces (g.map_face (rectUnitBlock_mem_rectComplex m n i₀ j₀))).2 hsub
      ((hne.image _).mono Finset.subset_union_left)
  · push Not at hex
    have heq : B.image (digitalize g.toTriangulatedSphere) = B.image gDouble :=
      Finset.image_congr fun q hq ↦ by
        rw [hgDouble q]; simp [digitalizeVertex, hex q hq]
    rw [heq, Finset.union_idempotent]
    exact gDouble.map_face (rectUnitBlock_mem_rectComplex _ _ a b)

/-- Contiguity equivalence `D_{g ∘ E} ≃ g ∘ (α_m^{m + 1} × α_n^{n + 1})` on
`I_{2m + 1} × I_{2n + 1}`. -/
theorem contiguityEquiv_digitalize_toTriangulatedSphere_trivialExt
    {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : FaceSphere X x₀ m n) :
    (digitalize g.toTriangulatedSphere).ContiguityEquiv
      ((g.trivialExt (m + 1) (n + 1)).cast (doubleMulEq m) (doubleMulEq n)) := by
  refine (FaceSphere.ContiguityEquiv.of_areContiguous
    (areContiguous_digitalize_toTriangulatedSphere_compShrinkSeq g)).trans ?_
  rw [FaceSphere.trivialExt_def, FaceSphere.extend_def]
  exact (g.contiguityEquiv_compShrinkSeq
    (doubleShrinkSeq m) (.iter m (Fin.last m) (m + 1))
    (doubleShrinkSeq n) (.iter n (Fin.last n) (n + 1))).cast (doubleMulEq m) (doubleMulEq n)

/-- For every face sphere `g : (I_m × I_n, ∂(I_m × I_n)) → (X, x₀)`, the digitalized bridge
pullback `D_{g ∘ E}` is extension-contiguity equivalent to `g` (`D_{g ∘ E} ≈ g`). -/
theorem extContiguityEquiv_digitalize_toTriangulatedSphere
    {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (g : FaceSphere X x₀ m n) :
    ExtContiguityEquiv (digitalize g.toTriangulatedSphere) g :=
  (ExtContiguityEquiv.of_contiguityEquiv
    (contiguityEquiv_digitalize_toTriangulatedSphere_trivialExt g)).trans
    ((ExtContiguityEquiv.of_cast (doubleMulEq m) (doubleMulEq n) _).trans
      (ExtContiguityEquiv.of_trivialExt g (m + 1) (n + 1)))

end Papers.arxiv_2503_23651

end
