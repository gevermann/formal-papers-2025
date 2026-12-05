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

/-!
# The Face Group `F(X, x₀)` of a Based Simplicial Complex

This module formalizes the first part of Section 4 (lines 566–958) of Lupton, Scoville, and
Staecker (`arXiv:2503.23651v2`) under standard Lean axioms: the face group `FaceGroup X x₀` as the
quotient of face spheres of all rectangular sizes modulo extension-contiguity equivalence, the
diagonal block multiplication `f · g` (`FaceSphere.mul`), well-definedness under
extension-contiguity equivalence (Proposition 4.2), the group structure via horizontal reflection
`f̃(i, j) = f(m - i, j)` (`FaceSphere.inv`), side-by-side concatenation `f | g`
(`FaceSphere.horizConcat`), and symmetric column reductions `g_r` (`symmColSphere`) (Theorem 4.3),
and commutativity via the direct four-step local rectangular sliding argument (Theorem 4.4).

## Main declarations

- `Papers.arxiv_2503_23651.FaceGroup`, `Papers.arxiv_2503_23651.FaceGroup.mk`:
  the face group `F(X, x₀)` and the quotient map `f ↦ [f]`.
- `Papers.arxiv_2503_23651.FaceSphere.mul`, `Papers.arxiv_2503_23651.ExtContiguityEquiv.mul`:
  diagonal block product `f · g` of face spheres and its invariance under `ExtContiguityEquiv`.
- `Papers.arxiv_2503_23651.FaceSphere.inv`, `Papers.arxiv_2503_23651.FaceSphere.horizConcat`,
  `Papers.arxiv_2503_23651.symmColSphere`,
  `Papers.arxiv_2503_23651.FaceSphere.extContiguityEquiv_mul_inv`:
  horizontal reflection `f̃`, side-by-side concatenation `f | g`, symmetric column reductions
  `g_r`, and the right-inverse proof `f · f̃ ≈ c_{x₀}`.
- `Papers.arxiv_2503_23651.FaceSphere.contiguityEquiv_mul_comm`,
  `Papers.arxiv_2503_23651.instCommGroupFaceGroup`:
  direct combinatorial commutativity `f · g ≃ g · f` and the `CommGroup (FaceGroup X x₀)`
  instance.

## Source correspondence

- Definition 4.1 & binary operation `f · g`
  (`main.tex`, lines 570–608):
  `FaceGroup`, `FaceGroup.mk`, `FaceGroup.mk_eq_mk_iff`, `FaceSphere.mul`.
- `\label{prop: operation well-defined}` (`main.tex`,
  lines 610–666):
  `FaceSphere.ContiguityEquiv.mul`, `FaceSphere.trivialExt_mul_eq_compShrinkSeq`,
  `ExtContiguityEquiv.mul`.
- `\label{thm: group}` (`main.tex`, lines 670–885):
  `FaceSphere.mul_assoc`, `FaceSphere.mul_const_zero`, `FaceSphere.const_zero_mul`,
  `FaceSphere.inv`, `FaceSphere.horizConcat`, `FaceSphere.extContiguityEquiv_mul_horizConcat`,
  `symmColSphere`, `areContiguous_symmColSphere_extend`, `extContiguityEquiv_symmColSphere_pred`,
  `FaceSphere.extContiguityEquiv_mul_inv`.
- `\label{thm: Face group abelian}` (`main.tex`, lines 889–957):
  `FaceSphere.contiguityEquiv_mul_comm`, `instCommGroupFaceGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-! ### 1. Definition of `FaceGroup` and Diagonal Multiplication `FaceSphere.mul` -/

/-- The **face group** `F(X, x₀)` of a based abstract simplicial complex `(X, x₀)`: equivalence
classes of face spheres `(I_m × I_n, ∂(I_m × I_n)) → (X, x₀)` across all rectangular dimensions
modulo extension-contiguity equivalence `ExtContiguityEquiv`. -/
def FaceGroup {ι : Type*} [DecidableEq ι] (X : AbstractSimplicialComplex ι) (x₀ : ι) : Type _ :=
  Quotient (faceSphereSetoid X x₀)

namespace FaceGroup

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- The equivalence class `[f] ∈ FaceGroup X x₀` of a face sphere `f : FaceSphere X x₀ m n`. -/
def mk {m n : ℕ} (f : FaceSphere X x₀ m n) : FaceGroup X x₀ :=
  Quotient.mk (faceSphereSetoid X x₀) ⟨m, n, f⟩

/-- Two face spheres represent the same element of `FaceGroup X x₀` iff they are
extension-contiguity equivalent. -/
@[simp] theorem mk_eq_mk_iff {m₁ n₁ m₂ n₂ : ℕ}
    {f : FaceSphere X x₀ m₁ n₁} {g : FaceSphere X x₀ m₂ n₂} :
    mk f = mk g ↔ ExtContiguityEquiv f g :=
  (Quotient.eq (r := faceSphereSetoid X x₀)).trans (faceSphereSetoid_equiv _ _)

/-- Induction principle for predicates on `FaceGroup X x₀`. -/
@[elab_as_elim]
theorem ind {motive : FaceGroup X x₀ → Prop}
    (h : ∀ {m n : ℕ} (f : FaceSphere X x₀ m n), motive (mk f)) (x : FaceGroup X x₀) :
    motive x :=
  Quotient.inductionOn x fun ⟨_, _, f⟩ ↦ h f

/-- Every element of `FaceGroup X x₀` is represented by some face sphere. -/
theorem exists_rep (x : FaceGroup X x₀) :
    ∃ (m n : ℕ) (f : FaceSphere X x₀ m n), x = mk f :=
  ind (fun {m n} f ↦ ⟨m, n, f, rfl⟩) x

/-- Lift an `ExtContiguityEquiv`-invariant family of maps out of `FaceSphere` to
`FaceGroup X x₀`. -/
def lift {α : Type*} (F : ∀ {m n : ℕ}, FaceSphere X x₀ m n → α)
    (hF : ∀ {m₁ n₁ m₂ n₂ : ℕ} {f : FaceSphere X x₀ m₁ n₁} {g : FaceSphere X x₀ m₂ n₂},
      ExtContiguityEquiv f g → F f = F g) : FaceGroup X x₀ → α :=
  Quotient.lift (fun a : SigmaFaceSphere X x₀ ↦ F a.2.2)
    fun _ _ hab ↦ hF ((faceSphereSetoid_equiv _ _).mp hab)

@[simp] theorem lift_mk {α : Type*} (F : ∀ {m n : ℕ}, FaceSphere X x₀ m n → α)
    (hF : ∀ {m₁ n₁ m₂ n₂ : ℕ} {f : FaceSphere X x₀ m₁ n₁} {g : FaceSphere X x₀ m₂ n₂},
      ExtContiguityEquiv f g → F f = F g)
    {m n : ℕ} (f : FaceSphere X x₀ m n) : lift F hF (mk f) = F f := by rfl

@[simp] theorem mk_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (f : FaceSphere X x₀ m n) : mk (f.cast hm hn) = mk f :=
  mk_eq_mk_iff.mpr (ExtContiguityEquiv.of_cast hm hn f)

@[simp] theorem mk_trivialExt {m n : ℕ} (f : FaceSphere X x₀ m n) (r s : ℕ) :
    mk (f.trivialExt r s) = mk f :=
  mk_eq_mk_iff.mpr (ExtContiguityEquiv.of_trivialExt f r s)

@[simp] theorem mk_extend {m n : ℕ} (f : FaceSphere X x₀ m n)
    (i : Fin (m + 1)) (r : ℕ) (j : Fin (n + 1)) (s : ℕ) :
    mk (f.extend i r j s) = mk f :=
  mk_eq_mk_iff.mpr (ExtContiguityEquiv.of_extend f i r j s)

end FaceGroup

namespace FaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

private theorem extend_zero_apply {m n : ℕ} (f : FaceSphere X x₀ m n) (r s : ℕ)
    (p : Fin (m + r + 1) × Fin (n + s + 1)) :
    f.extend 0 r 0 s p =
      if h : r ≤ p.1.val ∧ s ≤ p.2.val then
        f (⟨p.1.val - r, by have := p.1.isLt; omega⟩,
          ⟨p.2.val - s, by have := p.2.isLt; omega⟩)
      else x₀ := by
  rw [extend_apply]
  by_cases hr : r ≤ p.1.val
  · by_cases hs : s ≤ p.2.val
    · split_ifs with h
      · apply congrArg f
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · rw [val_intervalShrinkIter_apply]
          split_ifs with h₁ h₂ <;> simp only [Fin.val_zero] at * <;> omega
        · rw [val_intervalShrinkIter_apply]
          split_ifs with h₁ h₂ <;> simp only [Fin.val_zero] at * <;> omega
      · exact False.elim (h ⟨hr, hs⟩)
    · split_ifs with h
      · exact False.elim (hs h.2)
      · have hj : intervalShrinkIter n 0 s p.2 = 0 := by
          apply Fin.ext; rw [val_intervalShrinkIter_apply, Fin.val_zero]
          split_ifs with h₁ h₂
          · omega
          · rfl
          · omega
        rw [hj, f.apply_zero_right]
  · split_ifs with h
    · exact False.elim (hr h.1)
    · have hi : intervalShrinkIter m 0 r p.1 = 0 := by
        apply Fin.ext; rw [val_intervalShrinkIter_apply, Fin.val_zero]
        split_ifs with h₁ h₂
        · omega
        · rfl
        · omega
      rw [hi, f.apply_zero_left]

private theorem subRect_boundary_of_forall {m n p q r s : ℕ}
    (hpq : p ≤ q) (hqm : q ≤ m) (hrs : r ≤ s) (hsn : s ≤ n) (f : FaceSphere X x₀ m n)
    (h : ∀ u : Fin (m + 1) × Fin (n + 1),
      p ≤ u.1.val → u.1.val ≤ q → r ≤ u.2.val → u.2.val ≤ s →
      (u.1.val = p ∨ u.1.val = q ∨ u.2.val = r ∨ u.2.val = s) → f u = x₀) :
    ∀ u ∈ (rectBoundary (q - p) (s - r)).vertices,
      f (subRectEmbed hpq hqm hrs hsn u) = x₀ :=
  (forall_subRectEmbed_rectBoundary_iff hpq hqm hrs hsn (P := fun w ↦ f w = x₀)).mpr h

private def mulFun {m n r s : ℕ} (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s)
    (p : Fin (m + r + 2) × Fin (n + s + 2)) : ι :=
  if h₁ : p.1.val ≤ m ∧ p.2.val ≤ n then
    f (⟨p.1.val, Nat.lt_succ_of_le h₁.1⟩, ⟨p.2.val, Nat.lt_succ_of_le h₁.2⟩)
  else if h₂ : m + 1 ≤ p.1.val ∧ n + 1 ≤ p.2.val then
    g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩,
      ⟨p.2.val - (n + 1), by have := p.2.isLt; omega⟩)
  else x₀

private theorem mulFun_eq_basepoint_of_not_boxes {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s)
    {i : Fin (m + r + 2)} {j : Fin (n + s + 2)}
    (hnot₁ : ¬ (i.val < m ∧ j.val < n)) (hnot₂ : ¬ (m + 1 ≤ i.val ∧ n + 1 ≤ j.val))
    {u : Fin (m + r + 2) × Fin (n + s + 2)}
    (hu : u ∈ rectUnitBlock (m + r + 1) (n + s + 1) i j) :
    mulFun f g u = x₀ := by
  have hub : i.val ≤ u.1.val ∧ u.1.val ≤ i.val + 1 ∧ j.val ≤ u.2.val ∧ u.2.val ≤ j.val + 1 := by
    have := i.isLt; have := j.isLt
    rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
      simp only [val_clampSucc] <;> omega
  dsimp only [mulFun]
  split_ifs with h₁ h₂
  · rcases (show u.1.val = m ∨ u.2.val = n by omega) with hm | hn
    · rw [show (⟨u.1.val, Nat.lt_succ_of_le h₁.1⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hm,
        f.apply_last_left]
    · rw [show (⟨u.2.val, Nat.lt_succ_of_le h₁.2⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hn,
        f.apply_last_right]
  · rcases (show u.1.val = m + 1 ∨ u.2.val = n + 1 by omega) with hm | hn
    · rw [show (⟨u.1.val - (m + 1), _⟩ : Fin (r + 1)) = 0 from Fin.ext (by simp [hm]),
        g.apply_zero_left]
    · rw [show (⟨u.2.val - (n + 1), _⟩ : Fin (s + 1)) = 0 from Fin.ext (by simp [hn]),
        g.apply_zero_right]
  · rfl

/-- The diagonal block product `f · g : FaceSphere X x₀ (m + r + 1) (n + s + 1)` placing `f` on
`[0, m] × [0, n]`, `g ∘ T_{m + 1, n + 1}` on `[m + 1, m + r + 1] × [n + 1, n + s + 1]`, and `x₀`
elsewhere. -/
def mul {m n r s : ℕ} (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) :
    FaceSphere X x₀ (m + r + 1) (n + s + 1) :=
  ofBlocks (mulFun f g)
    (fun i j ↦ by
      by_cases h₁ : i.val < m ∧ j.val < n
      · let i₀ : Fin (m + 1) := ⟨i.val, by omega⟩
        let j₀ : Fin (n + 1) := ⟨j.val, by omega⟩
        have hsub : (rectUnitBlock (m + r + 1) (n + s + 1) i j).image (mulFun f g) ⊆
            (rectUnitBlock m n i₀ j₀).image f := by
          intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have hu_le : u.1.val ≤ m ∧ u.2.val ≤ n := by
            rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
              simp only [val_clampSucc] <;> omega
          have heval : mulFun f g u =
              f (⟨u.1.val, Nat.lt_succ_of_le hu_le.1⟩, ⟨u.2.val, Nat.lt_succ_of_le hu_le.2⟩) := by
            dsimp only [mulFun]; split_ifs; rfl
          rw [heval]
          refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
          rw [mem_rectUnitBlock] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) (Fin.ext rfl)))
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext rfl) (Fin.ext (by simp [j₀]; omega)))))
          · exact Or.inr (Or.inr (Or.inr
              (Prod.ext (Fin.ext (by simp [i₀]; omega)) (Fin.ext (by simp [j₀]; omega)))))
        exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n i₀ j₀))).2
          hsub ((rectUnitBlock_nonempty _ _ i j).image _)
      · by_cases h₂ : m + 1 ≤ i.val ∧ n + 1 ≤ j.val
        · let i₀ : Fin (r + 1) := ⟨i.val - (m + 1), by have := i.isLt; omega⟩
          let j₀ : Fin (s + 1) := ⟨j.val - (n + 1), by have := j.isLt; omega⟩
          have hsub : (rectUnitBlock (m + r + 1) (n + s + 1) i j).image (mulFun f g) ⊆
              (rectUnitBlock r s i₀ j₀).image g := by
            intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            have hu_ge : m + 1 ≤ u.1.val ∧ n + 1 ≤ u.2.val := by
              rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
                simp only [val_clampSucc] <;> omega
            have heval : mulFun f g u =
                g (⟨u.1.val - (m + 1), by have := u.1.isLt; omega⟩,
                  ⟨u.2.val - (n + 1), by have := u.2.isLt; omega⟩) := by
              dsimp only [mulFun]; split_ifs <;> first | rfl | omega
            rw [heval]
            refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
            have hilt := i.isLt; have hjlt := j.isLt
            rw [mem_rectUnitBlock] at hu ⊢
            rcases hu with rfl | rfl | rfl | rfl
            · exact Or.inl (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
            · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) (Fin.ext rfl)))
            · exact Or.inr (Or.inr (Or.inl
                (Prod.ext (Fin.ext rfl) (Fin.ext (by simp [j₀]; omega)))))
            · exact Or.inr (Or.inr (Or.inr
                (Prod.ext (Fin.ext (by simp [i₀]; omega)) (Fin.ext (by simp [j₀]; omega)))))
          exact (X.isRelLowerSet_faces (g.map_face (rectUnitBlock_mem_rectComplex r s i₀ j₀))).2
            hsub ((rectUnitBlock_nonempty _ _ i j).image _)
        · have hsub : (rectUnitBlock (m + r + 1) (n + s + 1) i j).image (mulFun f g) ⊆ {x₀} := by
            intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_singleton.mpr (mulFun_eq_basepoint_of_not_boxes f g h₁ h₂ hu)
          exact (X.isRelLowerSet_faces (X.singleton_mem x₀)).2 hsub
            ((rectUnitBlock_nonempty _ _ i j).image _))
    (fun p hp ↦ by
      have hp1lt := p.1.isLt; have hp2lt := p.2.isLt
      dsimp only [mulFun]
      rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
      · have hp1 : p.1.val = 0 := congrArg Fin.val h₁
        split_ifs with ha hb
        · rw [show (⟨p.1.val, Nat.lt_succ_of_le ha.1⟩ : Fin (m + 1)) = 0 from Fin.ext hp1,
            f.apply_zero_left]
        · omega
        · rfl
      · have hp1 : p.1.val = m + r + 1 := congrArg Fin.val h₁
        split_ifs with ha hb
        · omega
        · rw [show (⟨p.1.val - (m + 1), _⟩ : Fin (r + 1)) = Fin.last r from
            Fin.ext (by simp [hp1]), g.apply_last_left]
        · rfl
      · have hp2 : p.2.val = 0 := congrArg Fin.val h₂
        split_ifs with ha hb
        · rw [show (⟨p.2.val, Nat.lt_succ_of_le ha.2⟩ : Fin (n + 1)) = 0 from Fin.ext hp2,
            f.apply_zero_right]
        · omega
        · rfl
      · have hp2 : p.2.val = n + s + 1 := congrArg Fin.val h₂
        split_ifs with ha hb
        · omega
        · rw [show (⟨p.2.val - (n + 1), _⟩ : Fin (s + 1)) = Fin.last s from
            Fin.ext (by simp [hp2]), g.apply_last_right]
        · rfl)

@[simp, grind =] theorem mul_apply {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s)
    (p : Fin (m + r + 2) × Fin (n + s + 2)) :
    f.mul g p =
      if h₁ : p.1.val ≤ m ∧ p.2.val ≤ n then
        f (⟨p.1.val, Nat.lt_succ_of_le h₁.1⟩, ⟨p.2.val, Nat.lt_succ_of_le h₁.2⟩)
      else if h₂ : m + 1 ≤ p.1.val ∧ n + 1 ≤ p.2.val then
        g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩,
          ⟨p.2.val - (n + 1), by have := p.2.isLt; omega⟩)
      else x₀ :=
  ofBlocks_apply _ _ _ p

/-! ### 2. Proposition 4.2: Well-Definedness of Multiplication -/

/-- Decompose `(f.trivialExt p q).mul (g.trivialExt p' q')` as `(f.mul g)` precomposed with the
composite shrinking sequences `(α_m^p ∘ α_{m+p+r+1}^{p'}) × (α_n^q ∘ α_{n+q+s+1}^{q'})`. -/
theorem trivialExt_mul_eq_compShrinkSeq {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) (p q p' q' : ℕ) :
    (f.trivialExt p q).mul (g.trivialExt p' q') =
      ((f.mul g).compShrinkSeq
        ((IntervalShrinkSeq.iter (m + r + 1) ⟨m, by omega⟩ p).append
          (IntervalShrinkSeq.iter (m + r + 1 + p) (Fin.last (m + r + 1 + p)) p'))
        ((IntervalShrinkSeq.iter (n + s + 1) ⟨n, by omega⟩ q).append
          (IntervalShrinkSeq.iter (n + s + 1 + q) (Fin.last (n + s + 1 + q)) q'))).cast
        (by omega) (by omega) := by
  have shrink_coord : ∀ (a b c d : ℕ) (t : Fin ((a + d) + (b + c) + 2)),
      (intervalShrinkIter (a + b + 1) ⟨a, by omega⟩ d
        (intervalShrinkIter (a + b + 1 + d) (Fin.last (a + b + 1 + d)) c
          (t.cast (by omega))) : ℕ) =
        if t.val ≤ a then t.val
        else if t.val ≤ a + d then a
        else if t.val ≤ a + d + b + 1 then t.val - d
        else a + b + 1 := by
    intro a b c d t; have := t.isLt
    rw [val_intervalShrinkIter_apply, val_intervalShrinkIter_last_apply]
    simp only [Fin.val_cast]
    split_ifs <;> omega
  ext u
  rw [cast_apply, compShrinkSeq_apply, IntervalShrinkSeq.toSimplicialMap_append_apply,
    IntervalShrinkSeq.toSimplicialMap_append_apply,
    ← intervalShrinkIter_def, ← intervalShrinkIter_def,
    ← intervalShrinkIter_def, ← intervalShrinkIter_def]
  change (f.trivialExt p q).mul (g.trivialExt p' q') u =
    f.mul g
      (intervalShrinkIter (m + r + 1) ⟨m, by omega⟩ p
        (intervalShrinkIter (m + r + 1 + p) (Fin.last (m + r + 1 + p)) p' (u.1.cast (by omega))),
       intervalShrinkIter (n + s + 1) ⟨n, by omega⟩ q
        (intervalShrinkIter (n + s + 1 + q) (Fin.last (n + s + 1 + q)) q' (u.2.cast (by omega))))
  have hx : (intervalShrinkIter (m + r + 1) ⟨m, by omega⟩ p
      (intervalShrinkIter (m + r + 1 + p) (Fin.last (m + r + 1 + p)) p'
        (u.1.cast (by omega)))).val =
      if u.1.val ≤ m then u.1.val
      else if u.1.val ≤ m + p then m
      else if u.1.val ≤ m + p + r + 1 then u.1.val - p
      else m + r + 1 := shrink_coord m r p' p u.1
  have hy : (intervalShrinkIter (n + s + 1) ⟨n, by omega⟩ q
      (intervalShrinkIter (n + s + 1 + q) (Fin.last (n + s + 1 + q)) q'
        (u.2.cast (by omega)))).val =
      if u.2.val ≤ n then u.2.val
      else if u.2.val ≤ n + q then n
      else if u.2.val ≤ n + q + s + 1 then u.2.val - q
      else n + s + 1 := shrink_coord n s q' q u.2
  generalize intervalShrinkIter (m + r + 1) ⟨m, by omega⟩ p
    (intervalShrinkIter (m + r + 1 + p) (Fin.last (m + r + 1 + p)) p' (u.1.cast (by omega))) = x'
    at hx ⊢
  generalize intervalShrinkIter (n + s + 1) ⟨n, by omega⟩ q
    (intervalShrinkIter (n + s + 1 + q) (Fin.last (n + s + 1 + q)) q' (u.2.cast (by omega))) = y'
    at hy ⊢
  have hu1 := u.1.isLt; have hu2 := u.2.isLt
  rw [mul_apply, mul_apply]; dsimp only
  by_cases hA : u.1.val ≤ m + p ∧ u.2.val ≤ n + q
  · have hxyA : x'.val ≤ m ∧ y'.val ≤ n := by split_ifs at hx hy <;> omega
    split_ifs <;> try contradiction
    rw [trivialExt_apply]; dsimp only
    split_ifs with hf
    · apply congrArg f
      exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hx <;> omega))
        (Fin.ext (by dsimp only; split_ifs at hy <;> omega))
    · rcases (show x'.val = m ∨ y'.val = n by split_ifs at hx hy <;> omega) with hxm | hyn
      · rw [show (⟨x'.val, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext hxm, f.apply_last_left]
      · rw [show (⟨y'.val, _⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hyn, f.apply_last_right]
  · by_cases hB : m + p + 1 ≤ u.1.val ∧ n + q + 1 ≤ u.2.val
    · have hxyB : m + 1 ≤ x'.val ∧ n + 1 ≤ y'.val := by split_ifs at hx hy <;> omega
      have hnotA' : ¬ (x'.val ≤ m ∧ y'.val ≤ n) := by omega
      split_ifs <;> try contradiction
      rw [trivialExt_apply]; dsimp only
      split_ifs with hg
      · apply congrArg g
        exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hx <;> omega))
          (Fin.ext (by dsimp only; split_ifs at hy <;> omega))
      · rcases (show x'.val - (m + 1) = r ∨ y'.val - (n + 1) = s by
          split_ifs at hx hy <;> omega) with hxr | hys
        · rw [show (⟨x'.val - (m + 1), _⟩ : Fin (r + 1)) = Fin.last r from Fin.ext hxr,
            g.apply_last_left]
        · rw [show (⟨y'.val - (n + 1), _⟩ : Fin (s + 1)) = Fin.last s from Fin.ext hys,
            g.apply_last_right]
    · have hnot₁ : ¬ (x'.val ≤ m ∧ y'.val ≤ n) := by split_ifs at hx hy <;> omega
      have hnot₂ : ¬ (m + 1 ≤ x'.val ∧ n + 1 ≤ y'.val) := by split_ifs at hx hy <;> omega
      split_ifs <;> first | rfl | contradiction

/-- Multiplying trivial extensions of `f` and `g` is extension-contiguity equivalent to `f.mul g`.
-/
theorem extContiguityEquiv_trivialExt_mul {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) (p q p' q' : ℕ) :
    ExtContiguityEquiv ((f.trivialExt p q).mul (g.trivialExt p' q')) (f.mul g) := by
  rw [trivialExt_mul_eq_compShrinkSeq, extContiguityEquiv_cast_left]
  exact ExtContiguityEquiv.of_compShrinkSeq (f.mul g) _ _

/-- Contiguity equivalence of same-sized face spheres is preserved by `FaceSphere.mul`, proved by
patching `[0, m] × [0, n]` and `[m + 1, m + r + 1] × [n + 1, n + s + 1]` via `patchSubRect`. -/
theorem ContiguityEquiv.mul {m n r s : ℕ}
    {f₁ f₂ : FaceSphere X x₀ m n} {g₁ g₂ : FaceSphere X x₀ r s}
    (hf : f₁.ContiguityEquiv f₂) (hg : g₁.ContiguityEquiv g₂) :
    (f₁.mul g₁).ContiguityEquiv (f₂.mul g₂) := by
  have hL_bd : ∀ u ∈ (rectBoundary (m - 0) (n - 0)).vertices,
      (f₁.mul g₁) (subRectEmbed (Nat.zero_le m) (by omega) (Nat.zero_le n) (by omega) u) = x₀ := by
    apply subRect_boundary_of_forall; intro u _ hum _ hun hbd
    rw [mul_apply]; split_ifs with ha hb
    · apply f₁.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · exact Or.inl (Or.inl (Fin.ext h))
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    · omega
    · rfl
  have hL_rest : (f₁.mul g₁).restrictSubRect (Nat.zero_le m) (by omega)
      (Nat.zero_le n) (by omega) hL_bd = f₁ := by
    ext u; have := u.1.isLt; have := u.2.isLt
    rw [restrictSubRect_apply, subRectEmbed_apply, mul_apply]
    dsimp only
    split_ifs with ha hb
    · apply congrArg f₁; ext <;> simp
    · omega
    · omega
  have hL_patch : (f₁.mul g₁).patchSubRect (Nat.zero_le m) (by omega)
      (Nat.zero_le n) (by omega) hL_bd f₂ = f₂.mul g₁ := by
    ext u; rw [patchSubRect_apply, mul_apply, mul_apply]
    split_ifs <;> first | (apply congrArg f₂; ext <;> simp) | rfl | omega
  have step₁ : (f₁.mul g₁).ContiguityEquiv (f₂.mul g₁) := by
    rw [← hL_patch]
    exact contiguityEquiv_patchSubRect (Nat.zero_le m) (by omega) (Nat.zero_le n) (by omega)
      (f₁.mul g₁) hL_bd (hL_rest ▸ hf)
  have hm_sub : r = (m + r + 1) - (m + 1) := by omega
  have hn_sub : s = (n + s + 1) - (n + 1) := by omega
  have hR_bd : ∀ u ∈ (rectBoundary ((m + r + 1) - (m + 1)) ((n + s + 1) - (n + 1))).vertices,
      (f₂.mul g₁) (subRectEmbed (by omega) le_rfl (by omega) le_rfl u) = x₀ := by
    apply subRect_boundary_of_forall; intro u hmp _ hnp _ hbd
    rw [mul_apply]; split_ifs with ha hb
    · omega
    · apply g₁.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · exact Or.inl (Or.inl (Fin.ext (by simp; omega)))
      · exact Or.inl (Or.inr (Fin.ext (by simp; omega)))
      · exact Or.inr (Or.inl (Fin.ext (by simp; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
    · exact False.elim (hb ⟨hmp, hnp⟩)
  have hR_rest : (f₂.mul g₁).restrictSubRect (by omega) le_rfl (by omega) le_rfl hR_bd =
      g₁.cast hm_sub hn_sub := by
    ext u; rw [restrictSubRect_apply, subRectEmbed_apply, mul_apply, cast_apply]
    split_ifs with ha hb
    · exfalso; simp at ha; omega
    · apply congrArg g₁; ext <;> simp
    · exfalso; apply hb; simp
  have hR_patch : (f₂.mul g₁).patchSubRect (by omega) le_rfl (by omega) le_rfl hR_bd
      (g₂.cast hm_sub hn_sub) = f₂.mul g₂ := by
    ext u; have := u.1.isLt; have := u.2.isLt
    rw [patchSubRect_apply, mul_apply, mul_apply]
    split_ifs with hin hf_in hg_in <;> try omega
    · rw [cast_apply]; apply congrArg g₂; ext <;> simp
    · rfl
    · rfl
  have step₂ : (f₂.mul g₁).ContiguityEquiv (f₂.mul g₂) := by
    rw [← hR_patch]
    exact contiguityEquiv_patchSubRect (by omega) le_rfl (by omega) le_rfl (f₂.mul g₁) hR_bd
      (hR_rest ▸ hg.cast hm_sub hn_sub)
  exact step₁.trans step₂

theorem mul_cast {m m' n n' r r' s s' : ℕ}
    (hm : m = m') (hn : n = n') (hr : r = r') (hs : s = s')
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) :
    (f.cast hm hn).mul (g.cast hr hs) =
      (f.mul g).cast (by omega) (by omega) := by
  subst hm; subst hn; subst hr; subst hs; simp

end FaceSphere

/-- Diagonal multiplication of face spheres respects extension-contiguity equivalence across
arbitrary rectangle dimensions. -/
theorem ExtContiguityEquiv.mul {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m₁ n₁ m₂ n₂ r₁ s₁ r₂ s₂ : ℕ}
    {f₁ : FaceSphere X x₀ m₁ n₁} {f₂ : FaceSphere X x₀ m₂ n₂}
    {g₁ : FaceSphere X x₀ r₁ s₁} {g₂ : FaceSphere X x₀ r₂ s₂}
    (hf : ExtContiguityEquiv f₁ f₂) (hg : ExtContiguityEquiv g₁ g₂) :
    ExtContiguityEquiv (f₁.mul g₁) (f₂.mul g₂) := by
  obtain ⟨p₁, p₂, q₁, q₂, hm, hn, hcf⟩ := extContiguityEquiv_def.mp hf
  obtain ⟨p₁', p₂', q₁', q₂', hr, hs, hcg⟩ := extContiguityEquiv_def.mp hg
  have hmid : (((f₁.trivialExt p₁ q₁).mul (g₁.trivialExt p₁' q₁')).cast
      (by omega) (by omega)).ContiguityEquiv
      ((f₂.trivialExt p₂ q₂).mul (g₂.trivialExt p₂' q₂')) := by
    rw [← FaceSphere.mul_cast hm hn hr hs]
    exact hcf.mul hcg
  exact (FaceSphere.extContiguityEquiv_trivialExt_mul f₁ g₁ p₁ q₁ p₁' q₁').symm.trans
    (((extContiguityEquiv_cast_left _ _ _ _).mp
      (ExtContiguityEquiv.of_contiguityEquiv hmid)).trans
      (FaceSphere.extContiguityEquiv_trivialExt_mul f₂ g₂ p₂ q₂ p₂' q₂'))

/-! ### 3. Theorem 4.3: Associativity, Identity, Inverses, and Group Structure -/

namespace FaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- Associativity of diagonal multiplication `(f · g) · h = f · (g · h)` at the level of maps (up
to arithmetic dimension cast). -/
theorem mul_assoc {m n r s k l : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) (h : FaceSphere X x₀ k l) :
    ((f.mul g).mul h).cast (by omega) (by omega) = f.mul (g.mul h) := by
  ext p
  rw [cast_apply, mul_apply, mul_apply]
  simp only [Fin.val_cast]
  split_ifs with h₁ h₂ h₃ h₄
  · rw [mul_apply]; simp only
    split_ifs with h₅
    · apply congrArg f; ext <;> simp
    · exact False.elim (h₅ h₂)
  · rw [mul_apply, mul_apply]; simp only
    split_ifs <;> first | (apply congrArg g; ext <;> simp) | omega
  · rw [mul_apply]; simp only
    split_ifs <;> first | rfl | omega
  · omega
  · rw [mul_apply]; simp only
    split_ifs <;> first | (apply congrArg h; ext <;> (simp; omega)) | omega
  · omega
  · omega
  · rw [mul_apply]; dsimp only
    split_ifs <;> first | rfl | omega
  · rfl

/-- Right multiplication by `const X x₀ 0 0` equals the trivial `(1, 1)`-extension of `f`. -/
theorem mul_const_zero {m n : ℕ} (f : FaceSphere X x₀ m n) :
    f.mul (const X x₀ 0 0) = f.trivialExt 1 1 := by
  ext p; rw [mul_apply, trivialExt_apply]; split_ifs <;> simp

/-- Left multiplication by `const X x₀ 0 0` equals `f.extend 0 1 0 1` (doubling the first column
and first row of `f`). -/
theorem const_zero_mul {m n : ℕ} (f : FaceSphere X x₀ m n) :
    ((const X x₀ 0 0).mul f).cast (by omega) (by omega) = f.extend 0 1 0 1 := by
  ext p
  rw [cast_apply, mul_apply, extend_zero_apply]
  simp only [Fin.val_cast, const_apply]
  split_ifs <;> first | (apply congrArg f; ext <;> simp) | rfl | omega

theorem extContiguityEquiv_mul_const_zero {m n : ℕ} (f : FaceSphere X x₀ m n) :
    ExtContiguityEquiv (f.mul (const X x₀ 0 0)) f := by
  rw [mul_const_zero]
  exact ExtContiguityEquiv.of_trivialExt f 1 1

theorem extContiguityEquiv_const_zero_mul {m n : ℕ} (f : FaceSphere X x₀ m n) :
    ExtContiguityEquiv ((const X x₀ 0 0).mul f) f := by
  rw [← extContiguityEquiv_cast_left (m₁ := m + 1) (n₁ := n + 1) (by omega) (by omega),
    const_zero_mul]
  exact ExtContiguityEquiv.of_extend f 0 1 0 1

/-- The horizontal reflection `f̃(i, j) = f(m - i, j)` representing the inverse of `[f]` in
`FaceGroup X x₀`. -/
def inv {m n : ℕ} (f : FaceSphere X x₀ m n) : FaceSphere X x₀ m n :=
  ofBlocks (fun p ↦ f (⟨m - p.1.val, by omega⟩, p.2))
    (fun i j ↦ by
      by_cases hi : i.val < m
      · let i' : Fin (m + 1) := ⟨m - (i.val + 1), by omega⟩
        have hsub : (rectUnitBlock m n i j).image (fun p ↦ f (⟨m - p.1.val, by omega⟩, p.2)) ⊆
            (rectUnitBlock m n i' j).image f := by
          intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          refine Finset.mem_image.mpr ⟨(⟨m - p.1.val, by omega⟩, p.2), ?_, rfl⟩
          rw [mem_rectUnitBlock] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i']; omega)) rfl))
          · exact Or.inl (Prod.ext (Fin.ext (by simp [i']; omega)) rfl)
          · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [i']; omega)) rfl)))
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i']; omega)) rfl)))
        exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n i' j))).2
          hsub ((rectUnitBlock_nonempty m n i j).image _)
      · have him : i.val = m := by have := i.isLt; omega
        have hsub : (rectUnitBlock m n i j).image (fun p ↦ f (⟨m - p.1.val, by omega⟩, p.2)) ⊆
            (rectUnitBlock m n 0 j).image f := by
          intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          refine Finset.mem_image.mpr ⟨(⟨m - p.1.val, by omega⟩, p.2), ?_, rfl⟩
          rw [mem_rectUnitBlock] at hp ⊢
          rcases hp with rfl | rfl | rfl | rfl
          · exact Or.inl (Prod.ext (Fin.ext (by simp [him])) rfl)
          · exact Or.inl (Prod.ext (Fin.ext (by simp [him])) rfl)
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [him])) rfl)))
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [him])) rfl)))
        exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n 0 j))).2
          hsub ((rectUnitBlock_nonempty m n i j).image _))
    (fun p hp ↦ by
      rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
      · rw [show (⟨m - p.1.val, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp [h₁]),
          f.apply_last_left]
      · rw [show (⟨m - p.1.val, by omega⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp [h₁]),
          f.apply_zero_left]
      · rw [h₂, f.apply_zero_right]
      · rw [h₂, f.apply_last_right])

@[simp, grind =] theorem inv_apply {m n : ℕ} (f : FaceSphere X x₀ m n)
    (p : Fin (m + 1) × Fin (n + 1)) :
    f.inv p = f (⟨m - p.1.val, by omega⟩, p.2) :=
  ofBlocks_apply _ _ _ p

@[simp] theorem inv_inv {m n : ℕ} (f : FaceSphere X x₀ m n) : f.inv.inv = f := by
  ext p; have := p.1.isLt
  rw [inv_apply, inv_apply]
  apply congrArg f; refine Prod.ext (Fin.ext ?_) rfl; dsimp; omega

/-- Horizontal side-by-side concatenation `(f | g) : FaceSphere X x₀ (2 * m + 1) n` placing `f` on
`[0, m] × [0, n]` and `g` on `[m + 1, 2 * m + 1] × [0, n]`. -/
def horizConcat {m n : ℕ} (f g : FaceSphere X x₀ m n) : FaceSphere X x₀ (2 * m + 1) n :=
  ofBlocks
    (fun p ↦
      if h : p.1.val ≤ m then f (⟨p.1.val, Nat.lt_succ_of_le h⟩, p.2)
      else g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩, p.2))
    (fun i j ↦ by
      by_cases h₁ : i.val < m
      · let i₀ : Fin (m + 1) := ⟨i.val, by omega⟩
        have hsub : (rectUnitBlock (2 * m + 1) n i j).image
            (fun p ↦ if h : p.1.val ≤ m then f (⟨p.1.val, Nat.lt_succ_of_le h⟩, p.2)
              else g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩, p.2)) ⊆
            (rectUnitBlock m n i₀ j).image f := by
          intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have hu_le : u.1.val ≤ m := by
            rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
              simp only [val_clampSucc] <;> omega
          split_ifs
          refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
          rw [mem_rectUnitBlock] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl (Prod.ext (Fin.ext rfl) rfl)
          · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl))
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext rfl) rfl)))
          · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)))
        exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n i₀ j))).2
          hsub ((rectUnitBlock_nonempty _ _ i j).image _)
      · by_cases h₂ : i.val = m
        · have hcl : (clampSucc (2 * m + 1) i).val = m + 1 := by simp [h₂]; omega
          have hsub : (rectUnitBlock (2 * m + 1) n i j).image
              (fun p ↦ if h : p.1.val ≤ m then f (⟨p.1.val, Nat.lt_succ_of_le h⟩, p.2)
                else g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩, p.2)) ⊆ {x₀} := by
            intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            rw [Finset.mem_singleton]
            rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
              dsimp only <;> split_ifs with hle
            · rw [show (⟨i.val, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext h₂, f.apply_last_left]
            · omega
            · omega
            · rw [show (⟨(clampSucc (2 * m + 1) i).val - (m + 1), _⟩ : Fin (m + 1)) = 0 from
                Fin.ext (by dsimp; rw [hcl]; omega), g.apply_zero_left]
            · rw [show (⟨i.val, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext h₂, f.apply_last_left]
            · omega
            · omega
            · rw [show (⟨(clampSucc (2 * m + 1) i).val - (m + 1), _⟩ : Fin (m + 1)) = 0 from
                Fin.ext (by dsimp; rw [hcl]; omega), g.apply_zero_left]
          exact (X.isRelLowerSet_faces (X.singleton_mem x₀)).2 hsub
            ((rectUnitBlock_nonempty _ _ i j).image _)
        · let i₀ : Fin (m + 1) := ⟨i.val - (m + 1), by have := i.isLt; omega⟩
          have hsub : (rectUnitBlock (2 * m + 1) n i j).image
              (fun p ↦ if h : p.1.val ≤ m then f (⟨p.1.val, Nat.lt_succ_of_le h⟩, p.2)
                else g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩, p.2)) ⊆
              (rectUnitBlock m n i₀ j).image g := by
            intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            have hu_gt : m + 1 ≤ u.1.val := by
              rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
                simp only [val_clampSucc] <;> omega
            split_ifs with hle
            · omega
            · refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
              have hilt := i.isLt
              rw [mem_rectUnitBlock] at hu ⊢
              rcases hu with rfl | rfl | rfl | rfl
              · exact Or.inl (Prod.ext (Fin.ext rfl) rfl)
              · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl))
              · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext rfl) rfl)))
              · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)))
          exact (X.isRelLowerSet_faces (g.map_face (rectUnitBlock_mem_rectComplex m n i₀ j))).2
            hsub ((rectUnitBlock_nonempty _ _ i j).image _))
    (fun p hp ↦ by
      have hp1lt := p.1.isLt
      rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
      · have hp1 : p.1.val = 0 := congrArg Fin.val h₁
        split_ifs with hle
        · rw [show (⟨p.1.val, _⟩ : Fin (m + 1)) = 0 from Fin.ext hp1, f.apply_zero_left]
        · omega
      · have hp1 : p.1.val = 2 * m + 1 := congrArg Fin.val h₁
        split_ifs with hle
        · omega
        · rw [show (⟨p.1.val - (m + 1), _⟩ : Fin (m + 1)) = Fin.last m from
            Fin.ext (by simp [hp1]; omega), g.apply_last_left]
      · split_ifs <;> [rw [h₂, f.apply_zero_right]; rw [h₂, g.apply_zero_right]]
      · split_ifs <;> [rw [h₂, f.apply_last_right]; rw [h₂, g.apply_last_right]])

@[simp, grind =] theorem horizConcat_apply {m n : ℕ} (f g : FaceSphere X x₀ m n)
    (p : Fin (2 * m + 2) × Fin (n + 1)) :
    horizConcat f g p =
      if h : p.1.val ≤ m then f (⟨p.1.val, Nat.lt_succ_of_le h⟩, p.2)
      else g (⟨p.1.val - (m + 1), by have := p.1.isLt; omega⟩, p.2) :=
  ofBlocks_apply _ _ _ p

/-- Sliding `g` down inside `[m + 1, 2 * m + 1] × [0, 2 * n + 1]` gives a contiguity equivalence
`f · g ≃ (f | g) ∘ (id × α_n^{n + 1})` and hence `f · g ≈ (f | g)`. -/
theorem extContiguityEquiv_mul_horizConcat {m n : ℕ} (f g : FaceSphere X x₀ m n) :
    ExtContiguityEquiv (f.mul g) (horizConcat f g) := by
  let h₀ : FaceSphere X x₀ (2 * m + 1) (n + (n + 1)) :=
    (f.mul g).cast (by omega) (by omega)
  have hm_sub : m = (2 * m + 1) - (m + 1) := by omega
  have hbd : ∀ u ∈ (rectBoundary ((2 * m + 1) - (m + 1)) ((n + (n + 1)) - 0)).vertices,
      h₀ (subRectEmbed (by omega) le_rfl (Nat.zero_le _) le_rfl u) = x₀ := by
    apply subRect_boundary_of_forall; intro u hmp _ _ _ hbd
    dsimp only [h₀]; rw [cast_apply, mul_apply]; simp only [Fin.val_cast]
    split_ifs with hf_in hg_in
    · omega
    · apply g.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · exact Or.inl (Or.inl (Fin.ext (by simp; omega)))
      · exact Or.inl (Or.inr (Fin.ext (by simp; omega)))
      · omega
      · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
    · rfl
  have hrest : h₀.restrictSubRect (by omega) le_rfl (Nat.zero_le _) le_rfl hbd =
      (g.extend 0 0 0 (n + 1)).cast hm_sub rfl := by
    ext u; dsimp only [h₀]
    rw [restrictSubRect_apply, subRectEmbed_apply, cast_apply, mul_apply, cast_apply,
      extend_zero_apply]
    simp only [Fin.val_cast]
    split_ifs <;> first | (apply congrArg g; ext <;> simp) | rfl | omega
  have hpatch : h₀.patchSubRect (by omega) le_rfl (Nat.zero_le _) le_rfl hbd
      ((g.trivialExt 0 (n + 1)).cast hm_sub rfl) = (horizConcat f g).trivialExt 0 (n + 1) := by
    ext u; have := u.1.isLt; have := u.2.isLt
    dsimp only [h₀]
    rw [patchSubRect_apply, trivialExt_apply]
    split_ifs with hin hu_le
    · rw [cast_apply, trivialExt_apply, horizConcat_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | (apply congrArg g; ext <;> simp) | omega
    · rw [cast_apply, trivialExt_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | omega
    · rw [cast_apply, mul_apply, horizConcat_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | (apply congrArg f; ext <;> simp) | omega
    · rw [cast_apply, mul_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | omega
  have hcont : h₀.ContiguityEquiv ((horizConcat f g).trivialExt 0 (n + 1)) := by
    rw [← hpatch]
    exact contiguityEquiv_patchSubRect (by omega) le_rfl (Nat.zero_le _) le_rfl h₀ hbd
      (hrest ▸ (g.contiguityEquiv_extend_trivialExt 0 0 0 (n + 1)).cast hm_sub rfl)
  exact ((extContiguityEquiv_cast_left (by omega) (by omega) (f.mul g) _).mp
    (ExtContiguityEquiv.of_contiguityEquiv hcont)).trans
    (ExtContiguityEquiv.of_trivialExt (horizConcat f g) 0 (n + 1))

end FaceSphere

/-- Symmetric column reduction `g_r : FaceSphere X x₀ (2 * r) n` (`r ≤ m`) of `f` (`g_r(i, j) =
f(i, j)` for `i ≤ r` and `f(2r - i, j)` for `i > r`). -/
def symmColSphere {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}
    {m n : ℕ} (f : FaceSphere X x₀ m n) (r : ℕ) (hr : r ≤ m) :
    FaceSphere X x₀ (2 * r) n :=
  FaceSphere.ofBlocks
    (fun p ↦
      if h : p.1.val ≤ r then f (⟨p.1.val, by omega⟩, p.2)
      else f (⟨2 * r - p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun i j ↦ by
      by_cases h₁ : i.val < r
      · let i₀ : Fin (m + 1) := ⟨i.val, by omega⟩
        have hsub : (rectUnitBlock (2 * r) n i j).image
            (fun p ↦ if h : p.1.val ≤ r then f (⟨p.1.val, by omega⟩, p.2)
              else f (⟨2 * r - p.1.val, by have := p.1.isLt; omega⟩, p.2)) ⊆
            (rectUnitBlock m n i₀ j).image f := by
          intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          have hu_le : u.1.val ≤ r := by
            rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
              simp only [val_clampSucc] <;> omega
          split_ifs
          refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
          rw [mem_rectUnitBlock] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl (Prod.ext (Fin.ext rfl) rfl)
          · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl))
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext rfl) rfl)))
          · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)))
        exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n i₀ j))).2
          hsub ((rectUnitBlock_nonempty _ _ i j).image _)
      · by_cases h₂ : i.val < 2 * r
        · let i₀ : Fin (m + 1) := ⟨2 * r - (i.val + 1), by omega⟩
          have eval_ge : ∀ (a : Fin (2 * r + 1)) (b : Fin (n + 1)) (ha : r ≤ a.val),
              (if h : a.val ≤ r then f (⟨a.val, by omega⟩, b)
                else f (⟨2 * r - a.val, by have := a.isLt; omega⟩, b)) =
              f (⟨2 * r - a.val, by omega⟩, b) := by
            intro a b ha; split_ifs with h
            · apply congrArg f; refine Prod.ext (Fin.ext ?_) rfl; dsimp; omega
            · rfl
          have hsub : (rectUnitBlock (2 * r) n i j).image
              (fun p ↦ if h : p.1.val ≤ r then f (⟨p.1.val, by omega⟩, p.2)
                else f (⟨2 * r - p.1.val, by have := p.1.isLt; omega⟩, p.2)) ⊆
              (rectUnitBlock m n i₀ j).image f := by
            intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
            have hp_ge : r ≤ p.1.val := by
              rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;>
                simp only [val_clampSucc] <;> omega
            rw [eval_ge p.1 p.2 hp_ge]
            refine Finset.mem_image.mpr ⟨(⟨2 * r - p.1.val, by omega⟩, p.2), ?_, rfl⟩
            rw [mem_rectUnitBlock] at hp ⊢
            rcases hp with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl))
            · exact Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)
            · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)))
            · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)))
          exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n i₀ j))).2
            hsub ((rectUnitBlock_nonempty (2 * r) n i j).image _)
        · have hi_eq : i.val = 2 * r := by have := i.isLt; omega
          have hsub : (rectUnitBlock (2 * r) n i j).image
              (fun p ↦ if h : p.1.val ≤ r then f (⟨p.1.val, by omega⟩, p.2)
                else f (⟨2 * r - p.1.val, by have := p.1.isLt; omega⟩, p.2)) ⊆
              (rectUnitBlock m n 0 j).image f := by
            intro v hv; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
            have hp1 : p.1.val = 2 * r := by
              rcases mem_rectUnitBlock.mp hp with rfl | rfl | rfl | rfl <;> simp [hi_eq]
            have heval : (if h : p.1.val ≤ r then f (⟨p.1.val, by omega⟩, p.2)
                else f (⟨2 * r - p.1.val, by have := p.1.isLt; omega⟩, p.2)) = f (0, p.2) := by
              split_ifs <;> (apply congrArg f; refine Prod.ext (Fin.ext ?_) rfl; dsimp; omega)
            rw [heval]
            refine Finset.mem_image.mpr ⟨(0, p.2), ?_, rfl⟩
            rw [mem_rectUnitBlock] at hp ⊢
            rcases hp with rfl | rfl | rfl | rfl <;> simp
          exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n 0 j))).2
            hsub ((rectUnitBlock_nonempty (2 * r) n i j).image _))
    (fun p hp ↦ by
      rcases mem_vertices_rectBoundary.mp hp with (h₁ | h₁) | (h₂ | h₂)
      · have hp1 : p.1.val = 0 := congrArg Fin.val h₁
        split_ifs with hle
        · rw [show (⟨p.1.val, _⟩ : Fin (m + 1)) = 0 from Fin.ext hp1, f.apply_zero_left]
        · omega
      · have hp1 : p.1.val = 2 * r := congrArg Fin.val h₁
        split_ifs with hle
        · rw [show (⟨p.1.val, _⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp; omega),
            f.apply_zero_left]
        · rw [show (⟨2 * r - p.1.val, _⟩ : Fin (m + 1)) = 0 from Fin.ext (by simp [hp1]),
            f.apply_zero_left]
      · split_ifs <;> rw [h₂, f.apply_zero_right]
      · split_ifs <;> rw [h₂, f.apply_last_right])

@[simp, grind =] theorem symmColSphere_apply {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) (r : ℕ) (hr : r ≤ m) (p : Fin (2 * r + 1) × Fin (n + 1)) :
    symmColSphere f r hr p =
      if h : p.1.val ≤ r then f (⟨p.1.val, by omega⟩, p.2)
      else f (⟨2 * r - p.1.val, by have := p.1.isLt; omega⟩, p.2) :=
  FaceSphere.ofBlocks_apply _ _ _ p

/-- `(f | f̃)` equals `g_m ∘ (α_m × id)`, collapsing the two central `x₀` columns into one. -/
theorem horizConcat_inv_eq_extend_symmColSphere {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (f : FaceSphere X x₀ m n) :
    FaceSphere.horizConcat f f.inv =
      (symmColSphere f m le_rfl).extend ⟨m, by omega⟩ 1 0 0 := by
  ext p; have := p.1.isLt
  rw [FaceSphere.horizConcat_apply, FaceSphere.extend_apply, intervalShrinkIter_zero,
    SimplicialMap.id_apply]
  have hk : (intervalShrinkIter (2 * m) ⟨m, by omega⟩ 1 p.1).val =
      if p.1.val ≤ m then p.1.val else p.1.val - 1 := by
    rw [val_intervalShrinkIter_apply]; dsimp only; split_ifs <;> omega
  generalize intervalShrinkIter (2 * m) ⟨m, by omega⟩ 1 p.1 = k at hk ⊢
  rw [symmColSphere_apply]; dsimp only
  split_ifs with h₁ h₂
  · apply congrArg f
    exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hk <;> omega)) rfl
  · split_ifs at hk <;> omega
  · rw [FaceSphere.inv_apply]
    apply congrArg f
    exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hk <;> omega)) rfl
  · rw [FaceSphere.inv_apply]
    apply congrArg f
    exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hk <;> omega)) rfl

/-- For `1 ≤ r ≤ m`, the symmetric column reduction `g_r` is directly contiguous to
`g_{r - 1} ∘ (α_{r - 1}^2 × id)`. -/
theorem areContiguous_symmColSphere_extend {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n r : ℕ}
    (f : FaceSphere X x₀ m n) (hr₁ : 1 ≤ r) (hr : r ≤ m) :
    (symmColSphere f r hr).AreContiguous
      (((symmColSphere f (r - 1) (by omega)).extend ⟨r - 1, by omega⟩ 2 0 0).cast
        (by omega) rfl) := by
  let g' : FaceSphere X x₀ (2 * r) n :=
    ((symmColSphere f (r - 1) (by omega)).extend ⟨r - 1, by omega⟩ 2 0 0).cast (by omega) rfl
  have hg'_eq : ∀ p : Fin (2 * r + 1) × Fin (n + 1),
      g' p = if p.1.val = r then f (⟨r - 1, by omega⟩, p.2) else symmColSphere f r hr p := by
    intro p; have := p.1.isLt
    dsimp only [g']
    rw [FaceSphere.cast_apply, FaceSphere.extend_apply, Fin.cast_refl,
      intervalShrinkIter_zero, SimplicialMap.id_apply]
    have hk : (intervalShrinkIter (2 * (r - 1)) ⟨r - 1, by omega⟩ 2
        (Fin.cast (by omega) p.1)).val =
        if p.1.val ≤ r - 1 then p.1.val
        else if p.1.val ≤ r + 1 then r - 1
        else p.1.val - 2 := by
      rw [val_intervalShrinkIter_apply]; simp only [Fin.val_cast]; split_ifs <;> omega
    generalize intervalShrinkIter (2 * (r - 1)) ⟨r - 1, by omega⟩ 2 (Fin.cast (by omega) p.1) = k
      at hk ⊢
    rw [symmColSphere_apply, symmColSphere_apply]; dsimp only
    split_ifs <;>
      first
      | (split_ifs at hk <;> omega)
      | (apply congrArg f
         exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hk <;> omega)) rfl)
  rw [FaceSphere.areContiguous_iff_rectUnitBlock]
  intro i j
  change (rectUnitBlock (2 * r) n i j).image (symmColSphere f r hr) ∪
    (rectUnitBlock (2 * r) n i j).image g' ∈ X
  by_cases hhit : i.val = r - 1 ∨ i.val = r
  · let i₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
    have hsub : (rectUnitBlock (2 * r) n i j).image (symmColSphere f r hr) ∪
        (rectUnitBlock (2 * r) n i j).image g' ⊆ (rectUnitBlock m n i₀ j).image f := by
      have mem_of_coord : ∀ (k : ℕ) (hk : k = r - 1 ∨ k = r)
          (v : Fin (n + 1)) (hv : v = j ∨ v = clampSucc n j),
          f (⟨k, by omega⟩, v) ∈ (rectUnitBlock m n i₀ j).image f := by
        intro k hk v hv
        refine Finset.mem_image.mpr ⟨(⟨k, by omega⟩, v), ?_, rfl⟩
        rw [mem_rectUnitBlock]
        rcases hk with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Or.inl (Prod.ext (Fin.ext rfl) rfl)
        · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext rfl) rfl)))
        · exact Or.inr (Or.inl (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext (by simp [i₀]; omega)) rfl)))
      intro w hw
      have check_u : ∀ u ∈ rectUnitBlock (2 * r) n i j,
          symmColSphere f r hr u ∈ (rectUnitBlock m n i₀ j).image f ∧
          g' u ∈ (rectUnitBlock m n i₀ j).image f := by
        intro u hu
        have hu1 : u.1.val = r - 1 ∨ u.1.val = r ∨ u.1.val = r + 1 := by
          rcases hhit with hi | hi <;>
            rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
            simp only [val_clampSucc] <;> omega
        have hu2 : u.2 = j ∨ u.2 = clampSucc n j := by
          rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;> simp
        refine ⟨?_, ?_⟩
        · rw [symmColSphere_apply]; split_ifs
          · exact mem_of_coord u.1.val (by omega) u.2 hu2
          · exact mem_of_coord (2 * r - u.1.val) (by omega) u.2 hu2
        · rw [hg'_eq]; split_ifs
          · exact mem_of_coord (r - 1) (Or.inl rfl) u.2 hu2
          · rw [symmColSphere_apply]; split_ifs
            · exact mem_of_coord u.1.val (by omega) u.2 hu2
            · exact mem_of_coord (2 * r - u.1.val) (by omega) u.2 hu2
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (check_u u hu).1
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (check_u u hu).2
    exact (X.isRelLowerSet_faces (f.map_face (rectUnitBlock_mem_rectComplex m n i₀ j))).2 hsub
      (((rectUnitBlock_nonempty (2 * r) n i j).image _).mono Finset.subset_union_left)
  · have heq : ∀ u ∈ rectUnitBlock (2 * r) n i j, g' u = symmColSphere f r hr u := by
      intro u hu; rw [hg'_eq]
      have hne : u.1.val ≠ r := by
        have := i.isLt
        rcases mem_rectUnitBlock.mp hu with rfl | rfl | rfl | rfl <;>
          simp only [val_clampSucc] <;> omega
      split_ifs <;> first | rfl | contradiction
    rw [Finset.image_congr heq, Finset.union_idempotent]
    exact (symmColSphere f r hr).map_face (rectUnitBlock_mem_rectComplex (2 * r) n i j)

/-- Extension-contiguity step `g_r ≈ g_{r - 1}` for `1 ≤ r ≤ m`. -/
theorem extContiguityEquiv_symmColSphere_pred {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n r : ℕ}
    (f : FaceSphere X x₀ m n) (hr₁ : 1 ≤ r) (hr : r ≤ m) :
    ExtContiguityEquiv (symmColSphere f r hr) (symmColSphere f (r - 1) (by omega)) :=
  ((extContiguityEquiv_cast_right _ _ _ _).mp
    (ExtContiguityEquiv.of_areContiguous (areContiguous_symmColSphere_extend f hr₁ hr))).trans
    (ExtContiguityEquiv.of_extend (symmColSphere f (r - 1) (by omega)) ⟨r - 1, by omega⟩ 2 0 0)

/-- By induction on `r`, every `g_r` is extension-contiguity equivalent to `g_0`. -/
theorem extContiguityEquiv_symmColSphere_zero {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ}
    (f : FaceSphere X x₀ m n) :
    ∀ (r : ℕ) (hr : r ≤ m),
      ExtContiguityEquiv (symmColSphere f r hr) (symmColSphere f 0 (Nat.zero_le m))
  | 0, _ => .refl _
  | r + 1, hr =>
    (extContiguityEquiv_symmColSphere_pred f (Nat.succ_pos r) hr).trans
      (extContiguityEquiv_symmColSphere_zero f r (by omega))

/-- Right inverse for face spheres: `f · f̃ ≈ c_{x₀}`. -/
theorem FaceSphere.extContiguityEquiv_mul_inv {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (f : FaceSphere X x₀ m n) :
    ExtContiguityEquiv (f.mul f.inv) (FaceSphere.const X x₀ 0 0) := by
  have h₁ : ExtContiguityEquiv (FaceSphere.horizConcat f f.inv) (symmColSphere f m le_rfl) := by
    rw [horizConcat_inv_eq_extend_symmColSphere]
    exact ExtContiguityEquiv.of_extend (symmColSphere f m le_rfl) ⟨m, by omega⟩ 1 0 0
  have h₂ := extContiguityEquiv_symmColSphere_zero f m le_rfl
  rw [(symmColSphere f 0 (Nat.zero_le m)).eq_const_of_zero_left] at h₂
  exact (FaceSphere.extContiguityEquiv_mul_horizConcat f f.inv).trans
    (h₁.trans (h₂.trans (extContiguityEquiv_const X x₀ 0 n 0 0)))

/-- Left inverse for face spheres: `f̃ · f ≈ c_{x₀}`. -/
theorem FaceSphere.extContiguityEquiv_inv_mul {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n : ℕ} (f : FaceSphere X x₀ m n) :
    ExtContiguityEquiv (f.inv.mul f) (FaceSphere.const X x₀ 0 0) := by
  simpa only [FaceSphere.inv_inv] using f.inv.extContiguityEquiv_mul_inv

/-! ### 4. Theorem 4.4: Direct Combinatorial Commutativity and `CommGroup` Structure -/

namespace FaceSphere

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- For any face spheres `f` and `g`, `f · g` is contiguity equivalent (on
`I_{m + r + 1} × I_{n + s + 1}` relative to the boundary) to `g · f`, proved via four local
rectangular slides on `[m + 1, m + r + 1] × [0, n + s + 1]`, `[0, m] × [0, n + s + 1]`,
`[0, m + r + 1] × [s + 1, n + s + 1]`, and `[0, m + r + 1] × [0, s]`. -/
theorem contiguityEquiv_mul_comm {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) :
    (f.mul g).ContiguityEquiv ((g.mul f).cast (by omega) (by omega)) := by
  -- Slide 1: slide `g` down on `[m + 1, m + r + 1] × [0, n + s + 1]`
  have hr₁ : r = (m + r + 1) - (m + 1) := by omega
  have hs₁ : s + (n + 1) = (n + s + 1) - 0 := by omega
  have hbd₁ : ∀ u ∈ (rectBoundary ((m + r + 1) - (m + 1)) ((n + s + 1) - 0)).vertices,
      (f.mul g) (subRectEmbed (by omega) le_rfl (Nat.zero_le _) le_rfl u) = x₀ := by
    apply subRect_boundary_of_forall; intro u hmp _ _ _ hbd
    rw [mul_apply]; split_ifs with hf_in hg_in
    · omega
    · apply g.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · exact Or.inl (Or.inl (Fin.ext (by simp; omega)))
      · exact Or.inl (Or.inr (Fin.ext (by simp; omega)))
      · omega
      · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
    · rfl
  have hrest₁ : (f.mul g).restrictSubRect (by omega) le_rfl (Nat.zero_le _) le_rfl hbd₁ =
      (g.extend 0 0 0 (n + 1)).cast hr₁ hs₁ := by
    ext u
    rw [restrictSubRect_apply, subRectEmbed_apply, mul_apply, cast_apply, extend_zero_apply]
    simp only [Fin.val_cast]
    split_ifs <;> first | (apply congrArg g; ext <;> simp) | rfl | omega
  let h₁ : FaceSphere X x₀ (m + r + 1) (n + s + 1) :=
    (f.mul g).patchSubRect (by omega) le_rfl (Nat.zero_le _) le_rfl hbd₁
      ((g.trivialExt 0 (n + 1)).cast hr₁ hs₁)
  have step₁ : (f.mul g).ContiguityEquiv h₁ :=
    contiguityEquiv_patchSubRect (by omega) le_rfl (Nat.zero_le _) le_rfl (f.mul g) hbd₁
      (hrest₁ ▸ (g.contiguityEquiv_extend_trivialExt 0 0 0 (n + 1)).cast hr₁ hs₁)
  have h₁_apply : ∀ u : Fin (m + r + 2) × Fin (n + s + 2),
      h₁ u =
        if hf_in : u.1.val ≤ m ∧ u.2.val ≤ n then
          f (⟨u.1.val, Nat.lt_succ_of_le hf_in.1⟩, ⟨u.2.val, Nat.lt_succ_of_le hf_in.2⟩)
        else if hg_in : m + 1 ≤ u.1.val ∧ u.2.val ≤ s then
          g (⟨u.1.val - (m + 1), by have := u.1.isLt; omega⟩,
            ⟨u.2.val, Nat.lt_succ_of_le hg_in.2⟩)
        else x₀ := by
    intro u; have := u.1.isLt; have := u.2.isLt
    dsimp only [h₁]
    rw [patchSubRect_apply, mul_apply]
    split_ifs with hin hf_in hg_in <;> try omega
    · rw [cast_apply, trivialExt_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | (apply congrArg g; ext <;> simp) | omega
    · rw [cast_apply, trivialExt_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | omega
    · rfl
    · rfl
  -- Slide 2: slide `f` up on `[0, m] × [0, n + s + 1]`
  have hm₂ : m = m - 0 := rfl
  have hn₂ : n + (s + 1) = (n + s + 1) - 0 := by omega
  have hbd₂ : ∀ u ∈ (rectBoundary (m - 0) ((n + s + 1) - 0)).vertices,
      h₁ (subRectEmbed (Nat.zero_le m) (by omega) (Nat.zero_le _) le_rfl u) = x₀ := by
    apply subRect_boundary_of_forall; intro u _ hum _ _ hbd
    rw [h₁_apply]; split_ifs with hf_in hg_in
    · apply f.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · exact Or.inl (Or.inl (Fin.ext h))
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr (Or.inl (Fin.ext h))
      · omega
    · omega
    · rfl
  have hrest₂ : h₁.restrictSubRect (Nat.zero_le m) (by omega) (Nat.zero_le _) le_rfl hbd₂ =
      (f.trivialExt 0 (s + 1)).cast hm₂ hn₂ := by
    ext u
    rw [restrictSubRect_apply, subRectEmbed_apply, h₁_apply, cast_apply, trivialExt_apply]
    simp only [Fin.val_cast]
    split_ifs <;> first | (apply congrArg f; ext <;> simp) | rfl | omega
  let h₂ : FaceSphere X x₀ (m + r + 1) (n + s + 1) :=
    h₁.patchSubRect (Nat.zero_le m) (by omega) (Nat.zero_le _) le_rfl hbd₂
      ((f.extend 0 0 0 (s + 1)).cast hm₂ hn₂)
  have step₂ : h₁.ContiguityEquiv h₂ :=
    contiguityEquiv_patchSubRect (Nat.zero_le m) (by omega) (Nat.zero_le _) le_rfl h₁ hbd₂
      (hrest₂ ▸ (f.contiguityEquiv_extend_trivialExt 0 0 0 (s + 1)).symm.cast hm₂ hn₂)
  have h₂_apply : ∀ u : Fin (m + r + 2) × Fin (n + s + 2),
      h₂ u =
        if hf_in : u.1.val ≤ m ∧ s + 1 ≤ u.2.val then
          f (⟨u.1.val, Nat.lt_succ_of_le hf_in.1⟩,
            ⟨u.2.val - (s + 1), by have := u.2.isLt; omega⟩)
        else if hg_in : m + 1 ≤ u.1.val ∧ u.2.val ≤ s then
          g (⟨u.1.val - (m + 1), by have := u.1.isLt; omega⟩,
            ⟨u.2.val, Nat.lt_succ_of_le hg_in.2⟩)
        else x₀ := by
    intro u; have := u.1.isLt; have := u.2.isLt
    dsimp only [h₂]
    rw [patchSubRect_apply, h₁_apply]
    split_ifs with hin hf_in hg_in <;> try omega
    · rw [cast_apply, extend_zero_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | (apply congrArg f; ext <;> simp) | omega
    · rw [cast_apply, extend_zero_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | omega
    · rfl
    · rfl
  -- Slide 3: slide `f` right on `[0, m + r + 1] × [s + 1, n + s + 1]`
  have hm₃ : m + (r + 1) = (m + r + 1) - 0 := by omega
  have hn₃ : n = (n + s + 1) - (s + 1) := by omega
  have hbd₃ : ∀ u ∈ (rectBoundary ((m + r + 1) - 0) ((n + s + 1) - (s + 1))).vertices,
      h₂ (subRectEmbed (Nat.zero_le _) le_rfl (by omega) le_rfl u) = x₀ := by
    apply subRect_boundary_of_forall; intro u _ _ hsp _ hbd
    rw [h₂_apply]; split_ifs with hf_in hg_in
    · apply f.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · exact Or.inl (Or.inl (Fin.ext h))
      · omega
      · exact Or.inr (Or.inl (Fin.ext (by simp; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))
    · omega
    · rfl
  have hrest₃ : h₂.restrictSubRect (Nat.zero_le _) le_rfl (by omega) le_rfl hbd₃ =
      (f.trivialExt (r + 1) 0).cast hm₃ hn₃ := by
    ext u
    rw [restrictSubRect_apply, subRectEmbed_apply, h₂_apply, cast_apply, trivialExt_apply]
    simp only [Fin.val_cast]
    split_ifs <;> first | (apply congrArg f; ext <;> simp) | rfl | omega
  let h₃ : FaceSphere X x₀ (m + r + 1) (n + s + 1) :=
    h₂.patchSubRect (Nat.zero_le _) le_rfl (by omega) le_rfl hbd₃
      ((f.extend 0 (r + 1) 0 0).cast hm₃ hn₃)
  have step₃ : h₂.ContiguityEquiv h₃ :=
    contiguityEquiv_patchSubRect (Nat.zero_le _) le_rfl (by omega) le_rfl h₂ hbd₃
      (hrest₃ ▸ (f.contiguityEquiv_extend_trivialExt 0 (r + 1) 0 0).symm.cast hm₃ hn₃)
  have h₃_apply : ∀ u : Fin (m + r + 2) × Fin (n + s + 2),
      h₃ u =
        if hf_in : r + 1 ≤ u.1.val ∧ s + 1 ≤ u.2.val then
          f (⟨u.1.val - (r + 1), by have := u.1.isLt; omega⟩,
            ⟨u.2.val - (s + 1), by have := u.2.isLt; omega⟩)
        else if hg_in : m + 1 ≤ u.1.val ∧ u.2.val ≤ s then
          g (⟨u.1.val - (m + 1), by have := u.1.isLt; omega⟩,
            ⟨u.2.val, Nat.lt_succ_of_le hg_in.2⟩)
        else x₀ := by
    intro u; have := u.1.isLt; have := u.2.isLt
    dsimp only [h₃]
    rw [patchSubRect_apply, h₂_apply]
    split_ifs with hin hf_in hg_in <;> try omega
    · rw [cast_apply, extend_zero_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | (apply congrArg f; ext <;> simp) | omega
    · rw [cast_apply, extend_zero_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | omega
    · rfl
    · rfl
  -- Slide 4: slide `g` left on `[0, m + r + 1] × [0, s]`
  have hr₄ : r + (m + 1) = (m + r + 1) - 0 := by omega
  have hs₄ : s = s - 0 := rfl
  have hbd₄ : ∀ u ∈ (rectBoundary ((m + r + 1) - 0) (s - 0)).vertices,
      h₃ (subRectEmbed (Nat.zero_le _) le_rfl (Nat.zero_le s) (by omega) u) = x₀ := by
    apply subRect_boundary_of_forall; intro u _ _ _ hus hbd
    rw [h₃_apply]; split_ifs with hf_in hg_in
    · omega
    · apply g.map_boundary; rw [mem_vertices_rectBoundary]
      rcases hbd with h | h | h | h
      · omega
      · exact Or.inl (Or.inr (Fin.ext (by simp; omega)))
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    · rfl
  have hrest₄ : h₃.restrictSubRect (Nat.zero_le _) le_rfl (Nat.zero_le s) (by omega) hbd₄ =
      (g.extend 0 (m + 1) 0 0).cast hr₄ hs₄ := by
    ext u
    rw [restrictSubRect_apply, subRectEmbed_apply, h₃_apply, cast_apply, extend_zero_apply]
    simp only [Fin.val_cast]
    split_ifs <;> first | (apply congrArg g; ext <;> simp) | rfl | omega
  have hpatch₄ : h₃.patchSubRect (Nat.zero_le _) le_rfl (Nat.zero_le s) (by omega) hbd₄
      ((g.trivialExt (m + 1) 0).cast hr₄ hs₄) =
      (g.mul f).cast (by omega) (by omega) := by
    ext u; have := u.1.isLt; have := u.2.isLt
    rw [patchSubRect_apply, h₃_apply, cast_apply, mul_apply]
    simp only [Fin.val_cast]
    split_ifs with hin hg_in hf_in <;> try omega
    · rw [cast_apply, trivialExt_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | (apply congrArg g; ext <;> simp) | omega
    · rw [cast_apply, trivialExt_apply]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | omega
    · apply congrArg f; ext <;> simp
    · rfl
  have step₄ : h₃.ContiguityEquiv ((g.mul f).cast (by omega) (by omega)) := by
    rw [← hpatch₄]
    exact contiguityEquiv_patchSubRect (Nat.zero_le _) le_rfl (Nat.zero_le s) (by omega) h₃ hbd₄
      (hrest₄ ▸ (g.contiguityEquiv_extend_trivialExt 0 (m + 1) 0 0).cast hr₄ hs₄)
  exact step₁.trans (step₂.trans (step₃.trans step₄))

end FaceSphere

/-- Diagonal multiplication of face spheres is commutative up to extension-contiguity equivalence.
-/
theorem ExtContiguityEquiv.mul_comm {ι : Type*} [DecidableEq ι]
    {X : AbstractSimplicialComplex ι} {x₀ : ι} {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) :
    ExtContiguityEquiv (f.mul g) (g.mul f) :=
  (extContiguityEquiv_cast_right _ _ _ _).mp
    (ExtContiguityEquiv.of_contiguityEquiv (f.contiguityEquiv_mul_comm g))

/-! ### 5. Algebraic Group and Abelian Group Instances on `FaceGroup` -/

namespace FaceGroup

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι}

/-- Multiplication on `FaceGroup X x₀` induced by diagonal block multiplication `[f] · [g] =
[f · g]`. -/
protected def mul : FaceGroup X x₀ → FaceGroup X x₀ → FaceGroup X x₀ :=
  Quotient.lift₂
    (fun a b : SigmaFaceSphere X x₀ ↦ mk (a.2.2.mul b.2.2))
    (fun _ _ _ _ hf hg ↦ mk_eq_mk_iff.mpr
      (ExtContiguityEquiv.mul ((faceSphereSetoid_equiv _ _).mp hf)
        ((faceSphereSetoid_equiv _ _).mp hg)))

/-- Identity element `[c_{x₀}]` of `FaceGroup X x₀`. -/
protected def one : FaceGroup X x₀ := mk (FaceSphere.const X x₀ 0 0)

/-- Inverse operation `[f]⁻¹ = [f̃]` on `FaceGroup X x₀` induced by horizontal reflection. -/
protected def inv : FaceGroup X x₀ → FaceGroup X x₀ :=
  Quotient.lift
    (fun a : SigmaFaceSphere X x₀ ↦ mk a.2.2.inv)
    (fun a b hab ↦ mk_eq_mk_iff.mpr <| by
      have h : ExtContiguityEquiv a.2.2 b.2.2 := (faceSphereSetoid_equiv a b).mp hab
      have hmul : ExtContiguityEquiv ((a.2.2.inv.mul b.2.2).mul b.2.2.inv)
          (a.2.2.inv.mul (b.2.2.mul b.2.2.inv)) := by
        rw [← extContiguityEquiv_cast_left
          (m₁ := a.1 + (b.1 + b.1 + 1) + 1) (n₁ := a.2.1 + (b.2.1 + b.2.1 + 1) + 1)
          (by omega) (by omega), FaceSphere.mul_assoc]
        exact .refl _
      have hL : ExtContiguityEquiv ((a.2.2.inv.mul b.2.2).mul b.2.2.inv) b.2.2.inv :=
        ((ExtContiguityEquiv.mul (ExtContiguityEquiv.mul (.refl _) h.symm) (.refl _)).trans
          (ExtContiguityEquiv.mul a.2.2.extContiguityEquiv_inv_mul (.refl _))).trans
          (FaceSphere.extContiguityEquiv_const_zero_mul b.2.2.inv)
      have hR : ExtContiguityEquiv (a.2.2.inv.mul (b.2.2.mul b.2.2.inv)) a.2.2.inv :=
        (ExtContiguityEquiv.mul (.refl _) b.2.2.extContiguityEquiv_mul_inv).trans
          (FaceSphere.extContiguityEquiv_mul_const_zero a.2.2.inv)
      exact (hL.symm.trans (hmul.trans hR)).symm)

/-- `Mul` instance on `FaceGroup X x₀`. -/
instance instMul : Mul (FaceGroup X x₀) where
  mul := FaceGroup.mul

/-- `One` instance on `FaceGroup X x₀`. -/
instance instOne : One (FaceGroup X x₀) where
  one := FaceGroup.one

/-- `Inv` instance on `FaceGroup X x₀`. -/
instance instInv : Inv (FaceGroup X x₀) where
  inv := FaceGroup.inv

@[simp] theorem mk_mul_mk {m n r s : ℕ}
    (f : FaceSphere X x₀ m n) (g : FaceSphere X x₀ r s) :
    mk f * mk g = mk (f.mul g) := by rfl

/-- The identity element of `FaceGroup X x₀` is represented by `FaceSphere.const X x₀ 0 0`. -/
theorem one_eq_mk_const :
    (1 : FaceGroup X x₀) = mk (FaceSphere.const X x₀ 0 0) := by rfl

@[simp] theorem mk_const (m n : ℕ) :
    mk (FaceSphere.const X x₀ m n) = 1 :=
  mk_eq_mk_iff.mpr (extContiguityEquiv_const X x₀ m n 0 0)

@[simp] theorem inv_mk {m n : ℕ} (f : FaceSphere X x₀ m n) :
    (mk f)⁻¹ = mk f.inv := by rfl

end FaceGroup

/-- The face group `FaceGroup X x₀` with multiplication `[f] · [g] = [f · g]`, identity
`[c_{x₀}]`, and inverse `[f]⁻¹ = [f̃]` is an abelian group. -/
instance instCommGroupFaceGroup {ι : Type*} [DecidableEq ι]
    (X : AbstractSimplicialComplex ι) (x₀ : ι) : CommGroup (FaceGroup X x₀) where
  mul_assoc a b c := by
    refine FaceGroup.ind (fun f ↦ FaceGroup.ind (fun g ↦ FaceGroup.ind (fun h ↦ ?_) c) b) a
    rw [FaceGroup.mk_mul_mk, FaceGroup.mk_mul_mk, FaceGroup.mk_mul_mk, FaceGroup.mk_mul_mk,
      ← FaceSphere.mul_assoc, FaceGroup.mk_cast]
  one_mul a := by
    refine FaceGroup.ind (fun f ↦ ?_) a
    rw [FaceGroup.one_eq_mk_const, FaceGroup.mk_mul_mk, FaceGroup.mk_eq_mk_iff]
    exact FaceSphere.extContiguityEquiv_const_zero_mul f
  mul_one a := by
    refine FaceGroup.ind (fun f ↦ ?_) a
    rw [FaceGroup.one_eq_mk_const, FaceGroup.mk_mul_mk, FaceGroup.mk_eq_mk_iff]
    exact FaceSphere.extContiguityEquiv_mul_const_zero f
  inv_mul_cancel a := by
    refine FaceGroup.ind (fun f ↦ ?_) a
    rw [FaceGroup.inv_mk, FaceGroup.mk_mul_mk, FaceGroup.one_eq_mk_const, FaceGroup.mk_eq_mk_iff]
    exact f.extContiguityEquiv_inv_mul
  mul_comm a b := by
    refine FaceGroup.ind (fun f ↦ FaceGroup.ind (fun g ↦ ?_) b) a
    rw [FaceGroup.mk_mul_mk, FaceGroup.mk_mul_mk, FaceGroup.mk_eq_mk_iff]
    exact ExtContiguityEquiv.mul_comm f g

end Papers.arxiv_2503_23651
end
