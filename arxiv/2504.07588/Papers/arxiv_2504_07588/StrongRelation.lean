module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Jordan Decomposition for
   WBV-functions in Ordered Normed Spaces", arXiv:2504.07588, https://arxiv.org/abs/2504.07588.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07588.OrderedSpaces

/-!
# Strong Relation in Absolutely Ordered Spaces and Vector Lattices

This module formalizes Section 3 (first half, strong relation $x \sim_{x_0} y$) of Amit Kumar,
*Jordan Decomposition for WBV-functions in Ordered Normed Spaces* (`arXiv:2504.07588`).

## Main declarations
- `StrongRel`: the strong relation $x \sim_{x_0} y$ defined by $(x - y) \perp x_0$ in an
  absolutely ordered space (Definition 3.1 / `\label{6}`).
- `StrongRel.add_right`, `StrongRel.sub_right`: translation invariance $x \pm z \sim_{x_0} y \pm z$
  (Remark 3.2).
- `strongRel_equivalence`: $\sim_{x_0}$ is an equivalence relation on any real vector lattice
  (Proposition 3.3).
- `StrongRel.smul`, `StrongRel.smul_base`, `StrongRel.smul_smul_base`: invariance under scalar
  multiplication of the elements and of the base point $x_0$ (Proposition 3.4 / `\label{3}`).
- `StrongRel.add`, `StrongRel.sub`: additivity of $\sim_{x_0}$ in a vector lattice
  (Lemma 3.5 / `\label{4}`).
- `tfae_strongRel`: four-way equivalence characterizing $x \sim_{x_0} y$ via
  $x^\pm \sim_{x_0} y^\pm$, $x \vee y \sim_{x_0} x \wedge y$, and
  $x \vee z \sim_{x_0} y \vee z$, $x \wedge z \sim_{x_0} y \wedge z$
  (Proposition 3.6 / `\label{8}`).
- `strongRel_abs`, `strongRel_abs_add_inf_abs_sub_zero`, `strongRel_abs_neg_abs_imp`,
  `strongRel_of_sup_zero_of_inf_zero`, `strongRel_and_neg_imp`: lattice and absolute-value
  implications for $\sim_{x_0}$ (Proposition 3.7).
- `eq_zero_iff_strongRel_self`: characterization $x = 0 \iff x \sim_x 0$ in an absolutely ordered
  space (Corollary 3.8 / `\label{14}`).
- `tfae_isOrderProjection`: three-way characterization of order projections $p \in \mathbb{X}^+$
  with $\|p\| \le 1$ in an absolute order unit space via $e - p \sim_p 0$ and $p \sim_{e - p} 0$
  (Corollary 3.9).

## Source correspondence
- `main.tex`, Section 3 (`\label{6}`, Definition 3.1, Remark 3.2, Propositions 3.3, 3.4, 3.6, 3.7,
  Lemma 3.5, Corollaries 3.8, 3.9).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2504_07588

section AbsolutelyOrdered

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Definition 3.1: strong relation `x ~_{x₀} y` in an absolutely ordered space,
defined by `(x - y) ⊥ x₀`. -/
def StrongRel (A : AbsolutelyOrderedSpace X) (x₀ x y : X) : Prop :=
  A.Orthogonal (x - y) x₀

@[simp]
theorem strongRel_iff (A : AbsolutelyOrderedSpace X) (x₀ x y : X) :
    StrongRel A x₀ x y ↔ A.Orthogonal (x - y) x₀ :=
  Iff.rfl

theorem strongRel_iff_abs (A : AbsolutelyOrderedSpace X) (x₀ x y : X) :
    StrongRel A x₀ x y ↔ A.abs (A.abs (x - y) - A.abs x₀) = A.abs (x - y) + A.abs x₀ :=
  A.orthogonal_iff

theorem strongRel_refl (A : AbsolutelyOrderedSpace X) (x₀ x : X) : StrongRel A x₀ x x := by
  rw [strongRel_iff, sub_self]
  exact A.orthogonal_refl_zero x₀

theorem strongRel_symm (A : AbsolutelyOrderedSpace X) {x₀ x y : X}
    (h : StrongRel A x₀ x y) : StrongRel A x₀ y x := by
  have hneg := A.orthogonal_neg_left h
  rwa [neg_sub] at hneg

theorem strongRel_zero_right_iff (A : AbsolutelyOrderedSpace X) (x₀ x : X) :
    StrongRel A x₀ x 0 ↔ A.Orthogonal x x₀ := by
  simp [StrongRel]

theorem strongRel_neg (A : AbsolutelyOrderedSpace X) {x₀ x y : X}
    (h : StrongRel A x₀ x y) : StrongRel A x₀ (-x) (-y) := by
  have hneg := A.orthogonal_neg_left h
  have heq : -(x - y) = -x - -y := by abel
  rwa [heq] at hneg

theorem strongRel_neg_base (A : AbsolutelyOrderedSpace X) {x₀ x y : X}
    (h : StrongRel A x₀ x y) : StrongRel A (-x₀) x y :=
  A.orthogonal_neg_right h

/-- Remark 3.2: if `x ~_{x₀} y`, then `x + z ~_{x₀} y + z` for all `z`. -/
theorem StrongRel.add_right {A : AbsolutelyOrderedSpace X} {x₀ x y : X}
    (h : StrongRel A x₀ x y) (z : X) : StrongRel A x₀ (x + z) (y + z) := by
  rw [strongRel_iff, add_sub_add_right_eq_sub]
  exact h

/-- Remark 3.2: if `x ~_{x₀} y`, then `x - z ~_{x₀} y - z` for all `z`. -/
theorem StrongRel.sub_right {A : AbsolutelyOrderedSpace X} {x₀ x y : X}
    (h : StrongRel A x₀ x y) (z : X) : StrongRel A x₀ (x - z) (y - z) := by
  rw [strongRel_iff, sub_sub_sub_cancel_right]
  exact h

private theorem coneLe_smul_self_of_le_one {A : AbsolutelyOrderedSpace X} {v : X}
    (hv : v ∈ A.cone) {r : ℝ} (hr1 : r ≤ 1) :
    ConeLe A.cone (r • v) v := by
  rw [coneLe_iff]
  have hsub : v - r • v = (1 - r) • v := by
    rw [sub_smul, one_smul]
  rw [hsub]
  exact A.cone.smul_mem (sub_nonneg.mpr hr1) hv

/-- Proposition 3.4(1): if `x ~_{x₀} y`, then `α • x ~_{x₀} α • y` for all
`α : ℝ`. -/
theorem StrongRel.smul {A : AbsolutelyOrderedSpace X} {x₀ x y : X}
    (h : StrongRel A x₀ x y) (α : ℝ) : StrongRel A x₀ (α • x) (α • y) := by
  rw [strongRel_iff, ← smul_sub, A.orthogonal_iff, A.abs_smul]
  set u : X := A.abs x₀
  set v : X := A.abs (x - y)
  have hu : u ∈ A.cone := A.abs_mem_cone x₀
  have hv : v ∈ A.cone := A.abs_mem_cone (x - y)
  have hvu : A.abs (v - u) = v + u := (A.orthogonal_iff).mp h
  have huv : A.abs (u - v) = u + v := by
    rw [← A.abs_neg (u - v), neg_sub, hvu, add_comm]
  rcases le_or_gt |α| 1 with hle | hgt
  · have hmono := A.orth_mono u v (|α| • v) huv
      (A.cone.smul_mem (abs_nonneg α) hv)
      (coneLe_smul_self_of_le_one hv hle)
    rw [← A.abs_neg (|α| • v - u), neg_sub, hmono, add_comm]
  · have hpos : 0 < |α| := lt_trans zero_lt_one hgt
    have hinv_nonneg : 0 ≤ |α|⁻¹ := inv_nonneg.mpr hpos.le
    have hinv_le : |α|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
    have hmono := A.orth_mono v u (|α|⁻¹ • u) hvu
      (A.cone.smul_mem hinv_nonneg hu)
      (coneLe_smul_self_of_le_one hu hinv_le)
    have hscaled := congrArg (|α| • ·) hmono
    rw [← abs_of_pos hpos, ← A.abs_smul, abs_of_pos hpos, smul_sub, smul_add,
      smul_inv_smul₀ hpos.ne'] at hscaled
    exact hscaled

/-- Proposition 3.4(2): if `x ~_{x₀} y`, then `x ~_{β • x₀} y` for all
`β : ℝ`. -/
theorem StrongRel.smul_base {A : AbsolutelyOrderedSpace X} {x₀ x y : X}
    (h : StrongRel A x₀ x y) (β : ℝ) : StrongRel A (β • x₀) x y := by
  have h1 : StrongRel A (x - y) x₀ 0 := by
    rw [strongRel_iff, sub_zero]
    exact A.orthogonal_symm h
  have h2 := h1.smul β
  rw [strongRel_iff, smul_zero, sub_zero] at h2
  exact A.orthogonal_symm h2

/-- Proposition 3.4 (`\label{3}`, combined): if `x ~_{x₀} y`, then `α • x ~_{β • x₀} α • y`
for all `α, β : ℝ`. -/
theorem StrongRel.smul_smul_base {A : AbsolutelyOrderedSpace X} {x₀ x y : X}
    (h : StrongRel A x₀ x y) (α β : ℝ) : StrongRel A (β • x₀) (α • x) (α • y) :=
  (h.smul α).smul_base β

/-- Corollary 3.8: in an absolutely ordered space, `x = 0 ↔ x ~_x 0`. -/
theorem eq_zero_iff_strongRel_self (A : AbsolutelyOrderedSpace X) (x : X) :
    x = 0 ↔ StrongRel A x x 0 := by
  constructor
  · rintro rfl
    exact strongRel_refl A 0 0
  · intro h
    rw [strongRel_iff, sub_zero, A.orthogonal_iff, sub_self, A.abs_zero] at h
    have habs0 : A.abs x = 0 := by
      have h2 : (2 : ℝ) • A.abs x = 0 := by
        rw [two_smul]
        exact h.symm
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hx_mem : x ∈ A.cone := by
      have hadd := A.abs_add_mem_cone x
      rwa [habs0, zero_add] at hadd
    have hnx_mem : -x ∈ A.cone := by
      have hsub := A.abs_sub_mem_cone x
      rwa [habs0, zero_sub] at hsub
    exact A.eq_zero_of_mem_of_neg_mem hx_mem hnx_mem

/-- Corollary 3.9: in an absolute order unit space, for `p ∈ A.cone` with `‖p‖ ≤ 1`,
being an order projection is equivalent to `e - p ~_p 0` and to `p ~_{e - p} 0`. -/
theorem tfae_isOrderProjection {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : AbsoluteOrderUnitSpace Y) {p : Y} (hp : p ∈ A.cone) (hnorm : ‖p‖ ≤ 1) :
    List.TFAE
      [ A.IsOrderProjection p,
        StrongRel A.toAbsolutelyOrderedSpace p (A.unit - p) 0,
        StrongRel A.toAbsolutelyOrderedSpace (A.unit - p) p 0 ] := by
  tfae_have 1 ↔ 3 := by
    rw [A.isOrderProjection_iff, strongRel_iff, sub_zero]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hp, hnorm, h⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [strongRel_iff, sub_zero, strongRel_iff, sub_zero]
    exact ⟨fun h ↦ A.orthogonal_symm h, fun h ↦ A.orthogonal_symm h⟩
  tfae_finish

end AbsolutelyOrdered

section VectorLattice

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [IsOrderedModule ℝ X]

omit [Module ℝ X] [IsOrderedModule ℝ X] in
private theorem vl_abs_add_le (x y : X) : |x + y| ≤ |x| + |y| := by
  change (x + y) ⊔ -(x + y) ≤ |x| + |y|
  refine sup_le (add_le_add (le_abs_self x) (le_abs_self y)) ?_
  rw [neg_add]
  exact add_le_add (neg_le_abs x) (neg_le_abs y)

private theorem vl_strongRel_of_abs_sub_le {x₀ x y u v : X}
    (h : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y)
    (hle : |u - v| ≤ |x - y|) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ u v := by
  let A : AbsolutelyOrderedSpace X := AbsolutelyOrderedSpace.ofVectorLattice
  have h1 : A.abs (A.abs x₀ - A.abs (x - y)) = A.abs x₀ + A.abs (x - y) :=
    (A.orthogonal_iff).mp (A.orthogonal_symm h)
  have hmem : A.abs (u - v) ∈ A.cone := A.abs_mem_cone (u - v)
  have hconeLe : ConeLe A.cone (A.abs (u - v)) (A.abs (x - y)) := by
    rw [coneLe_iff, AbsolutelyOrderedSpace.ofVectorLattice_cone,
      AbsolutelyOrderedSpace.ofVectorLattice_abs, AbsolutelyOrderedSpace.ofVectorLattice_abs,
      PointedCone.mem_positive]
    exact sub_nonneg.mpr hle
  have h2 := A.orth_mono (A.abs x₀) (A.abs (x - y)) (A.abs (u - v)) h1 hmem hconeLe
  exact A.orthogonal_symm ((A.orthogonal_iff).mpr h2)

/-- Proposition 3.3: in a vector lattice, `~_{x₀}` is an equivalence relation. -/
theorem strongRel_equivalence (x₀ : X) :
    Equivalence (StrongRel (AbsolutelyOrderedSpace.ofVectorLattice (X := X)) x₀) where
  refl x := strongRel_refl AbsolutelyOrderedSpace.ofVectorLattice x₀ x
  symm h := strongRel_symm AbsolutelyOrderedSpace.ofVectorLattice h
  trans {x y z} hxy hyz := by
    let A : AbsolutelyOrderedSpace X := AbsolutelyOrderedSpace.ofVectorLattice
    have h1 : A.abs (A.abs x₀ - A.abs (x - y)) = A.abs x₀ + A.abs (x - y) :=
      (A.orthogonal_iff).mp (A.orthogonal_symm hxy)
    have h2 : A.abs (A.abs x₀ - A.abs (y - z)) = A.abs x₀ + A.abs (y - z) :=
      (A.orthogonal_iff).mp (A.orthogonal_symm hyz)
    have hsum := (A.orth_add_sub (A.abs x₀) (A.abs (x - y)) (A.abs (y - z)) h1 h2).1
    have hpos : A.abs (A.abs (x - y) + A.abs (y - z)) = A.abs (x - y) + A.abs (y - z) :=
      A.abs_of_mem_cone _ (A.cone.add_mem (A.abs_mem_cone _) (A.abs_mem_cone _))
    rw [hpos] at hsum
    have hmem : A.abs (x - z) ∈ A.cone := A.abs_mem_cone (x - z)
    have hle : ConeLe A.cone (A.abs (x - z)) (A.abs (x - y) + A.abs (y - z)) := by
      rw [coneLe_iff, AbsolutelyOrderedSpace.ofVectorLattice_cone,
        AbsolutelyOrderedSpace.ofVectorLattice_abs,
        AbsolutelyOrderedSpace.ofVectorLattice_abs,
        AbsolutelyOrderedSpace.ofVectorLattice_abs,
        PointedCone.mem_positive]
      have htri : |x - z| ≤ |x - y| + |y - z| := by
        have hx : x - z = (x - y) + (y - z) := by abel
        rw [hx]
        exact vl_abs_add_le (x - y) (y - z)
      exact sub_nonneg.mpr htri
    have h3 := A.orth_mono (A.abs x₀) (A.abs (x - y) + A.abs (y - z)) (A.abs (x - z)) hsum hmem hle
    exact A.orthogonal_symm ((A.orthogonal_iff).mpr h3)

/-- Lemma 3.5 (`\label{4}`, sum): in a vector lattice, if `x₁ ~_{x₀} y₁` and `x₂ ~_{x₀} y₂`,
then `x₁ + x₂ ~_{x₀} y₁ + y₂`. -/
theorem StrongRel.add {x₀ x₁ y₁ x₂ y₂ : X}
    (h₁ : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x₁ y₁)
    (h₂ : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x₂ y₂) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x₁ + x₂) (y₁ + y₂) := by
  let A : AbsolutelyOrderedSpace X := AbsolutelyOrderedSpace.ofVectorLattice
  have ha : A.abs (A.abs x₀ - A.abs (x₁ - y₁)) = A.abs x₀ + A.abs (x₁ - y₁) :=
    (A.orthogonal_iff).mp (A.orthogonal_symm h₁)
  have hb : A.abs (A.abs x₀ - A.abs (x₂ - y₂)) = A.abs x₀ + A.abs (x₂ - y₂) :=
    (A.orthogonal_iff).mp (A.orthogonal_symm h₂)
  have hsum := (A.orth_add_sub (A.abs x₀) (A.abs (x₁ - y₁)) (A.abs (x₂ - y₂)) ha hb).1
  have hpos : A.abs (A.abs (x₁ - y₁) + A.abs (x₂ - y₂)) =
      A.abs (x₁ - y₁) + A.abs (x₂ - y₂) :=
    A.abs_of_mem_cone _ (A.cone.add_mem (A.abs_mem_cone _) (A.abs_mem_cone _))
  rw [hpos] at hsum
  have hmem : A.abs ((x₁ + x₂) - (y₁ + y₂)) ∈ A.cone := A.abs_mem_cone _
  have hle : ConeLe A.cone (A.abs ((x₁ + x₂) - (y₁ + y₂)))
      (A.abs (x₁ - y₁) + A.abs (x₂ - y₂)) := by
    rw [coneLe_iff, AbsolutelyOrderedSpace.ofVectorLattice_cone,
      AbsolutelyOrderedSpace.ofVectorLattice_abs,
      AbsolutelyOrderedSpace.ofVectorLattice_abs,
      AbsolutelyOrderedSpace.ofVectorLattice_abs,
      PointedCone.mem_positive]
    have htri : |(x₁ + x₂) - (y₁ + y₂)| ≤ |x₁ - y₁| + |x₂ - y₂| := by
      have hx : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by abel
      rw [hx]
      exact vl_abs_add_le (x₁ - y₁) (x₂ - y₂)
    exact sub_nonneg.mpr htri
  have h3 := A.orth_mono (A.abs x₀) (A.abs (x₁ - y₁) + A.abs (x₂ - y₂))
    (A.abs ((x₁ + x₂) - (y₁ + y₂))) hsum hmem hle
  exact A.orthogonal_symm ((A.orthogonal_iff).mpr h3)

/-- Lemma 3.5 (`\label{4}`, difference): in a vector lattice, if `x₁ ~_{x₀} y₁` and
`x₂ ~_{x₀} y₂`, then `x₁ - x₂ ~_{x₀} y₁ - y₂`. -/
theorem StrongRel.sub {x₀ x₁ y₁ x₂ y₂ : X}
    (h₁ : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x₁ y₁)
    (h₂ : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x₂ y₂) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x₁ - x₂) (y₁ - y₂) := by
  have h := h₁.add (strongRel_neg _ h₂)
  simpa only [sub_eq_add_neg] using h

/-- Proposition 3.6: in a vector lattice, characterization of `x ~_{x₀} y` via
positive/negative parts, `x ⊔ y ~_{x₀} x ⊓ y`, and `x ⊔ z ~_{x₀} y ⊔ z`, `x ⊓ z ~_{x₀} y ⊓ z`. -/
theorem tfae_strongRel (x₀ x y : X) :
    List.TFAE
      [ StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y,
        StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x⁺ y⁺ ∧
          StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x⁻ y⁻,
        StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊔ y) (x ⊓ y),
        ∀ z : X, StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊔ z) (y ⊔ z) ∧
          StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊓ z) (y ⊓ z) ] := by
  tfae_have 1 → 2 := fun h1 ↦
    ⟨vl_strongRel_of_abs_sub_le h1 (abs_posPart_sub_posPart_le_abs x y),
      vl_strongRel_of_abs_sub_le h1 (abs_negPart_sub_negPart_le_abs x y)⟩
  tfae_have 2 → 1 := by
    rintro ⟨hp, hn⟩
    have h := hp.sub hn
    rwa [posPart_sub_negPart, posPart_sub_negPart] at h
  tfae_have 1 ↔ 3 := by
    rw [strongRel_iff, strongRel_iff,
      (AbsolutelyOrderedSpace.ofVectorLattice (X := X)).orthogonal_iff,
      (AbsolutelyOrderedSpace.ofVectorLattice (X := X)).orthogonal_iff]
    simp only [AbsolutelyOrderedSpace.ofVectorLattice_abs]
    have hnonneg : 0 ≤ x ⊔ y - x ⊓ y := sub_nonneg.mpr inf_le_sup
    rw [abs_of_nonneg hnonneg, abs_sub_eq_sup_sub_inf x y]
  tfae_have 1 → 4 := fun h1 z ↦
    ⟨vl_strongRel_of_abs_sub_le h1 (abs_sup_sub_sup_le_abs x y z),
      vl_strongRel_of_abs_sub_le h1 (abs_inf_sub_inf_le_abs x y z)⟩
  tfae_have 4 → 2 := by
    intro h4
    rcases h4 0 with ⟨hsup, hinf⟩
    refine ⟨?_, ?_⟩
    · simpa only [posPart_def] using hsup
    · have hneg := strongRel_neg _ hinf
      have hx : -(x ⊓ 0) = x⁻ := by
        rw [neg_inf, neg_zero, ← negPart_def]
      have hy : -(y ⊓ 0) = y⁻ := by
        rw [neg_inf, neg_zero, ← negPart_def]
      rwa [hx, hy] at hneg
  tfae_finish

/-- Proposition 3.7(1): in a vector lattice, `x ~_{x₀} y` implies `|x| ~_{x₀} |y|`. -/
theorem strongRel_abs {x₀ x y : X}
    (h : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ |x| |y| :=
  vl_strongRel_of_abs_sub_le h (abs_abs_sub_abs_le_abs_sub x y)

/-- Proposition 3.7(2): in a vector lattice, `|x| ~_{x₀} |y|` implies
`|x + y| ⊓ |x - y| ~_{x₀} 0`. -/
theorem strongRel_abs_add_inf_abs_sub_zero {x₀ x y : X}
    (h : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ |x| |y|) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x + y| ⊓ |x - y|) 0 := by
  refine vl_strongRel_of_abs_sub_le h ?_
  rw [sub_zero, abs_add_inf_abs_sub_eq_abs_abs_sub_abs, abs_of_nonneg (abs_nonneg (|x| - |y|))]

/-- Proposition 3.7(3): in a vector lattice, `|x| ~_{x₀} -|y|` implies
`|x + y| ⊔ |x - y| ~_{x₀} 0`, `x ~_{x₀} y`, and `x ~_{x₀} -y`. -/
theorem strongRel_abs_neg_abs_imp {x₀ x y : X}
    (h : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ |x| (-|y|)) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x + y| ⊔ |x - y|) 0 ∧
      StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y ∧
      StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x (-y) := by
  have hnonneg : 0 ≤ |x + y| ⊔ |x - y| := le_sup_of_le_left (abs_nonneg (x + y))
  have hsup : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x + y| ⊔ |x - y|) 0 := by
    refine vl_strongRel_of_abs_sub_le h ?_
    rw [sub_zero, sub_neg_eq_add, abs_add_sup_abs_sub_eq_abs_add_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))]
  have hxy : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y := by
    refine vl_strongRel_of_abs_sub_le hsup ?_
    rw [sub_zero, abs_of_nonneg hnonneg]
    exact le_sup_right
  have hxny : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x (-y) := by
    refine vl_strongRel_of_abs_sub_le hsup ?_
    rw [sub_zero, sub_neg_eq_add, abs_of_nonneg hnonneg]
    exact le_sup_left
  exact ⟨hsup, hxy, hxny⟩

/-- Proposition 3.7(4): in a vector lattice, `x ⊔ y ~_{x₀} 0` and `x ⊓ y ~_{x₀} 0` imply
`x ~_{x₀} y`. -/
theorem strongRel_of_sup_zero_of_inf_zero {x₀ x y : X}
    (hsup : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊔ y) 0)
    (hinf : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊓ y) 0) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y := by
  have hsub := hsup.sub hinf
  rw [sub_self, ← abs_sub_eq_sup_sub_inf] at hsub
  refine vl_strongRel_of_abs_sub_le hsub ?_
  rw [sub_zero, abs_of_nonneg (abs_nonneg (x - y))]

/-- Proposition 3.7(5): in a vector lattice, `x ~_{x₀} y` and `x ~_{x₀} -y` imply
`x ~_{x₀} 0`, `x ⊔ y ~_{x₀} 0`, `x ⊓ y ~_{x₀} 0`, `|x| ⊔ |y| ~_{x₀} 0`, and
`|x| ⊓ |y| ~_{x₀} 0`. -/
theorem strongRel_and_neg_imp {x₀ x y : X}
    (hxy : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x y)
    (hxny : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x (-y)) :
    StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x 0 ∧
      StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊔ y) 0 ∧
      StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊓ y) 0 ∧
      StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x| ⊔ |y|) 0 ∧
      StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x| ⊓ |y|) 0 := by
  have hx0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ x 0 := by
    have h2 := (hxy.add hxny).smul (1 / 2 : ℝ)
    have hL : (1 / 2 : ℝ) • (x + x) = x := by
      rw [← two_smul ℝ x, smul_smul]
      norm_num
    have hR : (1 / 2 : ℝ) • (y + -y) = 0 := by
      rw [add_neg_cancel, smul_zero]
    rwa [hL, hR] at h2
  have hxmy0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x - y) 0 := by
    simpa [StrongRel] using hxy
  have hxpy0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x + y) 0 := by
    simpa [StrongRel, sub_neg_eq_add] using hxny
  have habs_xmy0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ |x - y| 0 := by
    refine vl_strongRel_of_abs_sub_le hxmy0 ?_
    rw [sub_zero, sub_zero, abs_of_nonneg (abs_nonneg (x - y))]
  have habs_xpy0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ |x + y| 0 := by
    refine vl_strongRel_of_abs_sub_le hxpy0 ?_
    rw [sub_zero, sub_zero, abs_of_nonneg (abs_nonneg (x + y))]
  have hsup0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊔ y) 0 := by
    have h := (hxpy0.add habs_xmy0).smul (1 / 2 : ℝ)
    rw [add_zero, smul_zero, ← sup_eq_half_add_add_abs_sub] at h
    exact h
  have hinf0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (x ⊓ y) 0 := by
    have h := (hxpy0.sub habs_xmy0).smul (1 / 2 : ℝ)
    rw [sub_zero, smul_zero, ← inf_eq_half_add_sub_abs_sub] at h
    exact h
  have habs_sup0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x| ⊔ |y|) 0 := by
    have h := (habs_xpy0.add habs_xmy0).smul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) • (|x + y| + |x - y|) = |x| ⊔ |y| := by
      have h1 : |x + y| + |x - y| = |x| + |y| + |(|x| - |y|)| := by
        calc
          |x + y| + |x - y| = |x + y| ⊓ |x - y| + |x + y| ⊔ |x - y| :=
            (inf_add_sup |x + y| |x - y|).symm
          _ = |(|x| - |y|)| + (|x| + |y|) := by
            rw [abs_add_inf_abs_sub_eq_abs_abs_sub_abs, abs_add_sup_abs_sub_eq_abs_add_abs]
          _ = |x| + |y| + |(|x| - |y|)| := add_comm _ _
      rw [h1, ← sup_eq_half_add_add_abs_sub]
    rwa [add_zero, smul_zero, heq] at h
  have habs_inf0 : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x| ⊓ |y|) 0 := by
    have hdiff : StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ (|x + y| - |x - y|) 0 := by
      simpa [sub_zero] using habs_xpy0.sub habs_xmy0
    have habs_diff :
        StrongRel AbsolutelyOrderedSpace.ofVectorLattice x₀ |(|x + y| - |x - y|)| 0 := by
      refine vl_strongRel_of_abs_sub_le hdiff ?_
      rw [sub_zero, sub_zero, abs_of_nonneg (abs_nonneg (|x + y| - |x - y|))]
    have h := habs_diff.smul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) • |(|x + y| - |x - y|)| = |x| ⊓ |y| := by
      have h1 : |(|x + y| - |x - y|)| = |x| + |y| - |(|x| - |y|)| := by
        rw [abs_sub_eq_sup_sub_inf, abs_add_sup_abs_sub_eq_abs_add_abs,
          abs_add_inf_abs_sub_eq_abs_abs_sub_abs]
      rw [h1, ← inf_eq_half_add_sub_abs_sub]
    rwa [smul_zero, heq] at h
  exact ⟨hx0, hsup0, hinf0, habs_sup0, habs_inf0⟩

end VectorLattice

end Papers.arxiv_2504_07588

end
