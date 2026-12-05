module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "On the structure of
   modular lattices -- Axioms for gluing", arXiv:2504.05507 (v1),
   https://arxiv.org/abs/2504.05507v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05507.SaturatedChains

/-!
# Baseline, Minimal, and Maximal Gluing Axiom Systems

This module formalizes the three gluing axiom systems for polytone and monotone systems of modular
lattices from Sections 3, 4, and 5 of Dale R. Worley's *On the structure of modular lattices --
Axioms for gluing* (`arXiv:2504.05507v1`), together with extended connections and order-dual
equivalences:

- **Section 3 (Baseline axioms)**: `BaselinePolytoneSystem` (`(PS1)`--`(PS9)`), monotony
  `BaselinePolytoneSystem.IsMonotone` (`(MS)`), `MonotonePolytoneSystem`, extended connections
  `BaselinePolytoneSystem.phiExt` on all `x ≤ y`, and `BaselinePolytoneSystem.dual`.
- **Section 4 (Minimal axioms)**: cover-map predicates `SatisfiesPS3Minus`,
  `SatisfiesPS6MinusMeet`, `SatisfiesPS6MinusJoin`, `SatisfiesPS6Minus`, `SatisfiesPS7MinusMeet`,
  `SatisfiesPS8MinusJoin`, `SatisfiesMSCover`, dual cover family `omegaDual`, order-dual
  equivalences, and structures `MinimalPolytoneSystemMeet`, `MinimalPolytoneSystemJoin`, and
  `MinimalPolytoneSystem`.
- **Section 5 (Maximal axioms)**: `MaximalPolytoneSystem` (`(PS1⁺)`--`(PS9⁺)`), monotony
  `MaximalPolytoneSystem.IsMonotone`, and `MaximalPolytoneSystem.dual`.

## Main declarations

- `BaselinePolytoneSystem`, `MonotonePolytoneSystem`, `BaselinePolytoneSystem.phiExt`,
  `BaselinePolytoneSystem.dual`, `MonotonePolytoneSystem.dual`
- `SatisfiesPS3Minus`, `SatisfiesPS6MinusMeet`, `SatisfiesPS6MinusJoin`, `SatisfiesPS6Minus`,
  `SatisfiesPS7MinusMeet`, `SatisfiesPS8MinusJoin`, `SatisfiesMSCover`, `omegaDual`
- `MinimalPolytoneSystemMeet`, `MinimalPolytoneSystemJoin`, `MinimalPolytoneSystem`,
  `MinimalPolytoneSystemMeet.dualEquivJoin`, `MinimalPolytoneSystem.dual`
- `MaximalPolytoneSystem`, `MaximalPolytoneSystem.IsMonotone`, `MaximalPolytoneSystem.dual`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`):
  - Section 3: baseline/monotone
    polytone systems and extended connections `phiExt`.
  - Section 4: minimal cover-map predicates and minimal polytone systems.
  - Section 5: maximal polytone systems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05507

universe u v

private theorem preimage_ofDual_eq_univ_iff {α : Type*} {s : Set α} :
    (OrderDual.ofDual ⁻¹' s : Set αᵒᵈ) = Set.univ ↔ s = Set.univ :=
  ⟨fun h ↦ Set.eq_univ_of_forall fun x ↦ by
      simpa using Set.eq_univ_iff_forall.mp h (OrderDual.toDual x),
    fun h ↦ by simp [h]⟩

private theorem pequivDom_pequivDual_ne_univ_iff {A B : Type*} {f : A ≃. B} :
    pequivDom (pequivDual f) ≠ Set.univ ↔ pequivIm f ≠ Set.univ := by
  rw [pequivDom_pequivDual, ne_eq, preimage_ofDual_eq_univ_iff]

private theorem pequivIm_pequivDual_ne_univ_iff {A B : Type*} {f : A ≃. B} :
    pequivIm (pequivDual f) ≠ Set.univ ↔ pequivDom f ≠ Set.univ := by
  rw [pequivIm_pequivDual, ne_eq, preimage_ofDual_eq_univ_iff]

private theorem dual_dual_gamma {S' : Type u} [Lattice S'] (γ : Order.LatticeTolerance S') :
    γ.dual.dual = γ :=
  Order.LatticeTolerance.ext <| funext fun x ↦ funext fun y ↦ propext <|
    (γ.dual.dual.rel_def x y).trans (((γ.dual.dual_apply x y).trans (γ.dual_apply _ _)).trans
      (γ.rel_def _ _).symm)

/-! ### Section 3: Baseline and Monotone Polytone Systems -/

/-- A polytone system satisfying the baseline gluing axioms `(PS1)`--`(PS9)` (`def:polytone`) over
a skeleton lattice `S` and block lattices `(L x)_{x ∈ S}`. -/
@[ext]
structure BaselinePolytoneSystem (S : Type u) [Lattice S]
    (L : S → Type v) [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)] where
  /-- Overlap tolerance `γ` on the skeleton lattice `S`. -/
  gamma : Order.LatticeTolerance S
  /-- Connection partial bijections `φ_{x, y} : L x ≃. L y` for `x ≤_γ y`. -/
  phi : ∀ ⦃x y : S⦄, gamma.tolLe x y → (L x ≃. L y)
  /-- `(PS1)`: the skeleton `S` is locally finite with finite covers. -/
  ps1 : IsLffc S
  /-- `(PS2)`: every block `L x` is finite, modular, and complemented. -/
  ps2 : ∀ x : S, IsFmc (L x)
  /-- `(PS3)`: for `x ≤_γ y`, `φ_{x, y}` is a partial lattice isomorphism. -/
  ps3 : ∀ ⦃x y : S⦄ (h : gamma.tolLe x y), IsPartialLatticeIso (phi h)
  /-- `(PS4)`: for every `x ∈ S`, `φ_{x, x}` is the identity partial bijection on `L x`. -/
  ps4 : ∀ x : S, phi (gamma.tolLe_refl x) = PEquiv.refl (L x)
  /-- `(PS5)`: if `x ≤_γ y ≤_γ z` and `im φ_{x, y} ∩ dom φ_{y, z}` is nonempty, then `γ x z`. -/
  ps5 : ∀ ⦃x y z : S⦄ (hxy : gamma.tolLe x y) (hyz : gamma.tolLe y z),
    (pequivIm (phi hxy) ∩ pequivDom (phi hyz)).Nonempty → gamma x z
  /-- `(PS6)`: for `x ≤ z ≤ y` with `x ≤_γ y`, `φ_{x, y} = φ_{z, y} ∘ φ_{x, z}`. -/
  ps6 : ∀ ⦃x z y : S⦄ (hxz : x ≤ z) (hzy : z ≤ y) (hxy : gamma.tolLe x y),
    phi hxy = (phi (tolLe_left_of_between gamma hxz hzy hxy)).trans
      (phi (tolLe_right_of_between gamma hxz hzy hxy))
  /-- `(PS7)`: for `γ x y`, `im φ_{x, x ⊔ y} ∩ im φ_{y, x ⊔ y} ⊆ im φ_{x ⊓ y, x ⊔ y}`. -/
  ps7 : ∀ ⦃x y : S⦄ (hxy : gamma x y),
    pequivIm (phi (tolLe_sup_left_of_rel gamma hxy)) ∩
      pequivIm (phi (tolLe_sup_right_of_rel gamma hxy)) ⊆
      pequivIm (phi (tolLe_inf_sup_of_rel gamma hxy))
  /-- `(PS8)`: for `γ x y`, `dom φ_{x ⊓ y, x} ∩ dom φ_{x ⊓ y, y} ⊆ dom φ_{x ⊓ y, x ⊔ y}`. -/
  ps8 : ∀ ⦃x y : S⦄ (hxy : gamma x y),
    pequivDom (phi (tolLe_inf_left_of_rel gamma hxy)) ∩
      pequivDom (phi (tolLe_inf_right_of_rel gamma hxy)) ⊆
      pequivDom (phi (tolLe_inf_sup_of_rel gamma hxy))
  /-- `(PS9)`: covering pairs `x ⋖ y` in `S` satisfy `γ x y`. -/
  ps9 : ∀ ⦃x y : S⦄, x ⋖ y → gamma x y

namespace BaselinePolytoneSystem

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Extensionality for `BaselinePolytoneSystem` via equality of tolerances and connection maps. -/
theorem ext' {sys₁ sys₂ : BaselinePolytoneSystem S L} (hγ : sys₁.gamma = sys₂.gamma)
    (hφ : ∀ ⦃x y : S⦄ (h₁ : sys₁.gamma.tolLe x y) (h₂ : sys₂.gamma.tolLe x y),
      sys₁.phi h₁ = sys₂.phi h₂) : sys₁ = sys₂ := by
  cases sys₁; cases sys₂; dsimp at hγ; subst hγ; congr; funext x y h; exact hφ h h

/-- Monotony condition `(MS)` on a baseline polytone system. -/
def IsMonotone (sys : BaselinePolytoneSystem S L) : Prop :=
  ∀ ⦃x y : S⦄ (h : x ⋖ y),
    pequivDom (sys.phi ⟨h.le, sys.ps9 h⟩) ≠ Set.univ ∧
      pequivIm (sys.phi ⟨h.le, sys.ps9 h⟩) ≠ Set.univ

/-- Definitional unfolding of `BaselinePolytoneSystem.IsMonotone`. -/
theorem isMonotone_def (sys : BaselinePolytoneSystem S L) :
    sys.IsMonotone ↔ ∀ ⦃x y : S⦄ (h : x ⋖ y),
      pequivDom (sys.phi ⟨h.le, sys.ps9 h⟩) ≠ Set.univ ∧
        pequivIm (sys.phi ⟨h.le, sys.ps9 h⟩) ≠ Set.univ := by rfl

/-- Characterization of `BaselinePolytoneSystem.IsMonotone`. -/
@[simp, grind =] theorem isMonotone_iff (sys : BaselinePolytoneSystem S L) :
    sys.IsMonotone ↔ ∀ ⦃x y : S⦄ (h : x ⋖ y),
      pequivDom (sys.phi ⟨h.le, sys.ps9 h⟩) ≠ Set.univ ∧
        pequivIm (sys.phi ⟨h.le, sys.ps9 h⟩) ≠ Set.univ := by rfl

/-- Extended connection partial bijection `φ_{x, y}` (`def:phi-extended`) for all `x ≤ y` in `S`:
equals `sys.phi ⟨hxy, hγ⟩` when `sys.gamma x y`, and `⊥` otherwise. -/
noncomputable def phiExt (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    L x ≃. L y := by
  classical exact if hγ : sys.gamma x y then sys.phi ⟨hxy, hγ⟩ else ⊥

/-- Definitional unfolding of `BaselinePolytoneSystem.phiExt`. -/
theorem phiExt_def (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y)
    [Decidable (sys.gamma x y)] :
    sys.phiExt hxy = if hγ : sys.gamma x y then sys.phi ⟨hxy, hγ⟩ else ⊥ := by
  unfold phiExt; congr

/-- When `sys.gamma x y` holds, `sys.phiExt hxy` agrees with `sys.phi ⟨hxy, hγ⟩`. -/
@[simp] theorem phiExt_of_rel (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y)
    (hγ : sys.gamma x y) : sys.phiExt hxy = sys.phi ⟨hxy, hγ⟩ := by
  classical rw [phiExt_def]; simp [hγ]

/-- When `¬ sys.gamma x y`, `sys.phiExt hxy` is `⊥`. -/
@[simp] theorem phiExt_of_not_rel (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y)
    (hγ : ¬ sys.gamma x y) : sys.phiExt hxy = ⊥ := by
  classical rw [phiExt_def]; simp [hγ]

/-- On equal endpoints `x ≤_γ x`, `sys.phi` is `PEquiv.refl (L x)`. -/
@[simp] theorem phi_refl (sys : BaselinePolytoneSystem S L) (x : S) :
    sys.phi (sys.gamma.tolLe_refl x) = PEquiv.refl (L x) := sys.ps4 x

/-- On equal endpoints `x ≤ x`, `sys.phiExt` is `PEquiv.refl (L x)`. -/
theorem phiExt_refl (sys : BaselinePolytoneSystem S L) (x : S) :
    sys.phiExt (le_refl x) = PEquiv.refl (L x) := by
  rw [sys.phiExt_of_rel (le_refl x) (sys.gamma.refl x)]; exact sys.ps4 x

/-- `sys.phiExt hxy` is nonempty if and only if `sys.gamma x y`. -/
theorem phiExt_ne_bot_iff (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.phiExt hxy ≠ ⊥ ↔ sys.gamma x y := by
  by_cases hγ : sys.gamma x y
  · rw [sys.phiExt_of_rel hxy hγ]; exact iff_of_true (sys.ps3 ⟨hxy, hγ⟩).ne_bot hγ
  · rw [sys.phiExt_of_not_rel hxy hγ]; exact iff_of_false (not_not.mpr rfl) hγ

/-- `sys.phiExt hxy` equals `⊥` if and only if `¬ sys.gamma x y`. -/
@[simp] theorem phiExt_eq_bot_iff (sys : BaselinePolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.phiExt hxy = ⊥ ↔ ¬ sys.gamma x y :=
  (not_iff_comm.mp (sys.phiExt_ne_bot_iff hxy)).symm

private def toDualSys {S' : Type u} [Lattice S'] {L' : S' → Type v}
    [∀ x, Lattice (L' x)] [∀ x, BoundedOrder (L' x)] (sys : BaselinePolytoneSystem S' L') :
    BaselinePolytoneSystem S'ᵒᵈ (fun x : S'ᵒᵈ ↦ (L' (OrderDual.ofDual x))ᵒᵈ) where
  gamma := sys.gamma.dual
  phi := fun ⦃_ _⦄ h ↦ pequivDual (sys.phi ((tolLe_dual_iff sys.gamma).mp h))
  ps1 := sys.ps1.dual
  ps2 x := (sys.ps2 (OrderDual.ofDual x)).dual
  ps3 := fun ⦃_ _⦄ h ↦ (sys.ps3 ((tolLe_dual_iff sys.gamma).mp h)).dual
  ps4 x := by
    have hprf : (tolLe_dual_iff sys.gamma).mp (sys.gamma.dual.tolLe_refl x) =
        sys.gamma.tolLe_refl (OrderDual.ofDual x) := Subsingleton.elim _ _
    rw [hprf, sys.ps4, pequivDual_refl]
  ps5 := fun ⦃x y z⦄ hxy hyz ⟨u, huIm, huDom⟩ ↦ by
    rw [pequivIm_pequivDual] at huIm; rw [pequivDom_pequivDual] at huDom
    exact (sys.gamma.dual_apply x z).mpr (sys.gamma.symm
      (sys.ps5 ((tolLe_dual_iff sys.gamma).mp hyz) ((tolLe_dual_iff sys.gamma).mp hxy)
        ⟨OrderDual.ofDual u, huDom, huIm⟩))
  ps6 := fun ⦃x z y⦄ hxz hzy hxy ↦ by
    have h6 := congrArg pequivDual
      (sys.ps6 (OrderDual.ofDual_le_ofDual.mpr hzy) (OrderDual.ofDual_le_ofDual.mpr hxz)
        ((tolLe_dual_iff sys.gamma).mp hxy))
    rwa [pequivDual_trans] at h6
  ps7 := fun ⦃x y⦄ hxy u ⟨hu₁, hu₂⟩ ↦ by
    rw [pequivIm_pequivDual] at hu₁ hu₂ ⊢
    exact sys.ps8 ((sys.gamma.dual_apply x y).mp hxy) ⟨hu₁, hu₂⟩
  ps8 := fun ⦃x y⦄ hxy u ⟨hu₁, hu₂⟩ ↦ by
    rw [pequivDom_pequivDual] at hu₁ hu₂ ⊢
    exact sys.ps7 ((sys.gamma.dual_apply x y).mp hxy) ⟨hu₁, hu₂⟩
  ps9 := fun ⦃x y⦄ h ↦ (sys.gamma.dual_apply x y).mpr (sys.gamma.symm (sys.ps9 h.ofDual))

/-- Order-dual equivalence of baseline polytone systems. -/
def dual :
    BaselinePolytoneSystem S L ≃
      BaselinePolytoneSystem Sᵒᵈ (fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ) where
  toFun := toDualSys
  invFun := toDualSys
  left_inv sys := ext' (dual_dual_gamma sys.gamma) fun _ _ _ _ ↦ pequivDual_pequivDual _
  right_inv sys := ext' (dual_dual_gamma sys.gamma) fun _ _ _ _ ↦ pequivDual_pequivDual _

@[simp] theorem dual_gamma (sys : BaselinePolytoneSystem S L) :
    (dual sys).gamma = sys.gamma.dual := by rfl
@[simp] theorem dual_phi (sys : BaselinePolytoneSystem S L) {x y : Sᵒᵈ}
    (h : (dual sys).gamma.tolLe x y) :
    (dual sys).phi h =
      pequivDual (sys.phi ((tolLe_dual_iff sys.gamma).mp (by rwa [← dual_gamma]))) := by rfl

/-- Order-dual invariance of `IsMonotone` for baseline polytone systems. -/
theorem isMonotone_dual_iff (sys : BaselinePolytoneSystem S L) :
    (dual sys).IsMonotone ↔ sys.IsMonotone :=
  ⟨fun h _ _ hxy ↦
      ⟨pequivIm_pequivDual_ne_univ_iff.mp ((isMonotone_iff (dual sys)).mp h hxy.toDual).2,
        pequivDom_pequivDual_ne_univ_iff.mp ((isMonotone_iff (dual sys)).mp h hxy.toDual).1⟩,
    fun h _ _ hxy ↦
      ⟨pequivDom_pequivDual_ne_univ_iff.mpr ((isMonotone_iff sys).mp h hxy.ofDual).2,
        pequivIm_pequivDual_ne_univ_iff.mpr ((isMonotone_iff sys).mp h hxy.ofDual).1⟩⟩

end BaselinePolytoneSystem

/-- A monotone polytone system: a baseline polytone system additionally satisfying `(MS)`. -/
@[ext]
structure MonotonePolytoneSystem (S : Type u) [Lattice S]
    (L : S → Type v) [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]
    extends BaselinePolytoneSystem S L where
  /-- `(MS)`: for every cover `x ⋖ y`, `dom φ_{x, y} ≠ Set.univ` and `im φ_{x, y} ≠ Set.univ`. -/
  ms : toBaselinePolytoneSystem.IsMonotone

/-- Order-dual equivalence for monotone polytone systems. -/
def MonotonePolytoneSystem.dual {S : Type u} [Lattice S]
    {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)] :
    MonotonePolytoneSystem S L ≃
      MonotonePolytoneSystem Sᵒᵈ (fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ) where
  toFun sys := ⟨BaselinePolytoneSystem.dual sys.toBaselinePolytoneSystem,
    (BaselinePolytoneSystem.isMonotone_dual_iff _).mpr sys.ms⟩
  invFun sys := ⟨BaselinePolytoneSystem.dual.symm sys.toBaselinePolytoneSystem,
    (BaselinePolytoneSystem.isMonotone_dual_iff _).mp
      ((BaselinePolytoneSystem.dual.apply_symm_apply sys.toBaselinePolytoneSystem).symm ▸ sys.ms)⟩
  left_inv sys := by cases sys; simp
  right_inv sys := by cases sys; simp

/-! ### Section 4: Minimal Gluing Axioms -/

section MinimalPredicates

/-- Order-dual cover family sending `h : x ⋖ y` in `Sᵒᵈ` to `pequivDual (ω h.ofDual)`. -/
@[expose] def omegaDual {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    ∀ ⦃x y : Sᵒᵈ⦄, x ⋖ y → ((L (OrderDual.ofDual x))ᵒᵈ ≃. (L (OrderDual.ofDual y))ᵒᵈ) :=
  fun _ _ h ↦ pequivDual (ω h.ofDual)

@[simp, grind =] theorem omegaDual_apply {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) {x y : Sᵒᵈ} (h : x ⋖ y) :
    omegaDual ω h = pequivDual (ω h.ofDual) := rfl

private theorem omegaDual_omegaDual {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : omegaDual (omegaDual ω) = ω := by
  funext x y h; exact pequivDual_pequivDual (ω h)

/-- Minimal axiom `(PS3⁻)`: every cover map `ω h` (`x ⋖ y`) is a partial lattice isomorphism. -/
def SatisfiesPS3Minus {S : Type u} [Preorder S] {L : S → Type v} [∀ x, Lattice (L x)]
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  ∀ ⦃x y : S⦄ (h : x ⋖ y), IsPartialLatticeIso (ω h)
theorem satisfiesPS3Minus_def {S : Type u} [Preorder S] {L : S → Type v} [∀ x, Lattice (L x)]
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS3Minus ω ↔ ∀ ⦃x y : S⦄ (h : x ⋖ y), IsPartialLatticeIso (ω h) := by rfl
@[simp, grind =] theorem satisfiesPS3Minus_iff {S : Type u} [Preorder S] {L : S → Type v}
    [∀ x, Lattice (L x)] (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS3Minus ω ↔ ∀ ⦃x y : S⦄ (h : x ⋖ y), IsPartialLatticeIso (ω h) := by rfl

/-- Minimal axiom `(PS6⁻∧)` (`PS10-m`): diamond composition compatibility above `x ⊓ y ⋖ x, y`. -/
def SatisfiesPS6MinusMeet {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  ∀ ⦃x y : S⦄ (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y),
    ∃ (sx sy : SatChain S) (hsx₁ : sx.head = x) (hsx₂ : sx.last = x ⊔ y)
      (hsy₁ : sy.head = y) (hsy₂ : sy.last = x ⊔ y),
      (ω hx).trans (chainEvalBetween ω sx hsx₁ hsx₂) =
        (ω hy).trans (chainEvalBetween ω sy hsy₁ hsy₂)
theorem satisfiesPS6MinusMeet_def {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusMeet ω ↔ ∀ ⦃x y : S⦄ (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y),
      ∃ (sx sy : SatChain S) (hsx₁ : sx.head = x) (hsx₂ : sx.last = x ⊔ y)
        (hsy₁ : sy.head = y) (hsy₂ : sy.last = x ⊔ y),
        (ω hx).trans (chainEvalBetween ω sx hsx₁ hsx₂) =
          (ω hy).trans (chainEvalBetween ω sy hsy₁ hsy₂) := by rfl
@[simp, grind =] theorem satisfiesPS6MinusMeet_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusMeet ω ↔ ∀ ⦃x y : S⦄ (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y),
      ∃ (sx sy : SatChain S) (hsx₁ : sx.head = x) (hsx₂ : sx.last = x ⊔ y)
        (hsy₁ : sy.head = y) (hsy₂ : sy.last = x ⊔ y),
        (ω hx).trans (chainEvalBetween ω sx hsx₁ hsx₂) =
          (ω hy).trans (chainEvalBetween ω sy hsy₁ hsy₂) := by rfl

/-- Minimal axiom `(PS6⁻∨)` (`PS10-j`): diamond composition compatibility below `x, y ⋖ x ⊔ y`. -/
def SatisfiesPS6MinusJoin {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  ∀ ⦃x y : S⦄ (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y),
    ∃ (sx sy : SatChain S) (hsx₁ : sx.head = x ⊓ y) (hsx₂ : sx.last = x)
      (hsy₁ : sy.head = x ⊓ y) (hsy₂ : sy.last = y),
      (chainEvalBetween ω sx hsx₁ hsx₂).trans (ω hx) =
        (chainEvalBetween ω sy hsy₁ hsy₂).trans (ω hy)
theorem satisfiesPS6MinusJoin_def {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusJoin ω ↔ ∀ ⦃x y : S⦄ (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y),
      ∃ (sx sy : SatChain S) (hsx₁ : sx.head = x ⊓ y) (hsx₂ : sx.last = x)
        (hsy₁ : sy.head = x ⊓ y) (hsy₂ : sy.last = y),
        (chainEvalBetween ω sx hsx₁ hsx₂).trans (ω hx) =
          (chainEvalBetween ω sy hsy₁ hsy₂).trans (ω hy) := by rfl
@[simp, grind =] theorem satisfiesPS6MinusJoin_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusJoin ω ↔ ∀ ⦃x y : S⦄ (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y),
      ∃ (sx sy : SatChain S) (hsx₁ : sx.head = x ⊓ y) (hsx₂ : sx.last = x)
        (hsy₁ : sy.head = x ⊓ y) (hsy₂ : sy.last = y),
        (chainEvalBetween ω sx hsx₁ hsx₂).trans (ω hx) =
          (chainEvalBetween ω sy hsy₁ hsy₂).trans (ω hy) := by rfl

/-- Minimal axiom `(PS6⁻)` (`PS10-`): disjunction of `(PS6⁻∧)` and `(PS6⁻∨)`. -/
def SatisfiesPS6Minus {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  SatisfiesPS6MinusMeet ω ∨ SatisfiesPS6MinusJoin ω
theorem satisfiesPS6Minus_def {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6Minus ω ↔ SatisfiesPS6MinusMeet ω ∨ SatisfiesPS6MinusJoin ω := by rfl
@[simp, grind =] theorem satisfiesPS6Minus_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6Minus ω ↔ SatisfiesPS6MinusMeet ω ∨ SatisfiesPS6MinusJoin ω := by rfl

/-- Minimal axiom `(PS7⁻∧)` (`PS11-mm`): domain intersection inclusion above `x ⊓ y ⋖ x, y`. -/
def SatisfiesPS7MinusMeet {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  ∀ ⦃x y : S⦄ (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y),
    ∃ (sz : SatChain S) (hz₁ : sz.head = x ⊓ y) (hz₂ : sz.last = x ⊔ y),
      pequivDom (ω hx) ∩ pequivDom (ω hy) ⊆ pequivDom (chainEvalBetween ω sz hz₁ hz₂)
theorem satisfiesPS7MinusMeet_def {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS7MinusMeet ω ↔ ∀ ⦃x y : S⦄ (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y),
      ∃ (sz : SatChain S) (hz₁ : sz.head = x ⊓ y) (hz₂ : sz.last = x ⊔ y),
        pequivDom (ω hx) ∩ pequivDom (ω hy) ⊆ pequivDom (chainEvalBetween ω sz hz₁ hz₂) := by rfl
@[simp, grind =] theorem satisfiesPS7MinusMeet_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS7MinusMeet ω ↔ ∀ ⦃x y : S⦄ (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y),
      ∃ (sz : SatChain S) (hz₁ : sz.head = x ⊓ y) (hz₂ : sz.last = x ⊔ y),
        pequivDom (ω hx) ∩ pequivDom (ω hy) ⊆ pequivDom (chainEvalBetween ω sz hz₁ hz₂) := by rfl

/-- Minimal axiom `(PS8⁻∨)` (`PS11-jj`): image intersection inclusion below `x, y ⋖ x ⊔ y`. -/
def SatisfiesPS8MinusJoin {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  ∀ ⦃x y : S⦄ (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y),
    ∃ (sz : SatChain S) (hz₁ : sz.head = x ⊓ y) (hz₂ : sz.last = x ⊔ y),
      pequivIm (ω hx) ∩ pequivIm (ω hy) ⊆ pequivIm (chainEvalBetween ω sz hz₁ hz₂)
theorem satisfiesPS8MinusJoin_def {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS8MinusJoin ω ↔ ∀ ⦃x y : S⦄ (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y),
      ∃ (sz : SatChain S) (hz₁ : sz.head = x ⊓ y) (hz₂ : sz.last = x ⊔ y),
        pequivIm (ω hx) ∩ pequivIm (ω hy) ⊆ pequivIm (chainEvalBetween ω sz hz₁ hz₂) := by rfl
@[simp, grind =] theorem satisfiesPS8MinusJoin_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS8MinusJoin ω ↔ ∀ ⦃x y : S⦄ (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y),
      ∃ (sz : SatChain S) (hz₁ : sz.head = x ⊓ y) (hz₂ : sz.last = x ⊔ y),
        pequivIm (ω hx) ∩ pequivIm (ω hy) ⊆ pequivIm (chainEvalBetween ω sz hz₁ hz₂) := by rfl

/-- Cover monotony condition `(MS)` on a cover-map family `ω`. -/
def SatisfiesMSCover {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) : Prop :=
  ∀ ⦃x y : S⦄ (h : x ⋖ y), pequivDom (ω h) ≠ Set.univ ∧ pequivIm (ω h) ≠ Set.univ
theorem satisfiesMSCover_def {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesMSCover ω ↔
      ∀ ⦃x y : S⦄ (h : x ⋖ y), pequivDom (ω h) ≠ Set.univ ∧ pequivIm (ω h) ≠ Set.univ := by rfl
@[simp, grind =] theorem satisfiesMSCover_iff {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesMSCover ω ↔
      ∀ ⦃x y : S⦄ (h : x ⋖ y), pequivDom (ω h) ≠ Set.univ ∧ pequivIm (ω h) ≠ Set.univ := by rfl

/-- Order-dual transport of `SatisfiesPS3Minus`. -/
theorem SatisfiesPS3Minus.dual {S : Type u} [Preorder S] {L : S → Type v} [∀ x, Lattice (L x)]
    {ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)} (h : SatisfiesPS3Minus ω) :
    SatisfiesPS3Minus (omegaDual ω) := fun ⦃_ _⦄ hxy ↦ (h hxy.ofDual).dual

/-- Order-dual equivalence for `SatisfiesPS3Minus`. -/
theorem satisfiesPS3Minus_dual_iff {S : Type u} [Preorder S] {L : S → Type v}
    [∀ x, Lattice (L x)] (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS3Minus (omegaDual ω) ↔ SatisfiesPS3Minus ω :=
  ⟨fun h ↦ omegaDual_omegaDual ω ▸ h.dual, fun h ↦ h.dual⟩

/-- Order-dual transport sending `SatisfiesPS6MinusJoin` to `SatisfiesPS6MinusMeet`. -/
theorem SatisfiesPS6MinusJoin.dual {S : Type u} [Lattice S] {L : S → Type v}
    {ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)} (hjoin : SatisfiesPS6MinusJoin ω) :
    SatisfiesPS6MinusMeet (omegaDual ω) := by
  intro x y hx hy
  obtain ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, heq⟩ := hjoin hx.ofDual hy.ofDual
  refine ⟨sx.dual, sy.dual,
    (SatChain.head_dual sx).trans (congrArg OrderDual.toDual hsx₂),
    (SatChain.last_dual sx).trans (congrArg OrderDual.toDual hsx₁),
    (SatChain.head_dual sy).trans (congrArg OrderDual.toDual hsy₂),
    (SatChain.last_dual sy).trans (congrArg OrderDual.toDual hsy₁), ?_⟩
  exact (congrArg ((omegaDual ω hx).trans ·) (chainEvalBetween_dual ω sx hsx₁ hsx₂)).trans
    (((pequivDual_trans (chainEvalBetween ω sx hsx₁ hsx₂) (ω hx.ofDual)).symm.trans
      (congrArg pequivDual heq)).trans
      ((pequivDual_trans (chainEvalBetween ω sy hsy₁ hsy₂) (ω hy.ofDual)).trans
        (congrArg ((omegaDual ω hy).trans ·) (chainEvalBetween_dual ω sy hsy₁ hsy₂)).symm))

/-- Order-dual transport sending `SatisfiesPS6MinusMeet` to `SatisfiesPS6MinusJoin`. -/
theorem SatisfiesPS6MinusMeet.dual {S : Type u} [Lattice S] {L : S → Type v}
    {ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)} (hmeet : SatisfiesPS6MinusMeet ω) :
    SatisfiesPS6MinusJoin (omegaDual ω) := by
  intro x y hx hy
  obtain ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, heq⟩ := hmeet hx.ofDual hy.ofDual
  refine ⟨sx.dual, sy.dual,
    (SatChain.head_dual sx).trans (congrArg OrderDual.toDual hsx₂),
    (SatChain.last_dual sx).trans (congrArg OrderDual.toDual hsx₁),
    (SatChain.head_dual sy).trans (congrArg OrderDual.toDual hsy₂),
    (SatChain.last_dual sy).trans (congrArg OrderDual.toDual hsy₁), ?_⟩
  exact (congrArg (·.trans (omegaDual ω hx)) (chainEvalBetween_dual ω sx hsx₁ hsx₂)).trans
    (((pequivDual_trans (ω hx.ofDual) (chainEvalBetween ω sx hsx₁ hsx₂)).symm.trans
      (congrArg pequivDual heq)).trans
      ((pequivDual_trans (ω hy.ofDual) (chainEvalBetween ω sy hsy₁ hsy₂)).trans
        (congrArg (·.trans (omegaDual ω hy)) (chainEvalBetween_dual ω sy hsy₁ hsy₂)).symm))

/-- Order-dual equivalence between `SatisfiesPS6MinusMeet` and `SatisfiesPS6MinusJoin`. -/
theorem satisfiesPS6MinusMeet_dual_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusMeet (omegaDual ω) ↔ SatisfiesPS6MinusJoin ω :=
  ⟨fun h ↦ omegaDual_omegaDual ω ▸ h.dual, fun h ↦ h.dual⟩

/-- Order-dual equivalence between `SatisfiesPS6MinusJoin` and `SatisfiesPS6MinusMeet`. -/
theorem satisfiesPS6MinusJoin_dual_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6MinusJoin (omegaDual ω) ↔ SatisfiesPS6MinusMeet ω :=
  ⟨fun h ↦ omegaDual_omegaDual ω ▸ h.dual, fun h ↦ h.dual⟩

/-- Order-dual invariance of `SatisfiesPS6Minus`. -/
theorem satisfiesPS6Minus_dual_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS6Minus (omegaDual ω) ↔ SatisfiesPS6Minus ω := by
  rw [satisfiesPS6Minus_iff, satisfiesPS6Minus_iff,
    satisfiesPS6MinusMeet_dual_iff, satisfiesPS6MinusJoin_dual_iff, Or.comm]

/-- Order-dual transport sending `SatisfiesPS8MinusJoin` to `SatisfiesPS7MinusMeet`. -/
theorem SatisfiesPS8MinusJoin.dual {S : Type u} [Lattice S] {L : S → Type v}
    {ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)} (h8 : SatisfiesPS8MinusJoin ω) :
    SatisfiesPS7MinusMeet (omegaDual ω) := by
  intro x y hx hy
  obtain ⟨sz, hz₁, hz₂, hsub⟩ := h8 hx.ofDual hy.ofDual
  refine ⟨sz.dual,
    (SatChain.head_dual sz).trans (congrArg OrderDual.toDual hz₂),
    (SatChain.last_dual sz).trans (congrArg OrderDual.toDual hz₁), ?_⟩
  intro u ⟨hu₁, hu₂⟩
  rw [omegaDual_apply, pequivDom_pequivDual] at hu₁ hu₂
  exact ((congrArg pequivDom (chainEvalBetween_dual ω sz hz₁ hz₂)).trans
    (pequivDom_pequivDual (chainEvalBetween ω sz hz₁ hz₂))).symm ▸ hsub ⟨hu₁, hu₂⟩

/-- Order-dual transport sending `SatisfiesPS7MinusMeet` to `SatisfiesPS8MinusJoin`. -/
theorem SatisfiesPS7MinusMeet.dual {S : Type u} [Lattice S] {L : S → Type v}
    {ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)} (h7 : SatisfiesPS7MinusMeet ω) :
    SatisfiesPS8MinusJoin (omegaDual ω) := by
  intro x y hx hy
  obtain ⟨sz, hz₁, hz₂, hsub⟩ := h7 hx.ofDual hy.ofDual
  refine ⟨sz.dual,
    (SatChain.head_dual sz).trans (congrArg OrderDual.toDual hz₂),
    (SatChain.last_dual sz).trans (congrArg OrderDual.toDual hz₁), ?_⟩
  intro u ⟨hu₁, hu₂⟩
  rw [omegaDual_apply, pequivIm_pequivDual] at hu₁ hu₂
  exact ((congrArg pequivIm (chainEvalBetween_dual ω sz hz₁ hz₂)).trans
    (pequivIm_pequivDual (chainEvalBetween ω sz hz₁ hz₂))).symm ▸ hsub ⟨hu₁, hu₂⟩

/-- Order-dual equivalence between `SatisfiesPS7MinusMeet` and `SatisfiesPS8MinusJoin`. -/
theorem satisfiesPS7MinusMeet_dual_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS7MinusMeet (omegaDual ω) ↔ SatisfiesPS8MinusJoin ω :=
  ⟨fun h ↦ omegaDual_omegaDual ω ▸ h.dual, fun h ↦ h.dual⟩

/-- Order-dual equivalence between `SatisfiesPS8MinusJoin` and `SatisfiesPS7MinusMeet`. -/
theorem satisfiesPS8MinusJoin_dual_iff {S : Type u} [Lattice S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesPS8MinusJoin (omegaDual ω) ↔ SatisfiesPS7MinusMeet ω :=
  ⟨fun h ↦ omegaDual_omegaDual ω ▸ h.dual, fun h ↦ h.dual⟩

/-- Order-dual transport of `SatisfiesMSCover`. -/
theorem SatisfiesMSCover.dual {S : Type u} [Preorder S] {L : S → Type v}
    {ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)} (hms : SatisfiesMSCover ω) :
    SatisfiesMSCover (omegaDual ω) := fun ⦃_ _⦄ hxy ↦
  ⟨pequivDom_pequivDual_ne_univ_iff.mpr (hms hxy.ofDual).2,
    pequivIm_pequivDual_ne_univ_iff.mpr (hms hxy.ofDual).1⟩

/-- Order-dual invariance of `SatisfiesMSCover`. -/
theorem satisfiesMSCover_dual_iff {S : Type u} [Preorder S] {L : S → Type v}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) :
    SatisfiesMSCover (omegaDual ω) ↔ SatisfiesMSCover ω :=
  ⟨fun h ↦ omegaDual_omegaDual ω ▸ h.dual, fun h ↦ h.dual⟩

end MinimalPredicates

/-- Minimal polytone system (`def:polytone-min`) with the meet alternative `(PS6⁻∧)`. -/
@[ext]
structure MinimalPolytoneSystemMeet (S : Type u) [Lattice S]
    (L : S → Type v) [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)] where
  /-- Cover-indexed partial bijections `ω_{x, y} : L x ≃. L y` for `x ⋖ y`. -/
  omega : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)
  /-- `(PS1⁻)`: `S` is locally finite with finite covers. -/
  ps1 : IsLffc S
  /-- `(PS2⁻)`: every block `L x` is finite, modular, and complemented. -/
  ps2 : ∀ x : S, IsFmc (L x)
  /-- `(PS3⁻)`: every cover map is a partial lattice isomorphism. -/
  ps3 : SatisfiesPS3Minus omega
  /-- `(PS6⁻∧)`: diamond composition compatibility above common lower covers. -/
  ps6 : SatisfiesPS6MinusMeet omega
  /-- `(PS7⁻∧)`: domain intersection inclusion above common lower covers. -/
  ps7 : SatisfiesPS7MinusMeet omega
  /-- `(PS8⁻∨)`: image intersection inclusion below common upper covers. -/
  ps8 : SatisfiesPS8MinusJoin omega

/-- Minimal polytone system (`def:polytone-min`) with the join alternative `(PS6⁻∨)`. -/
@[ext]
structure MinimalPolytoneSystemJoin (S : Type u) [Lattice S]
    (L : S → Type v) [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)] where
  /-- Cover-indexed partial bijections `ω_{x, y} : L x ≃. L y` for `x ⋖ y`. -/
  omega : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)
  /-- `(PS1⁻)`: `S` is locally finite with finite covers. -/
  ps1 : IsLffc S
  /-- `(PS2⁻)`: every block `L x` is finite, modular, and complemented. -/
  ps2 : ∀ x : S, IsFmc (L x)
  /-- `(PS3⁻)`: every cover map is a partial lattice isomorphism. -/
  ps3 : SatisfiesPS3Minus omega
  /-- `(PS6⁻∨)`: diamond composition compatibility below common upper covers. -/
  ps6 : SatisfiesPS6MinusJoin omega
  /-- `(PS7⁻∧)`: domain intersection inclusion above common lower covers. -/
  ps7 : SatisfiesPS7MinusMeet omega
  /-- `(PS8⁻∨)`: image intersection inclusion below common upper covers. -/
  ps8 : SatisfiesPS8MinusJoin omega

/-- Minimal polytone system (`def:polytone-min`) with the disjunctive axiom `(PS6⁻)`. -/
@[ext]
structure MinimalPolytoneSystem (S : Type u) [Lattice S]
    (L : S → Type v) [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)] where
  /-- Cover-indexed partial bijections `ω_{x, y} : L x ≃. L y` for `x ⋖ y`. -/
  omega : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)
  /-- `(PS1⁻)`: `S` is locally finite with finite covers. -/
  ps1 : IsLffc S
  /-- `(PS2⁻)`: every block `L x` is finite, modular, and complemented. -/
  ps2 : ∀ x : S, IsFmc (L x)
  /-- `(PS3⁻)`: every cover map is a partial lattice isomorphism. -/
  ps3 : SatisfiesPS3Minus omega
  /-- `(PS6⁻)`: either `(PS6⁻∧)` or `(PS6⁻∨)`. -/
  ps6 : SatisfiesPS6Minus omega
  /-- `(PS7⁻∧)`: domain intersection inclusion above common lower covers. -/
  ps7 : SatisfiesPS7MinusMeet omega
  /-- `(PS8⁻∨)`: image intersection inclusion below common upper covers. -/
  ps8 : SatisfiesPS8MinusJoin omega

section MinimalAPI

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Monotony condition `(MS)` for `MinimalPolytoneSystemMeet`. -/
def MinimalPolytoneSystemMeet.IsMonotone (sys : MinimalPolytoneSystemMeet S L) : Prop :=
  SatisfiesMSCover sys.omega
theorem MinimalPolytoneSystemMeet.isMonotone_def (sys : MinimalPolytoneSystemMeet S L) :
    sys.IsMonotone ↔ SatisfiesMSCover sys.omega := by rfl
@[simp, grind =] theorem MinimalPolytoneSystemMeet.isMonotone_iff
    (sys : MinimalPolytoneSystemMeet S L) : sys.IsMonotone ↔ SatisfiesMSCover sys.omega := by rfl

/-- Forgetful conversion from `MinimalPolytoneSystemMeet` to `MinimalPolytoneSystem`. -/
def MinimalPolytoneSystemMeet.toMinimal (sys : MinimalPolytoneSystemMeet S L) :
    MinimalPolytoneSystem S L :=
  ⟨sys.omega, sys.ps1, sys.ps2, sys.ps3, Or.inl sys.ps6, sys.ps7, sys.ps8⟩
@[simp] theorem MinimalPolytoneSystemMeet.toMinimal_omega (sys : MinimalPolytoneSystemMeet S L) :
    sys.toMinimal.omega = sys.omega := by rfl

/-- Monotony condition `(MS)` for `MinimalPolytoneSystemJoin`. -/
def MinimalPolytoneSystemJoin.IsMonotone (sys : MinimalPolytoneSystemJoin S L) : Prop :=
  SatisfiesMSCover sys.omega
theorem MinimalPolytoneSystemJoin.isMonotone_def (sys : MinimalPolytoneSystemJoin S L) :
    sys.IsMonotone ↔ SatisfiesMSCover sys.omega := by rfl
@[simp, grind =] theorem MinimalPolytoneSystemJoin.isMonotone_iff
    (sys : MinimalPolytoneSystemJoin S L) : sys.IsMonotone ↔ SatisfiesMSCover sys.omega := by rfl

/-- Forgetful conversion from `MinimalPolytoneSystemJoin` to `MinimalPolytoneSystem`. -/
def MinimalPolytoneSystemJoin.toMinimal (sys : MinimalPolytoneSystemJoin S L) :
    MinimalPolytoneSystem S L :=
  ⟨sys.omega, sys.ps1, sys.ps2, sys.ps3, Or.inr sys.ps6, sys.ps7, sys.ps8⟩
@[simp] theorem MinimalPolytoneSystemJoin.toMinimal_omega (sys : MinimalPolytoneSystemJoin S L) :
    sys.toMinimal.omega = sys.omega := by rfl

/-- Monotony condition `(MS)` for `MinimalPolytoneSystem`. -/
def MinimalPolytoneSystem.IsMonotone (sys : MinimalPolytoneSystem S L) : Prop :=
  SatisfiesMSCover sys.omega
theorem MinimalPolytoneSystem.isMonotone_def (sys : MinimalPolytoneSystem S L) :
    sys.IsMonotone ↔ SatisfiesMSCover sys.omega := by rfl
@[simp, grind =] theorem MinimalPolytoneSystem.isMonotone_iff (sys : MinimalPolytoneSystem S L) :
    sys.IsMonotone ↔ SatisfiesMSCover sys.omega := by rfl

/-- Order-dual equivalence exchanging `MinimalPolytoneSystemMeet` and
`MinimalPolytoneSystemJoin`. -/
def MinimalPolytoneSystemMeet.dualEquivJoin :
    MinimalPolytoneSystemMeet S L ≃
      MinimalPolytoneSystemJoin Sᵒᵈ (fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ) where
  toFun sys := ⟨omegaDual sys.omega, sys.ps1.dual, fun x ↦ (sys.ps2 (OrderDual.ofDual x)).dual,
    sys.ps3.dual, sys.ps6.dual, sys.ps8.dual, sys.ps7.dual⟩
  invFun sys := ⟨omegaDual sys.omega, sys.ps1.dual, fun x ↦ (sys.ps2 (OrderDual.ofDual x)).dual,
    sys.ps3.dual, sys.ps6.dual, sys.ps8.dual, sys.ps7.dual⟩
  left_inv sys := MinimalPolytoneSystemMeet.ext (omegaDual_omegaDual sys.omega)
  right_inv sys := MinimalPolytoneSystemJoin.ext (omegaDual_omegaDual sys.omega)

@[simp] theorem MinimalPolytoneSystemMeet.dualEquivJoin_omega
    (sys : MinimalPolytoneSystemMeet S L) :
    (MinimalPolytoneSystemMeet.dualEquivJoin sys).omega = omegaDual sys.omega := by rfl
theorem MinimalPolytoneSystemMeet.isMonotone_dualEquivJoin_iff
    (sys : MinimalPolytoneSystemMeet S L) :
    (MinimalPolytoneSystemMeet.dualEquivJoin sys).IsMonotone ↔ sys.IsMonotone := by
  rw [MinimalPolytoneSystemJoin.isMonotone_iff, MinimalPolytoneSystemMeet.isMonotone_iff,
    MinimalPolytoneSystemMeet.dualEquivJoin_omega, satisfiesMSCover_dual_iff]

/-- Order-dual equivalence of disjunctive `MinimalPolytoneSystem`s. -/
def MinimalPolytoneSystem.dual :
    MinimalPolytoneSystem S L ≃
      MinimalPolytoneSystem Sᵒᵈ (fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ) where
  toFun sys := ⟨omegaDual sys.omega, sys.ps1.dual, fun x ↦ (sys.ps2 (OrderDual.ofDual x)).dual,
    sys.ps3.dual, (satisfiesPS6Minus_dual_iff sys.omega).mpr sys.ps6, sys.ps8.dual, sys.ps7.dual⟩
  invFun sys := ⟨omegaDual sys.omega, sys.ps1.dual, fun x ↦ (sys.ps2 (OrderDual.ofDual x)).dual,
    sys.ps3.dual, (satisfiesPS6Minus_dual_iff sys.omega).mpr sys.ps6, sys.ps8.dual, sys.ps7.dual⟩
  left_inv sys := MinimalPolytoneSystem.ext (omegaDual_omegaDual sys.omega)
  right_inv sys := MinimalPolytoneSystem.ext (omegaDual_omegaDual sys.omega)

@[simp] theorem MinimalPolytoneSystem.dual_omega (sys : MinimalPolytoneSystem S L) :
    (MinimalPolytoneSystem.dual sys).omega = omegaDual sys.omega := by rfl
theorem MinimalPolytoneSystem.isMonotone_dual_iff (sys : MinimalPolytoneSystem S L) :
    (MinimalPolytoneSystem.dual sys).IsMonotone ↔ sys.IsMonotone := by
  rw [MinimalPolytoneSystem.isMonotone_iff, MinimalPolytoneSystem.isMonotone_iff,
    MinimalPolytoneSystem.dual_omega, satisfiesMSCover_dual_iff]

end MinimalAPI

/-! ### Section 5: Maximal Gluing Axioms -/

/-- A polytone system satisfying the maximal gluing axioms `(PS1⁺)`--`(PS9⁺)` (`def:polytone-max`)
over a skeleton lattice `S` and block lattices `(L x)_{x ∈ S}`. -/
@[ext]
structure MaximalPolytoneSystem (S : Type u) [Lattice S]
    (L : S → Type v) [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)] where
  /-- Overlap tolerance `γ` on the skeleton lattice `S`. -/
  gamma : Order.LatticeTolerance S
  /-- Connection partial bijections `φ_{x, y} : L x ≃. L y` for all `x ≤ y` in `S`. -/
  phi : ∀ ⦃x y : S⦄, x ≤ y → (L x ≃. L y)
  /-- `(PS1⁺)`: `S` is locally finite with finite covers. -/
  ps1 : IsLffc S
  /-- `(PS2⁺)`: every block `L x` is finite, modular, and complemented. -/
  ps2 : ∀ x : S, IsFmc (L x)
  /-- `(PS3⁺)` (empty case): if `x ≤ y` and `¬ γ x y`, then `φ_{x, y} = ⊥`. -/
  ps3_empty : ∀ ⦃x y : S⦄ (hxy : x ≤ y), ¬ gamma x y → phi hxy = ⊥
  /-- `(PS3⁺)` (isomorphism case): if `x ≤ y` and `γ x y`, then `φ_{x, y}` is a partial lattice
  isomorphism. -/
  ps3_iso : ∀ ⦃x y : S⦄ (hxy : x ≤ y), gamma x y → IsPartialLatticeIso (phi hxy)
  /-- `(PS4⁺)`: for every `x ∈ S`, `φ_{x, x} = PEquiv.refl (L x)`. -/
  ps4 : ∀ x : S, phi (le_refl x) = PEquiv.refl (L x)
  /-- `(PS5⁺)`: if `x ≤ y ≤ z` and `im φ_{x, y} ∩ dom φ_{y, z}` is nonempty, then `γ x z`. -/
  ps5 : ∀ ⦃x y z : S⦄ (hxy : x ≤ y) (hyz : y ≤ z),
    (pequivIm (phi hxy) ∩ pequivDom (phi hyz)).Nonempty → gamma x z
  /-- `(PS6⁺)`: for all `x ≤ z ≤ y`, `φ_{x, y} = φ_{z, y} ∘ φ_{x, z}`. -/
  ps6 : ∀ ⦃x z y : S⦄ (hxz : x ≤ z) (hzy : z ≤ y),
    phi (hxz.trans hzy) = (phi hxz).trans (phi hzy)
  /-- `(PS7⁺)`: for all `z ≤ x ⊓ y`, `dom φ_{z, x} ∩ dom φ_{z, y} = dom φ_{z, x ⊔ y}`. -/
  ps7 : ∀ ⦃x y z : S⦄ (hz : z ≤ x ⊓ y),
    pequivDom (phi (hz.trans inf_le_left)) ∩ pequivDom (phi (hz.trans inf_le_right)) =
      pequivDom (phi (hz.trans ((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y))))
  /-- `(PS8⁺)`: for all `x ⊔ y ≤ z`, `im φ_{x, z} ∩ im φ_{y, z} = im φ_{x ⊓ y, z}`. -/
  ps8 : ∀ ⦃x y z : S⦄ (hz : x ⊔ y ≤ z),
    pequivIm (phi (le_sup_left.trans hz)) ∩ pequivIm (phi (le_sup_right.trans hz)) =
      pequivIm (phi (((inf_le_left : x ⊓ y ≤ x).trans (le_sup_left : x ≤ x ⊔ y)).trans hz))
  /-- `(PS9⁺)`: covering pairs `x ⋖ y` in `S` satisfy `γ x y`. -/
  ps9 : ∀ ⦃x y : S⦄, x ⋖ y → gamma x y

namespace MaximalPolytoneSystem

variable {S : Type u} [Lattice S] {L : S → Type v} [∀ x, Lattice (L x)] [∀ x, BoundedOrder (L x)]

/-- Extensionality for `MaximalPolytoneSystem` via equality of tolerances and connection maps. -/
theorem ext' {sys₁ sys₂ : MaximalPolytoneSystem S L} (hγ : sys₁.gamma = sys₂.gamma)
    (hφ : ∀ ⦃x y : S⦄ (hxy : x ≤ y), sys₁.phi hxy = sys₂.phi hxy) : sys₁ = sys₂ := by
  ext : 1
  · exact hγ
  · funext x y hxy; exact hφ hxy

/-- In a maximal polytone system, `sys.phi hxy ≠ ⊥` if and only if `sys.gamma x y`. -/
theorem phi_ne_bot_iff (sys : MaximalPolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.phi hxy ≠ ⊥ ↔ sys.gamma x y := by
  by_cases hγ : sys.gamma x y
  · exact iff_of_true (sys.ps3_iso hxy hγ).ne_bot hγ
  · rw [sys.ps3_empty hxy hγ]; exact iff_of_false (not_not.mpr rfl) hγ

/-- In a maximal polytone system, `sys.phi hxy = ⊥` if and only if `¬ sys.gamma x y`. -/
@[simp] theorem phi_eq_bot_iff (sys : MaximalPolytoneSystem S L) {x y : S} (hxy : x ≤ y) :
    sys.phi hxy = ⊥ ↔ ¬ sys.gamma x y :=
  (not_iff_comm.mp (sys.phi_ne_bot_iff hxy)).symm

/-- Monotony condition `(MS)` on a maximal polytone system. -/
def IsMonotone (sys : MaximalPolytoneSystem S L) : Prop :=
  ∀ ⦃x y : S⦄ (h : x ⋖ y),
    pequivDom (sys.phi h.le) ≠ Set.univ ∧ pequivIm (sys.phi h.le) ≠ Set.univ
theorem isMonotone_def (sys : MaximalPolytoneSystem S L) :
    sys.IsMonotone ↔ ∀ ⦃x y : S⦄ (h : x ⋖ y),
      pequivDom (sys.phi h.le) ≠ Set.univ ∧ pequivIm (sys.phi h.le) ≠ Set.univ := by rfl
@[simp, grind =] theorem isMonotone_iff (sys : MaximalPolytoneSystem S L) :
    sys.IsMonotone ↔ ∀ ⦃x y : S⦄ (h : x ⋖ y),
      pequivDom (sys.phi h.le) ≠ Set.univ ∧ pequivIm (sys.phi h.le) ≠ Set.univ := by rfl

private def toDualMax {S' : Type u} [Lattice S'] {L' : S' → Type v}
    [∀ x, Lattice (L' x)] [∀ x, BoundedOrder (L' x)] (sys : MaximalPolytoneSystem S' L') :
    MaximalPolytoneSystem S'ᵒᵈ (fun x : S'ᵒᵈ ↦ (L' (OrderDual.ofDual x))ᵒᵈ) where
  gamma := sys.gamma.dual
  phi := fun ⦃_ _⦄ hxy ↦ pequivDual (sys.phi (OrderDual.ofDual_le_ofDual.mpr hxy))
  ps1 := sys.ps1.dual
  ps2 x := (sys.ps2 (OrderDual.ofDual x)).dual
  ps3_empty := fun ⦃x y⦄ hxy hnot ↦ by
    rw [sys.ps3_empty (OrderDual.ofDual_le_ofDual.mpr hxy)
      (fun hγ ↦ hnot ((sys.gamma.dual_apply x y).mpr (sys.gamma.symm hγ))), pequivDual_bot]
  ps3_iso := fun ⦃x y⦄ hxy hγ ↦
    (sys.ps3_iso (OrderDual.ofDual_le_ofDual.mpr hxy)
      (sys.gamma.symm ((sys.gamma.dual_apply x y).mp hγ))).dual
  ps4 x := by rw [sys.ps4, pequivDual_refl]
  ps5 := fun ⦃x y z⦄ hxy hyz ⟨u, huIm, huDom⟩ ↦ by
    rw [pequivIm_pequivDual] at huIm; rw [pequivDom_pequivDual] at huDom
    exact (sys.gamma.dual_apply x z).mpr (sys.gamma.symm
      (sys.ps5 (OrderDual.ofDual_le_ofDual.mpr hyz) (OrderDual.ofDual_le_ofDual.mpr hxy)
        ⟨OrderDual.ofDual u, huDom, huIm⟩))
  ps6 := fun ⦃_ _ _⦄ hxz hzy ↦ by
    have h6 := congrArg pequivDual
      (sys.ps6 (OrderDual.ofDual_le_ofDual.mpr hzy) (OrderDual.ofDual_le_ofDual.mpr hxz))
    rwa [pequivDual_trans] at h6
  ps7 := fun ⦃x y z⦄ hz ↦ by
    ext u; simp only [Set.mem_inter_iff, pequivDom_pequivDual, Set.mem_preimage]
    exact Set.ext_iff.mp
      (sys.ps8 (hz : OrderDual.ofDual x ⊔ OrderDual.ofDual y ≤ OrderDual.ofDual z))
      (OrderDual.ofDual u)
  ps8 := fun ⦃x y z⦄ hz ↦ by
    ext u; simp only [Set.mem_inter_iff, pequivIm_pequivDual, Set.mem_preimage]
    exact Set.ext_iff.mp
      (sys.ps7 (hz : OrderDual.ofDual z ≤ OrderDual.ofDual x ⊓ OrderDual.ofDual y))
      (OrderDual.ofDual u)
  ps9 := fun ⦃x y⦄ h ↦ (sys.gamma.dual_apply x y).mpr (sys.gamma.symm (sys.ps9 h.ofDual))

/-- Order-dual equivalence of maximal polytone systems. -/
def dual :
    MaximalPolytoneSystem S L ≃
      MaximalPolytoneSystem Sᵒᵈ (fun x : Sᵒᵈ ↦ (L (OrderDual.ofDual x))ᵒᵈ) where
  toFun := toDualMax
  invFun := toDualMax
  left_inv sys := ext' (dual_dual_gamma sys.gamma) fun _ _ _ ↦ pequivDual_pequivDual _
  right_inv sys := ext' (dual_dual_gamma sys.gamma) fun _ _ _ ↦ pequivDual_pequivDual _

@[simp] theorem dual_gamma (sys : MaximalPolytoneSystem S L) :
    (dual sys).gamma = sys.gamma.dual := by rfl
@[simp] theorem dual_phi (sys : MaximalPolytoneSystem S L) {x y : Sᵒᵈ} (hxy : x ≤ y) :
    (dual sys).phi hxy = pequivDual (sys.phi (OrderDual.ofDual_le_ofDual.mpr hxy)) := by rfl

/-- Order-dual invariance of `IsMonotone` for maximal polytone systems. -/
theorem isMonotone_dual_iff (sys : MaximalPolytoneSystem S L) :
    (dual sys).IsMonotone ↔ sys.IsMonotone :=
  ⟨fun h _ _ hxy ↦
      ⟨pequivIm_pequivDual_ne_univ_iff.mp ((isMonotone_iff (dual sys)).mp h hxy.toDual).2,
        pequivDom_pequivDual_ne_univ_iff.mp ((isMonotone_iff (dual sys)).mp h hxy.toDual).1⟩,
    fun h _ _ hxy ↦
      ⟨pequivDom_pequivDual_ne_univ_iff.mpr ((isMonotone_iff sys).mp h hxy.ofDual).2,
        pequivIm_pequivDual_ne_univ_iff.mpr ((isMonotone_iff sys).mp h hxy.ofDual).1⟩⟩

end MaximalPolytoneSystem

end Papers.arxiv_2504_05507
