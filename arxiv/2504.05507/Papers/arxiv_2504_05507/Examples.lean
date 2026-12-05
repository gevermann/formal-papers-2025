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

public import Papers.arxiv_2504_05507.MaximalEquivalence
public import Papers.arxiv_2504_05507.MinimalEquivalence
public import Papers.arxiv_2504_05507.LocalFiniteness

import Mathlib.Basic.Finite.Prod

/-!
# Concrete Gluing Examples Across Axiom Systems

This module constructs concrete, finite-block polytone and monotone gluing systems under standard
Lean axioms illustrating the baseline, minimal, and maximal gluing axiom systems and their
canonical equivalences (`th:axioms-min`, `th:axioms-max`) from Dale R. Worley's *On the structure
of modular lattices -- Axioms for gluing* (`arXiv:2504.05507v1`):

- **Partial lattice isomorphisms on `Bool × Bool`**: the coordinate-shift partial bijections
  `shiftX` (`{(true, false), (true, true)} ≃ {(false, false), (false, true)}`) and `shiftY`
  (`{(false, true), (true, true)} ≃ {(false, false), (true, false)}`), their twisted variants
  `mapLeft := shiftX.trans prodSwap` and `mapRight := prodSwap.trans shiftX`, and the singleton
  diagonal map `topToBot := PEquiv.single (true, true) (false, false)`, all shown to be proper
  partial lattice isomorphisms (`dom ≠ Set.univ`, `im ≠ Set.univ`).
- **Three-element chain gluing with a non-transitive tolerance (`Fin 3`)**: using the
  non-congruence lattice tolerance `Order.finThreeChainTolerance` (`γ 0 1`, `γ 1 2`, `¬ γ 0 2`)
  and `Bool × Bool` blocks glued by `mapLeft` (`0 ≤ 1`) and `mapRight` (`1 ≤ 2`), whose overlap
  intersection `im mapLeft ∩ dom mapRight = ∅` validates `(PS5)`. We construct
  `finThreeBaselineSys`, `finThreeMonotoneSys`, `finThreeMaximalSys`, and `finThreeMinimalSys`,
  verifying `(MS)` and `finThreeMaximalSys.phi (0 ≤ 2) = ⊥`.
- **Diamond gluing of four `Bool × Bool` blocks (`3 × 3` grid)**: over the four-element diamond
  skeleton `Bool × Bool`, assigning `shiftX` to horizontal covers and `shiftY` to vertical covers
  yields `diamondMinimalMeet` (`MinimalPolytoneSystemMeet`) satisfying `(MS)`. Transporting across
  `minimalMeetEquivMinimalJoin`, `baselineEquivMinimal.symm`, and `baselineEquivMaximal` yields
  compatible join-minimal, baseline, monotone, and maximal systems in which `(false, false) γ
  (true, true)` (and in fact every pair of blocks overlaps with `φ_{⊥, ⊤} = topToBot`).

## Main declarations

- `Papers.arxiv_2504_05507.shiftX`, `Papers.arxiv_2504_05507.shiftY`,
  `Papers.arxiv_2504_05507.mapLeft`, `Papers.arxiv_2504_05507.mapRight`,
  `Papers.arxiv_2504_05507.topToBot`
- `Papers.arxiv_2504_05507.isPartialLatticeIso_shiftX`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_shiftY`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_mapLeft`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_mapRight`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_topToBot`
- `Papers.arxiv_2504_05507.finThreePhi`,
  `Papers.arxiv_2504_05507.finThreeBaselineSys`,
  `Papers.arxiv_2504_05507.finThreeMonotoneSys`,
  `Papers.arxiv_2504_05507.finThreeMaximalSys`,
  `Papers.arxiv_2504_05507.finThreeMinimalSys`
- `Papers.arxiv_2504_05507.diamondOmega`,
  `Papers.arxiv_2504_05507.diamondMinimalMeet`,
  `Papers.arxiv_2504_05507.diamondMinimal`,
  `Papers.arxiv_2504_05507.diamondMinimalJoin`,
  `Papers.arxiv_2504_05507.diamondBaselineSys`,
  `Papers.arxiv_2504_05507.diamondMonotoneSys`,
  `Papers.arxiv_2504_05507.diamondMaximalSys`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`):
  - Section 3: `finThreeBaselineSys`,
    `finThreeMonotoneSys`, `diamondBaselineSys`, `diamondMonotoneSys`
  - Section 4: `finThreeMinimalSys`,
    `diamondMinimalMeet`, `diamondMinimal`, `diamondMinimalJoin`
  - Section 5: `finThreeMaximalSys`,
    `diamondMaximalSys`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05507

/-! ### Private Helpers -/

private theorem isLffc_of_finite {S : Type*} [Lattice S] [Finite S] : IsLffc S := by
  rw [isLffc_iff]
  exact ⟨fun _ _ ↦ Set.toFinite _, fun _ ↦ Set.toFinite _, fun _ ↦ Set.toFinite _⟩

private theorem pequivCast_const {T : Type*} {hA hB : T = T} (f : T ≃. T) :
    pequivCast hA hB f = f := by
  rw [Subsingleton.elim hA rfl, Subsingleton.elim hB rfl, pequivCast_rfl]

private theorem chainEvalBetween_const_congr {S T : Type*} [Preorder S]
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (T ≃. T)) (s : SatChain S) {a₁ b₁ a₂ b₂ : S}
    (ha₁ : s.head = a₁) (hb₁ : s.last = b₁) (ha₂ : s.head = a₂) (hb₂ : s.last = b₂) :
    chainEvalBetween (L := fun _ : S ↦ T) ω s ha₁ hb₁ =
      chainEvalBetween (L := fun _ : S ↦ T) ω s ha₂ hb₂ := by
  rw [chainEvalBetween_eq_pequivCast ω s ha₁ hb₁, pequivCast_const,
    chainEvalBetween_eq_pequivCast ω s ha₂ hb₂, pequivCast_const]

/-! ### Partial Lattice Isomorphisms on `Bool × Bool` -/

/-- Horizontal shift partial bijection on `Bool × Bool`, mapping `(true, b) ↦ (false, b)` from
the upper filter `{(true, false), (true, true)}` onto the lower ideal
`{(false, false), (false, true)}`. -/
def shiftX : Bool × Bool ≃. Bool × Bool where
  toFun p := if p.1 then some (false, p.2) else none
  invFun q := if !q.1 then some (true, q.2) else none
  inv
    | (true, b), (false, d) => by cases b <;> cases d <;> simp
    | (false, _), _ => by simp
    | (true, _), (true, _) => by simp

/-- Pointwise forward evaluation of `shiftX`. -/
@[simp, grind =]
theorem shiftX_apply (p : Bool × Bool) :
    shiftX p = if p.1 then some (false, p.2) else none := by
  rfl

/-- Pointwise inverse evaluation of `shiftX`. -/
@[simp, grind =]
theorem shiftX_symm_apply (q : Bool × Bool) :
    shiftX.symm q = if !q.1 then some (true, q.2) else none := by
  rfl

theorem mem_pequivDom_shiftX (p : Bool × Bool) : p ∈ pequivDom shiftX ↔ p.1 = true := by
  rw [mem_pequivDom, shiftX_apply]; cases p.1 <;> simp

theorem mem_pequivIm_shiftX (q : Bool × Bool) : q ∈ pequivIm shiftX ↔ q.1 = false := by
  rw [mem_pequivIm, shiftX_symm_apply]; cases q.1 <;> simp

theorem pequivDom_shiftX_ne_univ : pequivDom shiftX ≠ Set.univ := fun h ↦ by
  have hm : (false, false) ∈ pequivDom shiftX := h ▸ Set.mem_univ _
  rw [mem_pequivDom_shiftX] at hm; cases hm

theorem pequivIm_shiftX_ne_univ : pequivIm shiftX ≠ Set.univ := fun h ↦ by
  have hm : (true, true) ∈ pequivIm shiftX := h ▸ Set.mem_univ _
  rw [mem_pequivIm_shiftX] at hm; cases hm

/-- `shiftX` is a partial lattice isomorphism on `Bool × Bool`. -/
theorem isPartialLatticeIso_shiftX : IsPartialLatticeIso shiftX := by
  refine IsPartialLatticeIso.mk' ?_ ?_ ?_
  · refine Order.IsPFilter.of_def ⟨(true, false), (mem_pequivDom_shiftX _).mpr rfl⟩ ?_ ?_
    · intro x hx y hy
      rw [mem_pequivDom_shiftX] at hx hy
      exact ⟨x ⊓ y, (mem_pequivDom_shiftX _).mpr (by simp [hx, hy]), inf_le_left, inf_le_right⟩
    · intro x y hxy hx
      rw [mem_pequivDom_shiftX] at hx ⊢
      have h1 : x.1 ≤ y.1 := hxy.1
      rw [hx] at h1; exact top_le_iff.mp h1
  · refine ⟨?_, ⟨(false, false), (mem_pequivIm_shiftX _).mpr rfl⟩, ?_⟩
    · intro y x hxy hy
      rw [mem_pequivIm_shiftX] at hy ⊢
      have h1 : x.1 ≤ y.1 := hxy.1
      rw [hy] at h1; exact le_bot_iff.mp h1
    · intro x hx y hy
      rw [mem_pequivIm_shiftX] at hx hy
      exact ⟨x ⊔ y, (mem_pequivIm_shiftX _).mpr (by simp [hx, hy]), le_sup_left, le_sup_right⟩
  · intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨a₁', a₂'⟩ ⟨b₁', b₂'⟩ ha hb
    cases a₁ <;> cases b₁
    · simp [shiftX_apply] at ha
    · simp [shiftX_apply] at ha
    · simp [shiftX_apply] at hb
    · simp only [shiftX_apply, ite_true, Option.some.injEq, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩; simp

/-- Twisted horizontal-to-vertical partial bijection on `Bool × Bool`, mapping
`{(true, false), (true, true)}` onto `{(false, false), (true, false)}` via
`(true, b) ↦ (b, false)`. -/
def mapLeft : Bool × Bool ≃. Bool × Bool :=
  shiftX.trans prodSwap

theorem mapLeft_def : mapLeft = shiftX.trans prodSwap := by rfl

@[simp, grind =]
theorem mapLeft_apply (p : Bool × Bool) :
    mapLeft p = if p.1 then some (p.2, false) else none := by
  apply Option.ext; intro r
  rw [mapLeft_def, PEquiv.trans_eq_some]
  rcases p with ⟨_ | _, b⟩ <;> rcases r with ⟨c, d⟩ <;> simp

@[simp, grind =]
theorem mapLeft_symm_apply (q : Bool × Bool) :
    mapLeft.symm q = if !q.2 then some (true, q.1) else none := by
  apply Option.ext; intro p
  rw [mapLeft_def, pequivTrans_symm, PEquiv.trans_eq_some]
  rcases q with ⟨_ | _, _ | _⟩ <;> rcases p with ⟨_ | _, _ | _⟩ <;> simp [PEquiv.eq_some_iff]

theorem mem_pequivDom_mapLeft (p : Bool × Bool) : p ∈ pequivDom mapLeft ↔ p.1 = true := by
  rw [mem_pequivDom, mapLeft_apply]; cases p.1 <;> simp

theorem mem_pequivIm_mapLeft (q : Bool × Bool) : q ∈ pequivIm mapLeft ↔ q.2 = false := by
  rw [mem_pequivIm, mapLeft_symm_apply]; cases q.2 <;> simp

theorem pequivDom_mapLeft_ne_univ : pequivDom mapLeft ≠ Set.univ := fun h ↦ by
  have hm : (false, false) ∈ pequivDom mapLeft := h ▸ Set.mem_univ _
  rw [mem_pequivDom_mapLeft] at hm; cases hm

theorem pequivIm_mapLeft_ne_univ : pequivIm mapLeft ≠ Set.univ := fun h ↦ by
  have hm : (true, true) ∈ pequivIm mapLeft := h ▸ Set.mem_univ _
  rw [mem_pequivIm_mapLeft] at hm; cases hm

theorem mapLeft_ne_bot : mapLeft ≠ ⊥ := fun h ↦ by
  have := PEquiv.ext_iff.mp h (true, false); simp at this

/-- `mapLeft` is a partial lattice isomorphism on `Bool × Bool`. -/
theorem isPartialLatticeIso_mapLeft : IsPartialLatticeIso mapLeft := by
  rw [mapLeft_def]
  exact isPartialLatticeIso_shiftX.trans isPartialLatticeIso_prodSwap
    (mapLeft_def ▸ mapLeft_ne_bot)

/-- Twisted vertical-to-horizontal partial bijection on `Bool × Bool`, mapping
`{(false, true), (true, true)}` onto `{(false, false), (false, true)}` via
`(a, true) ↦ (false, a)`. -/
def mapRight : Bool × Bool ≃. Bool × Bool :=
  prodSwap.trans shiftX

theorem mapRight_def : mapRight = prodSwap.trans shiftX := by rfl

@[simp, grind =]
theorem mapRight_apply (p : Bool × Bool) :
    mapRight p = if p.2 then some (false, p.1) else none := by
  apply Option.ext; intro r
  rw [mapRight_def, PEquiv.trans_eq_some]
  rcases p with ⟨a, _ | _⟩ <;> rcases r with ⟨c, d⟩ <;> simp

@[simp, grind =]
theorem mapRight_symm_apply (q : Bool × Bool) :
    mapRight.symm q = if !q.1 then some (q.2, true) else none := by
  apply Option.ext; intro p
  rw [mapRight_def, pequivTrans_symm, PEquiv.trans_eq_some]
  rcases q with ⟨_ | _, _ | _⟩ <;> rcases p with ⟨_ | _, _ | _⟩ <;> simp [PEquiv.eq_some_iff]

theorem mem_pequivDom_mapRight (p : Bool × Bool) : p ∈ pequivDom mapRight ↔ p.2 = true := by
  rw [mem_pequivDom, mapRight_apply]; cases p.2 <;> simp

theorem mem_pequivIm_mapRight (q : Bool × Bool) : q ∈ pequivIm mapRight ↔ q.1 = false := by
  rw [mem_pequivIm, mapRight_symm_apply]; cases q.1 <;> simp

theorem pequivDom_mapRight_ne_univ : pequivDom mapRight ≠ Set.univ := fun h ↦ by
  have hm : (false, false) ∈ pequivDom mapRight := h ▸ Set.mem_univ _
  rw [mem_pequivDom_mapRight] at hm; cases hm

theorem pequivIm_mapRight_ne_univ : pequivIm mapRight ≠ Set.univ := fun h ↦ by
  have hm : (true, true) ∈ pequivIm mapRight := h ▸ Set.mem_univ _
  rw [mem_pequivIm_mapRight] at hm; cases hm

theorem mapRight_ne_bot : mapRight ≠ ⊥ := fun h ↦ by
  have := PEquiv.ext_iff.mp h (false, true); simp at this

/-- `mapRight` is a partial lattice isomorphism on `Bool × Bool`. -/
theorem isPartialLatticeIso_mapRight : IsPartialLatticeIso mapRight := by
  rw [mapRight_def]
  exact isPartialLatticeIso_prodSwap.trans isPartialLatticeIso_shiftX
    (mapRight_def ▸ mapRight_ne_bot)

/-- Vertical shift partial bijection on `Bool × Bool`, mapping `(a, true) ↦ (a, false)` from
the upper filter `{(false, true), (true, true)}` onto the lower ideal
`{(false, false), (true, false)}`. -/
def shiftY : Bool × Bool ≃. Bool × Bool :=
  prodSwap.trans mapLeft

theorem shiftY_def : shiftY = prodSwap.trans mapLeft := by rfl

@[simp, grind =]
theorem shiftY_apply (p : Bool × Bool) :
    shiftY p = if p.2 then some (p.1, false) else none := by
  apply Option.ext; intro r
  rw [shiftY_def, PEquiv.trans_eq_some]
  rcases p with ⟨a, _ | _⟩ <;> rcases r with ⟨c, d⟩ <;> simp

@[simp, grind =]
theorem shiftY_symm_apply (q : Bool × Bool) :
    shiftY.symm q = if !q.2 then some (q.1, true) else none := by
  apply Option.ext; intro p
  rw [shiftY_def, pequivTrans_symm, PEquiv.trans_eq_some]
  rcases q with ⟨_ | _, _ | _⟩ <;> rcases p with ⟨_ | _, _ | _⟩ <;> simp [PEquiv.eq_some_iff]

theorem mem_pequivDom_shiftY (p : Bool × Bool) : p ∈ pequivDom shiftY ↔ p.2 = true := by
  rw [mem_pequivDom, shiftY_apply]; cases p.2 <;> simp

theorem mem_pequivIm_shiftY (q : Bool × Bool) : q ∈ pequivIm shiftY ↔ q.2 = false := by
  rw [mem_pequivIm, shiftY_symm_apply]; cases q.2 <;> simp

theorem pequivDom_shiftY_ne_univ : pequivDom shiftY ≠ Set.univ := fun h ↦ by
  have hm : (false, false) ∈ pequivDom shiftY := h ▸ Set.mem_univ _
  rw [mem_pequivDom_shiftY] at hm; cases hm

theorem pequivIm_shiftY_ne_univ : pequivIm shiftY ≠ Set.univ := fun h ↦ by
  have hm : (true, true) ∈ pequivIm shiftY := h ▸ Set.mem_univ _
  rw [mem_pequivIm_shiftY] at hm; cases hm

theorem shiftY_ne_bot : shiftY ≠ ⊥ := fun h ↦ by
  have := PEquiv.ext_iff.mp h (false, true); simp at this

/-- `shiftY` is a partial lattice isomorphism on `Bool × Bool`. -/
theorem isPartialLatticeIso_shiftY : IsPartialLatticeIso shiftY := by
  rw [shiftY_def]
  exact isPartialLatticeIso_prodSwap.trans isPartialLatticeIso_mapLeft
    (shiftY_def ▸ shiftY_ne_bot)

/-- Singleton partial bijection on `Bool × Bool` mapping `(true, true)` to `(false, false)`. -/
def topToBot : Bool × Bool ≃. Bool × Bool where
  toFun p := if p = (true, true) then some (false, false) else none
  invFun q := if q = (false, false) then some (true, true) else none
  inv p q := by rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;> simp

@[simp, grind =]
theorem topToBot_apply (p : Bool × Bool) :
    topToBot p = if p = (true, true) then some (false, false) else none := by
  rfl

@[simp, grind =]
theorem topToBot_symm_apply (q : Bool × Bool) :
    topToBot.symm q = if q = (false, false) then some (true, true) else none := by
  rfl

theorem topToBot_ne_bot : topToBot ≠ ⊥ := fun h ↦ by
  have := PEquiv.ext_iff.mp h (true, true); simp at this

@[simp]
theorem shiftX_trans_shiftY : shiftX.trans shiftY = topToBot := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [PEquiv.trans_eq_some]; cases a <;> cases b <;> cases c <;> cases d <;> simp

@[simp]
theorem shiftY_trans_shiftX : shiftY.trans shiftX = topToBot := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [PEquiv.trans_eq_some]; cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- `topToBot` is a partial lattice isomorphism on `Bool × Bool`. -/
theorem isPartialLatticeIso_topToBot : IsPartialLatticeIso topToBot := by
  rw [← shiftX_trans_shiftY]
  exact isPartialLatticeIso_shiftX.trans isPartialLatticeIso_shiftY
    (shiftX_trans_shiftY ▸ topToBot_ne_bot)

theorem pequivIm_mapLeft_inter_dom_mapRight :
    pequivIm mapLeft ∩ pequivDom mapRight = ∅ := by
  ext ⟨a, b⟩; simp

@[simp]
theorem mapLeft_trans_mapRight : mapLeft.trans mapRight = ⊥ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [PEquiv.trans_eq_some]; cases a <;> cases b <;> cases c <;> cases d <;> simp

theorem pequivDom_shiftX_inter_shiftY :
    pequivDom shiftX ∩ pequivDom shiftY = pequivDom topToBot := by
  ext ⟨a, b⟩; simp

theorem pequivIm_shiftY_inter_shiftX :
    pequivIm shiftY ∩ pequivIm shiftX = pequivIm topToBot := by
  ext ⟨a, b⟩; simp [and_comm]

/-! ### Example 1: `Fin 3` Chain Gluing with `Order.finThreeChainTolerance` -/

private theorem finThree_covBy_iff (x y : Fin 3) :
    x ⋖ y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  constructor
  · intro ⟨hlt, hno⟩
    match x, y with
    | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl ⟨rfl, rfl⟩
    | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inr ⟨rfl, rfl⟩
    | ⟨0, _⟩, ⟨2, _⟩ =>
      exfalso; exact hno (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [Fin.lt_def] at hlt
    | ⟨_ + 3, hx⟩, _ => omega
    | _, ⟨_ + 3, hy⟩ => omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by decide, fun {c} h1 h2 ↦ ?_⟩
      match c with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Fin.lt_def] at h1 h2
      | ⟨_ + 3, hc⟩ => omega
    · refine ⟨by decide, fun {c} h1 h2 ↦ ?_⟩
      match c with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Fin.lt_def] at h1 h2
      | ⟨_ + 3, hc⟩ => omega

/-- Connection partial bijections on `Fin 3` with tolerance `Order.finThreeChainTolerance` and
constant `Bool × Bool` blocks: identity on `x = y`, `mapLeft` on `0 ≤ 1`, and `mapRight` on
`1 ≤ 2`. -/
def finThreePhi ⦃x y : Fin 3⦄ (_ : Order.finThreeChainTolerance.tolLe x y) :
    Bool × Bool ≃. Bool × Bool :=
  if x = y then PEquiv.refl (Bool × Bool)
  else if x = 0 ∧ y = 1 then mapLeft
  else mapRight

theorem finThreePhi_def ⦃x y : Fin 3⦄ (h : Order.finThreeChainTolerance.tolLe x y) :
    finThreePhi h =
      if x = y then PEquiv.refl (Bool × Bool)
      else if x = 0 ∧ y = 1 then mapLeft
      else mapRight := by
  rfl

@[simp]
theorem finThreePhi_refl {x : Fin 3} (h : Order.finThreeChainTolerance.tolLe x x) :
    finThreePhi h = PEquiv.refl (Bool × Bool) := by
  rw [finThreePhi_def]; simp

@[simp]
theorem finThreePhi_zero_one (h : Order.finThreeChainTolerance.tolLe 0 1) :
    finThreePhi h = mapLeft := by
  rw [finThreePhi_def]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp [h01]

@[simp]
theorem finThreePhi_one_two (h : Order.finThreeChainTolerance.tolLe 1 2) :
    finThreePhi h = mapRight := by
  rw [finThreePhi_def]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp [h12, h10]

private theorem finThreePhi_congr_eq {x₁ y₁ x₂ y₂ : Fin 3} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : Order.finThreeChainTolerance.tolLe x₁ y₁)
    (h₂ : Order.finThreeChainTolerance.tolLe x₂ y₂) :
    finThreePhi h₁ = finThreePhi h₂ := by
  subst hx hy; rfl

private theorem finThree_tolLe_elim {x y : Fin 3}
    (h : Order.finThreeChainTolerance.tolLe x y) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  rw [Order.LatticeTolerance.tolLe_iff, Order.finThreeChainTolerance_apply] at h
  match x, y with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact Or.inl rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
    simp [Fin.le_def] at h
  | ⟨_ + 3, hx⟩, _ => omega
  | _, ⟨_ + 3, hy⟩ => omega

/-- Concrete baseline polytone system on `Fin 3` with non-transitive tolerance
`Order.finThreeChainTolerance` and constant `Bool × Bool` blocks. -/
def finThreeBaselineSys : BaselinePolytoneSystem (Fin 3) (fun _ ↦ Bool × Bool) where
  gamma := Order.finThreeChainTolerance
  phi := finThreePhi
  ps1 := isLffc_of_finite
  ps2 := fun _ ↦ isFmc_boolProdBool
  ps3 := fun ⦃x y⦄ h ↦ by
    rcases finThree_tolLe_elim h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [finThreePhi_refl]; exact IsPartialLatticeIso.refl (Bool × Bool)
    · rw [finThreePhi_zero_one]; exact isPartialLatticeIso_mapLeft
    · rw [finThreePhi_one_two]; exact isPartialLatticeIso_mapRight
  ps4 := fun x ↦ finThreePhi_refl _
  ps5 := fun ⦃x y z⦄ hxy hyz hne ↦ by
    rcases finThree_tolLe_elim hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hyz.2
    · rcases finThree_tolLe_elim hyz with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hxy.2
      · exfalso; cases h1
      · rw [finThreePhi_zero_one, finThreePhi_one_two,
          pequivIm_mapLeft_inter_dom_mapRight] at hne
        exact absurd hne (by simp)
    · rcases finThree_tolLe_elim hyz with rfl | ⟨h2, _⟩ | ⟨h2, _⟩
      · exact hxy.2
      · exfalso; cases h2
      · exfalso; cases h2
  ps6 := fun ⦃x z y⦄ hxz hzy hxy ↦ by
    rcases finThree_tolLe_elim hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hzx : z = x := le_antisymm hzy hxz
      subst hzx; simp
    · rcases eq_or_lt_of_le hxz with rfl | h0z
      · simp
      · have hz1 : z = 1 := le_antisymm hzy h0z
        subst hz1; simp
    · rcases eq_or_lt_of_le hxz with rfl | h1z
      · simp
      · have hz2 : z = 2 := le_antisymm hzy h1z
        subst hz2; simp
  ps7 := fun ⦃x y⦄ hxy ↦ by
    rcases le_total x y with hle | hle
    · intro u ⟨hu₁, _⟩
      rwa [finThreePhi_congr_eq (inf_eq_left.mpr hle).symm rfl
        (tolLe_sup_left_of_rel Order.finThreeChainTolerance hxy)
        (tolLe_inf_sup_of_rel Order.finThreeChainTolerance hxy)] at hu₁
    · intro u ⟨_, hu₂⟩
      rwa [finThreePhi_congr_eq (inf_eq_right.mpr hle).symm rfl
        (tolLe_sup_right_of_rel Order.finThreeChainTolerance hxy)
        (tolLe_inf_sup_of_rel Order.finThreeChainTolerance hxy)] at hu₂
  ps8 := fun ⦃x y⦄ hxy ↦ by
    rcases le_total x y with hle | hle
    · intro u ⟨_, hu₂⟩
      rwa [finThreePhi_congr_eq rfl (sup_eq_right.mpr hle).symm
        (tolLe_inf_right_of_rel Order.finThreeChainTolerance hxy)
        (tolLe_inf_sup_of_rel Order.finThreeChainTolerance hxy)] at hu₂
    · intro u ⟨hu₁, _⟩
      rwa [finThreePhi_congr_eq rfl (sup_eq_left.mpr hle).symm
        (tolLe_inf_left_of_rel Order.finThreeChainTolerance hxy)
        (tolLe_inf_sup_of_rel Order.finThreeChainTolerance hxy)] at hu₁
  ps9 := fun ⦃x y⦄ h ↦ by
    rcases (finThree_covBy_iff x y).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [Order.finThreeChainTolerance_apply] <;> decide

@[simp]
theorem finThreeBaselineSys_gamma :
    finThreeBaselineSys.gamma = Order.finThreeChainTolerance := by
  rfl

private theorem finThreeBaselineSys_phi_eq {x y : Fin 3}
    (h : finThreeBaselineSys.gamma.tolLe x y)
    (h' : Order.finThreeChainTolerance.tolLe x y) :
    finThreeBaselineSys.phi h = finThreePhi h' := by
  rfl

/-- `finThreeBaselineSys` satisfies the monotony axiom `(MS)`. -/
theorem finThreeBaselineSys_isMonotone : finThreeBaselineSys.IsMonotone := by
  rw [BaselinePolytoneSystem.isMonotone_iff]
  intro x y h
  rcases (finThree_covBy_iff x y).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have htol0 : finThreeBaselineSys.gamma.tolLe 0 1 := ⟨h.le, finThreeBaselineSys.ps9 h⟩
    have htol : Order.finThreeChainTolerance.tolLe 0 1 := by
      rw [Order.LatticeTolerance.tolLe_iff, Order.finThreeChainTolerance_apply]; decide
    have hphi : finThreeBaselineSys.phi htol0 = mapLeft :=
      (finThreeBaselineSys_phi_eq htol0 htol).trans (finThreePhi_zero_one htol)
    rw [show finThreeBaselineSys.phi ⟨h.le, finThreeBaselineSys.ps9 h⟩ = mapLeft from hphi]
    exact ⟨pequivDom_mapLeft_ne_univ, pequivIm_mapLeft_ne_univ⟩
  · have htol0 : finThreeBaselineSys.gamma.tolLe 1 2 := ⟨h.le, finThreeBaselineSys.ps9 h⟩
    have htol : Order.finThreeChainTolerance.tolLe 1 2 := by
      rw [Order.LatticeTolerance.tolLe_iff, Order.finThreeChainTolerance_apply]; decide
    have hphi : finThreeBaselineSys.phi htol0 = mapRight :=
      (finThreeBaselineSys_phi_eq htol0 htol).trans (finThreePhi_one_two htol)
    rw [show finThreeBaselineSys.phi ⟨h.le, finThreeBaselineSys.ps9 h⟩ = mapRight from hphi]
    exact ⟨pequivDom_mapRight_ne_univ, pequivIm_mapRight_ne_univ⟩

/-- Concrete monotone polytone system on `Fin 3` with non-transitive tolerance
`Order.finThreeChainTolerance`. -/
def finThreeMonotoneSys : MonotonePolytoneSystem (Fin 3) (fun _ ↦ Bool × Bool) :=
  ⟨finThreeBaselineSys, finThreeBaselineSys_isMonotone⟩

@[simp]
theorem finThreeMonotoneSys_toBaseline :
    finThreeMonotoneSys.toBaselinePolytoneSystem = finThreeBaselineSys := by
  rfl

/-- Maximal polytone system obtained by transporting `finThreeMonotoneSys` along
`baselineEquivMaximal`. -/
noncomputable def finThreeMaximalSys : MaximalPolytoneSystem (Fin 3) (fun _ ↦ Bool × Bool) :=
  baselineEquivMaximal finThreeMonotoneSys.toBaselinePolytoneSystem

theorem finThreeMaximalSys_def :
    finThreeMaximalSys = baselineEquivMaximal finThreeMonotoneSys.toBaselinePolytoneSystem := by
  rfl

/-- Minimal polytone system obtained by transporting `finThreeBaselineSys` along
`baselineEquivMinimal`. -/
noncomputable def finThreeMinimalSys : MinimalPolytoneSystem (Fin 3) (fun _ ↦ Bool × Bool) :=
  baselineEquivMinimal finThreeBaselineSys

theorem finThreeMinimalSys_def :
    finThreeMinimalSys = baselineEquivMinimal finThreeBaselineSys := by
  rfl

/-- The overlap tolerance of `finThreeMaximalSys` is `Order.finThreeChainTolerance`. -/
theorem finThreeMaximalSys_gamma :
    finThreeMaximalSys.gamma = Order.finThreeChainTolerance := by
  rw [finThreeMaximalSys_def, finThreeMonotoneSys_toBaseline, baselineEquivMaximal_apply,
    BaselinePolytoneSystem.toMaximal_gamma, finThreeBaselineSys_gamma]

/-- `0` and `2` are not tolerance-related in `finThreeMaximalSys`. -/
theorem finThreeMaximalSys_not_gamma_zero_two : ¬ finThreeMaximalSys.gamma 0 2 := by
  rw [finThreeMaximalSys_gamma, Order.finThreeChainTolerance_apply]
  decide

/-- In `finThreeMaximalSys`, `φ_{0, 2} = ⊥` since `¬ γ 0 2`. -/
theorem finThreeMaximalSys_phi_zero_two (h : (0 : Fin 3) ≤ 2) :
    finThreeMaximalSys.phi h = ⊥ :=
  finThreeMaximalSys.ps3_empty h finThreeMaximalSys_not_gamma_zero_two

/-- In `finThreeMaximalSys`, `φ_{0, 1} = mapLeft`. -/
theorem finThreeMaximalSys_phi_zero_one (h : (0 : Fin 3) ≤ 1) :
    finThreeMaximalSys.phi h = mapLeft := by
  have hγ : finThreeBaselineSys.gamma 0 1 := by
    rw [finThreeBaselineSys_gamma, Order.finThreeChainTolerance_apply]; decide
  have htol0 : finThreeBaselineSys.gamma.tolLe 0 1 :=
    (finThreeBaselineSys.gamma.tolLe_iff 0 1).mpr ⟨h, hγ⟩
  have htol : Order.finThreeChainTolerance.tolLe 0 1 := by
    rw [Order.LatticeTolerance.tolLe_iff, Order.finThreeChainTolerance_apply]; decide
  rw [finThreeMaximalSys_def, finThreeMonotoneSys_toBaseline, baselineEquivMaximal_apply,
    BaselinePolytoneSystem.toMaximal_phi, finThreeBaselineSys.phiExt_of_rel h hγ]
  exact (finThreeBaselineSys_phi_eq htol0 htol).trans (finThreePhi_zero_one htol)

/-- In `finThreeMaximalSys`, `φ_{1, 2} = mapRight`. -/
theorem finThreeMaximalSys_phi_one_two (h : (1 : Fin 3) ≤ 2) :
    finThreeMaximalSys.phi h = mapRight := by
  have hγ : finThreeBaselineSys.gamma 1 2 := by
    rw [finThreeBaselineSys_gamma, Order.finThreeChainTolerance_apply]; decide
  have htol0 : finThreeBaselineSys.gamma.tolLe 1 2 :=
    (finThreeBaselineSys.gamma.tolLe_iff 1 2).mpr ⟨h, hγ⟩
  have htol : Order.finThreeChainTolerance.tolLe 1 2 := by
    rw [Order.LatticeTolerance.tolLe_iff, Order.finThreeChainTolerance_apply]; decide
  rw [finThreeMaximalSys_def, finThreeMonotoneSys_toBaseline, baselineEquivMaximal_apply,
    BaselinePolytoneSystem.toMaximal_phi, finThreeBaselineSys.phiExt_of_rel h hγ]
  exact (finThreeBaselineSys_phi_eq htol0 htol).trans (finThreePhi_one_two htol)

/-- `finThreeMaximalSys` satisfies `(MS)`. -/
theorem finThreeMaximalSys_isMonotone : finThreeMaximalSys.IsMonotone := by
  rw [finThreeMaximalSys_def, finThreeMonotoneSys_toBaseline, baselineEquivMaximal_apply]
  exact (BaselinePolytoneSystem.isMonotone_toMaximal_iff finThreeBaselineSys).mpr
    finThreeBaselineSys_isMonotone

/-- `finThreeMinimalSys` satisfies `(MS)`. -/
theorem finThreeMinimalSys_isMonotone : finThreeMinimalSys.IsMonotone := by
  rw [finThreeMinimalSys_def, baselineEquivMinimal_apply]
  exact (BaselinePolytoneSystem.isMonotone_toMinimal_iff finThreeBaselineSys).mpr
    finThreeBaselineSys_isMonotone

/-- Transporting `finThreeMinimalSys` back via `baselineEquivMinimal.symm` recovers
`finThreeBaselineSys`. -/
theorem finThreeMinimalSys_roundtrip :
    baselineEquivMinimal.symm finThreeMinimalSys = finThreeBaselineSys := by
  rw [finThreeMinimalSys_def]
  exact baselineEquivMinimal.left_inv finThreeBaselineSys

/-! ### Example 2: `Bool × Bool` Diamond Gluing (`3 × 3` Grid) -/

private theorem boolProdBool_covBy_iff (x y : Bool × Bool) :
    x ⋖ y ↔
      (x.1 = false ∧ y.1 = true ∧ x.2 = y.2) ∨
        (x.1 = y.1 ∧ x.2 = false ∧ y.2 = true) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  constructor
  · intro ⟨hlt, hno⟩
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hlt
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂
    all_goals try exact absurd hlt (by decide)
    all_goals try (simp; done)
    exact False.elim (hno
      (lt_iff_le_not_ge.mpr (by rw [Prod.le_def, Prod.le_def]; decide) :
        (false, false) < (true, false))
      (lt_iff_le_not_ge.mpr (by rw [Prod.le_def, Prod.le_def]; decide)))
  · rintro (⟨rfl, rfl, h2⟩ | ⟨h1, rfl, rfl⟩)
    · dsimp at h2; subst h2
      cases x₂
      · refine ⟨lt_iff_le_not_ge.mpr (by rw [Prod.le_def, Prod.le_def]; decide),
          fun {c} h1 h2 ↦ ?_⟩
        rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at h1 h2
        rcases c with ⟨_ | _, _ | _⟩ <;> exact absurd (And.intro h1 h2) (by decide)
      · refine ⟨lt_iff_le_not_ge.mpr (by rw [Prod.le_def, Prod.le_def]; decide),
          fun {c} h1 h2 ↦ ?_⟩
        rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at h1 h2
        rcases c with ⟨_ | _, _ | _⟩ <;> exact absurd (And.intro h1 h2) (by decide)
    · dsimp at h1; subst h1
      cases x₁
      · refine ⟨lt_iff_le_not_ge.mpr (by rw [Prod.le_def, Prod.le_def]; decide),
          fun {c} h1 h2 ↦ ?_⟩
        rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at h1 h2
        rcases c with ⟨_ | _, _ | _⟩ <;> exact absurd (And.intro h1 h2) (by decide)
      · refine ⟨lt_iff_le_not_ge.mpr (by rw [Prod.le_def, Prod.le_def]; decide),
          fun {c} h1 h2 ↦ ?_⟩
        rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at h1 h2
        rcases c with ⟨_ | _, _ | _⟩ <;> exact absurd (And.intro h1 h2) (by decide)

/-- Cover-map family on the diamond lattice `Bool × Bool` with constant `Bool × Bool` blocks:
horizontal covers (`x.1 ≠ y.1`) map via `shiftX` and vertical covers (`x.1 = y.1`) map via
`shiftY`. -/
def diamondOmega ⦃x y : Bool × Bool⦄ (_ : x ⋖ y) : Bool × Bool ≃. Bool × Bool :=
  if x.1 ≠ y.1 then shiftX else shiftY

theorem diamondOmega_def ⦃x y : Bool × Bool⦄ (h : x ⋖ y) :
    diamondOmega h = if x.1 ≠ y.1 then shiftX else shiftY := by
  rfl

private theorem diamondOmega_eq_shiftX {x y : Bool × Bool} (h : x ⋖ y) (hx : x.1 ≠ y.1) :
    diamondOmega h = shiftX := by
  rw [diamondOmega_def]; simp [hx]

private theorem diamondOmega_eq_shiftY {x y : Bool × Bool} (h : x ⋖ y) (hx : x.1 = y.1) :
    diamondOmega h = shiftY := by
  rw [diamondOmega_def]; simp [hx]

private theorem diamondOmega_left_step (h : (false, false) ⋖ (true, false)) :
    diamondOmega h = shiftX :=
  diamondOmega_eq_shiftX h (by decide)

private theorem diamondOmega_topLeft_step (h : (true, false) ⋖ (true, true)) :
    diamondOmega h = shiftY :=
  diamondOmega_eq_shiftY h rfl

private theorem diamondOmega_right_step (h : (false, false) ⋖ (false, true)) :
    diamondOmega h = shiftY :=
  diamondOmega_eq_shiftY h rfl

private theorem diamondOmega_topRight_step (h : (false, true) ⋖ (true, true)) :
    diamondOmega h = shiftX :=
  diamondOmega_eq_shiftX h (by decide)

private theorem covBy_both_diamond_elim {x y : Bool × Bool}
    (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y) :
    (x = (true, false) ∧ y = (false, true)) ∨ (x = (false, true) ∧ y = (true, false)) := by
  rw [boolProdBool_covBy_iff] at hx hy
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩
  all_goals try exact absurd hx (by decide)
  all_goals try exact absurd hy (by decide)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private theorem covBy_join_diamond_elim {x y : Bool × Bool}
    (hx : x ⋖ x ⊔ y) (hy : y ⋖ x ⊔ y) :
    (x = (true, false) ∧ y = (false, true)) ∨ (x = (false, true) ∧ y = (true, false)) := by
  rw [boolProdBool_covBy_iff] at hx hy
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩
  all_goals try exact absurd hx (by decide)
  all_goals try exact absurd hy (by decide)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private def diamondChainStep : SatChain (Bool × Bool) :=
  satChainOfCovBy (show (true, false) ⋖ (true, true) from
    (boolProdBool_covBy_iff _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩))

private theorem diamondChainStep_def :
    diamondChainStep = satChainOfCovBy (show (true, false) ⋖ (true, true) from
      (boolProdBool_covBy_iff _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)) := by
  rfl

private theorem diamondChainStep_head : diamondChainStep.head = (true, false) := by
  rw [diamondChainStep_def]; exact head_satChainOfCovBy _

private theorem diamondChainStep_last : diamondChainStep.last = (true, true) := by
  rw [diamondChainStep_def]; exact last_satChainOfCovBy _

private def diamondChainLeft : SatChain (Bool × Bool) :=
  diamondChainStep.cons (false, false) (by
    rw [diamondChainStep_head]
    exact (boolProdBool_covBy_iff _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))

private theorem diamondChainLeft_def :
    diamondChainLeft = diamondChainStep.cons (false, false) (by
      rw [diamondChainStep_head]
      exact (boolProdBool_covBy_iff _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)) := by
  rfl

private theorem diamondChainLeft_head : diamondChainLeft.head = (false, false) := by
  rw [diamondChainLeft_def]; exact RelSeries.head_cons _ _ _

private theorem diamondChainLeft_last : diamondChainLeft.last = (true, true) := by
  rw [diamondChainLeft_def, RelSeries.last_cons, diamondChainStep_last]

private theorem chainEvalBetween_diamondChainLeft :
    chainEvalBetween diamondOmega diamondChainLeft
      diamondChainLeft_head diamondChainLeft_last = topToBot := by
  have hc := chainEvalBetween_cons_mid diamondOmega diamondChainStep
    (by
      rw [diamondChainStep_head]
      exact (boolProdBool_covBy_iff _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩))
    diamondChainLeft_head diamondChainStep_head diamondChainLeft_last
  have hcongr : chainEvalBetween diamondOmega diamondChainLeft
      diamondChainLeft_head diamondChainLeft_last =
      chainEvalBetween diamondOmega (diamondChainStep.cons (false, false) _)
        diamondChainLeft_head diamondChainLeft_last :=
    chainEvalBetween_congr_chain diamondOmega diamondChainLeft_def _ _ _ _
  rw [hcongr, hc, pequivCast_const,
    diamondOmega_eq_shiftX _ (by rw [diamondChainStep_head]; decide)]
  have hstep : chainEvalBetween diamondOmega diamondChainStep diamondChainStep_head
      ((RelSeries.last_cons diamondChainStep (false, false) _).symm.trans
        diamondChainLeft_last) = shiftY := by
    rw [chainEvalBetween_const_congr diamondOmega diamondChainStep _ _
        diamondChainStep_head diamondChainStep_last,
      chainEvalBetween_congr_chain diamondOmega diamondChainStep_def _ _
        (head_satChainOfCovBy _) (last_satChainOfCovBy _),
      chainEvalBetween_satChainOfCovBy, diamondOmega_topLeft_step]
  rw [hstep, shiftX_trans_shiftY]

/-- Concrete meet-minimal polytone system (`MinimalPolytoneSystemMeet`) realizing a `3 × 3` grid
gluing of four `Bool × Bool` blocks over the `Bool × Bool` diamond skeleton. -/
def diamondMinimalMeet : MinimalPolytoneSystemMeet (Bool × Bool) (fun _ ↦ Bool × Bool) where
  omega := diamondOmega
  ps1 := isLffc_of_finite
  ps2 := fun _ ↦ isFmc_boolProdBool
  ps3 := by
    rw [satisfiesPS3Minus_iff]
    intro x y h
    rw [diamondOmega_def]
    split_ifs
    · exact isPartialLatticeIso_shiftX
    · exact isPartialLatticeIso_shiftY
  ps6 := by
    rw [satisfiesPS6MinusMeet_iff]
    intro x y hx hy
    have hc₁ : (true, false) ⋖ (true, true) :=
      (boolProdBool_covBy_iff _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
    have hc₂ : (false, true) ⋖ (true, true) :=
      (boolProdBool_covBy_iff _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
    rcases covBy_both_diamond_elim hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨satChainOfCovBy hc₁, satChainOfCovBy hc₂,
        head_satChainOfCovBy hc₁, last_satChainOfCovBy hc₁,
        head_satChainOfCovBy hc₂, last_satChainOfCovBy hc₂, ?_⟩
      rw [chainEvalBetween_satChainOfCovBy, chainEvalBetween_satChainOfCovBy,
        diamondOmega_left_step, diamondOmega_topLeft_step,
        diamondOmega_right_step, diamondOmega_topRight_step,
        shiftX_trans_shiftY, shiftY_trans_shiftX]
    · refine ⟨satChainOfCovBy hc₂, satChainOfCovBy hc₁,
        head_satChainOfCovBy hc₂, last_satChainOfCovBy hc₂,
        head_satChainOfCovBy hc₁, last_satChainOfCovBy hc₁, ?_⟩
      rw [chainEvalBetween_satChainOfCovBy, chainEvalBetween_satChainOfCovBy,
        diamondOmega_right_step, diamondOmega_topRight_step,
        diamondOmega_left_step, diamondOmega_topLeft_step,
        shiftY_trans_shiftX, shiftX_trans_shiftY]
  ps7 := by
    rw [satisfiesPS7MinusMeet_iff]
    intro x y hx hy
    rcases covBy_both_diamond_elim hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨diamondChainLeft, diamondChainLeft_head, diamondChainLeft_last, ?_⟩
      rw [chainEvalBetween_diamondChainLeft, diamondOmega_left_step, diamondOmega_right_step,
        pequivDom_shiftX_inter_shiftY]
    · refine ⟨diamondChainLeft, diamondChainLeft_head, diamondChainLeft_last, ?_⟩
      rw [chainEvalBetween_diamondChainLeft, diamondOmega_right_step, diamondOmega_left_step,
        Set.inter_comm, pequivDom_shiftX_inter_shiftY]
  ps8 := by
    rw [satisfiesPS8MinusJoin_iff]
    intro x y hx hy
    rcases covBy_join_diamond_elim hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨diamondChainLeft, diamondChainLeft_head, diamondChainLeft_last, ?_⟩
      rw [chainEvalBetween_diamondChainLeft, diamondOmega_topLeft_step,
        diamondOmega_topRight_step, pequivIm_shiftY_inter_shiftX]
    · refine ⟨diamondChainLeft, diamondChainLeft_head, diamondChainLeft_last, ?_⟩
      rw [chainEvalBetween_diamondChainLeft, diamondOmega_topRight_step,
        diamondOmega_topLeft_step, Set.inter_comm, pequivIm_shiftY_inter_shiftX]

@[simp]
theorem diamondMinimalMeet_omega : diamondMinimalMeet.omega = diamondOmega := by
  rfl

/-- `diamondMinimalMeet` satisfies `(MS)`. -/
theorem diamondMinimalMeet_isMonotone : diamondMinimalMeet.IsMonotone := by
  rw [MinimalPolytoneSystemMeet.isMonotone_iff, satisfiesMSCover_iff]
  intro x y h
  rw [diamondMinimalMeet_omega, diamondOmega_def]
  split_ifs
  · exact ⟨pequivDom_shiftX_ne_univ, pequivIm_shiftX_ne_univ⟩
  · exact ⟨pequivDom_shiftY_ne_univ, pequivIm_shiftY_ne_univ⟩

/-- Disjunctive minimal polytone system associated to `diamondMinimalMeet`. -/
def diamondMinimal : MinimalPolytoneSystem (Bool × Bool) (fun _ ↦ Bool × Bool) :=
  diamondMinimalMeet.toMinimal

theorem diamondMinimal_def : diamondMinimal = diamondMinimalMeet.toMinimal := by rfl

@[simp]
theorem diamondMinimal_omega : diamondMinimal.omega = diamondOmega := by
  rw [diamondMinimal_def, MinimalPolytoneSystemMeet.toMinimal_omega, diamondMinimalMeet_omega]

/-- `diamondMinimal` satisfies `(MS)`. -/
theorem diamondMinimal_isMonotone : diamondMinimal.IsMonotone := by
  have hms := diamondMinimalMeet_isMonotone
  rw [MinimalPolytoneSystemMeet.isMonotone_iff, diamondMinimalMeet_omega] at hms
  rw [MinimalPolytoneSystem.isMonotone_iff, diamondMinimal_omega]
  exact hms

/-- Join-minimal polytone system obtained by transporting `diamondMinimalMeet` along
`minimalMeetEquivMinimalJoin`. -/
noncomputable def diamondMinimalJoin :
    MinimalPolytoneSystemJoin (Bool × Bool) (fun _ ↦ Bool × Bool) :=
  minimalMeetEquivMinimalJoin diamondMinimalMeet

theorem diamondMinimalJoin_def :
    diamondMinimalJoin = minimalMeetEquivMinimalJoin diamondMinimalMeet := by
  rfl

/-- `diamondMinimalJoin` preserves the cover-map family `diamondOmega`. -/
theorem diamondMinimalJoin_omega : diamondMinimalJoin.omega = diamondOmega := by
  rw [diamondMinimalJoin_def, minimalMeetEquivMinimalJoin_omega, diamondMinimalMeet_omega]

/-- `diamondMinimalJoin` satisfies `(MS)`. -/
theorem diamondMinimalJoin_isMonotone : diamondMinimalJoin.IsMonotone := by
  rw [diamondMinimalJoin_def]
  exact (diamondMinimalMeet.isMonotone_minimalMeetEquivMinimalJoin_iff).mpr
    diamondMinimalMeet_isMonotone

/-- Baseline polytone system obtained from `diamondMinimal` via `baselineEquivMinimal.symm`. -/
noncomputable def diamondBaselineSys :
    BaselinePolytoneSystem (Bool × Bool) (fun _ ↦ Bool × Bool) :=
  baselineEquivMinimal.symm diamondMinimal

theorem diamondBaselineSys_def :
    diamondBaselineSys = baselineEquivMinimal.symm diamondMinimal := by
  rfl

/-- `diamondBaselineSys` satisfies `(MS)`. -/
theorem diamondBaselineSys_isMonotone : diamondBaselineSys.IsMonotone := by
  rw [diamondBaselineSys_def, baselineEquivMinimal_symm_apply]
  exact (diamondMinimal.isMonotone_toBaseline_iff).mpr diamondMinimal_isMonotone

/-- Monotone polytone system associated to `diamondBaselineSys`. -/
noncomputable def diamondMonotoneSys :
    MonotonePolytoneSystem (Bool × Bool) (fun _ ↦ Bool × Bool) :=
  ⟨diamondBaselineSys, diamondBaselineSys_isMonotone⟩

theorem diamondMonotoneSys_def :
    diamondMonotoneSys = ⟨diamondBaselineSys, diamondBaselineSys_isMonotone⟩ := by
  rfl

@[simp]
theorem diamondMonotoneSys_toBaseline :
    diamondMonotoneSys.toBaselinePolytoneSystem = diamondBaselineSys := by
  rfl

/-- Maximal polytone system obtained from `diamondBaselineSys` via `baselineEquivMaximal`. -/
noncomputable def diamondMaximalSys :
    MaximalPolytoneSystem (Bool × Bool) (fun _ ↦ Bool × Bool) :=
  baselineEquivMaximal diamondBaselineSys

theorem diamondMaximalSys_def :
    diamondMaximalSys = baselineEquivMaximal diamondBaselineSys := by
  rfl

/-- `diamondMaximalSys` satisfies `(MS)`. -/
theorem diamondMaximalSys_isMonotone : diamondMaximalSys.IsMonotone := by
  rw [diamondMaximalSys_def, baselineEquivMaximal_apply]
  exact (BaselinePolytoneSystem.isMonotone_toMaximal_iff diamondBaselineSys).mpr
    diamondBaselineSys_isMonotone

/-- In `diamondMinimal`, evaluating `phiFromOmega` from `(false, false)` to `(true, true)` yields
`topToBot`. -/
theorem diamondMinimal_phiExt_bot_top (h : (false, false) ≤ (true, true)) :
    phiFromOmega diamondMinimal.omega diamondMinimal.ps1 diamondMinimal.ps6 h = topToBot := by
  rw [phiFromOmega_eq_chainEvalBetween diamondMinimal.omega diamondMinimal.ps1 diamondMinimal.ps6
    h diamondChainLeft diamondChainLeft_head diamondChainLeft_last]
  exact (congrArg (fun ω ↦ chainEvalBetween ω diamondChainLeft diamondChainLeft_head
    diamondChainLeft_last) diamondMinimal_omega).trans chainEvalBetween_diamondChainLeft

/-- `(false, false)` and `(true, true)` satisfy `relXi` in `diamondMinimal`. -/
theorem diamondMinimal_relXi_bot_top :
    diamondMinimal.relXi (false, false) (true, true) := by
  rw [MinimalPolytoneSystem.relXi_iff_of_le diamondMinimal
      (show (false, false) ≤ (true, true) from bot_le),
    diamondMinimal_phiExt_bot_top]
  exact topToBot_ne_bot

/-- `(false, false)` and `(true, true)` are tolerance-related in
`(baselineEquivMinimal.symm diamondMinimalMeet.toMinimal).gamma`. -/
theorem diamondBaselineSys_gamma_bot_top :
    (baselineEquivMinimal.symm diamondMinimalMeet.toMinimal).gamma
      (false, false) (true, true) := by
  rw [← diamondMinimal_def, baselineEquivMinimal_symm_apply,
    MinimalPolytoneSystem.toBaseline_gamma,
    MinimalPolytoneSystem.toLatticeTolerance_of_le diamondMinimal
      (show (false, false) ≤ (true, true) from bot_le)]
  exact diamondMinimal_relXi_bot_top

/-- The two incomparable atoms `(true, false)` and `(false, true)` are tolerance-related in
`diamondBaselineSys.gamma`. -/
theorem diamondBaselineSys_gamma_atoms :
    diamondBaselineSys.gamma (true, false) (false, true) := by
  rw [diamondBaselineSys_def, baselineEquivMinimal_symm_apply,
    MinimalPolytoneSystem.toBaseline_gamma, MinimalPolytoneSystem.toLatticeTolerance_apply]
  exact diamondMinimal_relXi_bot_top

/-- All elements of `Bool × Bool` are pairwise tolerance-related in `diamondBaselineSys.gamma`. -/
theorem diamondBaselineSys_gamma_all (x y : Bool × Bool) :
    diamondBaselineSys.gamma x y := by
  have hbt : diamondBaselineSys.gamma (false, false) (true, true) := by
    rw [diamondBaselineSys_def, diamondMinimal_def]
    exact diamondBaselineSys_gamma_bot_top
  have h1 : diamondBaselineSys.gamma (x ⊓ y) (true, true) :=
    diamondBaselineSys.gamma.convex_right hbt bot_le le_top
  have h2 : diamondBaselineSys.gamma (x ⊓ y) (x ⊔ y) :=
    diamondBaselineSys.gamma.convex_left h1 inf_le_sup le_top
  exact (diamondBaselineSys.gamma.rel_iff_inf_sup x y).mpr h2

private theorem diamondBaselineSys_phi_eq {x y : Bool × Bool}
    (h : diamondBaselineSys.gamma.tolLe x y) :
    diamondBaselineSys.phi h =
      phiFromOmega diamondMinimal.omega diamondMinimal.ps1 diamondMinimal.ps6 h.1 := by
  revert h
  rw [diamondBaselineSys_def, baselineEquivMinimal_symm_apply]
  intro h
  exact diamondMinimal.toBaseline_phi h

private theorem diamondBaselineSys_coverOmega_eq :
    diamondBaselineSys.coverOmega = diamondMinimal.omega := by
  funext x y h
  have htol : diamondBaselineSys.gamma.tolLe x y :=
    (diamondBaselineSys.gamma.tolLe_iff x y).mpr ⟨h.le, diamondBaselineSys.ps9 h⟩
  exact (diamondBaselineSys.coverOmega_apply h).trans
    ((diamondBaselineSys_phi_eq htol).trans
      (phiFromOmega_of_covBy diamondMinimal.omega diamondMinimal.ps1 diamondMinimal.ps6 h))

/-- In `diamondMaximalSys`, `φ_{(false, false), (true, true)} = topToBot`. -/
theorem diamondMaximalSys_phi_bot_top (h : (false, false) ≤ (true, true)) :
    diamondMaximalSys.phi h = topToBot := by
  have hγ : diamondBaselineSys.gamma (false, false) (true, true) :=
    diamondBaselineSys_gamma_all _ _
  have htol : diamondBaselineSys.gamma.tolLe (false, false) (true, true) :=
    (diamondBaselineSys.gamma.tolLe_iff (false, false) (true, true)).mpr ⟨h, hγ⟩
  rw [diamondMaximalSys_def, baselineEquivMaximal_apply, BaselinePolytoneSystem.toMaximal_phi,
    diamondBaselineSys.phiExt_of_rel h hγ]
  exact (diamondBaselineSys_phi_eq htol).trans (diamondMinimal_phiExt_bot_top h)

/-- Compatibility of `diamondBaselineSys` with `baselineEquivMinimalMeet` and
`baselineEquivMinimalJoin`. -/
theorem diamondMinimalMeet_roundtrip :
    baselineEquivMinimalMeet.symm diamondMinimalMeet = diamondBaselineSys ∧
      baselineEquivMinimalJoin.symm diamondMinimalJoin = diamondBaselineSys := by
  constructor
  · rw [Equiv.symm_apply_eq]
    apply MinimalPolytoneSystemMeet.ext
    rw [baselineEquivMinimalMeet_apply, BaselinePolytoneSystem.toMinimalMeet_omega,
      diamondBaselineSys_coverOmega_eq, diamondMinimal_omega, diamondMinimalMeet_omega]
  · rw [Equiv.symm_apply_eq]
    apply MinimalPolytoneSystemJoin.ext
    rw [diamondMinimalJoin_omega, baselineEquivMinimalJoin_apply,
      BaselinePolytoneSystem.toMinimalJoin_omega, diamondBaselineSys_coverOmega_eq,
      diamondMinimal_omega]

/-- Coherence of `diamondMonotoneSys` and `diamondMaximalSys` across
`monotoneEquivMaximalMonotone` and `baselineEquivMaximal`. -/
theorem diamondMonotoneSys_equiv_coherence :
    monotoneEquivMaximalMonotone diamondMonotoneSys =
        ⟨diamondMaximalSys, diamondMaximalSys_isMonotone⟩ ∧
      baselineEquivMaximal.symm diamondMaximalSys = diamondBaselineSys := by
  constructor
  · rw [monotoneEquivMaximalMonotone_apply]
    simp only [diamondMonotoneSys_toBaseline, diamondMaximalSys_def, baselineEquivMaximal_apply]
  · rw [diamondMaximalSys_def]
    exact baselineEquivMaximal.left_inv diamondBaselineSys

end Papers.arxiv_2504_05507
