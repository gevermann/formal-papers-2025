module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.Probability
public import PaperLib.Order.Lattice.InvolutionKleeneLattice

/-!
# Orthomodular Compatibility Calculus and Finitely Additive States

This module provides the compatibility relation and finitely additive probability state calculus on
orthomodular lattices (`OrthomodularLattice`) needed for the quantum-logic extension in Section 3 of
Dominika Burešová, *"A countable Boolean algebra that is Reichenbach's common cause complete"*
(`arXiv:2501.14567v1`, lines 231–232):

1. **Compatibility and orthomodular calculus (`Commutes`)**: the standard symmetric compatibility
   (commutativity) relation $a \leftrightarrow b \iff a = (a \wedge b) \vee (a \wedge b')$,
   closure of the commutant under joins, meets, and orthocomplements, Foulis–Holland distributivity
   `commutes_inf_sup_eq`, and universal compatibility on Boolean algebras (`commutes_of_boolean`).
2. **Finitely additive states (`OrthoProbMeasure`)**: orthogonal-additive states on orthomodular
   lattices, monotonicity, complementation, strict positivity `OrthoProbMeasure.IsStrictlyPositive`,
   conditional probability `OrthoProbMeasure.condProb`, algebraic covariance
   `OrthoProbMeasure.cov`, Reichenbach's conditional-independence covariance factorization
   `OrthoProbMeasure.cov_eq_of_cond_indep`, and the canonical embedding `toOrthoProbMeasure` from
   `BooleanAlgebra.ProbMeasure`.

## Main declarations

- `Papers.arxiv_2501_14567.Commutes`, `Papers.arxiv_2501_14567.Commutes.symm`,
  `Papers.arxiv_2501_14567.commutes_inf_sup_eq`, `Papers.arxiv_2501_14567.Commutes.sup_left`,
  `Papers.arxiv_2501_14567.Commutes.inf_left`, `Papers.arxiv_2501_14567.commutes_of_boolean`
- `Papers.arxiv_2501_14567.OrthoProbMeasure`,
  `Papers.arxiv_2501_14567.OrthoProbMeasure.IsStrictlyPositive`,
  `Papers.arxiv_2501_14567.OrthoProbMeasure.condProb`,
  `Papers.arxiv_2501_14567.OrthoProbMeasure.cov`,
  `Papers.arxiv_2501_14567.OrthoProbMeasure.total_prob_of_commutes`,
  `Papers.arxiv_2501_14567.OrthoProbMeasure.cov_eq_of_cond_indep`,
  `Papers.arxiv_2501_14567.toOrthoProbMeasure`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Section 3, lines 231–232):
  - Quantum-logic probability states and compatibility (`main.tex` line 231, referencing Gudder
    1979 and Hofer-Szabó–Rédei–Szabó 2013): `Commutes`, `OrthoProbMeasure`, `toOrthoProbMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra InvolutionLattice

/-! ### Compatibility and orthomodular calculus -/

section OrthomodularCommutes

variable {L : Type*} [OrthomodularLattice L]

/-- Compatibility (commutativity) in an orthomodular lattice `L`: `a` commutes with `b` if
`a = (a ⊓ b) ⊔ (a ⊓ b')`. -/
@[nolint defsWithUnderscore]
def Commutes (a b : L) : Prop :=
  a = (a ⊓ b) ⊔ (a ⊓ inv b)

lemma commutes_def (a b : L) :
    Commutes a b = (a = (a ⊓ b) ⊔ (a ⊓ inv b)) := by
  delta Commutes; rfl

@[simp, grind =]
lemma commutes_iff (a b : L) :
    Commutes a b ↔ a = (a ⊓ b) ⊔ (a ⊓ inv b) :=
  Iff.rfl

/-- Every element of an orthomodular lattice commutes with itself. -/
lemma Commutes.refl (a : L) : Commutes a a := by
  rw [commutes_iff, inf_idem, OrthomodularLattice.inf_inv_self, sup_bot_eq]

/-- `⊥` commutes with every element. -/
lemma commutes_bot_left (b : L) : Commutes (⊥ : L) b := by
  rw [commutes_iff, bot_inf_eq, bot_inf_eq, bot_sup_eq]

/-- `⊤` commutes with every element. -/
lemma commutes_top_left (b : L) : Commutes (⊤ : L) b := by
  rw [commutes_iff, top_inf_eq, top_inf_eq, OrthomodularLattice.sup_inv_self]

/-- If `a` commutes with `b`, then `a` commutes with `inv b`. -/
lemma Commutes.inv_right {a b : L} (h : Commutes a b) : Commutes a (inv b) := by
  rw [commutes_iff, InvolutionLattice.inv_inv, sup_comm]
  exact h

private lemma inv_inf_inf_eq_of_commutes {a b : L} (h : Commutes a b) :
    b ⊓ inv (a ⊓ b) = b ⊓ inv a := by
  apply le_antisymm
  · have ha_le : a ≤ (a ⊓ b) ⊔ inv b := by
      nth_rw 1 [h]
      exact sup_le_sup_left inf_le_right _
    have hinv_le : inv (a ⊓ b) ⊓ b ≤ inv a := by
      have h1 := inv_antitone ha_le
      rwa [InvolutionLattice.inv_sup, InvolutionLattice.inv_inv] at h1
    rw [inf_comm b (inv (a ⊓ b))]
    exact le_inf inf_le_right hinv_le
  · exact inf_le_inf_left b (inv_antitone inf_le_left)

/-- Compatibility in an orthomodular lattice is symmetric: `Commutes a b` implies `Commutes b a`. -/
theorem Commutes.symm {a b : L} (h : Commutes a b) : Commutes b a := by
  rw [commutes_iff]
  have hom := OrthomodularLattice.orthomodular (inf_le_right : a ⊓ b ≤ b)
  rw [inv_inf_inf_eq_of_commutes h, inf_comm a b] at hom
  exact hom

/-- Symmetry equivalence for compatibility in an orthomodular lattice. -/
theorem commutes_comm (a b : L) : Commutes a b ↔ Commutes b a :=
  ⟨Commutes.symm, Commutes.symm⟩

/-- If `a` commutes with `b`, then `inv a` commutes with `b`. -/
lemma Commutes.inv_left {a b : L} (h : Commutes a b) : Commutes (inv a) b :=
  (h.symm.inv_right).symm

/-- Comparable elements (`a ≤ b`) commute in any orthomodular lattice. -/
lemma commutes_of_le {a b : L} (hab : a ≤ b) : Commutes a b := by
  rw [commutes_iff, inf_eq_left.mpr hab]
  have hbot : a ⊓ inv b = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right (inv b) hab).trans (OrthomodularLattice.inf_inv_self b).le)
  rw [hbot, sup_bot_eq]

/-- Orthogonal elements (`a ≤ inv b`) commute in any orthomodular lattice. -/
lemma commutes_of_le_inv {a b : L} (hab : a ≤ inv b) : Commutes a b := by
  have h := (commutes_of_le hab).inv_right
  rwa [InvolutionLattice.inv_inv] at h

/-- Foulis–Holland distributivity: if `x` commutes with both `y` and `z`, then
`x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem commutes_inf_sup_eq {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  let u : L := (x ⊓ y) ⊔ (x ⊓ z)
  have hu_le : u ≤ x ⊓ (y ⊔ z) :=
    sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  have hy_eq : x ⊓ inv (x ⊓ y) = x ⊓ inv y := by
    rw [inf_comm x y, inv_inf_inf_eq_of_commutes hxy.symm]
  have hz_eq : x ⊓ inv (x ⊓ z) = x ⊓ inv z := by
    rw [inf_comm x z, inv_inf_inf_eq_of_commutes hxz.symm]
  have hrem : (x ⊓ (y ⊔ z)) ⊓ inv u = ⊥ := by
    have hinv_u : inv u = inv (x ⊓ y) ⊓ inv (x ⊓ z) := InvolutionLattice.inv_sup (x ⊓ y) (x ⊓ z)
    calc
      (x ⊓ (y ⊔ z)) ⊓ inv u
          = (y ⊔ z) ⊓ (x ⊓ (inv (x ⊓ y) ⊓ inv (x ⊓ z))) := by rw [hinv_u]; ac_rfl
      _ = (y ⊔ z) ⊓ ((x ⊓ inv (x ⊓ y)) ⊓ (x ⊓ inv (x ⊓ z))) := by
            congr 1
            calc
              x ⊓ (inv (x ⊓ y) ⊓ inv (x ⊓ z))
                  = (x ⊓ x) ⊓ (inv (x ⊓ y) ⊓ inv (x ⊓ z)) := by rw [inf_idem]
              _ = (x ⊓ inv (x ⊓ y)) ⊓ (x ⊓ inv (x ⊓ z)) := by ac_rfl
      _ = (y ⊔ z) ⊓ ((x ⊓ inv y) ⊓ (x ⊓ inv z)) := by rw [hy_eq, hz_eq]
      _ = (y ⊔ z) ⊓ ((x ⊓ x) ⊓ (inv y ⊓ inv z)) := by congr 1; ac_rfl
      _ = x ⊓ ((y ⊔ z) ⊓ (inv y ⊓ inv z)) := by rw [inf_idem]; ac_rfl
      _ = x ⊓ ((y ⊔ z) ⊓ InvolutionLattice.inv (y ⊔ z)) := by rw [← InvolutionLattice.inv_sup]
      _ = ⊥ := by rw [OrthomodularLattice.inf_inv_self, inf_bot_eq]
  have hom := OrthomodularLattice.orthomodular hu_le
  rwa [hrem, sup_bot_eq] at hom

/-- The commutant of `c` is closed under binary joins. -/
theorem Commutes.sup_left {a b c : L} (hac : Commutes a c) (hbc : Commutes b c) :
    Commutes (a ⊔ b) c := by
  refine Commutes.symm ?_
  rw [commutes_iff]
  let u : L := (c ⊓ (a ⊔ b)) ⊔ (c ⊓ inv (a ⊔ b))
  have hu_le : u ≤ c := sup_le inf_le_left inf_le_left
  have hca : c ⊓ inv u ≤ c ⊓ inv a := by
    have h1 : c ⊓ a ≤ u := (inf_le_inf_left c le_sup_left).trans le_sup_left
    have h2 : c ⊓ inv u ≤ c ⊓ inv (c ⊓ a) := inf_le_inf_left c (inv_antitone h1)
    rw [inf_comm c a] at h2
    rwa [inv_inf_inf_eq_of_commutes hac] at h2
  have hcb : c ⊓ inv u ≤ c ⊓ inv b := by
    have h1 : c ⊓ b ≤ u := (inf_le_inf_left c le_sup_right).trans le_sup_left
    have h2 : c ⊓ inv u ≤ c ⊓ inv (c ⊓ b) := inf_le_inf_left c (inv_antitone h1)
    rw [inf_comm c b] at h2
    rwa [inv_inf_inf_eq_of_commutes hbc] at h2
  have hle_u : c ⊓ inv u ≤ u := by
    have h1 : c ⊓ inv u ≤ c ⊓ inv (a ⊔ b) := by
      rw [InvolutionLattice.inv_sup a b]
      exact le_inf (hca.trans inf_le_left)
        (le_inf (hca.trans inf_le_right) (hcb.trans inf_le_right))
    exact h1.trans le_sup_right
  have hbot : c ⊓ inv u = ⊥ :=
    le_bot_iff.mp ((le_inf hle_u inf_le_right).trans (OrthomodularLattice.inf_inv_self u).le)
  have hom := OrthomodularLattice.orthomodular hu_le
  rwa [hbot, sup_bot_eq] at hom

/-- The commutant of `c` is closed under binary meets. -/
theorem Commutes.inf_left {a b c : L} (hac : Commutes a c) (hbc : Commutes b c) :
    Commutes (a ⊓ b) c := by
  have hsup := (hac.inv_left).sup_left (hbc.inv_left)
  have hinv := hsup.inv_left
  rw [InvolutionLattice.inv_sup, InvolutionLattice.inv_inv, InvolutionLattice.inv_inv] at hinv
  exact hinv

/-- Every pair of elements in a Boolean algebra commutes. -/
theorem commutes_of_boolean {B : Type*} [BooleanAlgebra B] (a b : B) : Commutes a b := by
  rw [commutes_iff, BooleanAlgebra.inv_eq_compl, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

end OrthomodularCommutes

/-! ### Finitely additive probability states on orthomodular lattices -/

section OrthoProbMeasureDefs

/-- A finitely additive probability state on an orthomodular lattice `L`: a map `toFun : L → ℝ`
sending `⊥` to `0` and `⊤` to `1`, taking nonnegative values, and satisfying orthogonal additivity
`toFun (a ⊔ b) = toFun a + toFun b` whenever `a ≤ inv b`. -/
structure OrthoProbMeasure (L : Type*) [OrthomodularLattice L] where
  /-- Underlying state evaluation `L → ℝ`. -/
  toFun : L → ℝ
  /-- Vanishing at `⊥`. -/
  map_bot' : toFun ⊥ = 0
  /-- Normalization at `⊤`. -/
  map_top' : toFun ⊤ = 1
  /-- Nonnegativity on `L`. -/
  nonneg' (a : L) : 0 ≤ toFun a
  /-- Finite additivity on orthogonal pairs (`a ≤ inv b`). -/
  map_sup_ortho' {a b : L} : a ≤ inv b → toFun (a ⊔ b) = toFun a + toFun b

namespace OrthoProbMeasure

attribute [nolint defsWithUnderscore] toFun

variable {L : Type*} [OrthomodularLattice L]

/-- `FunLike` coercion evaluating an `OrthoProbMeasure` on elements of `L`. -/
@[nolint defsWithUnderscore]
instance instFunLike : FunLike (OrthoProbMeasure L) L ℝ where
  coe m := m.toFun
  coe_injective m₁ m₂ h := by cases m₁; cases m₂; congr

@[simp]
lemma toFun_eq_coe (m : OrthoProbMeasure L) : m.toFun = m := rfl

/-- Two finitely additive states on `L` are equal iff they agree pointwise. -/
@[ext]
lemma ext {m₁ m₂ : OrthoProbMeasure L} (h : ∀ a, m₁ a = m₂ a) : m₁ = m₂ :=
  DFunLike.ext m₁ m₂ h

/-- Construct an `OrthoProbMeasure` from `f ⊤ = 1`, nonnegativity, and orthogonal binary
additivity (deriving `f ⊥ = 0` automatically from `⊥ ≤ inv ⊥`). -/
@[nolint defsWithUnderscore]
def ofOrtho (f : L → ℝ) (htop : f ⊤ = 1) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ ⦃a b : L⦄, a ≤ inv b → f (a ⊔ b) = f a + f b) : OrthoProbMeasure L where
  toFun := f
  map_bot' := by
    have h := hsup (a := ⊥) (b := ⊥) (by simp)
    rw [bot_sup_eq] at h
    linarith
  map_top' := htop
  nonneg' := hnn
  map_sup_ortho' hab := hsup hab

@[simp, grind =]
lemma ofOrtho_apply (f : L → ℝ) (htop : f ⊤ = 1) (hnn : ∀ a, 0 ≤ f a)
    (hsup : ∀ ⦃a b : L⦄, a ≤ inv b → f (a ⊔ b) = f a + f b) (a : L) :
    ofOrtho f htop hnn hsup a = f a := by
  delta ofOrtho; rfl

/-- Every state maps `⊥` to `0`. -/
@[simp, grind =]
lemma map_bot (m : OrthoProbMeasure L) : m ⊥ = 0 := m.map_bot'

/-- Every state maps `⊤` to `1`. -/
@[simp, grind =]
lemma map_top (m : OrthoProbMeasure L) : m ⊤ = 1 := m.map_top'

/-- Every state takes nonnegative values. -/
lemma nonneg (m : OrthoProbMeasure L) (a : L) : 0 ≤ m a := m.nonneg' a

/-- Orthogonal binary additivity of `m`: `m (a ⊔ b) = m a + m b` whenever `a ≤ inv b`. -/
lemma map_sup_ortho (m : OrthoProbMeasure L) {a b : L} (hab : a ≤ inv b) :
    m (a ⊔ b) = m a + m b :=
  m.map_sup_ortho' hab

/-- Orthomodular difference identity: if `a ≤ b`, then `m (b ⊓ inv a) = m b - m a`. -/
lemma map_inf_inv_of_le (m : OrthoProbMeasure L) {a b : L} (hab : a ≤ b) :
    m (b ⊓ inv a) = m b - m a := by
  have hortho : a ≤ inv (b ⊓ inv a) :=
    le_inv_iff_inv_le.mpr inf_le_right
  have hsum := m.map_sup_ortho hortho
  rw [← OrthomodularLattice.orthomodular hab] at hsum
  linarith

/-- Monotonicity of any finitely additive state: `a ≤ b` implies `m a ≤ m b`. -/
lemma mono (m : OrthoProbMeasure L) {a b : L} (hab : a ≤ b) : m a ≤ m b := by
  linarith [m.map_inf_inv_of_le hab, m.nonneg (b ⊓ inv a)]

/-- Every state value lies in `[0, 1]`. -/
lemma le_one (m : OrthoProbMeasure L) (a : L) : m a ≤ 1 :=
  (m.mono le_top).trans_eq m.map_top

/-- If `a ≤ b` and `m a < m b`, then `a < b`. -/
lemma lt_of_le_of_map_lt (m : OrthoProbMeasure L) {a b : L} (hab : a ≤ b) (hm : m a < m b) :
    a < b :=
  lt_of_le_of_ne hab fun h ↦ hm.ne (congrArg m h)

/-- Complementation law `m (inv a) = 1 - m a`. -/
@[simp, grind =]
lemma map_inv (m : OrthoProbMeasure L) (a : L) : m (inv a) = 1 - m a := by
  have h := m.map_sup_ortho (a := a) (b := inv a) (by rw [InvolutionLattice.inv_inv])
  rw [OrthomodularLattice.sup_inv_self, m.map_top] at h
  linarith

/-- `0 < m (inv a)` holds iff `m a < 1`. -/
@[grind =]
lemma map_inv_pos_iff (m : OrthoProbMeasure L) {a : L} : 0 < m (inv a) ↔ m a < 1 := by
  rw [m.map_inv, sub_pos]

/-- `m (inv a) = 0` holds iff `m a = 1`. -/
@[grind =]
lemma map_inv_eq_zero_iff (m : OrthoProbMeasure L) {a : L} : m (inv a) = 0 ↔ m a = 1 := by
  rw [m.map_inv, sub_eq_zero, eq_comm]

/-- Partition identity under compatibility: if `Commutes a c`, then
`m (a ⊓ c) + m (a ⊓ inv c) = m a`. -/
lemma map_inf_add_map_inf_inv_of_commutes (m : OrthoProbMeasure L) {a c : L}
    (hac : Commutes a c) :
    m (a ⊓ c) + m (a ⊓ inv c) = m a := by
  have hortho : a ⊓ c ≤ inv (a ⊓ inv c) := by
    calc
      a ⊓ c ≤ c := inf_le_right
      _ = inv (inv c) := (InvolutionLattice.inv_inv c).symm
      _ ≤ inv (a ⊓ inv c) := inv_antitone inf_le_right
  rw [← m.map_sup_ortho hortho, ← hac]

/-- Modular valuation identity for compatible pairs: if `Commutes a b`, then
`m (a ⊔ b) + m (a ⊓ b) = m a + m b`. -/
lemma map_sup_add_map_inf_of_commutes (m : OrthoProbMeasure L) {a b : L} (hab : Commutes a b) :
    m (a ⊔ b) + m (a ⊓ b) = m a + m b := by
  have h1 := m.map_inf_add_map_inf_inv_of_commutes hab.symm
  have hsup : a ⊔ b = a ⊔ (b ⊓ inv a) := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      nth_rw 1 [hab.symm]
      exact sup_le (inf_le_right.trans le_sup_left) le_sup_right
    · exact sup_le le_sup_left (inf_le_left.trans le_sup_right)
  have hortho : a ≤ inv (b ⊓ inv a) := le_inv_iff_inv_le.mpr inf_le_right
  rw [hsup, m.map_sup_ortho hortho, inf_comm a b]
  linarith

/-- Joint orthocomplement identity for compatible pairs: if `Commutes a b`, then
`m (inv a ⊓ inv b) = 1 + m (a ⊓ b) - m a - m b`. -/
lemma map_inv_inf_inv_of_commutes (m : OrthoProbMeasure L) {a b : L} (hab : Commutes a b) :
    m (inv a ⊓ inv b) = 1 + m (a ⊓ b) - m a - m b := by
  rw [← InvolutionLattice.inv_sup, m.map_inv]
  linarith [m.map_sup_add_map_inf_of_commutes hab]

/-- Strict positivity of a state `m : OrthoProbMeasure L`: `m a = 0 → a = ⊥`. -/
@[nolint defsWithUnderscore]
def IsStrictlyPositive (m : OrthoProbMeasure L) : Prop :=
  ∀ ⦃a : L⦄, m a = 0 → a = ⊥

lemma isStrictlyPositive_def (m : OrthoProbMeasure L) :
    m.IsStrictlyPositive = (∀ ⦃a : L⦄, m a = 0 → a = ⊥) := by
  delta IsStrictlyPositive
  exact (rfl : (m.IsStrictlyPositive : Prop) = _)

@[simp, grind =]
lemma isStrictlyPositive_iff (m : OrthoProbMeasure L) :
    m.IsStrictlyPositive ↔ ∀ a : L, m a = 0 → a = ⊥ :=
  ⟨fun h a ha ↦ @h a ha, fun h a ha ↦ h a ha⟩

namespace IsStrictlyPositive

lemma map_eq_zero_iff {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) {a : L} :
    m a = 0 ↔ a = ⊥ :=
  ⟨fun h ↦ hm h, fun h ↦ h ▸ m.map_bot⟩

lemma map_pos_iff {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) {a : L} :
    0 < m a ↔ a ≠ ⊥ :=
  ⟨fun h ha ↦ h.ne' (ha ▸ m.map_bot),
    fun ha ↦ lt_of_le_of_ne (m.nonneg a) (Ne.symm (mt hm.map_eq_zero_iff.mp ha))⟩

lemma map_eq_one_iff {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) {a : L} :
    m a = 1 ↔ a = ⊤ := by
  rw [← m.map_inv_eq_zero_iff, hm.map_eq_zero_iff, InvolutionLattice.inv_eq_bot_iff]

lemma map_lt_one_iff {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) {a : L} :
    m a < 1 ↔ a ≠ ⊤ := by
  rw [← m.map_inv_pos_iff, hm.map_pos_iff, Ne, InvolutionLattice.inv_eq_bot_iff]

/-- Under strict positivity on an orthomodular lattice, `a ≤ b` and `m a = m b` force `a = b`. -/
lemma eq_of_le_of_map_eq {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) {a b : L}
    (hab : a ≤ b) (heq : m a = m b) : a = b := by
  have h0 : m (b ⊓ inv a) = 0 := by rw [m.map_inf_inv_of_le hab, heq, sub_self]
  have hbot : b ⊓ inv a = ⊥ := hm h0
  have hom := OrthomodularLattice.orthomodular hab
  rw [hbot, sup_bot_eq] at hom
  exact hom.symm

/-- Every strictly positive state on an orthomodular lattice is strictly monotone. -/
lemma strictMono {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) : StrictMono m := by
  intro a b hab
  have hne : b ⊓ inv a ≠ ⊥ := by
    intro h0
    have hom := OrthomodularLattice.orthomodular hab.le
    rw [h0, sup_bot_eq] at hom
    exact hab.ne hom.symm
  have hpos : 0 < m (b ⊓ inv a) := hm.map_pos_iff.mpr hne
  rw [m.map_inf_inv_of_le hab.le, sub_pos] at hpos
  exact hpos

end IsStrictlyPositive

/-- Conditional probability `m(a | b) := m (a ⊓ b) / m b` on an orthomodular lattice (meaningful
when `0 < m b`). -/
@[nolint defsWithUnderscore]
noncomputable def condProb (m : OrthoProbMeasure L) (a b : L) : ℝ :=
  m (a ⊓ b) / m b

lemma condProb_def (m : OrthoProbMeasure L) (a b : L) :
    m.condProb a b = m (a ⊓ b) / m b := by
  delta condProb
  exact (rfl : m.condProb a b = _)

lemma condProb_nonneg (m : OrthoProbMeasure L) (a b : L) : 0 ≤ m.condProb a b :=
  div_nonneg (m.nonneg (a ⊓ b)) (m.nonneg b)

lemma condProb_le_one (m : OrthoProbMeasure L) (a b : L) : m.condProb a b ≤ 1 :=
  div_le_one_of_le₀ (m.mono inf_le_right) (m.nonneg b)

lemma condProb_eq_one_of_le (m : OrthoProbMeasure L) {a b : L} (hba : b ≤ a) (hb : 0 < m b) :
    m.condProb a b = 1 := by
  rw [m.condProb_def, inf_eq_right.mpr hba, div_self hb.ne']

lemma mul_condProb (m : OrthoProbMeasure L) (a : L) {b : L} (hb : 0 < m b) :
    m b * m.condProb a b = m (a ⊓ b) :=
  mul_div_cancel₀ (m (a ⊓ b)) hb.ne'

/-- Law of total probability under compatibility `Commutes a c` when `0 < m c` and
`0 < m (inv c)`. -/
theorem total_prob_of_commutes (m : OrthoProbMeasure L) {a c : L} (hac : Commutes a c)
    (hc : 0 < m c) (hc' : 0 < m (inv c)) :
    m a = m c * m.condProb a c + m (inv c) * m.condProb a (inv c) := by
  rw [m.mul_condProb a hc, m.mul_condProb a hc', m.map_inf_add_map_inf_inv_of_commutes hac]

/-- Algebraic covariance `m (a ⊓ b) - m a * m b` on an orthomodular lattice. -/
@[nolint defsWithUnderscore]
def cov (m : OrthoProbMeasure L) (a b : L) : ℝ :=
  m (a ⊓ b) - m a * m b

lemma cov_def (m : OrthoProbMeasure L) (a b : L) : m.cov a b = m (a ⊓ b) - m a * m b := by
  delta cov
  exact (rfl : m.cov a b = _)

lemma cov_comm (m : OrthoProbMeasure L) (a b : L) : m.cov a b = m.cov b a := by
  rw [m.cov_def, m.cov_def, inf_comm, mul_comm]

lemma cov_inv_inv_of_commutes (m : OrthoProbMeasure L) {a b : L} (hab : Commutes a b) :
    m.cov (inv a) (inv b) = m.cov a b := by
  rw [cov_def, cov_def, m.map_inv_inf_inv_of_commutes hab, m.map_inv, m.map_inv]
  ring

lemma map_inf_pos_of_cov_pos (m : OrthoProbMeasure L) {a b : L} (hcov : 0 < m.cov a b) :
    0 < m (a ⊓ b) := by
  rw [cov_def] at hcov
  linarith [mul_nonneg (m.nonneg a) (m.nonneg b)]

lemma map_pos_left_of_cov_pos (m : OrthoProbMeasure L) {a b : L} (hcov : 0 < m.cov a b) :
    0 < m a :=
  (m.map_inf_pos_of_cov_pos hcov).trans_le (m.mono inf_le_left)

lemma map_pos_right_of_cov_pos (m : OrthoProbMeasure L) {a b : L} (hcov : 0 < m.cov a b) :
    0 < m b :=
  (m.map_inf_pos_of_cov_pos hcov).trans_le (m.mono inf_le_right)

lemma map_inv_inf_inv_pos_of_cov_pos_of_commutes (m : OrthoProbMeasure L) {a b : L}
    (hab : Commutes a b) (hcov : 0 < m.cov a b) :
    0 < m (inv a ⊓ inv b) := by
  apply m.map_inf_pos_of_cov_pos
  rwa [m.cov_inv_inv_of_commutes hab]

lemma map_lt_one_left_of_cov_pos_of_commutes (m : OrthoProbMeasure L) {a b : L}
    (hab : Commutes a b) (hcov : 0 < m.cov a b) :
    m a < 1 := by
  rw [← m.map_inv_pos_iff]
  exact m.map_pos_left_of_cov_pos ((m.cov_inv_inv_of_commutes hab).symm ▸ hcov)

lemma map_lt_one_right_of_cov_pos_of_commutes (m : OrthoProbMeasure L) {a b : L}
    (hab : Commutes a b) (hcov : 0 < m.cov a b) :
    m b < 1 := by
  rw [← m.map_inv_pos_iff]
  exact m.map_pos_right_of_cov_pos ((m.cov_inv_inv_of_commutes hab).symm ▸ hcov)

/-- Reichenbach conditional-independence covariance factorization on an orthomodular lattice
when `c` commutes with `a` and `b`. -/
theorem cov_eq_of_cond_indep (m : OrthoProbMeasure L) {a b c : L}
    (hac : Commutes a c) (hbc : Commutes b c) (hc : 0 < m c) (hc' : 0 < m (inv c))
    (h1 : m.condProb (a ⊓ b) c = m.condProb a c * m.condProb b c)
    (h2 : m.condProb (a ⊓ b) (inv c) = m.condProb a (inv c) * m.condProb b (inv c)) :
    m.cov a b = m c * m (inv c) * (m.condProb a c - m.condProb a (inv c)) *
      (m.condProb b c - m.condProb b (inv c)) := by
  have habc : Commutes (a ⊓ b) c := hac.inf_left hbc
  have ha := m.total_prob_of_commutes hac hc hc'
  have hb := m.total_prob_of_commutes hbc hc hc'
  have hab := m.total_prob_of_commutes habc hc hc'
  rw [h1, h2] at hab
  have hcompl : m (inv c) = 1 - m c := m.map_inv c
  rw [cov_def, hab, ha, hb, hcompl]
  ring

end OrthoProbMeasure

/-- Canonical embedding of a Boolean finitely additive probability measure `p : ProbMeasure B` as
an orthomodular probability state `OrthoProbMeasure B`. -/
@[nolint defsWithUnderscore]
def toOrthoProbMeasure {B : Type*} [BooleanAlgebra B] (p : ProbMeasure B) :
    OrthoProbMeasure B where
  toFun := p
  map_bot' := p.map_bot
  map_top' := p.map_top
  nonneg' := p.nonneg
  map_sup_ortho' {a b} hab := by
    have hdisj : Disjoint a b := disjoint_compl_left.mono_left hab
    exact p.map_sup_disjoint hdisj

lemma toOrthoProbMeasure_def {B : Type*} [BooleanAlgebra B] (p : ProbMeasure B) :
    (toOrthoProbMeasure p : B → ℝ) = p := by
  delta toOrthoProbMeasure; rfl

@[simp, grind =]
lemma toOrthoProbMeasure_apply {B : Type*} [BooleanAlgebra B] (p : ProbMeasure B) (a : B) :
    toOrthoProbMeasure p a = p a := by
  delta toOrthoProbMeasure; rfl

@[grind =]
lemma toOrthoProbMeasure_isStrictlyPositive_iff {B : Type*} [BooleanAlgebra B]
    (p : ProbMeasure B) :
    (toOrthoProbMeasure p).IsStrictlyPositive ↔ p.IsStrictlyPositive := Iff.rfl

@[simp, grind =]
lemma toOrthoProbMeasure_condProb {B : Type*} [BooleanAlgebra B] (p : ProbMeasure B) (a b : B) :
    (toOrthoProbMeasure p).condProb a b = p.condProb a b := by
  rw [OrthoProbMeasure.condProb_def, ProbMeasure.condProb_def, toOrthoProbMeasure_apply,
    toOrthoProbMeasure_apply]

@[simp, grind =]
lemma toOrthoProbMeasure_cov {B : Type*} [BooleanAlgebra B] (p : ProbMeasure B) (a b : B) :
    (toOrthoProbMeasure p).cov a b = p.cov a b := by
  rw [OrthoProbMeasure.cov_def, ProbMeasure.cov_def, toOrthoProbMeasure_apply,
    toOrthoProbMeasure_apply, toOrthoProbMeasure_apply]

end OrthoProbMeasureDefs

end Papers.arxiv_2501_14567
