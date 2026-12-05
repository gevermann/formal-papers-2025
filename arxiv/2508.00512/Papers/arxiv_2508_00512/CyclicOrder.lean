module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Lucas Michel, Erika
   Ábrahám, Christopher W. Brown, James H. Davenport, Matthew England, Pierre Mathonet, Naïm
   Zénaïdi, "Projective Delineability for Single Cell Construction", arXiv:2508.00512,
   https://arxiv.org/abs/2508.00512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Topology.JordanCurve.OnePoint
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith

/-!
# Cyclic Order on the Real Projective Line

This module formalizes the real projective line `ℙ = ℝ ∪ {∞}` (modeled as `OnePoint ℝ`,
canonically identified with `ℙ ℝ (Fin 2 → ℝ)` via `OnePoint.equivProjectivization ℝ` and
homeomorphic to `Circle` via `TauCeti.onePointRealHomeomorphCircle`), its cyclic ordering
`[a, b, c]` and `[t₁, ..., tₖ]`, and the topological properties used in Sections 3–4 and
Appendix A of `arXiv:2508.00512`.

## Main definitions

* `Papers.arxiv_2508_00512.projLt`: the strict linear order on `OnePoint ℝ` extending `<` on
  `ℝ` with `a < ∞` for every `a : ℝ`.
* `Papers.arxiv_2508_00512.CyclicOrder3`: the ternary cyclic order `[a, b, c]` on `OnePoint ℝ`.
* `Papers.arxiv_2508_00512.CyclicOrder4`, `Papers.arxiv_2508_00512.CyclicOrderFin`: the
  4-ary and general `k`-ary cyclic orders on `OnePoint ℝ`.
* `Papers.arxiv_2508_00512.cyclicTripleSet`: the set `𝒞 = {(x, y, z) ∈ ℙ³ | [x, y, z]}`
  (Appendix A.1).
* `Papers.arxiv_2508_00512.cyclicArc`: the open cyclic arc `{x ∈ ℙ | [a, x, b]}`.

## Main results

* `Papers.arxiv_2508_00512.cyclicOrder3_or_swap_of_pairwise_ne`: connectedness of the cyclic
  order (Appendix A.1 lemma).
* `Papers.arxiv_2508_00512.isOpen_cyclicTripleSet` and
  `Papers.arxiv_2508_00512.closure_cyclicTripleSet`: openness and closure of `𝒞`
  (Proposition `prop:topoC`).
* `Papers.arxiv_2508_00512.isOpen_cyclicOrder3_set` and
  `Papers.arxiv_2508_00512.cyclicOrder3_set_eq_empty_or_univ`: openness and clopenness of
  `[f, g, h]` for continuous functions into `ℙ` (Proposition `prop:contfunctions`).
* `Papers.arxiv_2508_00512.cyclicOrder4_on_of_sample` and
  `Papers.arxiv_2508_00512.ne_of_cyclicOrder4_sample`: transitive projective root "ordering"
  (Lemma `thm:ordering:pdeltrans`).
-/

public section

open Filter Set Topology
open scoped OnePoint

namespace Papers.arxiv_2508_00512

/-! ### Extended linear order and cyclic order on `OnePoint ℝ` -/

/-- Strict linear order on `OnePoint ℝ` extending the usual order on `ℝ` by declaring
`a < ∞` for every `a : ℝ` (Appendix A.1, characterization 2). -/
def projLt (x y : OnePoint ℝ) : Prop :=
  x.elim False fun a ↦ y.elim True fun b ↦ a < b

@[simp]
theorem projLt_coe_coe (a b : ℝ) : projLt (a : OnePoint ℝ) (b : OnePoint ℝ) ↔ a < b :=
  Iff.rfl

@[simp]
theorem projLt_coe_infty (a : ℝ) : projLt (a : OnePoint ℝ) ∞ :=
  trivial

@[simp]
theorem not_projLt_infty (y : OnePoint ℝ) : ¬projLt ∞ y :=
  id

theorem projLt_irrefl (x : OnePoint ℝ) : ¬projLt x x := by
  induction x using OnePoint.rec with
  | infty => exact not_projLt_infty ∞
  | coe a => exact lt_irrefl a

theorem projLt_trans {x y z : OnePoint ℝ} (hxy : projLt x y) (hyz : projLt y z) :
    projLt x z := by
  induction x using OnePoint.rec with
  | infty => exact (not_projLt_infty y hxy).elim
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact (not_projLt_infty z hyz).elim
    | coe b =>
      induction z using OnePoint.rec with
      | infty => exact projLt_coe_infty a
      | coe c => exact lt_trans hxy hyz

theorem projLt_asymm {x y : OnePoint ℝ} (hxy : projLt x y) : ¬projLt y x :=
  fun hyx ↦ projLt_irrefl x (projLt_trans hxy hyx)

theorem projLt_trichotomy (x y : OnePoint ℝ) : projLt x y ∨ x = y ∨ projLt y x := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact .inr (.inl rfl)
    | coe b => exact .inr (.inr (projLt_coe_infty b))
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact .inl (projLt_coe_infty a)
    | coe b =>
      rcases lt_trichotomy a b with h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr h)

/-- The ternary cyclic order `[a, b, c]` on the real projective line `OnePoint ℝ`
(Section 3 and Appendix A.1). -/
def CyclicOrder3 (a b c : OnePoint ℝ) : Prop :=
  (projLt a b ∧ projLt b c) ∨ (projLt b c ∧ projLt c a) ∨ (projLt c a ∧ projLt a b)

/-- Characterization 1 of `CyclicOrder3` on three finite real numbers (Appendix A.1). -/
theorem cyclicOrder3_coe_coe_coe (a b c : ℝ) :
    CyclicOrder3 (a : OnePoint ℝ) (b : OnePoint ℝ) (c : OnePoint ℝ) ↔
      (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) :=
  Iff.rfl

/-- Characterization 1 of `[a, b, ∞]` for `a, b : ℝ` (Appendix A.1). -/
@[simp]
theorem cyclicOrder3_coe_coe_infty (a b : ℝ) :
    CyclicOrder3 (a : OnePoint ℝ) (b : OnePoint ℝ) ∞ ↔ a < b := by
  simp [CyclicOrder3]

/-- Characterization 1 of `[a, ∞, b]` for `a, b : ℝ` (Appendix A.1). -/
@[simp]
theorem cyclicOrder3_coe_infty_coe (a b : ℝ) :
    CyclicOrder3 (a : OnePoint ℝ) ∞ (b : OnePoint ℝ) ↔ b < a := by
  simp [CyclicOrder3]

/-- Characterization 1 of `[∞, a, b]` for `a, b : ℝ` (Appendix A.1). -/
@[simp]
theorem cyclicOrder3_infty_coe_coe (a b : ℝ) :
    CyclicOrder3 ∞ (a : OnePoint ℝ) (b : OnePoint ℝ) ↔ a < b := by
  simp [CyclicOrder3]

/-- Cyclic rotation invariance: `[a, b, c] → [b, c, a]`. -/
theorem CyclicOrder3.rotate {a b c : OnePoint ℝ} (h : CyclicOrder3 a b c) :
    CyclicOrder3 b c a := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

/-- Reverse cyclic rotation: `[a, b, c] → [c, a, b]`. -/
theorem CyclicOrder3.rotate_left {a b c : OnePoint ℝ} (h : CyclicOrder3 a b c) :
    CyclicOrder3 c a b :=
  h.rotate.rotate

/-- Cyclic rotation equivalence: `[a, b, c] ↔ [b, c, a]`. -/
theorem cyclicOrder3_rotate_iff (a b c : OnePoint ℝ) :
    CyclicOrder3 a b c ↔ CyclicOrder3 b c a :=
  ⟨CyclicOrder3.rotate, CyclicOrder3.rotate_left⟩

/-- Asymmetry of the cyclic order: `[a, b, c] → ¬[a, c, b]`. -/
theorem CyclicOrder3.asymm {a b c : OnePoint ℝ} (h : CyclicOrder3 a b c) :
    ¬CyclicOrder3 a c b := by
  rintro h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact projLt_asymm h2 k2
  · exact projLt_asymm h2 k1
  · exact projLt_asymm h1 k1
  · exact projLt_asymm h2 k1
  · exact projLt_asymm h1 k1
  · exact projLt_asymm h2 k2
  · exact projLt_asymm h1 k1
  · exact projLt_asymm h2 k2
  · exact projLt_asymm h2 k1

/-- A cyclically ordered triple has pairwise distinct entries. -/
theorem CyclicOrder3.ne_left {a b c : OnePoint ℝ} (h : CyclicOrder3 a b c) : a ≠ b := by
  rintro rfl
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact projLt_irrefl _ h1
  · exact projLt_asymm h1 h2
  · exact projLt_irrefl _ h2

theorem CyclicOrder3.ne_right {a b c : OnePoint ℝ} (h : CyclicOrder3 a b c) : b ≠ c :=
  h.rotate.ne_left

theorem CyclicOrder3.ne_outer {a b c : OnePoint ℝ} (h : CyclicOrder3 a b c) : a ≠ c :=
  h.rotate_left.ne_left.symm

/-- Transitivity of the cyclic order: `[a, b, c]` and `[a, c, d]` imply `[a, b, d]` and
`[b, c, d]`. -/
theorem CyclicOrder3.trans {a b c d : OnePoint ℝ}
    (h₁ : CyclicOrder3 a b c) (h₂ : CyclicOrder3 a c d) :
    CyclicOrder3 a b d ∧ CyclicOrder3 b c d := by
  rcases h₁ with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩ <;>
    rcases h₂ with ⟨hac, hcd⟩ | ⟨hcd, hda⟩ | ⟨hda, hac⟩
  · exact ⟨.inl ⟨hab, projLt_trans hbc hcd⟩, .inl ⟨hbc, hcd⟩⟩
  · exact absurd (projLt_trans hab hbc) (projLt_asymm (projLt_trans hcd hda))
  · exact ⟨.inr (.inr ⟨hda, hab⟩), .inr (.inr ⟨projLt_trans hda hab, hbc⟩)⟩
  · exact absurd hca (projLt_asymm hac)
  · exact ⟨.inr (.inl ⟨projLt_trans hbc hcd, hda⟩), .inl ⟨hbc, hcd⟩⟩
  · exact absurd hca (projLt_asymm hac)
  · exact absurd hca (projLt_asymm hac)
  · exact ⟨.inr (.inr ⟨hda, hab⟩), .inr (.inl ⟨hcd, projLt_trans hda hab⟩)⟩
  · exact absurd hca (projLt_asymm hac)

/-- Inserting a point into the right half of a cyclically ordered triple:
`[a, b, c]` and `[b, x, c]` imply `[a, x, c]` and `[a, b, x]`. -/
theorem CyclicOrder3.insert_right {a b c x : OnePoint ℝ}
    (h₁ : CyclicOrder3 a b c) (h₂ : CyclicOrder3 b x c) :
    CyclicOrder3 a x c ∧ CyclicOrder3 a b x := by
  have h := h₁.rotate_left.trans h₂.rotate_left
  exact ⟨h.1.rotate, h.2⟩

/-- Inserting a point into the left half of a cyclically ordered triple:
`[a, b, c]` and `[a, x, b]` imply `[a, x, c]` and `[x, b, c]`. -/
theorem CyclicOrder3.insert_left {a b c x : OnePoint ℝ}
    (h₁ : CyclicOrder3 a b c) (h₂ : CyclicOrder3 a x b) :
    CyclicOrder3 a x c ∧ CyclicOrder3 x b c :=
  h₂.trans h₁

/-- **Connectedness of the cyclic order** (Appendix A.1 lemma): for pairwise distinct
`x, y, z ∈ ℙ`, either `[x, y, z]` or `[x, z, y]`. -/
theorem cyclicOrder3_or_swap_of_pairwise_ne {x y z : OnePoint ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    CyclicOrder3 x y z ∨ CyclicOrder3 x z y := by
  rcases projLt_trichotomy x y with h1 | rfl | h1
  · rcases projLt_trichotomy y z with h2 | rfl | h2
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact absurd rfl hyz
    · rcases projLt_trichotomy x z with h3 | rfl | h3
      · exact .inr (.inl ⟨h3, h2⟩)
      · exact absurd rfl hxz
      · exact .inl (.inr (.inr ⟨h3, h1⟩))
  · exact absurd rfl hxy
  · rcases projLt_trichotomy y z with h2 | rfl | h2
    · rcases projLt_trichotomy x z with h3 | rfl | h3
      · exact .inr (.inr (.inr ⟨h1, h3⟩))
      · exact absurd rfl hxz
      · exact .inl (.inr (.inl ⟨h2, h3⟩))
    · exact absurd rfl hyz
    · exact .inr (.inr (.inl ⟨h2, h1⟩))

/-- Cyclic ordering `[t₁, t₂, t₃, t₄]` of four points on `OnePoint ℝ` (Section 3). -/
def CyclicOrder4 (t₁ t₂ t₃ t₄ : OnePoint ℝ) : Prop :=
  CyclicOrder3 t₁ t₂ t₃ ∧ CyclicOrder3 t₁ t₂ t₄ ∧
    CyclicOrder3 t₁ t₃ t₄ ∧ CyclicOrder3 t₂ t₃ t₄

theorem cyclicOrder4_iff (t₁ t₂ t₃ t₄ : OnePoint ℝ) :
    CyclicOrder4 t₁ t₂ t₃ t₄ ↔
      CyclicOrder3 t₁ t₂ t₃ ∧ CyclicOrder3 t₁ t₂ t₄ ∧
        CyclicOrder3 t₁ t₃ t₄ ∧ CyclicOrder3 t₂ t₃ t₄ := by
  rw [CyclicOrder4]

/-- Cyclic ordering `[t₁, ..., tₖ]` of a finite tuple on `OnePoint ℝ` (Section 3):
every strictly increasing triple is cyclically ordered. -/
def CyclicOrderFin {k : ℕ} (t : Fin k → OnePoint ℝ) : Prop :=
  ∀ ⦃j₁ j₂ j₃ : Fin k⦄, j₁ < j₂ → j₂ < j₃ → CyclicOrder3 (t j₁) (t j₂) (t j₃)

theorem cyclicOrderFin_iff {k : ℕ} (t : Fin k → OnePoint ℝ) :
    CyclicOrderFin t ↔
      ∀ ⦃j₁ j₂ j₃ : Fin k⦄, j₁ < j₂ → j₂ < j₃ → CyclicOrder3 (t j₁) (t j₂) (t j₃) := by
  rw [CyclicOrderFin]

theorem cyclicOrderFin_four_iff (t₁ t₂ t₃ t₄ : OnePoint ℝ) :
    CyclicOrderFin ![t₁, t₂, t₃, t₄] ↔ CyclicOrder4 t₁ t₂ t₃ t₄ := by
  constructor
  · intro h
    refine ⟨h (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide),
      h (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide),
      h (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide),
      h (show (1 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)⟩
  · rintro ⟨h123, h124, h134, h234⟩ j₁ j₂ j₃ h12 h23
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
      first | exact absurd (lt_trans h12 h23) (by decide) | exact absurd h12 (by decide) |
        exact absurd h23 (by decide) | exact h123 | exact h124 | exact h134 | exact h234

theorem CyclicOrder4.rotate {t₁ t₂ t₃ t₄ : OnePoint ℝ} (h : CyclicOrder4 t₁ t₂ t₃ t₄) :
    CyclicOrder4 t₂ t₃ t₄ t₁ :=
  ⟨h.2.2.2, h.1.rotate, h.2.1.rotate, h.2.2.1.rotate⟩

/-! ### Open cyclic arcs on `OnePoint ℝ` -/

/-- The open cyclic arc `{x ∈ ℙ | [a, x, b]}` from `a` to `b` in the cyclic order on `ℙ`. -/
def cyclicArc (a b : OnePoint ℝ) : Set (OnePoint ℝ) :=
  {x | CyclicOrder3 a x b}

theorem mem_cyclicArc_iff {a b x : OnePoint ℝ} :
    x ∈ cyclicArc a b ↔ CyclicOrder3 a x b :=
  Iff.rfl

theorem cyclicArc_coe_coe_of_lt {u v : ℝ} (huv : u < v) :
    cyclicArc (u : OnePoint ℝ) (v : OnePoint ℝ) = ((↑) : ℝ → OnePoint ℝ) '' Ioo u v := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp [cyclicArc, huv.not_gt]
  | coe t =>
    simp only [cyclicArc, mem_ofPred_eq, cyclicOrder3_coe_coe_coe, mem_image, mem_Ioo,
      OnePoint.coe_eq_coe, exists_eq_right]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · linarith
      · linarith
    · rintro ⟨h1, h2⟩
      exact .inl ⟨h1, h2⟩

theorem cyclicArc_coe_coe_of_gt {u v : ℝ} (hvu : v < u) :
    cyclicArc (u : OnePoint ℝ) (v : OnePoint ℝ) = (((↑) : ℝ → OnePoint ℝ) '' Icc v u)ᶜ := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simp [cyclicArc, hvu]
  | coe t =>
    simp only [cyclicArc, mem_ofPred_eq, cyclicOrder3_coe_coe_coe, mem_compl_iff, mem_image,
      mem_Icc, OnePoint.coe_eq_coe, exists_eq_right, not_and_or, not_le]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact .inl h1
      · exact .inr h2
    · rintro (h | h)
      · exact .inr (.inl ⟨h, hvu⟩)
      · exact .inr (.inr ⟨hvu, h⟩)

theorem cyclicArc_coe_infty (u : ℝ) :
    cyclicArc (u : OnePoint ℝ) ∞ = ((↑) : ℝ → OnePoint ℝ) '' Ioi u := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [cyclicArc, CyclicOrder3]
  | coe t => simp [cyclicArc]

theorem cyclicArc_infty_coe (v : ℝ) :
    cyclicArc ∞ (v : OnePoint ℝ) = ((↑) : ℝ → OnePoint ℝ) '' Iio v := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [cyclicArc, CyclicOrder3]
  | coe t => simp [cyclicArc]

/-- Every cyclic arc `{x ∈ ℙ | [a, x, b]}` is open in `OnePoint ℝ`. -/
theorem isOpen_cyclicArc (a b : OnePoint ℝ) : IsOpen (cyclicArc a b) := by
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty =>
      have : cyclicArc (∞ : OnePoint ℝ) ∞ = ∅ := by
        ext x; simp [cyclicArc, CyclicOrder3]
      rw [this]
      exact isOpen_empty
    | coe v =>
      rw [cyclicArc_infty_coe]
      exact OnePoint.isOpen_image_coe.mpr isOpen_Iio
  | coe u =>
    induction b using OnePoint.rec with
    | infty =>
      rw [cyclicArc_coe_infty]
      exact OnePoint.isOpen_image_coe.mpr isOpen_Ioi
    | coe v =>
      rcases lt_trichotomy u v with h | rfl | h
      · rw [cyclicArc_coe_coe_of_lt h]
        exact OnePoint.isOpen_image_coe.mpr isOpen_Ioo
      · have : cyclicArc (u : OnePoint ℝ) (u : OnePoint ℝ) = ∅ := by
          ext x
          exact ⟨fun hx ↦ hx.ne_outer rfl, False.elim⟩
        rw [this]
        exact isOpen_empty
      · rw [cyclicArc_coe_coe_of_gt h]
        exact (isCompact_Icc.image OnePoint.continuous_coe).isClosed.isOpen_compl

/-- Every cyclic arc between distinct points is nonempty. -/
theorem nonempty_cyclicArc {a b : OnePoint ℝ} (hab : a ≠ b) : (cyclicArc a b).Nonempty := by
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => exact absurd rfl hab
    | coe v =>
      exact ⟨((v - 1 : ℝ) : OnePoint ℝ), by simp [cyclicArc]⟩
  | coe u =>
    induction b using OnePoint.rec with
    | infty =>
      exact ⟨((u + 1 : ℝ) : OnePoint ℝ), by simp [cyclicArc]⟩
    | coe v =>
      have huv : u ≠ v := fun h ↦ hab (congrArg _ h)
      rcases lt_or_gt_of_ne huv with h | h
      · refine ⟨(((u + v) / 2 : ℝ) : OnePoint ℝ), ?_⟩
        rw [cyclicArc_coe_coe_of_lt h]
        exact ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, rfl⟩
      · exact ⟨∞, by simp [cyclicArc, h]⟩

theorem disjoint_cyclicArc_swap (a b : OnePoint ℝ) :
    Disjoint (cyclicArc a b) (cyclicArc b a) :=
  disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.asymm hx2.rotate_left

/-- Convexity (interval property) of cyclic arcs: if `u, v ∈ cyclicArc a b` are distinct,
then one of the two open arcs between `u` and `v` is contained in `cyclicArc a b`. -/
theorem cyclicArc_subset_of_mem_cyclicArc {a b u v : OnePoint ℝ}
    (hu : u ∈ cyclicArc a b) (hv : v ∈ cyclicArc a b) (huv : u ≠ v) :
    cyclicArc u v ⊆ cyclicArc a b ∨ cyclicArc v u ⊆ cyclicArc a b := by
  rcases cyclicOrder3_or_swap_of_pairwise_ne hu.ne_left hv.ne_left huv with h | h
  · left
    intro x hx
    exact ((h.insert_right hx).1.trans hv).1
  · right
    intro x hx
    exact ((h.insert_right hx).1.trans hu).1

/-! ### Topological properties of `𝒞 = {(x, y, z) ∈ ℙ³ | [x, y, z]}` (Proposition `prop:topoC`) -/

/-- The set `𝒞 = {(x, y, z) ∈ ℙ³ | [x, y, z]}` of cyclically ordered triples. -/
def cyclicTripleSet : Set (OnePoint ℝ × OnePoint ℝ × OnePoint ℝ) :=
  {p | CyclicOrder3 p.1 p.2.1 p.2.2}

@[simp]
theorem mem_cyclicTripleSet_iff {p : OnePoint ℝ × OnePoint ℝ × OnePoint ℝ} :
    p ∈ cyclicTripleSet ↔ CyclicOrder3 p.1 p.2.1 p.2.2 := by
  rw [cyclicTripleSet, mem_ofPred_eq]

/-- Three disjoint consecutive arcs preserve the cyclic order across all choices of points. -/
private theorem cyclicOrder3_of_mem_three_arcs {a b c x y z : OnePoint ℝ}
    (habc : CyclicOrder3 a b c)
    (hx : x ∈ cyclicArc a b) (hy : y ∈ cyclicArc b c) (hz : z ∈ cyclicArc c a) :
    CyclicOrder3 x y z := by
  have h1 : CyclicOrder3 x b c := (habc.insert_left hx).2
  have h2 : CyclicOrder3 x y c := (h1.insert_right hy).1
  have h3 : CyclicOrder3 c a x := (habc.insert_left hx).1.rotate_left
  have h4 : CyclicOrder3 c z x := (h3.insert_left hz).1
  have h5 : CyclicOrder3 x c z := h4.rotate_left
  exact (h2.trans h5).1

/-- **Proposition `prop:topoC` (openness)** (Appendix A.1):
`𝒞 = {(x, y, z) ∈ ℙ³ | [x, y, z]}` is open in `ℙ³`. -/
theorem isOpen_cyclicTripleSet : IsOpen cyclicTripleSet := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x₀, y₀, z₀⟩ h₀
  obtain ⟨a, ha⟩ := nonempty_cyclicArc h₀.ne_outer.symm
  obtain ⟨b, hb⟩ := nonempty_cyclicArc h₀.ne_left
  obtain ⟨c, hc⟩ := nonempty_cyclicArc h₀.ne_right
  -- Build `[a, b, c]` and `x₀ ∈ (a, b)`, `y₀ ∈ (b, c)`, `z₀ ∈ (c, a)`.
  have hax₀b : CyclicOrder3 a x₀ b := by
    have h1 : CyclicOrder3 z₀ x₀ b := (h₀.rotate_left.insert_right hb).2
    exact (h1.insert_left ha).2
  have hby₀c : CyclicOrder3 b y₀ c := by
    have h1 : CyclicOrder3 x₀ y₀ c := (h₀.insert_right hc).2
    exact (h1.insert_left hb).2
  have hcz₀a : CyclicOrder3 c z₀ a := by
    have h1 : CyclicOrder3 y₀ z₀ a := (h₀.rotate.insert_right ha).2
    exact (h1.insert_left hc).2
  have habc : CyclicOrder3 a b c := by
    have hzby : CyclicOrder3 z₀ b y₀ := (h₀.rotate_left.insert_right hb).1
    have hzxb : CyclicOrder3 z₀ x₀ b := (h₀.rotate_left.insert_right hb).2
    have hzab : CyclicOrder3 z₀ a b := (ha.trans hzxb).1
    have hzbc : CyclicOrder3 z₀ b c := (hzby.trans hc.rotate_left).1
    exact (hzab.trans hzbc).2
  refine ⟨cyclicArc a b ×ˢ (cyclicArc b c ×ˢ cyclicArc c a), ?_, ?_, ⟨hax₀b, hby₀c, hcz₀a⟩⟩
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    exact cyclicOrder3_of_mem_three_arcs habc hx hy hz
  · exact (isOpen_cyclicArc a b).prod ((isOpen_cyclicArc b c).prod (isOpen_cyclicArc c a))

/-- Every open neighborhood of any point in `OnePoint ℝ` contains a point distinct from two
given points. -/
private theorem exists_ne_of_mem_nhds {x y z : OnePoint ℝ} {U : Set (OnePoint ℝ)}
    (hU : U ∈ 𝓝 x) : ∃ u ∈ U, u ≠ y ∧ u ≠ z := by
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨V, hVU, hVo, hinfV⟩ := mem_nhds_iff.mp hU
    have hK : IsCompact (((↑) : ℝ → OnePoint ℝ) ⁻¹' V)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hinfV).mp hVo).2
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let bound : ℝ := max (max M 0) (max (y.elim 0 id) (z.elim 0 id)) + 1
    refine ⟨(bound : OnePoint ℝ), hVU ?_, ?_, ?_⟩
    · by_contra hnotV
      have hmemK : bound ∈ (((↑) : ℝ → OnePoint ℝ) ⁻¹' V)ᶜ := hnotV
      have hle : |bound| ≤ M := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hM hmemK
      have h1 : M < bound := by
        have := le_max_left M 0
        have := le_max_left (max M 0) (max (y.elim 0 id) (z.elim 0 id))
        linarith
      have h2 : 0 ≤ bound := by
        have := le_max_right M 0
        have := le_max_left (max M 0) (max (y.elim 0 id) (z.elim 0 id))
        linarith
      rw [abs_of_nonneg h2] at hle
      linarith
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _ hy
      | coe a =>
        have ha : bound = a := OnePoint.coe_eq_coe.mp hy
        simp only [bound, OnePoint.elim_some, id_eq] at ha
        have := le_max_left a (z.elim 0 id)
        have := le_max_right (max M 0) (max a (z.elim 0 id))
        linarith
    · intro hz
      induction z using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _ hz
      | coe b =>
        have hb : bound = b := OnePoint.coe_eq_coe.mp hz
        simp only [bound, OnePoint.elim_some, id_eq] at hb
        have := le_max_right (y.elim 0 id) b
        have := le_max_right (max M 0) (max (y.elim 0 id) b)
        linarith
  | coe a =>
    have hpre : (((↑) : ℝ → OnePoint ℝ) ⁻¹' U) ∈ 𝓝 a :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let s : Finset ℝ := {y.elim a id, z.elim a id}
    have hinf : (Metric.ball a ε).Infinite := by
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
    obtain ⟨t, htball, hts⟩ := (hinf.sdiff s.finite_toSet).nonempty
    refine ⟨(t : OnePoint ℝ), hball htball, ?_, ?_⟩
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _ hy
      | coe c =>
        have hc : t = c := OnePoint.coe_eq_coe.mp hy
        exact hts (by simp [s, hc])
    · intro hz
      induction z using OnePoint.rec with
      | infty => exact OnePoint.coe_ne_infty _ hz
      | coe c =>
        have hc : t = c := OnePoint.coe_eq_coe.mp hz
        exact hts (by simp [s, hc])

private theorem mem_closure_cyclicTripleSet_of_eq_left (x y : OnePoint ℝ) :
    (x, x, y) ∈ closure cyclicTripleSet := by
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at ht
  obtain ⟨U₁, hU₁, V, hV, hsub⟩ := ht
  rw [Filter.mem_prod_iff] at hV
  obtain ⟨U₂, hU₂, U₃, hU₃, hsubV⟩ := hV
  have hU₁₂ : U₁ ∩ U₂ ∈ 𝓝 x := Filter.inter_mem hU₁ hU₂
  obtain ⟨w, hwU₃, -, -⟩ := exists_ne_of_mem_nhds (y := x) (z := x) hU₃
  obtain ⟨u, hu, huw, -⟩ := exists_ne_of_mem_nhds (y := w) (z := w) hU₁₂
  obtain ⟨v, hv, hvu, hvw⟩ := exists_ne_of_mem_nhds (y := u) (z := w) hU₁₂
  rcases cyclicOrder3_or_swap_of_pairwise_ne hvu.symm huw hvw with h | h
  · exact ⟨(u, v, w), hsub ⟨hu.1, hsubV ⟨hv.2, hwU₃⟩⟩, h⟩
  · exact ⟨(v, u, w), hsub ⟨hv.1, hsubV ⟨hu.2, hwU₃⟩⟩, h.rotate_left⟩

/-- **Proposition `prop:topoC` (closure)** (Appendix A.1):
`closure 𝒞 = 𝒞 ∪ {(x, y, z) ∈ ℙ³ | x = y ∨ x = z ∨ y = z}`. -/
theorem closure_cyclicTripleSet :
    closure cyclicTripleSet =
      cyclicTripleSet ∪ {p | p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2} := by
  ext ⟨x, y, z⟩
  constructor
  · intro hcl
    by_cases hxy : x = y
    · exact .inr (.inl hxy)
    by_cases hxz : x = z
    · exact .inr (.inr (.inl hxz))
    by_cases hyz : y = z
    · exact .inr (.inr (.inr hyz))
    rcases cyclicOrder3_or_swap_of_pairwise_ne hxy hxz hyz with h | h
    · exact .inl h
    · let swap23 : OnePoint ℝ × OnePoint ℝ × OnePoint ℝ → OnePoint ℝ × OnePoint ℝ × OnePoint ℝ :=
        fun p ↦ (p.1, p.2.2, p.2.1)
      have hopen : IsOpen (swap23 ⁻¹' cyclicTripleSet) :=
        isOpen_cyclicTripleSet.preimage (by fun_prop)
      have hmem : (x, y, z) ∈ swap23 ⁻¹' cyclicTripleSet := h
      obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.mp hcl _ hopen hmem
      exact absurd hp1 (CyclicOrder3.asymm hp2)
  · rintro (h | h)
    · exact subset_closure h
    · let rot : OnePoint ℝ × OnePoint ℝ × OnePoint ℝ → OnePoint ℝ × OnePoint ℝ × OnePoint ℝ :=
        fun p ↦ (p.2.1, p.2.2, p.1)
      have hrot_cont : Continuous rot := by fun_prop
      have hrot_inv : MapsTo rot cyclicTripleSet cyclicTripleSet := fun _ hp ↦ hp.rotate
      have hrot_cl : ∀ p ∈ closure cyclicTripleSet, rot p ∈ closure cyclicTripleSet := fun p hp ↦
        closure_mono hrot_inv.image_subset
          (image_closure_subset_closure_image hrot_cont (mem_image_of_mem rot hp))
      dsimp only [mem_ofPred_eq] at h
      rcases h with hxy | hxz | hyz
      · rw [hxy]
        exact mem_closure_cyclicTripleSet_of_eq_left y z
      · rw [hxz]
        exact hrot_cl (z, z, y) (mem_closure_cyclicTripleSet_of_eq_left z y)
      · rw [hyz]
        exact hrot_cl (z, x, z) (hrot_cl (z, z, x) (mem_closure_cyclicTripleSet_of_eq_left z x))

/-! ### Continuous functions into `ℙ` (Proposition `prop:contfunctions`) -/

/-- **Proposition `prop:contfunctions` (openness)** (Appendix A.2):
for continuous functions `f, g, h : X → ℙ`, the set `{r | [f r, g r, h r]}` is open. -/
theorem isOpen_cyclicOrder3_set {X : Type*} [TopologicalSpace X]
    {f g h : X → OnePoint ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    IsOpen {r : X | CyclicOrder3 (f r) (g r) (h r)} :=
  isOpen_cyclicTripleSet.preimage (hf.prodMk (hg.prodMk hh))

/-- **Proposition `prop:contfunctions` (dichotomy on connected sets)** (Appendix A.2):
if `R` is preconnected and `f, g, h : R → ℙ` are continuous with pairwise disjoint graphs on `R`,
then `{r ∈ R | [f r, g r, h r]}` is either empty or all of `R`. -/
theorem cyclicOrder3_set_eq_empty_or_univ {X : Type*} [TopologicalSpace X]
    {R : Set X} (hR : IsPreconnected R) {f g h : R → OnePoint ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ r : R, f r ≠ g r) (hfh : ∀ r : R, f r ≠ h r) (hgh : ∀ r : R, g r ≠ h r) :
    {r : R | CyclicOrder3 (f r) (g r) (h r)} = ∅ ∨
      {r : R | CyclicOrder3 (f r) (g r) (h r)} = univ := by
  let _ : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hR
  set U : Set R := {r | CyclicOrder3 (f r) (g r) (h r)}
  set V : Set R := {r | CyclicOrder3 (f r) (h r) (g r)}
  have hUo : IsOpen U := isOpen_cyclicOrder3_set hf hg hh
  have hVo : IsOpen V := isOpen_cyclicOrder3_set hf hh hg
  have hdisj : Disjoint U V := disjoint_left.mpr fun _ hu hv ↦ hu.asymm hv
  have hunion : U ∪ V = univ := by
    ext r
    simp only [mem_union, mem_univ, iff_true, U, V, mem_ofPred_eq]
    exact cyclicOrder3_or_swap_of_pairwise_ne (hfg r) (hfh r) (hgh r)
  have hclopen : IsClopen U := ⟨by
    have hcompl : Uᶜ = V := by
      ext r
      constructor
      · intro hr
        rcases (show r ∈ U ∪ V by rw [hunion]; trivial) with h' | h'
        · exact absurd h' hr
        · exact h'
      · intro hr hu
        exact disjoint_left.mp hdisj hu hr
    rw [← isOpen_compl_iff, hcompl]
    exact hVo, hUo⟩
  exact isClopen_iff.mp hclopen

/-- Corollary of Proposition `prop:contfunctions`: if `f, g, h` are continuous and pairwise
disjoint on a preconnected set `R` and `[f s, g s, h s]` holds at one sample `s ∈ R`,
then `[f r, g r, h r]` holds for every `r ∈ R`. -/
theorem cyclicOrder3_forall_of_sample {X : Type*} [TopologicalSpace X]
    {R : Set X} (hR : IsPreconnected R) {f g h : R → OnePoint ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ r : R, f r ≠ g r) (hfh : ∀ r : R, f r ≠ h r) (hgh : ∀ r : R, g r ≠ h r)
    {s : R} (hs : CyclicOrder3 (f s) (g s) (h s)) (r : R) :
    CyclicOrder3 (f r) (g r) (h r) := by
  rcases cyclicOrder3_set_eq_empty_or_univ hR hf hg hh hfg hfh hgh with hempty | huniv
  · exact absurd (hempty ▸ hs : s ∈ (∅ : Set R)) (notMem_empty s)
  · exact (Set.eq_univ_iff_forall.mp huniv r)

/-! ### Transitive Projective Root "Ordering" (Lemma `thm:ordering:pdeltrans`) -/

/-- Helper: given a point `p` distinct from `q` and `w` on `OnePoint ℝ`, there exists an open
cyclic arc containing `p` whose opposite open arc contains both `q` and `w`. -/
private theorem exists_separating_cyclicArc {p q w : OnePoint ℝ}
    (hpq : p ≠ q) (hpw : p ≠ w) :
    ∃ a b : OnePoint ℝ, p ∈ cyclicArc a b ∧ q ∈ cyclicArc b a ∧ w ∈ cyclicArc b a := by
  by_cases hqw : q = w
  · subst hqw
    obtain ⟨a, ha⟩ := nonempty_cyclicArc hpq.symm
    obtain ⟨b, hb⟩ := nonempty_cyclicArc hpq
    have h1 : CyclicOrder3 q a p := ha
    have h2 : CyclicOrder3 q p b := hb.rotate_left
    have hp_ab : CyclicOrder3 a p b := (h1.trans h2).2
    have hq_ba : CyclicOrder3 b q a := by
      have h3 : CyclicOrder3 p b q := hb
      have h4 : CyclicOrder3 p q a := ha.rotate_left
      exact (h3.trans h4).2
    exact ⟨a, b, hp_ab, hq_ba, hq_ba⟩
  · rcases cyclicOrder3_or_swap_of_pairwise_ne hpq hpw hqw with h | h
    · obtain ⟨b, hb⟩ := nonempty_cyclicArc hpq
      obtain ⟨a, ha⟩ := nonempty_cyclicArc hpw.symm
      -- Cyclic order around the circle is `a → p → b → q → w → a`.
      have hwpb : CyclicOrder3 w p b := (h.rotate_left.insert_right hb).2
      have hp_ab : CyclicOrder3 a p b := (hwpb.insert_left ha).2
      have hbpw : CyclicOrder3 p b w := (h.insert_left hb).1
      have hq_ba : CyclicOrder3 b q a := by
        have hpqa : CyclicOrder3 p q a := (h.trans ha.rotate_left).1
        exact (hpqa.insert_left hb).2
      have hw_ba : CyclicOrder3 b w a := by
        have hpwa : CyclicOrder3 p w a := ha.rotate_left
        exact (hpwa.insert_left hbpw).2
      exact ⟨a, b, hp_ab, hq_ba, hw_ba⟩
    · obtain ⟨b, hb⟩ := nonempty_cyclicArc hpw
      obtain ⟨a, ha⟩ := nonempty_cyclicArc hpq.symm
      -- Cyclic order around the circle is `a → p → b → w → q → a`.
      have hqpb : CyclicOrder3 q p b := (h.rotate_left.insert_right hb).2
      have hp_ab : CyclicOrder3 a p b := (hqpb.insert_left ha).2
      have hbpq : CyclicOrder3 p b q := (h.insert_left hb).1
      have hw_ba : CyclicOrder3 b w a := by
        have hpwa : CyclicOrder3 p w a := (h.trans ha.rotate_left).1
        exact (hpwa.insert_left hb).2
      have hq_ba : CyclicOrder3 b q a := by
        have hpqa : CyclicOrder3 p q a := ha.rotate_left
        exact (hpqa.insert_left hbpq).2
      exact ⟨a, b, hp_ab, hq_ba, hw_ba⟩

/-- **Strengthened Lemma `thm:ordering:pdeltrans`** (Appendix A.3):
on a connected subset `R ⊆ ℝⁱ` (in fact any preconnected subset of a topological space), if
`θ₁, θ₂, θ₃, θ₄ : R → ℙ` are continuous, `[θ₁(s), θ₂(s), θ₃(s), θ₄(s)]` at `s ∈ R`, and
adjacent pairs are disjoint on `R` (`θ₁ ≠ θ₂`, `θ₂ ≠ θ₃`, `θ₃ ≠ θ₄`, `θ₄ ≠ θ₁`), then
`[θ₁(r), θ₂(r), θ₃(r), θ₄(r)]` holds for every `r ∈ R`. -/
theorem cyclicOrder4_on_of_sample {X : Type*} [TopologicalSpace X]
    {R : Set X} (hR : IsPreconnected R) {s : R}
    {θ₁ θ₂ θ₃ θ₄ : R → OnePoint ℝ}
    (h₁ : Continuous θ₁) (h₂ : Continuous θ₂) (h₃ : Continuous θ₃) (h₄ : Continuous θ₄)
    (hs : CyclicOrder4 (θ₁ s) (θ₂ s) (θ₃ s) (θ₄ s))
    (h12 : ∀ r : R, θ₁ r ≠ θ₂ r) (h23 : ∀ r : R, θ₂ r ≠ θ₃ r)
    (h34 : ∀ r : R, θ₃ r ≠ θ₄ r) (h41 : ∀ r : R, θ₄ r ≠ θ₁ r) :
    ∀ r : R, CyclicOrder4 (θ₁ r) (θ₂ r) (θ₃ r) (θ₄ r) := by
  let _ : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hR
  set Ω : Set R := {r | CyclicOrder4 (θ₁ r) (θ₂ r) (θ₃ r) (θ₄ r)}
  have hΩ_open : IsOpen Ω := by
    have hEq : Ω =
        {r | CyclicOrder3 (θ₁ r) (θ₂ r) (θ₃ r)} ∩
        ({r | CyclicOrder3 (θ₁ r) (θ₂ r) (θ₄ r)} ∩
        ({r | CyclicOrder3 (θ₁ r) (θ₃ r) (θ₄ r)} ∩
        {r | CyclicOrder3 (θ₂ r) (θ₃ r) (θ₄ r)})) := by
      ext r; simp [Ω, CyclicOrder4]
    rw [hEq]
    exact (isOpen_cyclicOrder3_set h₁ h₂ h₃).inter
      ((isOpen_cyclicOrder3_set h₁ h₂ h₄).inter
        ((isOpen_cyclicOrder3_set h₁ h₃ h₄).inter (isOpen_cyclicOrder3_set h₂ h₃ h₄)))
  -- Key step: no point in `closure Ω` can have `f₁ r₀ = f₃ r₀`.
  have hne_opp : ∀ {f₁ f₂ f₃ f₄ : R → OnePoint ℝ},
      Continuous f₁ → Continuous f₂ → Continuous f₃ → Continuous f₄ →
      (∀ r : R, f₁ r ≠ f₂ r) → (∀ r : R, f₃ r ≠ f₄ r) →
      ∀ r₀ ∈ closure {r : R | CyclicOrder4 (f₁ r) (f₂ r) (f₃ r) (f₄ r)},
      f₁ r₀ ≠ f₃ r₀ := by
    intro f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hf12 hf34 r₀ hr₀ heq
    obtain ⟨a, b, hp, hq, hw⟩ := exists_separating_cyclicArc (hf12 r₀) (heq ▸ hf34 r₀)
    let ω : Set R :=
      f₁ ⁻¹' cyclicArc a b ∩ f₃ ⁻¹' cyclicArc a b ∩
        f₂ ⁻¹' cyclicArc b a ∩ f₄ ⁻¹' cyclicArc b a
    have hω_open : IsOpen ω :=
      (((isOpen_cyclicArc a b).preimage hf₁).inter ((isOpen_cyclicArc a b).preimage hf₃)).inter
        ((isOpen_cyclicArc b a).preimage hf₂) |>.inter ((isOpen_cyclicArc b a).preimage hf₄)
    have hr₀_mem : r₀ ∈ ω := ⟨⟨⟨hp, show f₃ r₀ ∈ cyclicArc a b by rw [← heq]; exact hp⟩, hq⟩, hw⟩
    obtain ⟨r₁, hr₁ω, hr₁Ω⟩ := mem_closure_iff.mp hr₀ ω hω_open hr₀_mem
    obtain ⟨⟨⟨h1ab, h3ab⟩, h2ba⟩, h4ba⟩ := hr₁ω
    have h13_ne : f₁ r₁ ≠ f₃ r₁ := hr₁Ω.1.ne_outer
    rcases cyclicArc_subset_of_mem_cyclicArc h1ab h3ab h13_ne with hsub | hsub
    · exact disjoint_left.mp (disjoint_cyclicArc_swap a b) (hsub hr₁Ω.1) h2ba
    · exact disjoint_left.mp (disjoint_cyclicArc_swap a b) (hsub hr₁Ω.2.2.1.rotate) h4ba
  have hΩ_closed : IsClosed Ω := by
    rw [← closure_subset_iff_isClosed]
    intro r₀ hr₀
    have h13 : θ₁ r₀ ≠ θ₃ r₀ := hne_opp h₁ h₂ h₃ h₄ h12 h34 r₀ hr₀
    have h24 : θ₂ r₀ ≠ θ₄ r₀ := by
      have hsub : Ω ⊆ {r : R | CyclicOrder4 (θ₂ r) (θ₃ r) (θ₄ r) (θ₁ r)} :=
        fun _ hr ↦ hr.rotate
      exact hne_opp h₂ h₃ h₄ h₁ h23 h41 r₀ (closure_mono hsub hr₀)
    have hclTriple : ∀ {g₁ g₂ g₃ : R → OnePoint ℝ},
        Continuous g₁ → Continuous g₂ → Continuous g₃ →
        (∀ r ∈ Ω, CyclicOrder3 (g₁ r) (g₂ r) (g₃ r)) →
        g₁ r₀ ≠ g₂ r₀ → g₁ r₀ ≠ g₃ r₀ → g₂ r₀ ≠ g₃ r₀ →
        CyclicOrder3 (g₁ r₀) (g₂ r₀) (g₃ r₀) := by
      intro g₁ g₂ g₃ hg₁ hg₂ hg₃ hΩg hne12 hne13 hne23
      let F : R → OnePoint ℝ × OnePoint ℝ × OnePoint ℝ := fun r ↦ (g₁ r, g₂ r, g₃ r)
      have hF : Continuous F := hg₁.prodMk (hg₂.prodMk hg₃)
      have hmem : F r₀ ∈ closure cyclicTripleSet :=
        closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact hΩg r hr)
          (image_closure_subset_closure_image hF (mem_image_of_mem F hr₀))
      rw [closure_cyclicTripleSet] at hmem
      rcases hmem with hC | (h | h | h)
      · exact hC
      · exact absurd h hne12
      · exact absurd h hne13
      · exact absurd h hne23
    exact ⟨hclTriple h₁ h₂ h₃ (fun _ hr ↦ hr.1) (h12 r₀) h13 (h23 r₀),
      hclTriple h₁ h₂ h₄ (fun _ hr ↦ hr.2.1) (h12 r₀) (h41 r₀).symm h24,
      hclTriple h₁ h₃ h₄ (fun _ hr ↦ hr.2.2.1) h13 (h41 r₀).symm (h34 r₀),
      hclTriple h₂ h₃ h₄ (fun _ hr ↦ hr.2.2.2) (h23 r₀) h24 (h34 r₀)⟩
  have hΩ_univ : Ω = univ := by
    rcases isClopen_iff.mp ⟨hΩ_closed, hΩ_open⟩ with hempty | huniv
    · exact absurd (hempty ▸ hs : s ∈ (∅ : Set R)) (notMem_empty s)
    · exact huniv
  intro r
  exact Set.eq_univ_iff_forall.mp hΩ_univ r

/-- **Lemma 4.1 (`thm:ordering:pdeltrans`)** (Transitive Projective Root "Ordering",
Section 4, `main.tex:806-812`): on a connected set `R ⊆ ℝⁱ` containing `s`, if continuous
functions `θ₁, θ₂, θ₃, θ₄ : R → ℙ` satisfy `[θ₁(s), θ₂(s), θ₃(s), θ₄(s)]` and
`θ₁ ≠ θ₂`, `θ₂ ≠ θ₃`, `θ₃ ≠ θ₄`, `θ₄ ≠ θ₁` on `R`, then `θ₁ ≠ θ₃` on `R`. -/
theorem ne_of_cyclicOrder4_sample {i : ℕ} {R : Set (Fin i → ℝ)}
    (hR : IsConnected R) {s : R} {θ₁ θ₂ θ₃ θ₄ : R → OnePoint ℝ}
    (h₁ : Continuous θ₁) (h₂ : Continuous θ₂) (h₃ : Continuous θ₃) (h₄ : Continuous θ₄)
    (hs : CyclicOrder4 (θ₁ s) (θ₂ s) (θ₃ s) (θ₄ s))
    (h12 : ∀ r : R, θ₁ r ≠ θ₂ r) (h23 : ∀ r : R, θ₂ r ≠ θ₃ r)
    (h34 : ∀ r : R, θ₃ r ≠ θ₄ r) (h41 : ∀ r : R, θ₄ r ≠ θ₁ r) :
    ∀ r : R, θ₁ r ≠ θ₃ r :=
  fun r ↦ (cyclicOrder4_on_of_sample hR.isPreconnected h₁ h₂ h₃ h₄ hs h12 h23 h34 h41 r).1.ne_outer

end Papers.arxiv_2508_00512
