module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Near-Feasible Solutions to
   Complex Stable Matching Problems", arXiv:2502.02503, https://arxiv.org/abs/2502.02503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2502_02503.Polyhedra
public import Papers.arxiv_2502_02503.Scarf

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Near-Feasible College Admission with Common Quotas

Formalization of Section 2.2 (`main.tex:231-271`) and Section 4 (`main.tex:471-585`) of
Gergely Csáji, *Near-Feasible Solutions to Complex Stable Matching Problems* (`arXiv:2502.02503`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `CACQInstance`: an instance of College Admission with Common Quotas (`CA-CQ`) with acceptable
  student-college pairs `edges`, college sets `sets`, common quotas `cap`, student weak
  preferences `studentPref`, and master weak preferences `masterPref`.
- `CACQInstance.IsFractionalMatching`, `CACQInstance.IsIntegralMatching`,
  `CACQInstance.IsBlockedBy`, `CACQInstance.IsStable`: matchings, blocking edges (Definition 3),
  and stability (Definition 4).
- `CACQInstance.literalAlg2Polytope`: literal polytope of Algorithm 2 (`main.tex:538`).
- `CACQInstance.cacqPolytope`, `CACQAlgState`, `CACQInstance.CACQAlgStep`,
  `CACQInstance.CACQAlgTrace`: repaired Algorithm 2 retaining `Q_{C_j} x = q(C_j)` for remaining
  `x*`-tight rows `C_j`.

## Main results

- `CACQInstance.isStable_of_refinement`: tie-breaking preserves stability (`main.tex:476`).
- `CACQInstance.exists_scarf_dominating_extremePoint`: Scarf formulation (`main.tex:480-488`).
- `CACQInstance.rounding_stable`: **Lemma 3** (`lemma:cacq-1`, `main.tex:493-514`).
- `cacq_literal_alg2_counterexample`: concrete 18-student, 18-college (`ℓ = 4`, `2ℓ - 1 = 7`)
  counterexample showing that literal Algorithm 2 (`main.tex:538`), which omits equality
  constraints for remaining `x*`-tight college-set rows `C_j`, admits an integral extreme point
  `z* = 0` whose modified quota violates `|q'(C_big) - q(C_big)| = 9 > 7`.
- `cacq_near_feasible_stable_matching`: **Theorem 3** (`main.tex:548-582`) via repaired
  Algorithm 2, terminating in at most `Fintype.card J` iterations (and `≤ ℓ * Fintype.card C`
  when every set is nonempty, via `cacq_card_sets_le`).
- `cacq_nonvacuity`: joint intended-domain non-vacuity witness.
-/

public section

namespace Papers.arxiv_2502_02503

open Finset Matrix Set

/-! ## CA-CQ Model (Definitions 3 and 4) -/

/-- An instance of **College Admission with Common Quotas (`CA-CQ`)** (`main.tex:235-267`):
students `S`, colleges `C`, acceptable student-college pairs `edges`, common-quota sets `sets`
indexed by `J` with integer capacities `cap`, weak student preferences `studentPref`, and weak
master preference lists `masterPref`. Individual college quotas `{c}` may be included as singleton
sets in `sets` (`main.tex:247`). -/
@[ext]
structure CACQInstance (S C J : Type*) where
  /-- Acceptable student-college pairs `ℰ ⊆ S × C`. -/
  edges : Finset (S × C)
  /-- College sets `C_j ⊆ C` with common quotas. -/
  sets : J → Finset C
  /-- Common quotas `q(C_j) ∈ ℤ₊`. -/
  cap : J → ℕ
  /-- Student weak preference orders `≽_s` over colleges. -/
  studentPref : S → WeakPref C
  /-- Master weak preference lists `≽_{C_j}` over students. -/
  masterPref : J → WeakPref S

namespace CACQInstance

variable {S C J : Type*}

/-- Replace the common quota vector `q` of `I` with `q'`. -/
@[expose]
def withCap (I : CACQInstance S C J) (q' : J → ℕ) : CACQInstance S C J where
  edges := I.edges
  sets := I.sets
  cap := q'
  studentPref := I.studentPref
  masterPref := I.masterPref

/-- Replace the student and master preference profiles of `I`. -/
@[expose]
def withPref (I : CACQInstance S C J) (sp : S → WeakPref C) (mp : J → WeakPref S) :
    CACQInstance S C J where
  edges := I.edges
  sets := I.sets
  cap := I.cap
  studentPref := sp
  masterPref := mp

/-- Total load `|M(s)| = ∑_{(s, c) ∈ ℰ} M(s, c)` of student `s`. -/
noncomputable def studentLoad (I : CACQInstance S C J) (M : I.edges → ℝ) (s : S) : ℝ := by
  classical
  exact ∑ e : I.edges, if e.1.1 = s then M e else 0

/-- Total load `∑_{c ∈ C_j} |M(c)| = ∑_{(s, c) ∈ ℰ, c ∈ C_j} M(s, c)` of set `C_j`. -/
noncomputable def setLoad (I : CACQInstance S C J) (M : I.edges → ℝ) (j : J) : ℝ := by
  classical
  exact ∑ e : I.edges, if e.1.2 ∈ I.sets j then M e else 0

/-- Number of common-quota sets `C_j` containing college `c` (`main.tex:478`). -/
noncomputable def collegeDegree [Fintype J] (I : CACQInstance S C J) (c : C) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : J => c ∈ I.sets j).card

theorem collegeDegree_eq [Fintype J] [DecidableEq C] (I : CACQInstance S C J) (c : C) :
    I.collegeDegree c = (Finset.univ.filter fun j : J => c ∈ I.sets j).card := by
  classical
  unfold collegeDegree
  congr 1; ext j; simp

/-- Number of fractional edges (`0 < z e < 1`) incident to common-quota set `C_j`. -/
noncomputable def setFracCard (I : CACQInstance S C J) (z : I.edges → ℝ) (j : J) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ 0 < z e ∧ z e < 1).card

theorem setFracCard_eq (I : CACQInstance S C J) (z : I.edges → ℝ) (j : J)
    [DecidablePred fun e : I.edges => e.1.2 ∈ I.sets j ∧ 0 < z e ∧ z e < 1] :
    I.setFracCard z j =
      (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ 0 < z e ∧ z e < 1).card := by
  classical
  unfold setFracCard
  congr 1; ext e; simp

/-- A fractional matching satisfies `M ∈ [0, 1]^ℰ`, `|M(s)| ≤ 1`, and `∑_{c ∈ C_j} |M(c)| ≤ q(C_j)`
(`main.tex:239-245`). -/
def IsFractionalMatching (I : CACQInstance S C J) (M : I.edges → ℝ) : Prop :=
  (∀ e, 0 ≤ M e ∧ M e ≤ 1) ∧ (∀ s, I.studentLoad M s ≤ 1) ∧ (∀ j, I.setLoad M j ≤ I.cap j)

/-- An integral matching is a `{0, 1}`-valued fractional matching. -/
def IsIntegralMatching (I : CACQInstance S C J) (M : I.edges → ℝ) : Prop :=
  I.IsFractionalMatching M ∧ ∀ e, M e = 0 ∨ M e = 1

/-- **Definition 3 (`main.tex:251-258`)**: an acceptable pair `e = (s, c)` blocks `M` if
(1) `s` is unsaturated (`|M(s)| < 1`) or matched with positive weight to a strictly worse college,
and (2) every set `C_j` containing `c` is either below its quota or admits a student `s'` with
positive weight such that `s ≻_{C_j} s'`. -/
def IsBlockedBy (I : CACQInstance S C J) (M : I.edges → ℝ) (e : I.edges) : Prop :=
  (I.studentLoad M e.1.1 < 1 ∨
    ∃ e' : I.edges, e'.1.1 = e.1.1 ∧ 0 < M e' ∧ (I.studentPref e.1.1).gt e.1.2 e'.1.2) ∧
  (∀ j : J, e.1.2 ∈ I.sets j →
    I.setLoad M j < I.cap j ∨
    ∃ e' : I.edges, e'.1.2 ∈ I.sets j ∧ 0 < M e' ∧ (I.masterPref j).gt e.1.1 e'.1.1)

/-- **Definition 4 (`main.tex:262-264`)**: `M` is stable if no acceptable edge blocks it. -/
def IsStable (I : CACQInstance S C J) (M : I.edges → ℝ) : Prop :=
  ∀ e : I.edges, ¬ I.IsBlockedBy M e

/-- Stability under strict tie-broken preferences implies stability under the original weak
preferences (`main.tex:476`). -/
theorem isStable_of_refinement (I : CACQInstance S C J)
    (sp : S → WeakPref C) (mp : J → WeakPref S)
    (hrefS : ∀ s c₁ c₂, (I.studentPref s).gt c₁ c₂ → (sp s).gt c₁ c₂)
    (hrefM : ∀ j s₁ s₂, (I.masterPref j).gt s₁ s₂ → (mp j).gt s₁ s₂)
    {M : I.edges → ℝ} (hstab : (I.withPref sp mp).IsStable M) : I.IsStable M := by
  intro e ⟨hS, hJ⟩
  refine hstab e ⟨?_, fun j hj => ?_⟩
  · rcases hS with hlt | ⟨e', he's, hMe', hgt⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨e', he's, hMe', hrefS e.1.1 e.1.2 e'.1.2 hgt⟩
  · rcases hJ j hj with hlt | ⟨e', he'c, hMe', hgt⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨e', he'c, hMe', hrefM j e.1.1 e'.1.1 hgt⟩

/-! ### Scarf Matrix Formulation (`main.tex:480-488`) and Lemma 3 (`lemma:cacq-1`) -/

/-- The Scarf constraint matrix `Q` for `CA-CQ` (`main.tex:482`): rows indexed by `S ⊕ J`
(students and college sets), columns indexed by `I.edges`. -/
noncomputable def scarfMatrix (I : CACQInstance S C J) : Matrix (S ⊕ J) I.edges ℝ := by
  classical
  exact Matrix.of fun r e =>
    match r with
    | Sum.inl s => if e.1.1 = s then 1 else 0
    | Sum.inr j => if e.1.2 ∈ I.sets j then 1 else 0

/-- The Scarf RHS vector `d` equal to `1` on student rows and `q(C_j)` on set rows
(`main.tex:486`). -/
def scarfRHS (I : CACQInstance S C J) : S ⊕ J → ℝ
  | Sum.inl _ => 1
  | Sum.inr j => (I.cap j : ℝ)

/-- Lexicographic preference order of college-set row `C_j` over edges (`main.tex:484`), given a
strict master preference list `masterPref j`: `(s₁, c₁) ≽ (s₂, c₂)` iff `s₁ ≻_{C_j} s₂` or
(`s₁ = s₂` and `c₁ ≽_{s₁} c₂`). -/
def setRowPref (I : CACQInstance S C J) (j : J) (hstrictM : (I.masterPref j).IsStrict) :
    WeakPref I.edges where
  ge e₁ e₂ :=
    (I.masterPref j).gt e₁.1.1 e₂.1.1 ∨
      (e₁.1.1 = e₂.1.1 ∧ (I.studentPref e₁.1.1).ge e₁.1.2 e₂.1.2)
  refl e := Or.inr ⟨rfl, (I.studentPref e.1.1).refl e.1.2⟩
  trans := fun {a b c} hab hbc => by
    rcases hab with h1 | ⟨hs1, hc1⟩
    · rcases hbc with h2 | ⟨hs2, _⟩
      · exact Or.inl ((I.masterPref j).gt_trans h1 h2)
      · exact Or.inl (hs2 ▸ h1)
    · rcases hbc with h2 | ⟨hs2, hc2⟩
      · exact Or.inl (hs1.symm ▸ h2)
      · refine Or.inr ⟨hs1.trans hs2, ?_⟩
        rw [hs1]
        exact (I.studentPref b.1.1).trans (hs1 ▸ hc1) hc2
  total a b := by
    by_cases hs : a.1.1 = b.1.1
    · rcases (I.studentPref a.1.1).total a.1.2 b.1.2 with h | h
      · exact Or.inl (Or.inr ⟨hs, h⟩)
      · exact Or.inr (Or.inr ⟨hs.symm, hs ▸ h⟩)
    · rcases (I.masterPref j).total a.1.1 b.1.1 with h | h
      · exact Or.inl (Or.inl (((WeakPref.IsStrict.gt_iff_ge_and_ne hstrictM).2 ⟨h, hs⟩)))
      · exact Or.inr (Or.inl (((WeakPref.IsStrict.gt_iff_ge_and_ne hstrictM).2
          ⟨h, Ne.symm hs⟩)))

/-- Scarf row preference profile (`main.tex:484`) for strict master lists. -/
def scarfPref (I : CACQInstance S C J) (hstrictM : ∀ j, (I.masterPref j).IsStrict) :
    S ⊕ J → WeakPref I.edges
  | Sum.inl s => (I.studentPref s).comap fun e => e.1.2
  | Sum.inr j => I.setRowPref j (hstrictM j)

theorem scarfMatrix_mulVec_inl (I : CACQInstance S C J) (x : I.edges → ℝ) (s : S) :
    (I.scarfMatrix *ᵥ x) (Sum.inl s) = I.studentLoad x s := by
  classical
  simp only [scarfMatrix, studentLoad, mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem scarfMatrix_mulVec_inr (I : CACQInstance S C J) (x : I.edges → ℝ) (j : J) :
    (I.scarfMatrix *ᵥ x) (Sum.inr j) = I.setLoad x j := by
  classical
  simp only [scarfMatrix, setLoad, mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem mem_nonnegPolyhedron_scarf_iff (I : CACQInstance S C J) (x : I.edges → ℝ) :
    x ∈ nonnegPolyhedron I.scarfMatrix I.scarfRHS ↔ I.IsFractionalMatching x := by
  classical
  rw [mem_nonnegPolyhedron_iff]
  constructor
  · rintro ⟨hQx, hx0⟩
    have hS : ∀ s, I.studentLoad x s ≤ 1 := fun s => by
      simpa only [scarfMatrix_mulVec_inl, scarfRHS] using hQx (Sum.inl s)
    have hJ : ∀ j, I.setLoad x j ≤ I.cap j := fun j => by
      simpa only [scarfMatrix_mulVec_inr, scarfRHS] using hQx (Sum.inr j)
    refine ⟨fun e => ⟨hx0 e, ?_⟩, hS, hJ⟩
    have hle : x e ≤ I.studentLoad x e.1.1 := by
      rw [studentLoad]
      have hsingle := Finset.single_le_sum (f := fun e' : I.edges =>
        if e'.1.1 = e.1.1 then x e' else 0)
        (fun e' _ => by split_ifs <;> [exact hx0 e'; exact le_rfl]) (Finset.mem_univ e)
      simpa using hsingle
    exact hle.trans (hS e.1.1)
  · rintro ⟨hx01, hS, hJ⟩
    refine ⟨fun r => ?_, fun e => (hx01 e).1⟩
    cases r with
    | inl s => simpa only [scarfMatrix_mulVec_inl, scarfRHS] using hS s
    | inr j => simpa only [scarfMatrix_mulVec_inr, scarfRHS] using hJ j

/-- Every strict-preference `CACQInstance` admits a Scarf-dominating extreme point `x*`
(`main.tex:486`). -/
theorem exists_scarf_dominating_extremePoint [Finite S] [Finite J] (I : CACQInstance S C J)
    (hstrictS : ∀ s, (I.studentPref s).IsStrict) (hstrictM : ∀ j, (I.masterPref j).IsStrict) :
    ∃ x ∈ (nonnegPolyhedron I.scarfMatrix I.scarfRHS).extremePoints ℝ,
      IsScarfDominating I.scarfMatrix I.scarfRHS (I.scarfPref hstrictM) x := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite J
  refine scarf_lemma I.scarfMatrix I.scarfRHS (I.scarfPref hstrictM) ?_ ?_ ?_ ?_
  · intro r e
    cases r with
    | inl s => simp only [scarfMatrix, Matrix.of_apply]; split_ifs <;> norm_num
    | inr j => simp only [scarfMatrix, Matrix.of_apply]; split_ifs <;> norm_num
  · intro e
    exact ⟨Sum.inl e.1.1, by simp [scarfMatrix]⟩
  · intro r
    cases r with
    | inl _ => exact zero_le_one
    | inr j => exact Nat.cast_nonneg _
  · intro r e₁ e₂ h1 h2 hge1 hge2
    cases r with
    | inl s =>
      have hs1 : e₁.1.1 = s := by by_contra h; simp [scarfMatrix, h] at h1
      have hs2 : e₂.1.1 = s := by by_contra h; simp [scarfMatrix, h] at h2
      simp only [scarfPref] at hge1 hge2
      have hc : e₁.1.2 = e₂.1.2 :=
        (WeakPref.isStrict_iff _).1 (hstrictS s) _ _
          ((WeakPref.comap_ge (I.studentPref s) (fun e : I.edges => e.1.2) e₁ e₂).1 hge1)
          ((WeakPref.comap_ge (I.studentPref s) (fun e : I.edges => e.1.2) e₂ e₁).1 hge2)
      exact Subtype.ext (Prod.ext (hs1.trans hs2.symm) hc)
    | inr j =>
      simp only [scarfPref, setRowPref] at hge1 hge2
      rcases hge1 with hgt1 | ⟨hs1, hc1⟩
      · rcases hge2 with hgt2 | ⟨hs2, _⟩
        · exact absurd hgt2 ((I.masterPref j).gt_asymm hgt1)
        · exact absurd (hs2 ▸ hgt1) ((I.masterPref j).gt_irrefl _)
      · rcases hge2 with hgt2 | ⟨_, hc2⟩
        · exact absurd (hs1 ▸ hgt2) ((I.masterPref j).gt_irrefl _)
        · have hc : e₁.1.2 = e₂.1.2 := by
            have hc2' : (I.studentPref e₁.1.1).ge e₂.1.2 e₁.1.2 := hs1 ▸ hc2
            exact (WeakPref.isStrict_iff _).1 (hstrictS e₁.1.1) _ _ hc1 hc2'
          exact Subtype.ext (Prod.ext hs1 hc)

/-- Modified common quotas `q'` from **Lemma 3** (`lemma:cacq-1`, `main.tex:501-503`). -/
noncomputable def roundedCap (I : CACQInstance S C J) (x y : I.edges → ℝ) (j : J) : ℕ := by
  classical
  exact if I.setLoad x j = I.cap j then
    (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1).card
  else
    max (I.cap j) (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1).card

theorem setLoad_eq_card_of_zero_one (I : CACQInstance S C J) {y : I.edges → ℝ}
    (hy01 : ∀ e, y e = 0 ∨ y e = 1) (j : J)
    [DecidablePred fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1] :
    I.setLoad y j =
      ((Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1).card : ℝ) := by
  classical
  rw [setLoad, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases hy01 e with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Lemma 3 (`lemma:cacq-1`, `main.tex:493-514`)**:
Let `x*` be a Scarf-dominating solution on `{Q x ≤ d, x ≥ 0}` and `y : I.edges → ℝ` be a
`{0, 1}`-valued vector such that (1) `x* e = 0 → y e = 0`, and (2) for every student `s`,
`Q_s y = 1` if `Q_s x* = 1`, and `Q_s y ≤ 1` otherwise. Then `y` is a feasible and stable integral
matching with respect to `q' = I.roundedCap x* y`. -/
theorem rounding_stable (I : CACQInstance S C J)
    (hstrictM : ∀ j, (I.masterPref j).IsStrict) {x y : I.edges → ℝ}
    (hx : x ∈ nonnegPolyhedron I.scarfMatrix I.scarfRHS)
    (hdom : IsScarfDominating I.scarfMatrix I.scarfRHS (I.scarfPref hstrictM) x)
    (hy01 : ∀ e, y e = 0 ∨ y e = 1)
    (hy0 : ∀ e, x e = 0 → y e = 0)
    (hyS_eq : ∀ s, I.studentLoad x s = 1 → I.studentLoad y s = 1)
    (hyS_le : ∀ s, I.studentLoad y s ≤ 1) :
    let q' := I.roundedCap x y
    (I.withCap q').IsIntegralMatching y ∧ (I.withCap q').IsStable y := by
  classical
  intro q'
  have hload_card (j : J) : I.setLoad y j =
      ((Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1).card : ℝ) :=
    I.setLoad_eq_card_of_zero_one hy01 j
  have hfeas : (I.withCap q').IsIntegralMatching y := by
    refine ⟨⟨fun e => ?_, hyS_le, fun j => ?_⟩, hy01⟩
    · rcases hy01 e with h0 | h1
      · simp [h0]
      · simp [h1]
    · change I.setLoad y j ≤ (q' j : ℝ)
      rw [hload_card j]
      dsimp only [q', roundedCap]
      split_ifs
      · exact le_rfl
      · exact_mod_cast le_max_right (I.cap j) _
  refine ⟨hfeas, fun e ⟨hSblock, hJblock⟩ => ?_⟩
  let e₀ : I.edges := e
  obtain ⟨r, hQpos, htight, hpref⟩ := (isScarfDominating_iff _ _ _ _).1 hdom e₀
  cases r with
  | inl s =>
    have hes : e₀.1.1 = s := by
      by_contra h
      have h0 : I.scarfMatrix (Sum.inl s) e₀ = 0 := by simp [scarfMatrix, h]
      linarith
    rw [scarfMatrix_mulVec_inl, scarfRHS] at htight
    have hyS : I.studentLoad y s = 1 := hyS_eq s htight
    rcases hSblock with hunsat | ⟨e', he's, hye', hgt⟩
    · change I.studentLoad y e₀.1.1 < 1 at hunsat
      rw [hes] at hunsat
      linarith
    · let e₁ : I.edges := e'
      have hxe'_pos : 0 < x e₁ := by
        have h0 : 0 ≤ x e₁ := (mem_nonnegPolyhedron_iff.1 hx).2 e₁
        refine lt_of_le_of_ne h0 fun h => ?_
        linarith [hy0 e₁ h.symm]
      have hpos : 0 < I.scarfMatrix (Sum.inl s) e₁ * x e₁ := by
        have h1 : I.scarfMatrix (Sum.inl s) e₁ = 1 := by
          simp [scarfMatrix, show e₁.1.1 = s from he's.trans hes]
        rw [h1, one_mul]; exact hxe'_pos
      have hge := (WeakPref.comap_ge _ _ _ _).1 (hpref e₁ hpos)
      rw [← hes] at hge
      exact ((I.studentPref e₀.1.1).gt_iff _ _).1 hgt |>.2 hge
  | inr j =>
    have hec : e₀.1.2 ∈ I.sets j := by
      by_contra h
      have h0 : I.scarfMatrix (Sum.inr j) e₀ = 0 := by simp [scarfMatrix, h]
      linarith
    rw [scarfMatrix_mulVec_inr, scarfRHS] at htight
    have hq'j : (q' j : ℝ) = I.setLoad y j := by
      dsimp only [q', roundedCap]
      rw [ite_eq_left_iff.2 (fun h => absurd htight h), hload_card j]
    rcases hJblock j hec with hunsat | ⟨e', he'c, hye', hgt⟩
    · change I.setLoad y j < (q' j : ℝ) at hunsat
      linarith
    · let e₁ : I.edges := e'
      have hxe'_pos : 0 < x e₁ := by
        have h0 : 0 ≤ x e₁ := (mem_nonnegPolyhedron_iff.1 hx).2 e₁
        refine lt_of_le_of_ne h0 fun h => ?_
        linarith [hy0 e₁ h.symm]
      have hpos : 0 < I.scarfMatrix (Sum.inr j) e₁ * x e₁ := by
        have h1 : I.scarfMatrix (Sum.inr j) e₁ = 1 := by
          simp [scarfMatrix, show e₁.1.2 ∈ I.sets j from he'c]
        rw [h1, one_mul]; exact hxe'_pos
      have hge := hpref e₁ hpos
      simp only [scarfPref, setRowPref] at hge
      rcases hge with hgt' | ⟨hsEq, _⟩
      · exact (I.masterPref j).gt_asymm hgt hgt'
      · exact (I.masterPref j).gt_irrefl e₀.1.1 (hsEq ▸ hgt)

/-! ### Literal Algorithm 2 Polytope and Counterexample (`main.tex:538`) -/

/-- The **literal** polytope specified in Algorithm 2 (`main.tex:538`): retains the remaining
inequalities `Q_{C_j} x ≤ q(C_j)` (`j ∈ R`), student inequalities `Q_s x ≤ 1`, integral-coordinate
equalities `x[e] = z₀[e]`, and `x*`-tight student equalities `Q_s x = 1`, but omits equality
constraints `Q_{C_j} x = q(C_j)` for remaining `x*`-tight college-set rows `C_j`. -/
def literalAlg2Polytope (I : CACQInstance S C J) (xstar : I.edges → ℝ) (R : Finset J)
    (z₀ : I.edges → ℝ) : Set (I.edges → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
    (∀ s : S, I.studentLoad x s ≤ 1) ∧
    (∀ s : S, I.studentLoad xstar s = 1 → I.studentLoad x s = 1) ∧
    (∀ j ∈ R, I.setLoad x j ≤ I.cap j) ∧
    (∀ e, z₀ e = 0 → x e = 0) ∧ (∀ e, z₀ e = 1 → x e = 1)}

/-- **Case-1 source discrepancy witness (`main.tex:538`)**:
Construct an 18-student, 18-college `CA-CQ` instance (`S = C = Fin 6 × Fin 3`) with `ℓ = 4`
(every college belongs to 4 sets: its singleton `{c}`, two cyclic 2-sets in its 3-block, and the
global set `C_big = Finset.univ` with `q(C_big) = 9`), strict consistent preferences, and a
Scarf-dominating extreme point `x* ≡ 1/2`. Deleting a single non-tight singleton row `j₀`
(which has `1 ≤ 2ℓ - 1 = 7` fractional edges) leaves `z* = 0` as an integral extreme point of
`I.literalAlg2Polytope x* (Finset.univ.erase j₀) x*`, yielding `q'(C_big) = 0` and
`|q'(C_big) - q(C_big)| = 9 > 7 = 2ℓ - 1`. -/
theorem cacq_literal_alg2_counterexample :
    ∃ (I : CACQInstance (Fin 6 × Fin 3) (Fin 6 × Fin 3)
        ((Fin 6 × Fin 3) ⊕ (Fin 6 × Fin 3) ⊕ Unit))
      (hstrictM : ∀ j, (I.masterPref j).IsStrict)
      (xstar : I.edges → ℝ)
      (jDel jBig : (Fin 6 × Fin 3) ⊕ (Fin 6 × Fin 3) ⊕ Unit),
      -- Every student has strict preferences, every college has a singleton set (`main.tex:247`)
      -- and belongs to at most `ℓ = 4` sets.
      (∀ s, (I.studentPref s).IsStrict) ∧
      (∀ c, ∃ j, I.sets j = {c}) ∧
      (∀ c, I.collegeDegree c ≤ 4) ∧
      -- `x*` is a Scarf-dominating extreme point of the Scarf polyhedron.
      xstar ∈ (nonnegPolyhedron I.scarfMatrix I.scarfRHS).extremePoints ℝ ∧
      IsScarfDominating I.scarfMatrix I.scarfRHS (I.scarfPref hstrictM) xstar ∧
      -- `jDel` is non-tight at `x*` with `≤ 2 * 4 - 1 = 7` fractional incident edges.
      I.setLoad xstar jDel < I.cap jDel ∧
      I.setFracCard xstar jDel ≤ 7 ∧
      -- `z* = 0` is an integral extreme point of the literal Alg. 2 polytope after deleting `jDel`.
      (0 : I.edges → ℝ) ∈
        (I.literalAlg2Polytope xstar (Finset.univ.erase jDel) xstar).extremePoints ℝ ∧
      -- Yet Lemma 3's modified quota at `jBig` violates `|q'(jBig) - q(jBig)| ≤ 2 * 4 - 1 = 7`.
      7 < |(I.roundedCap xstar 0 jBig : ℤ) - (I.cap jBig : ℤ)| := by
  classical
  let P := Fin 6 × Fin 3
  let J := P ⊕ P ⊕ Unit
  let lexVal : P → ℕ := fun p => p.1.val * 3 + p.2.val
  have hlex_inj : Function.Injective lexVal := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have ha : a₁.val = a₂.val := by dsimp [lexVal] at h; omega
    have hb : b₁.val = b₂.val := by dsimp [lexVal] at h; omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  -- Cyclic rank within a 3-block for pair `P_{k, r} = {(k, r), (k, r + 1)}`: puts `(k, r)` first,
  -- `(k, r + 1)` second, and orders all other elements by `lexVal`.
  let pairRank : P → P → ℕ := fun p s =>
    if s = p then 0
    else if s = (p.1, p.2 + 1) then 1
    else lexVal s + 2
  have hpair_inj (p : P) : Function.Injective (pairRank p) := by
    intro s₁ s₂ h
    dsimp [pairRank] at h
    by_cases h1 : s₁ = p <;> by_cases h2 : s₂ = p
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at h; split_ifs at h
    · simp only [h1, h2, ↓reduceIte] at h; split_ifs at h
    · simp only [h1, h2, ↓reduceIte] at h
      by_cases h3 : s₁ = (p.1, p.2 + 1) <;> by_cases h4 : s₂ = (p.1, p.2 + 1)
      · exact h3.trans h4.symm
      · simp only [h3, h4, ↓reduceIte] at h; omega
      · simp only [h3, h4, ↓reduceIte] at h; omega
      · simp only [h3, h4, ↓reduceIte] at h; exact hlex_inj (by omega)
  let prefOfRank (rk : P → ℕ) : WeakPref P :=
    { ge := fun a b => rk a ≤ rk b
      refl := fun _ => le_rfl
      trans := fun {_ _ _} => le_trans
      total := fun _ _ => le_total _ _ }
  have hstrict_rank {rk : P → ℕ} (hinj : Function.Injective rk) : (prefOfRank rk).IsStrict := by
    rw [WeakPref.isStrict_iff]
    intro a b h1 h2
    exact hinj (le_antisymm h1 h2)
  let I : CACQInstance P P J :=
    { edges := Finset.univ.image fun p : P => (p, p)
      sets
        | Sum.inl p => {p}
        | Sum.inr (Sum.inl p) => {p, (p.1, p.2 + 1)}
        | Sum.inr (Sum.inr ()) => Finset.univ
      cap
        | Sum.inl _ => 1
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr ()) => 9
      studentPref := fun _ => prefOfRank lexVal
      masterPref
        | Sum.inl _ => prefOfRank lexVal
        | Sum.inr (Sum.inl p) => prefOfRank (pairRank p)
        | Sum.inr (Sum.inr ()) => prefOfRank lexVal }
  have hstrictS : ∀ s, (I.studentPref s).IsStrict := fun _ => hstrict_rank hlex_inj
  have hstrictM : ∀ j, (I.masterPref j).IsStrict := by
    rintro (p | p | ⟨⟩)
    · exact hstrict_rank hlex_inj
    · exact hstrict_rank (hpair_inj p)
    · exact hstrict_rank hlex_inj
  -- Helper bijection between `P` and `I.edges`: every edge is `(p, p)`.
  let mkE : P → I.edges := fun p => ⟨(p, p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
  have hmkE_bij : Function.Bijective mkE := by
    refine ⟨fun a b h => congrArg (fun e : I.edges => e.1.1) h, fun ⟨e, he⟩ => ?_⟩
    rcases Finset.mem_image.1 he with ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩
  have hsum_edges (f : I.edges → ℝ) : ∑ e : I.edges, f e = ∑ p : P, f (mkE p) :=
    (Fintype.sum_bijective mkE hmkE_bij _ _ fun _ => rfl).symm
  have hne_succ (p : P) : (p.1, p.2 + 1) ≠ p := by
    intro heq
    have h2 : (p.2 + 1 : Fin 3).val = p.2.val := congrArg (fun q : P => q.2.val) heq
    rcases p with ⟨_, b⟩; fin_cases b <;> simp at h2
  have hprev_succ (p : P) : (p.1, (p.2 - 1) + 1) = p := by
    rcases p with ⟨a, b⟩; ext <;> simp
  -- Explicit formulas for `studentLoad` and `setLoad`.
  have hSload (x : I.edges → ℝ) (p : P) : I.studentLoad x p = x (mkE p) := by
    rw [studentLoad, hsum_edges, Finset.sum_eq_single p]
    · simp [mkE]
    · intro q _ hne; simp [mkE, hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hJload_inl (x : I.edges → ℝ) (p : P) : I.setLoad x (Sum.inl p) = x (mkE p) := by
    rw [setLoad, hsum_edges, Finset.sum_eq_single p]
    · simp [mkE, I]
    · intro q _ hne; simp [mkE, I, hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hJload_pair (x : I.edges → ℝ) (p : P) :
      I.setLoad x (Sum.inr (Sum.inl p)) = x (mkE p) + x (mkE (p.1, p.2 + 1)) := by
    rw [setLoad, hsum_edges]
    have hsub : ({p, (p.1, p.2 + 1)} : Finset P) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (hne_succ p).symm]
      simp [mkE, I]
    · intro q _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [mkE, I, hnot.1, hnot.2]
  have hJload_big (x : I.edges → ℝ) :
      I.setLoad x (Sum.inr (Sum.inr ())) = ∑ p : P, x (mkE p) := by
    rw [setLoad, hsum_edges]
    simp [mkE, I]
  -- Define `x* ≡ 1/2`.
  let xstar : I.edges → ℝ := fun _ => (1 / 2 : ℝ)
  have hcardP : Fintype.card P = 18 := by decide
  have hxBig : I.setLoad xstar (Sum.inr (Sum.inr ())) = 9 := by
    rw [hJload_big]
    simp only [xstar, Finset.sum_const, Finset.card_univ, hcardP, nsmul_eq_mul]
    norm_num
  have hxMem : xstar ∈ nonnegPolyhedron I.scarfMatrix I.scarfRHS := by
    rw [I.mem_nonnegPolyhedron_scarf_iff]
    refine ⟨fun _ => by dsimp [xstar]; constructor <;> norm_num, fun p => ?_, fun j => ?_⟩
    · rw [hSload]; dsimp [xstar]; norm_num
    · rcases j with p | p | ⟨⟩
      · rw [hJload_inl]; dsimp [xstar, I]; norm_num
      · rw [hJload_pair]; dsimp [xstar, I]; norm_num
      · rw [hxBig]; dsimp [I]; norm_num
  -- `x*` is an extreme point of `nonnegPolyhedron`: the 18 tight pair rows uniquely determine `x*`.
  have hxExt : xstar ∈ (nonnegPolyhedron I.scarfMatrix I.scarfRHS).extremePoints ℝ := by
    refine ⟨hxMem, fun y hy z hz hseg => ?_⟩
    have hyF := (I.mem_nonnegPolyhedron_scarf_iff y).1 hy
    have hzF := (I.mem_nonnegPolyhedron_scarf_iff z).1 hz
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hcomb_pt (p : P) : a * y (mkE p) + b * z (mkE p) = 1 / 2 := by
      have h := congrFun hcomb (mkE p)
      simpa [xstar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have hy_pair (p : P) : y (mkE p) + y (mkE (p.1, p.2 + 1)) = 1 := by
      have hy_le : y (mkE p) + y (mkE (p.1, p.2 + 1)) ≤ 1 := by
        simpa [hJload_pair, I] using hyF.2.2 (Sum.inr (Sum.inl p))
      have hz_le : z (mkE p) + z (mkE (p.1, p.2 + 1)) ≤ 1 := by
        simpa [hJload_pair, I] using hzF.2.2 (Sum.inr (Sum.inl p))
      have hsum : a * (y (mkE p) + y (mkE (p.1, p.2 + 1))) +
          b * (z (mkE p) + z (mkE (p.1, p.2 + 1))) = 1 := by
        linarith [hcomb_pt p, hcomb_pt (p.1, p.2 + 1)]
      nlinarith
    have hy_eq (p : P) : y (mkE p) = 1 / 2 := by
      rcases p with ⟨k, r⟩
      have h0 := hy_pair (k, 0)
      have h1 := hy_pair (k, 1)
      have h2 := hy_pair (k, 2)
      change y (mkE (k, 0)) + y (mkE (k, 1)) = 1 at h0
      change y (mkE (k, 1)) + y (mkE (k, 2)) = 1 at h1
      change y (mkE (k, 2)) + y (mkE (k, 0)) = 1 at h2
      fin_cases r <;> (dsimp; linarith)
    ext e
    obtain ⟨p, rfl⟩ := hmkE_bij.2 e
    exact (hy_eq p).trans rfl
  -- `x*` is Scarf-dominating: column `mkE (k, r)` is dominated in pair row `P_{k, r - 1}`.
  have hxDom : IsScarfDominating I.scarfMatrix I.scarfRHS (I.scarfPref hstrictM) xstar := by
    rw [isScarfDominating_iff]
    intro e
    obtain ⟨p, rfl⟩ := hmkE_bij.2 e
    let q : P := (p.1, p.2 - 1)
    have hqp : (q.1, q.2 + 1) = p := hprev_succ p
    refine ⟨Sum.inr (Sum.inr (Sum.inl q)), ?_, ?_, fun e' he' => ?_⟩
    · simp [scarfMatrix, I, mkE, hqp]
    · rw [scarfMatrix_mulVec_inr, scarfRHS, hJload_pair]
      dsimp [xstar, I]; norm_num
    · obtain ⟨p', rfl⟩ := hmkE_bij.2 e'
      have hp'_in : p' ∈ ({q, p} : Finset P) := by
        by_contra hnot
        have hnot' : p' ∉ I.sets (Sum.inr (Sum.inl q)) := by simpa [I, hqp] using hnot
        simp [scarfMatrix, mkE, hnot'] at he'
      simp only [scarfPref, setRowPref, I, mkE]
      rcases Finset.mem_insert.1 hp'_in with rfl | hp'eq
      · refine Or.inl ?_
        rw [WeakPref.gt_iff]
        have hqp_ne : q ≠ p := by rw [← hqp]; exact (hne_succ q).symm
        simp [prefOfRank, pairRank, hqp, hqp_ne.symm]
      · have heq : p' = p := Finset.mem_singleton.1 hp'eq
        subst heq
        exact Or.inr ⟨rfl, (prefOfRank lexVal).refl p'⟩
  -- Every college belongs to exactly 4 sets: `{c}`, `P_{c}`, `P_{c.1, c.2 - 1}`, and `C_big`.
  have hdeg4 : ∀ c : P, (Finset.univ.filter fun j : J => c ∈ I.sets j).card ≤ 4 := by
    intro c
    let S4 : Finset J :=
      {Sum.inl c, Sum.inr (Sum.inl c), Sum.inr (Sum.inl (c.1, c.2 - 1)), Sum.inr (Sum.inr ())}
    have hsub : (Finset.univ.filter fun j : J => c ∈ I.sets j) ⊆ S4 := by
      intro j hj
      have hc : c ∈ I.sets j := (Finset.mem_filter.1 hj).2
      rcases j with p | p | ⟨⟩
      · have hcp : c = p := Finset.mem_singleton.1 hc
        subst hcp; simp [S4]
      · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | hcp
        · simp [S4]
        · have hp : p = (c.1, c.2 - 1) := by
            rcases p with ⟨k, r⟩; rcases c with ⟨k', r'⟩
            rcases Prod.mk.inj hcp with ⟨rfl, rfl⟩
            simp
          subst hp; simp [S4]
      · simp [S4]
    refine (Finset.card_le_card hsub).trans ?_
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  let jDel : J := Sum.inl (0, 0)
  let jBig : J := Sum.inr (Sum.inr ())
  refine ⟨I, hstrictM, xstar, jDel, jBig,
    hstrictS, fun c => ⟨Sum.inl c, rfl⟩,
    fun c => by rw [I.collegeDegree_eq]; exact hdeg4 c,
    hxExt, hxDom, ?_, ?_, ?_, ?_⟩
  · rw [hJload_inl]; dsimp [xstar, I]; norm_num
  · rw [I.setFracCard_eq]
    have hsub : (Finset.univ.filter fun e : I.edges =>
        e.1.2 ∈ I.sets jDel ∧ 0 < xstar e ∧ xstar e < 1) ⊆ {mkE (0, 0)} := by
      intro e he
      obtain ⟨p, rfl⟩ := hmkE_bij.2 e
      have hp : p = (0, 0) := Finset.mem_singleton.1 (Finset.mem_filter.1 he).2.1
      simp [hp]
    exact (Finset.card_le_card hsub).trans (by simp)
  · -- `0` is an extreme point of `I.literalAlg2Polytope xstar (univ.erase jDel) xstar`.
    refine ⟨⟨fun _ => le_rfl, fun _ => zero_le_one, fun p => ?_, fun p hp => ?_,
        fun j _ => ?_, fun e he => by dsimp [xstar] at he; norm_num at he,
        fun e he => by dsimp [xstar] at he; norm_num at he⟩,
      fun y hy z hz ⟨a, b, ha, hb, _, hcomb⟩ => ?_⟩
    · rw [hSload]; simp
    · rw [hSload] at hp; dsimp [xstar] at hp; norm_num at hp
    · have h0 : I.setLoad 0 j = 0 := by
        rw [setLoad]; exact Finset.sum_eq_zero fun e _ => by simp
      rw [h0]; exact Nat.cast_nonneg _
    · ext e
      have hcomb_e : a * y e + b * z e = 0 := by
        have h := congrFun hcomb e
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
      have hy0 : 0 ≤ y e := hy.1 e
      have hz0 : 0 ≤ z e := hz.1 e
      change y e = 0
      nlinarith
  · -- `I.roundedCap xstar 0 jBig = 0`, while `I.cap jBig = 9`, so `|0 - 9| = 9 > 7`.
    have hq0 : I.roundedCap xstar 0 jBig = 0 := by
      have hbig : I.setLoad xstar jBig = (I.cap jBig : ℝ) := by
        simpa [jBig, I] using hxBig
      rw [roundedCap, ite_eq_left_iff.2 (fun h => absurd hbig h), Finset.card_eq_zero]
      ext e
      simp
    rw [hq0]
    dsimp [jBig, I]
    norm_num

/-! ### Repaired Algorithm 2 and Proof of Theorem 3 (`main.tex:531-582`) -/

/-- State of repaired Algorithm 2: remaining college-set rows `R` and current extreme point `z`. -/
structure CACQAlgState (S C J : Type*) (I : CACQInstance S C J) where
  /-- Remaining college-set rows `C_j`. -/
  remSets : Finset J
  /-- Current fractional vector `z`. -/
  vec : I.edges → ℝ

/-- **Repaired Algorithm 2 polytope (`main.tex:538`)**: compared to `literalAlg2Polytope`, also
retains `Q_{C_j} x = q(C_j)` for every remaining college-set row `j ∈ R` that was tight at `x*`. -/
def cacqPolytope (I : CACQInstance S C J) (xstar : I.edges → ℝ) (R : Finset J)
    (z₀ : I.edges → ℝ) : Set (I.edges → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
    (∀ s : S, I.studentLoad x s ≤ 1) ∧
    (∀ s : S, I.studentLoad xstar s = 1 → I.studentLoad x s = 1) ∧
    (∀ j ∈ R, I.setLoad x j ≤ I.cap j) ∧
    (∀ j ∈ R, I.setLoad xstar j = I.cap j → I.setLoad x j = I.cap j) ∧
    (∀ e, z₀ e = 0 → x e = 0) ∧ (∀ e, z₀ e = 1 → x e = 1)}

/-- One iteration of repaired Algorithm 2 (`alg:cacq`, `main.tex:531-541`). -/
def CACQAlgStep (I : CACQInstance S C J) (ℓ : ℕ) (xstar : I.edges → ℝ)
    (s₁ s₂ : CACQAlgState S C J I) : Prop := by
  classical
  exact (∃ e, 0 < s₁.vec e ∧ s₁.vec e < 1) ∧
    ((∃ j ∈ s₁.remSets, I.setLoad s₁.vec j < I.cap j ∧
        I.setFracCard s₁.vec j ≤ 2 * ℓ - 1 ∧
        s₂.remSets = s₁.remSets.erase j) ∨
     (∃ j ∈ s₁.remSets, I.setLoad s₁.vec j = I.cap j ∧
        I.setFracCard s₁.vec j ≤ 2 * ℓ ∧
        s₂.remSets = s₁.remSets.erase j)) ∧
    s₂.vec ∈ (I.cacqPolytope xstar s₂.remSets s₁.vec).extremePoints ℝ

/-- Multi-step execution trace of repaired Algorithm 2 taking exactly `n` iterations. -/
def CACQAlgTrace (I : CACQInstance S C J) (ℓ : ℕ) (xstar : I.edges → ℝ) :
    ℕ → CACQAlgState S C J I → CACQAlgState S C J I → Prop
  | 0, s₁, s₂ => s₁ = s₂
  | n + 1, s₁, s₃ => ∃ s₂, I.CACQAlgStep ℓ xstar s₁ s₂ ∧ I.CACQAlgTrace ℓ xstar n s₂ s₃

private theorem cacqPolytope_eq_box [Fintype S] [DecidableEq S] [DecidableEq J]
    (I : CACQInstance S C J) (xstar : I.edges → ℝ) (R : Finset J) (z₀ : I.edges → ℝ)
    [DecidablePred fun s : S => I.studentLoad xstar s = 1]
    [DecidablePred fun j : J => I.setLoad xstar j = I.cap j]
    [DecidablePred fun e : I.edges => z₀ e = 0 ∨ z₀ e = 1] :
    let Irows : Finset (S ⊕ J) :=
      (Finset.univ.filter fun s : S => I.studentLoad xstar s ≠ 1).image Sum.inl ∪
      (R.filter fun j : J => I.setLoad xstar j ≠ I.cap j).image Sum.inr
    let Erows : Finset (S ⊕ J) :=
      (Finset.univ.filter fun s : S => I.studentLoad xstar s = 1).image Sum.inl ∪
      (R.filter fun j : J => I.setLoad xstar j = I.cap j).image Sum.inr
    let fixed : Finset I.edges := Finset.univ.filter fun e => z₀ e = 0 ∨ z₀ e = 1
    I.cacqPolytope xstar R z₀ =
      {x : I.edges → ℝ | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
        (∀ r ∈ Irows, (I.scarfMatrix *ᵥ x) r ≤ I.scarfRHS r) ∧
        (∀ r ∈ Erows, (I.scarfMatrix *ᵥ x) r = I.scarfRHS r) ∧
        (∀ e ∈ fixed, x e = z₀ e)} := by
  classical
  intro Irows Erows fixed
  ext x
  simp only [cacqPolytope, Set.mem_ofPred_eq, Irows, Erows, fixed, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, hSle, hSeq, hJle, hJeq, hz0, hz1⟩
    refine ⟨h0, h1, fun r hr => ?_, fun r hr => ?_, fun e he => ?_⟩
    · rcases hr with ⟨s, _, rfl⟩ | ⟨j, ⟨hjR, _⟩, rfl⟩
      · rw [scarfMatrix_mulVec_inl, scarfRHS]; exact hSle s
      · rw [scarfMatrix_mulVec_inr, scarfRHS]; exact hJle j hjR
    · rcases hr with ⟨s, hs, rfl⟩ | ⟨j, ⟨hjR, hj⟩, rfl⟩
      · rw [scarfMatrix_mulVec_inl, scarfRHS]; exact hSeq s hs
      · rw [scarfMatrix_mulVec_inr, scarfRHS]; exact hJeq j hjR hj
    · rcases he with h0' | h1'
      · rw [h0', hz0 e h0']
      · rw [h1', hz1 e h1']
  · rintro ⟨h0, h1, hI, hE, hfix⟩
    refine ⟨h0, h1, fun s => ?_, fun s hs => ?_, fun j hjR => ?_, fun j hjR hj => ?_,
      fun e he => ?_, fun e he => ?_⟩
    · by_cases hs : I.studentLoad xstar s = 1
      · have := hE (Sum.inl s) (Or.inl ⟨s, hs, rfl⟩)
        rw [scarfMatrix_mulVec_inl, scarfRHS] at this; exact this.le
      · have := hI (Sum.inl s) (Or.inl ⟨s, hs, rfl⟩)
        rwa [scarfMatrix_mulVec_inl, scarfRHS] at this
    · have := hE (Sum.inl s) (Or.inl ⟨s, hs, rfl⟩)
      rwa [scarfMatrix_mulVec_inl, scarfRHS] at this
    · by_cases hj : I.setLoad xstar j = I.cap j
      · have := hE (Sum.inr j) (Or.inr ⟨j, ⟨hjR, hj⟩, rfl⟩)
        rw [scarfMatrix_mulVec_inr, scarfRHS] at this; exact this.le
      · have := hI (Sum.inr j) (Or.inr ⟨j, ⟨hjR, hj⟩, rfl⟩)
        rwa [scarfMatrix_mulVec_inr, scarfRHS] at this
    · have := hE (Sum.inr j) (Or.inr ⟨j, ⟨hjR, hj⟩, rfl⟩)
      rwa [scarfMatrix_mulVec_inr, scarfRHS] at this
    · simpa only [he] using hfix e (Or.inl he)
    · simpa only [he] using hfix e (Or.inr he)

/-- **Termination / progress lemma for repaired Algorithm 2 (`main.tex:560-580`)**:
At any non-integral extreme point `z` of `I.cacqPolytope xstar R z`, if every college appears in
at most `ℓ` sets (`1 ≤ ℓ`), then some remaining row `j ∈ R` is deletable (either non-tight with
`≤ 2ℓ - 1` fractional edges, or tight with `≤ 2ℓ` fractional edges). -/
private theorem cacq_exists_deletable_row [Finite S] [Fintype J]
    (I : CACQInstance S C J) (ℓ : ℕ)
    (hdeg : ∀ c : C, I.collegeDegree c ≤ ℓ)
    (xstar : I.edges → ℝ) (R : Finset J) (z : I.edges → ℝ)
    (hz : z ∈ (I.cacqPolytope xstar R z).extremePoints ℝ)
    (hfrac : ∃ e, 0 < z e ∧ z e < 1) :
    (∃ j ∈ R, I.setLoad z j < I.cap j ∧ I.setFracCard z j ≤ 2 * ℓ - 1) ∨
    (∃ j ∈ R, I.setLoad z j = I.cap j ∧ I.setFracCard z j ≤ 2 * ℓ) := by
  classical
  have := Fintype.ofFinite S
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hNT, hT⟩
  set F : Finset I.edges := Finset.univ.filter fun e => 0 < z e ∧ z e < 1
  have hFne : F.Nonempty := by
    rcases hfrac with ⟨e, he⟩
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩⟩
  have hFpos : 0 < F.card := Finset.card_pos.2 hFne
  let Irows : Finset (S ⊕ J) :=
    (Finset.univ.filter fun s : S => I.studentLoad xstar s ≠ 1).image Sum.inl ∪
    (R.filter fun j : J => I.setLoad xstar j ≠ I.cap j).image Sum.inr
  let Erows : Finset (S ⊕ J) :=
    (Finset.univ.filter fun s : S => I.studentLoad xstar s = 1).image Sum.inl ∪
    (R.filter fun j : J => I.setLoad xstar j = I.cap j).image Sum.inr
  let fixed : Finset I.edges := Finset.univ.filter fun e => z e = 0 ∨ z e = 1
  have hfixed : ∀ e ∈ fixed, z e = 0 ∨ z e = 1 := fun e he => (Finset.mem_filter.1 he).2
  have hz' : z ∈ ({x : I.edges → ℝ | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧
      (∀ r ∈ Irows, (I.scarfMatrix *ᵥ x) r ≤ I.scarfRHS r) ∧
      (∀ r ∈ Erows, (I.scarfMatrix *ᵥ x) r = I.scarfRHS r) ∧
      (∀ e ∈ fixed, x e = z e)}).extremePoints ℝ := by
    rwa [← I.cacqPolytope_eq_box xstar R z]
  obtain ⟨_, hrank, _⟩ := card_fractional_le_finrank_tightRows
    I.scarfMatrix I.scarfRHS Irows Erows fixed z hfixed hz'
  set T : Finset (S ⊕ J) := (Irows ∪ Erows).filter fun r => (I.scarfMatrix *ᵥ z) r = I.scarfRHS r
  have hrankF : F.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun r : T => fun e : F =>
        I.scarfMatrix r.1 e.1)) := hrank
  -- Drop rows of `T` that are identically zero on `F` without shrinking the span!
  let Tpos : Finset (S ⊕ J) := T.filter fun r => ∃ e ∈ F, I.scarfMatrix r e ≠ 0
  have hspan_sub : Submodule.span ℝ (Set.range fun r : T => fun e : F => I.scarfMatrix r.1 e.1) ≤
      Submodule.span ℝ (Set.range fun r : Tpos => fun e : F => I.scarfMatrix r.1 e.1) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨r, hrT⟩, rfl⟩
    by_cases hnz : ∃ e ∈ F, I.scarfMatrix r e ≠ 0
    · exact Submodule.subset_span ⟨⟨r, Finset.mem_filter.2 ⟨hrT, hnz⟩⟩, rfl⟩
    · push Not at hnz
      have hzero : (fun e : F => I.scarfMatrix r e.1) = 0 := funext fun ⟨e, he⟩ => hnz e he
      dsimp only
      rw [hzero]
      exact Submodule.zero_mem _
  have hFleTpos : F.card ≤ Tpos.card := by
    have h1 := hrankF.trans (Submodule.finrank_mono hspan_sub)
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun r : Tpos =>
        fun e : F => I.scarfMatrix r.1 e.1)) ≤ Tpos.card := by
      have h := finrank_span_le_card (R := ℝ) (Set.range fun r : Tpos =>
        fun e : F => I.scarfMatrix r.1 e.1)
      have hle : (Set.range fun r : Tpos => fun e : F => I.scarfMatrix r.1 e.1).toFinset.card ≤
          Tpos.card := by
        simpa [Set.toFinset_range] using Finset.card_image_le (s := (Finset.univ : Finset Tpos))
          (f := fun r : Tpos => fun e : F => I.scarfMatrix r.1 e.1)
      exact h.trans (by simpa [Set.toFinset_card] using hle)
    exact h1.trans h2
  -- Partition `Tpos` into student rows `Ts` and college-set rows `Tj`.
  let Ts : Finset S := Finset.univ.filter fun s : S => Sum.inl s ∈ Tpos
  let Tj : Finset J := R.filter fun j : J => Sum.inr j ∈ Tpos
  have hTpos_sub : Tpos ⊆ Ts.image Sum.inl ∪ Tj.image Sum.inr := by
    intro r hr
    have hrT : r ∈ T := (Finset.mem_filter.1 hr).1
    have hrIE : r ∈ Irows ∪ Erows := (Finset.mem_filter.1 hrT).1
    cases r with
    | inl s =>
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ s, hr⟩))
    | inr j =>
      have hjR : j ∈ R := by
        simp only [Irows, Erows, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hrIE
        rcases hrIE with (⟨_, _, h⟩ | ⟨_, ⟨hjR, _⟩, h⟩) | (⟨_, _, h⟩ | ⟨_, ⟨hjR, _⟩, h⟩)
        · cases h
        · cases h; exact hjR
        · cases h
        · cases h; exact hjR
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨hjR, hr⟩))
  have hTpos_le : Tpos.card ≤ Ts.card + Tj.card := by
    refine (Finset.card_le_card hTpos_sub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hF_le_sum : F.card ≤ Ts.card + Tj.card := hFleTpos.trans hTpos_le
  -- Bound 1: `2 * Ts.card ≤ F.card` (each tight active student row has `≥ 2` fractional edges).
  have hTs_deg : ∀ s ∈ Ts, 2 ≤ (F.filter fun e : I.edges => e.1.1 = s).card := by
    intro s hs
    have hsPos : Sum.inl s ∈ Tpos := (Finset.mem_filter.1 hs).2
    have hstight : I.studentLoad z s = 1 := by
      have h := (Finset.mem_filter.1 (Finset.mem_filter.1 hsPos).1).2
      rwa [scarfMatrix_mulVec_inl, scarfRHS] at h
    obtain ⟨e₀, he₀F, hnz⟩ := (Finset.mem_filter.1 hsPos).2
    have he₀s : e₀.1.1 = s := by by_contra h; simp [scarfMatrix, h] at hnz
    set Fs : Finset I.edges := F.filter fun e => e.1.1 = s
    have he₀Fs : e₀ ∈ Fs := Finset.mem_filter.2 ⟨he₀F, he₀s⟩
    -- Suppose `Fs.card < 2`: then `Fs = {e₀}`, so `studentLoad z s` has `z e₀ ∈ (0, 1)` plus
    -- integers `{0, 1}`, impossible since `studentLoad z s = 1`!
    by_contra hlt2
    have hFs1 : Fs.card = 1 := le_antisymm (by omega) (Finset.card_pos.2 ⟨e₀, he₀Fs⟩)
    have hFseq : Fs = {e₀} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hFs1
      have : e₀ = a := Finset.mem_singleton.1 (ha ▸ he₀Fs)
      rwa [← this] at ha
    have hze₀ : 0 < z e₀ ∧ z e₀ < 1 := (Finset.mem_filter.1 he₀F).2
    have hother : ∀ e : I.edges, e ≠ e₀ → e.1.1 = s → z e = 0 := by
      intro e hne hes
      have hnotF : e ∉ F := fun hF => hne (Finset.mem_singleton.1
        (hFseq ▸ Finset.mem_filter.2 ⟨hF, hes⟩))
      have h01 : z e = 0 ∨ z e = 1 := by
        by_contra hnot; push Not at hnot
        exact hnotF (Finset.mem_filter.2 ⟨Finset.mem_univ e,
          lt_of_le_of_ne (hz.1.1 e) (Ne.symm hnot.1), lt_of_le_of_ne (hz.1.2.1 e) hnot.2⟩)
      rcases h01 with h0 | h1
      · exact h0
      · -- If `z e = 1`, then `I.studentLoad z s ≥ z e + z e₀ = 1 + z e₀ > 1`, contradiction!
        have h2le : z e + z e₀ ≤ I.studentLoad z s := by
          rw [studentLoad]
          have hsub2 : ({e, e₀} : Finset I.edges) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun u : I.edges => if u.1.1 = s then z u else 0) hsub2
            fun u _ _ => by split_ifs <;> [exact hz.1.1 u; exact le_rfl]
          rw [Finset.sum_pair hne] at hle
          simpa [hes, he₀s] using hle
        linarith
    have hload_e₀ : I.studentLoad z s = z e₀ := by
      rw [studentLoad, Finset.sum_eq_single e₀]
      · simp [he₀s]
      · intro e _ hne
        simp only [ite_eq_right_iff]
        exact fun hes => hother e hne hes
      · intro h; exact absurd (Finset.mem_univ e₀) h
    linarith
  have h2Ts : 2 * Ts.card ≤ F.card := by
    calc
      2 * Ts.card = ∑ _s ∈ Ts, 2 := by simp [mul_comm]
      _ ≤ ∑ s ∈ Ts, (F.filter fun e : I.edges => e.1.1 = s).card := Finset.sum_le_sum hTs_deg
      _ = ∑ s ∈ Ts, ∑ e ∈ F, if e.1.1 = s then 1 else 0 :=
          Finset.sum_congr rfl fun s _ => Finset.card_filter _ _
      _ = ∑ e ∈ F, ∑ s ∈ Ts, if e.1.1 = s then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ F, 1 := Finset.sum_le_sum fun e _ => by
          by_cases hmem : e.1.1 ∈ Ts
          · rw [Finset.sum_eq_single e.1.1]
            · simp
            · intro s _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hmem h
          · rw [Finset.sum_eq_zero fun s hs => by
              simp [show e.1.1 ≠ s from fun heq => hmem (heq ▸ hs)]]
            exact Nat.zero_le 1
      _ = F.card := by simp
  -- Bound 2: `(2 * ℓ + 1) * Tj.card ≤ ℓ * F.card`.
  have hTj_deg : ∀ j ∈ Tj, 2 * ℓ + 1 ≤ (F.filter fun e : I.edges => e.1.2 ∈ I.sets j).card := by
    intro j hj
    have hjR : j ∈ R := (Finset.mem_filter.1 hj).1
    have hjPos : Sum.inr j ∈ Tpos := (Finset.mem_filter.1 hj).2
    have hjtight : I.setLoad z j = I.cap j := by
      have h := (Finset.mem_filter.1 (Finset.mem_filter.1 hjPos).1).2
      rwa [scarfMatrix_mulVec_inr, scarfRHS] at h
    have hgt := hT j hjR hjtight
    rw [I.setFracCard_eq] at hgt
    have heq : (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ 0 < z e ∧ z e < 1) =
        F.filter fun e : I.edges => e.1.2 ∈ I.sets j := by
      ext e; simp [F, and_comm]
    rw [← heq]
    omega
  have hTj_bound : (2 * ℓ + 1) * Tj.card ≤ ℓ * F.card := by
    calc
      (2 * ℓ + 1) * Tj.card = ∑ _j ∈ Tj, (2 * ℓ + 1) := by simp [mul_comm]
      _ ≤ ∑ j ∈ Tj, (F.filter fun e : I.edges => e.1.2 ∈ I.sets j).card :=
          Finset.sum_le_sum hTj_deg
      _ = ∑ j ∈ Tj, ∑ e ∈ F, if e.1.2 ∈ I.sets j then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => Finset.card_filter _ _
      _ = ∑ e ∈ F, ∑ j ∈ Tj, if e.1.2 ∈ I.sets j then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ F, ℓ := Finset.sum_le_sum fun e _ => by
          rw [← Finset.card_filter]
          have hsub : (Tj.filter fun j => e.1.2 ∈ I.sets j) ⊆
              (Finset.univ.filter fun j : J => e.1.2 ∈ I.sets j) :=
            fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j, (Finset.mem_filter.1 hj).2⟩
          exact (Finset.card_le_card hsub).trans (by rw [← I.collegeDegree_eq]; exact hdeg e.1.2)
      _ = ℓ * F.card := by simp [mul_comm]
  -- Combine `2 * Ts ≤ F`, `(2ℓ + 1) * Tj ≤ ℓ * F`, and `F ≤ Ts + Tj`:
  -- `(4ℓ + 2) * F ≤ (4ℓ + 2) * (Ts + Tj) ≤ (4ℓ + 1) * F`, contradicting `0 < F.card`!
  nlinarith

/-- **Repaired Algorithm 2 iterative rounding loop (`alg:cacq`, `main.tex:531-542`)**:
executes at most `Fintype.card J` `CACQAlgStep` steps to reach an integral vector `z` satisfying
Lemma 3's hypotheses and `|q'(j) - q(j)| ≤ 2ℓ - 1` for every `j : J`. -/
private theorem cacq_iterative_rounding_loop [Finite S] [Fintype J]
    (I : CACQInstance S C J) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hdeg : ∀ c : C, I.collegeDegree c ≤ ℓ)
    (xstar : I.edges → ℝ) :
    ∀ (k : ℕ) (s : CACQAlgState S C J I),
      s.remSets.card = k →
      s.vec ∈ (I.cacqPolytope xstar s.remSets s.vec).extremePoints ℝ →
      (∀ e, xstar e = 0 → s.vec e = 0) →
      (∀ e, xstar e = 1 → s.vec e = 1) →
      (∀ j ∉ s.remSets, ∀ y : I.edges → ℝ, (∀ e, y e = 0 ∨ y e = 1) →
        (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
        |(I.roundedCap xstar y j : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1) →
      ∃ (sEnd : CACQAlgState S C J I) (steps : ℕ),
        steps ≤ k ∧ I.CACQAlgTrace ℓ xstar steps s sEnd ∧
        (∀ e, sEnd.vec e = 0 ∨ sEnd.vec e = 1) ∧
        (∀ e, xstar e = 0 → sEnd.vec e = 0) ∧
        (∀ s₀ : S, I.studentLoad xstar s₀ = 1 → I.studentLoad sEnd.vec s₀ = 1) ∧
        (∀ s₀ : S, I.studentLoad sEnd.vec s₀ ≤ 1) ∧
        (∀ j : J, |(I.roundedCap xstar sEnd.vec j : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1) := by
  classical
  have := Fintype.ofFinite S
  intro k
  induction k with
  | zero =>
    intro s hk hsExt hx0 hx1 hdel
    have hR0 : s.remSets = ∅ := Finset.card_eq_zero.1 hk
    have hint : ∀ e, s.vec e = 0 ∨ s.vec e = 1 := by
      by_contra hnot; push Not at hnot
      obtain ⟨e, he0, he1⟩ := hnot
      have hfrac : ∃ e, 0 < s.vec e ∧ s.vec e < 1 :=
        ⟨e, lt_of_le_of_ne (hsExt.1.1 e) (Ne.symm he0), lt_of_le_of_ne (hsExt.1.2.1 e) he1⟩
      rcases I.cacq_exists_deletable_row ℓ hdeg xstar s.remSets s.vec hsExt hfrac with
        ⟨j, hjR, _⟩ | ⟨j, hjR, _⟩ <;> (rw [hR0] at hjR; exact Finset.notMem_empty j hjR)
    exact ⟨s, 0, le_rfl, rfl, hint, hx0, hsExt.1.2.2.2.1, hsExt.1.2.2.1,
      fun j => hdel j (by simp [hR0]) s.vec hint (fun _ h => h) (fun _ h => h)⟩
  | succ k ih =>
    intro s hk hsExt hx0 hx1 hdel
    by_cases hint : ∀ e, s.vec e = 0 ∨ s.vec e = 1
    · refine ⟨s, 0, Nat.zero_le _, rfl, hint, hx0, hsExt.1.2.2.2.1, hsExt.1.2.2.1, fun j => ?_⟩
      by_cases hjR : j ∈ s.remSets
      · -- Row `j` was never deleted: `roundedCap xstar s.vec j = I.cap j` by the repaired equality!
        have hq_eq : I.roundedCap xstar s.vec j = I.cap j := by
          rw [roundedCap]
          have hcard : (I.setLoad s.vec j : ℝ) =
              ((Finset.univ.filter fun e : I.edges =>
                e.1.2 ∈ I.sets j ∧ s.vec e = 1).card : ℝ) :=
            I.setLoad_eq_card_of_zero_one hint j
          split_ifs with hxtight
          · have hztight : I.setLoad s.vec j = I.cap j := hsExt.1.2.2.2.2.2.1 j hjR hxtight
            have : ((Finset.univ.filter fun e : I.edges =>
                e.1.2 ∈ I.sets j ∧ s.vec e = 1).card : ℝ) = (I.cap j : ℝ) :=
              hcard.symm.trans hztight
            exact_mod_cast this
          · have hzle : I.setLoad s.vec j ≤ I.cap j := hsExt.1.2.2.2.2.1 j hjR
            have hle_nat : (Finset.univ.filter fun e : I.edges =>
                e.1.2 ∈ I.sets j ∧ s.vec e = 1).card ≤ I.cap j := by
              have : ((Finset.univ.filter fun e : I.edges =>
                  e.1.2 ∈ I.sets j ∧ s.vec e = 1).card : ℝ) ≤ (I.cap j : ℝ) := hcard ▸ hzle
              exact_mod_cast this
            exact max_eq_left hle_nat
        rw [hq_eq, sub_self, abs_zero]
        omega
      · exact hdel j hjR s.vec hint (fun _ h => h) (fun _ h => h)
    · push Not at hint
      obtain ⟨e₀, he₀0, he₀1⟩ := hint
      have hfrac : ∃ e, 0 < s.vec e ∧ s.vec e < 1 :=
        ⟨e₀, lt_of_le_of_ne (hsExt.1.1 e₀) (Ne.symm he₀0), lt_of_le_of_ne (hsExt.1.2.1 e₀) he₀1⟩
      -- Helper splitting `setLoad u j = Ij.card + ∑ e ∈ Fj, u e`.
      have hsplit_set : ∀ (j : J) (u : I.edges → ℝ),
          (∀ e, s.vec e = 0 → u e = 0) → (∀ e, s.vec e = 1 → u e = 1) →
          I.setLoad u j =
            ((Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ s.vec e = 1).card : ℝ) +
            ∑ e ∈ (Finset.univ.filter fun e : I.edges =>
              e.1.2 ∈ I.sets j ∧ 0 < s.vec e ∧ s.vec e < 1), u e := by
        intro j u hu0 hu1
        set Fj : Finset I.edges := Finset.univ.filter fun e =>
          e.1.2 ∈ I.sets j ∧ 0 < s.vec e ∧ s.vec e < 1
        set Ij : Finset I.edges := Finset.univ.filter fun e => e.1.2 ∈ I.sets j ∧ s.vec e = 1
        have hdisj : Disjoint Fj Ij := Finset.disjoint_filter.2 fun e _ h1 h2 => by linarith
        rw [setLoad, ← Finset.sum_subset (Finset.subset_univ (Fj ∪ Ij))]
        · rw [Finset.sum_union hdisj, add_comm]
          congr 1
          · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            have he' := (Finset.mem_filter.1 he).2
            simp [he'.1, hu1 e he'.2]
          · refine Finset.sum_congr rfl fun e he => ?_
            simp [(Finset.mem_filter.1 he).2.1]
        · intro e _ hnot
          split_ifs with hej
          · have h0 : s.vec e = 0 := by
              by_contra hne0
              have hgt0 : 0 < s.vec e := lt_of_le_of_ne (hsExt.1.1 e) (Ne.symm hne0)
              by_cases h1 : s.vec e = 1
              · exact hnot (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨Finset.mem_univ e, hej, h1⟩))
              · exact hnot (Finset.mem_union_left _
                  (Finset.mem_filter.2 ⟨Finset.mem_univ e, hej, hgt0,
                    lt_of_le_of_ne (hsExt.1.2.1 e) h1⟩))
            exact hu0 e h0
          · rfl
      -- Helper: bound on `|roundedCap xstar y j - cap j|` when deleting a non-tight row `j`.
      have hbound_nontight : ∀ j ∈ s.remSets, I.setLoad s.vec j < I.cap j →
          (Finset.univ.filter fun e : I.edges =>
            e.1.2 ∈ I.sets j ∧ 0 < s.vec e ∧ s.vec e < 1).card ≤ 2 * ℓ - 1 →
          ∀ y : I.edges → ℝ, (∀ e, y e = 0 ∨ y e = 1) →
            (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
            |(I.roundedCap xstar y j : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1 := by
        intro j hjR hlt hFjle y hy01 hy0 hy1
        have hx_nt : I.setLoad xstar j ≠ I.cap j := fun heq =>
          ne_of_lt hlt (hsExt.1.2.2.2.2.2.1 j hjR heq)
        set Fj : Finset I.edges := Finset.univ.filter fun e =>
          e.1.2 ∈ I.sets j ∧ 0 < s.vec e ∧ s.vec e < 1
        set Ij : Finset I.edges := Finset.univ.filter fun e => e.1.2 ∈ I.sets j ∧ s.vec e = 1
        have hsz : I.setLoad s.vec j = (Ij.card : ℝ) + ∑ e ∈ Fj, s.vec e :=
          hsplit_set j s.vec (fun _ h => h) (fun _ h => h)
        have hsy : I.setLoad y j = (Ij.card : ℝ) + ∑ e ∈ Fj, y e :=
          hsplit_set j y hy0 hy1
        have hy_le1 : ∀ e, y e ≤ 1 := fun e => by rcases hy01 e with h | h <;> linarith
        have hsy_le : I.setLoad y j ≤ (Ij.card : ℝ) + (Fj.card : ℝ) := by
          have : ∑ e ∈ Fj, y e ≤ (Fj.card : ℝ) := by
            calc ∑ e ∈ Fj, y e ≤ ∑ _e ∈ Fj, (1 : ℝ) := Finset.sum_le_sum fun e _ => hy_le1 e
              _ = (Fj.card : ℝ) := by simp
          linarith
        have hIj_le : Ij.card ≤ I.cap j := by
          have hnonneg : 0 ≤ ∑ e ∈ Fj, s.vec e :=
            Finset.sum_nonneg fun e he => (Finset.mem_filter.1 he).2.2.1.le
          have : (Ij.card : ℝ) ≤ (I.cap j : ℝ) := by linarith
          exact_mod_cast this
        have hcard_y := I.setLoad_eq_card_of_zero_one hy01 j
        let cy : ℕ := (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1).card
        have hcy_le : cy ≤ I.cap j + (2 * ℓ - 1) := by
          have h1 : (cy : ℝ) ≤ (I.cap j : ℝ) + ((2 * ℓ - 1 : ℕ) : ℝ) := by
            have hFjR : (Fj.card : ℝ) ≤ ((2 * ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hFjle
            have hIjR : (Ij.card : ℝ) ≤ (I.cap j : ℝ) := by exact_mod_cast hIj_le
            linarith
          have h2 : (cy : ℝ) ≤ ((I.cap j + (2 * ℓ - 1) : ℕ) : ℝ) := by
            simpa [Nat.cast_add] using h1
          exact_mod_cast h2
        have hq' : I.roundedCap xstar y j = max (I.cap j) cy := by
          rw [roundedCap, ite_eq_right_iff.2 fun h => absurd h hx_nt]
        rw [hq']
        have hge : I.cap j ≤ max (I.cap j) cy := le_max_left _ _
        have hle : max (I.cap j) cy ≤ I.cap j + (2 * ℓ - 1) := max_le (by omega) hcy_le
        rw [abs_le]
        constructor <;> omega
      -- Helper: bound on `|roundedCap xstar y j - cap j|` when deleting a tight row `j`.
      have hbound_tight : ∀ j ∈ s.remSets, I.setLoad s.vec j = I.cap j →
          (Finset.univ.filter fun e : I.edges =>
            e.1.2 ∈ I.sets j ∧ 0 < s.vec e ∧ s.vec e < 1).card ≤ 2 * ℓ →
          ∀ y : I.edges → ℝ, (∀ e, y e = 0 ∨ y e = 1) →
            (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
            |(I.roundedCap xstar y j : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1 := by
        intro j _ htight hFjle y hy01 hy0 hy1
        set Fj : Finset I.edges := Finset.univ.filter fun e =>
          e.1.2 ∈ I.sets j ∧ 0 < s.vec e ∧ s.vec e < 1
        set Ij : Finset I.edges := Finset.univ.filter fun e => e.1.2 ∈ I.sets j ∧ s.vec e = 1
        have hsz : I.setLoad s.vec j = (Ij.card : ℝ) + ∑ e ∈ Fj, s.vec e :=
          hsplit_set j s.vec (fun _ h => h) (fun _ h => h)
        have hsy : I.setLoad y j = (Ij.card : ℝ) + ∑ e ∈ Fj, y e :=
          hsplit_set j y hy0 hy1
        have hcard_y := I.setLoad_eq_card_of_zero_one hy01 j
        let cy : ℕ := (Finset.univ.filter fun e : I.edges => e.1.2 ∈ I.sets j ∧ y e = 1).card
        have hcy_bound : |(cy : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1 := by
          rcases Fj.eq_empty_or_nonempty with hFje | hFjne
          · rw [hFje, Finset.sum_empty, add_zero] at hsz hsy
            have hcy_eq : (cy : ℝ) = (I.cap j : ℝ) := by linarith
            have hnat : cy = I.cap j := by exact_mod_cast hcy_eq
            rw [hnat, sub_self, abs_zero]; omega
          · have hsum_pos : 0 < ∑ e ∈ Fj, s.vec e :=
              Finset.sum_pos (fun e he => (Finset.mem_filter.1 he).2.2.1) hFjne
            have hsum_lt : ∑ e ∈ Fj, s.vec e < (Fj.card : ℝ) := by
              calc ∑ e ∈ Fj, s.vec e < ∑ _e ∈ Fj, (1 : ℝ) :=
                    Finset.sum_lt_sum_of_nonempty hFjne fun e he => (Finset.mem_filter.1 he).2.2.2
                _ = (Fj.card : ℝ) := by simp
            have hIj_lt : Ij.card < I.cap j := by
              have : (Ij.card : ℝ) < (I.cap j : ℝ) := by linarith
              exact_mod_cast this
            have hdiff_eq : ∑ e ∈ Fj, s.vec e = ((I.cap j - Ij.card : ℕ) : ℝ) := by
              rw [Nat.cast_sub hIj_lt.le]; linarith
            have hnat_ge1 : 1 ≤ I.cap j - Ij.card := by omega
            have hnat_le : I.cap j - Ij.card ≤ Fj.card - 1 := by
              have hlt_nat : I.cap j - Ij.card < Fj.card := by
                have : ((I.cap j - Ij.card : ℕ) : ℝ) < (Fj.card : ℝ) := hdiff_eq ▸ hsum_lt
                exact_mod_cast this
              omega
            have hy_ge0 : 0 ≤ ∑ e ∈ Fj, y e :=
              Finset.sum_nonneg fun e _ => by rcases hy01 e with h | h <;> linarith
            have hy_le : ∑ e ∈ Fj, y e ≤ (Fj.card : ℝ) := by
              calc ∑ e ∈ Fj, y e ≤ ∑ _e ∈ Fj, (1 : ℝ) :=
                    Finset.sum_le_sum fun e _ => by rcases hy01 e with h | h <;> linarith
                _ = (Fj.card : ℝ) := by simp
            have h1r : (1 : ℝ) ≤ ∑ e ∈ Fj, s.vec e := by
              rw [hdiff_eq]; exact_mod_cast hnat_ge1
            have h2r : ∑ e ∈ Fj, s.vec e ≤ (Fj.card : ℝ) - 1 := by
              rw [hdiff_eq]
              have hFj1 : 1 ≤ Fj.card := Finset.card_pos.2 hFjne
              have : ((I.cap j - Ij.card : ℕ) : ℝ) ≤ ((Fj.card - 1 : ℕ) : ℝ) := by
                exact_mod_cast hnat_le
              rwa [Nat.cast_sub hFj1, Nat.cast_one] at this
            have hFj_real : (Fj.card : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hFjle
            have hreal : |(cy : ℝ) - (I.cap j : ℝ)| ≤ 2 * (ℓ : ℝ) - 1 := by
              rw [abs_le]; constructor <;> linarith
            have hint' : (|(cy : ℤ) - (I.cap j : ℤ)| : ℝ) ≤ ((2 * (ℓ : ℤ) - 1 : ℤ) : ℝ) := by
              simpa [Int.cast_abs] using hreal
            exact_mod_cast hint'
        rw [roundedCap]
        split_ifs
        · exact hcy_bound
        · rw [abs_le] at hcy_bound ⊢
          rcases le_total (I.cap j) cy with hle | hle
          · rw [max_eq_right hle]; exact hcy_bound
          · rw [max_eq_left hle]; constructor <;> omega
      -- Execute one deletion + extreme-point step and apply IH.
      have hstep : ∀ (j : J), j ∈ s.remSets →
          ((I.setLoad s.vec j < I.cap j ∧ I.setFracCard s.vec j ≤ 2 * ℓ - 1) ∨
           (I.setLoad s.vec j = I.cap j ∧ I.setFracCard s.vec j ≤ 2 * ℓ)) →
          (∀ y : I.edges → ℝ, (∀ e, y e = 0 ∨ y e = 1) →
            (∀ e, s.vec e = 0 → y e = 0) → (∀ e, s.vec e = 1 → y e = 1) →
            |(I.roundedCap xstar y j : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1) →
          ∃ (sEnd : CACQAlgState S C J I) (steps : ℕ),
            steps ≤ k + 1 ∧ I.CACQAlgTrace ℓ xstar steps s sEnd ∧
            (∀ e, sEnd.vec e = 0 ∨ sEnd.vec e = 1) ∧
            (∀ e, xstar e = 0 → sEnd.vec e = 0) ∧
            (∀ s₀ : S, I.studentLoad xstar s₀ = 1 → I.studentLoad sEnd.vec s₀ = 1) ∧
            (∀ s₀ : S, I.studentLoad sEnd.vec s₀ ≤ 1) ∧
            (∀ j' : J, |(I.roundedCap xstar sEnd.vec j' : ℤ) - (I.cap j' : ℤ)| ≤
              2 * (ℓ : ℤ) - 1) := by
        intro j hjR hcond hjbound
        let R' := s.remSets.erase j
        have hR'sub : R' ⊆ s.remSets := Finset.erase_subset j s.remSets
        have hk' : R'.card = k := by
          have hcard : R'.card + 1 = s.remSets.card := Finset.card_erase_add_one hjR
          omega
        have hs_mem : s.vec ∈ I.cacqPolytope xstar R' s.vec :=
          ⟨hsExt.1.1, hsExt.1.2.1, hsExt.1.2.2.1, hsExt.1.2.2.2.1,
            fun j' hj' => hsExt.1.2.2.2.2.1 j' (hR'sub hj'),
            fun j' hj' => hsExt.1.2.2.2.2.2.1 j' (hR'sub hj'), fun _ h => h, fun _ h => h⟩
        have hcomp : IsCompact (I.cacqPolytope xstar R' s.vec) := by
          rw [I.cacqPolytope_eq_box xstar R' s.vec]
          exact isCompact_box_polyhedron _ _ _ _ _ _
        obtain ⟨z', hz'ext, _⟩ :=
          exists_extremePoint_isMaxOn hcomp ⟨s.vec, hs_mem⟩ (fun _ => (0 : ℝ))
        have hz'0 : ∀ e, s.vec e = 0 → z' e = 0 := hz'ext.1.2.2.2.2.2.2.1
        have hz'1 : ∀ e, s.vec e = 1 → z' e = 1 := hz'ext.1.2.2.2.2.2.2.2
        have hz'ext_self : z' ∈ (I.cacqPolytope xstar R' z').extremePoints ℝ := by
          refine ⟨⟨hz'ext.1.1, hz'ext.1.2.1, hz'ext.1.2.2.1, hz'ext.1.2.2.2.1,
            hz'ext.1.2.2.2.2.1, hz'ext.1.2.2.2.2.2.1, fun _ h => h, fun _ h => h⟩,
            fun a ha b hb hseg => ?_⟩
          have hsub : I.cacqPolytope xstar R' z' ⊆ I.cacqPolytope xstar R' s.vec := fun x hx =>
            ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
              fun e he => hx.2.2.2.2.2.2.1 e (hz'0 e he),
              fun e he => hx.2.2.2.2.2.2.2 e (hz'1 e he)⟩
          exact hz'ext.2 (hsub ha) (hsub hb) hseg
        have hstep1 : I.CACQAlgStep ℓ xstar s ⟨R', z'⟩ := by
          refine ⟨hfrac, ?_, hz'ext⟩
          rcases hcond with ⟨hlt, hle⟩ | ⟨heq, hle⟩
          · exact Or.inl ⟨j, hjR, hlt, hle, rfl⟩
          · exact Or.inr ⟨j, hjR, heq, hle, rfl⟩
        have hdel' : ∀ j' ∉ R', ∀ y : I.edges → ℝ, (∀ e, y e = 0 ∨ y e = 1) →
            (∀ e, z' e = 0 → y e = 0) → (∀ e, z' e = 1 → y e = 1) →
            |(I.roundedCap xstar y j' : ℤ) - (I.cap j' : ℤ)| ≤ 2 * (ℓ : ℤ) - 1 := by
          intro j' hj' y hy01 hy0 hy1
          by_cases hEq : j' = j
          · subst hEq
            exact hjbound y hy01 (fun e he => hy0 e (hz'0 e he)) (fun e he => hy1 e (hz'1 e he))
          · exact hdel j' (fun h => hj' (Finset.mem_erase.2 ⟨hEq, h⟩)) y hy01
              (fun e he => hy0 e (hz'0 e he)) (fun e he => hy1 e (hz'1 e he))
        obtain ⟨sEnd, steps, hsteps, htr, hz01, hzx0, hS1, hSle, hJbnd⟩ :=
          ih ⟨R', z'⟩ hk' hz'ext_self
            (fun e he => hz'0 e (hx0 e he)) (fun e he => hz'1 e (hx1 e he)) hdel'
        exact ⟨sEnd, steps + 1, by omega, ⟨⟨R', z'⟩, hstep1, htr⟩, hz01, hzx0, hS1, hSle, hJbnd⟩
      rcases I.cacq_exists_deletable_row ℓ hdeg xstar s.remSets s.vec hsExt hfrac with
        ⟨j, hjR, hlt, hle⟩ | ⟨j, hjR, heq, hle⟩
      · exact hstep j hjR (Or.inl ⟨hlt, hle⟩)
          (hbound_nontight j hjR hlt (by rwa [← I.setFracCard_eq]))
      · exact hstep j hjR (Or.inr ⟨heq, hle⟩)
          (hbound_tight j hjR heq (by rwa [← I.setFracCard_eq]))

end CACQInstance

/-- **Iteration-count bound (`main.tex:581`)**: if every common-quota set `C_j` is nonempty and
every college belongs to at most `ℓ` sets, then the number of sets satisfies `|J| ≤ ℓ * |C|`. -/
theorem cacq_card_sets_le {S C J : Type*} [Fintype C] [Fintype J]
    (I : CACQInstance S C J) (ℓ : ℕ)
    (hne : ∀ j : J, (I.sets j).Nonempty)
    (hdeg : ∀ c : C, I.collegeDegree c ≤ ℓ) :
    Fintype.card J ≤ ℓ * Fintype.card C := by
  classical
  calc
    Fintype.card J = ∑ _j : J, 1 := by simp
    _ ≤ ∑ j : J, (I.sets j).card := Finset.sum_le_sum fun j _ => Finset.card_pos.2 (hne j)
    _ = ∑ j : J, ∑ c : C, if c ∈ I.sets j then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [← Finset.card_filter]
          congr 1; ext c; simp
    _ = ∑ c : C, ∑ j : J, if c ∈ I.sets j then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _c : C, ℓ := Finset.sum_le_sum fun c _ => by
        rw [← Finset.card_filter, ← I.collegeDegree_eq]; exact hdeg c
    _ = ℓ * Fintype.card C := by simp [mul_comm]

/-- **Theorem 3 (`main.tex:548-582`)**:
For any instance `I` of College Admission with Common Quotas (`CA-CQ`) where each college belongs
to at most `ℓ` common-quota sets (`1 ≤ ℓ`), repaired Algorithm 2 terminates in at most
`Fintype.card J` iterations and returns modified common quotas `q' : J → ℕ` and an integral
matching `M` such that `M` is feasible and stable with respect to `q'` and
`|q'(C_j) - q(C_j)| ≤ 2ℓ - 1` for every `j : J`. -/
theorem cacq_near_feasible_stable_matching {S C J : Type*} [Finite S] [Finite C] [Fintype J]
    (I : CACQInstance S C J) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hdeg : ∀ c : C, I.collegeDegree c ≤ ℓ) :
    ∃ (q' : J → ℕ) (M : I.edges → ℝ),
      (I.withCap q').IsIntegralMatching M ∧
      (I.withCap q').IsStable M ∧
      (∀ j : J, |(q' j : ℤ) - (I.cap j : ℤ)| ≤ 2 * (ℓ : ℤ) - 1) := by
  classical
  have := Fintype.ofFinite S
  -- Step 1: break ties in student and master preferences to strict orders.
  have hrefS_ex : ∀ s : S, ∃ p : WeakPref C,
      p.IsStrict ∧ ∀ c₁ c₂, (I.studentPref s).gt c₁ c₂ → p.gt c₁ c₂ :=
    fun s => (I.studentPref s).exists_strict_refinement
  have hrefM_ex : ∀ j : J, ∃ p : WeakPref S,
      p.IsStrict ∧ ∀ s₁ s₂, (I.masterPref j).gt s₁ s₂ → p.gt s₁ s₂ :=
    fun j => (I.masterPref j).exists_strict_refinement
  let sp : S → WeakPref C := fun s => (hrefS_ex s).choose
  let mp : J → WeakPref S := fun j => (hrefM_ex j).choose
  have hstrictS : ∀ s, (sp s).IsStrict := fun s => (hrefS_ex s).choose_spec.1
  have hrefS : ∀ s c₁ c₂, (I.studentPref s).gt c₁ c₂ → (sp s).gt c₁ c₂ :=
    fun s => (hrefS_ex s).choose_spec.2
  have hstrictM : ∀ j, (mp j).IsStrict := fun j => (hrefM_ex j).choose_spec.1
  have hrefM : ∀ j s₁ s₂, (I.masterPref j).gt s₁ s₂ → (mp j).gt s₁ s₂ :=
    fun j => (hrefM_ex j).choose_spec.2
  let I₁ : CACQInstance S C J := I.withPref sp mp
  -- Step 2: compute a Scarf-dominating extreme point `x*` of `I₁`.
  obtain ⟨xstar, hxExt, hxDom⟩ := I₁.exists_scarf_dominating_extremePoint hstrictS hstrictM
  have hxFr : I₁.IsFractionalMatching xstar :=
    (I₁.mem_nonnegPolyhedron_scarf_iff xstar).1 hxExt.1
  have hxPolyExt : xstar ∈ (I₁.cacqPolytope xstar Finset.univ xstar).extremePoints ℝ := by
    refine ⟨⟨fun e => (hxFr.1 e).1, fun e => (hxFr.1 e).2, hxFr.2.1, fun _ h => h,
      fun j _ => hxFr.2.2 j, fun _ _ h => h, fun _ h => h, fun _ h => h⟩,
      fun a ha b hb hseg => ?_⟩
    have hsub : I₁.cacqPolytope xstar Finset.univ xstar ⊆
        nonnegPolyhedron I₁.scarfMatrix I₁.scarfRHS := fun y hy =>
      (I₁.mem_nonnegPolyhedron_scarf_iff y).2
        ⟨fun e => ⟨hy.1 e, hy.2.1 e⟩, hy.2.2.1, fun j => hy.2.2.2.2.1 j (Finset.mem_univ j)⟩
    exact hxExt.2 (hsub ha) (hsub hb) hseg
  -- Step 3: run repaired Algorithm 2 iterative rounding loop.
  obtain ⟨sEnd, _steps, _hsteps, _htr, hz01, hzx0, hS1, hSle, hJbnd⟩ :=
    I₁.cacq_iterative_rounding_loop ℓ hℓ hdeg xstar (Fintype.card J)
      ⟨Finset.univ, xstar⟩ (by simp) hxPolyExt (fun _ h => h) (fun _ h => h)
      (fun j hj => absurd (Finset.mem_univ j) hj)
  -- Step 4: apply Lemma 3 (`rounding_stable`) and lift stability back to `I`.
  let q' : J → ℕ := I₁.roundedCap xstar sEnd.vec
  have hlem3 := I₁.rounding_stable hstrictM hxExt.1 hxDom hz01 hzx0 hS1 hSle
  refine ⟨q', sEnd.vec, hlem3.1,
    (I.withCap q').isStable_of_refinement sp mp hrefS hrefM hlem3.2, hJbnd⟩

/-! ## Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity witness for **Theorem 3**: the 18-student, 18-college
`CA-CQ` instance from `CACQInstance.cacq_literal_alg2_counterexample` (`ℓ = 4`, nonempty sets,
singletons present) satisfies all hypotheses of `cacq_near_feasible_stable_matching` and
`cacq_card_sets_le`. -/
theorem cacq_nonvacuity :
    ∃ (I : CACQInstance (Fin 6 × Fin 3) (Fin 6 × Fin 3)
        ((Fin 6 × Fin 3) ⊕ (Fin 6 × Fin 3) ⊕ Unit)),
      (∀ c, ∃ j, I.sets j = {c}) ∧
      (∀ c, I.collegeDegree c ≤ 4) ∧
      (∃ (q' : (Fin 6 × Fin 3) ⊕ (Fin 6 × Fin 3) ⊕ Unit → ℕ) (M : I.edges → ℝ),
        (I.withCap q').IsIntegralMatching M ∧
        (I.withCap q').IsStable M ∧
        (∀ j, |(q' j : ℤ) - (I.cap j : ℤ)| ≤ 7)) := by
  obtain ⟨I, _, _, _, _, _, hsing, hdeg, _⟩ := CACQInstance.cacq_literal_alg2_counterexample
  exact ⟨I, hsing, hdeg, cacq_near_feasible_stable_matching I 4 (by omega) hdeg⟩

end Papers.arxiv_2502_02503
