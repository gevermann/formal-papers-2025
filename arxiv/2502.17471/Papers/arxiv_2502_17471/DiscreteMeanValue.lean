module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilmos Totik, "The mean value property
   (corrected version)", arXiv:2502.17471 (v1), https://arxiv.org/abs/2502.17471. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.17471/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Relation
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Defs
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Mean Value Property and Maximum Principle

This module formalizes Sections 1 and 2 of Vilmos Totik's paper *The mean value property
(corrected version)* (`arXiv:2502.17471v1`), establishing:
- the discrete mean value property on `ℤ × ℤ` and on higher-dimensional integer lattices
  `Fin d → ℤ`, together with linearity, translation, and 90-degree rotation invariance, and the
  unbounded coordinate projection counterexample;
- the global minimum and maximum principles on `ℤ × ℤ` and the cofinite-limit corollary;
- lattice regions, exterior 4-neighbor boundaries, the finite-region maximum and minimum
  principles, boundary extrema bounds, and uniqueness of solutions to the discrete Dirichlet
  problem.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17471

/-! ### Section 1: Discrete Mean Value Property on Lattices -/

/-- A real-valued function on `ℤ × ℤ` satisfies the discrete mean value property at `p` if its
value at `p` is the arithmetic mean of its values at the four edge-adjacent lattice points. -/
def HasDiscreteMeanValueAt (f : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : Prop :=
  f p = (1 / 4 : ℝ) *
    (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1))

theorem hasDiscreteMeanValueAt_def (f : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    HasDiscreteMeanValueAt f p ↔
      f p = (1 / 4 : ℝ) *
        (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1)) :=
  Iff.rfl

@[simp]
theorem hasDiscreteMeanValueAt_iff (f : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    HasDiscreteMeanValueAt f p ↔
      f p = (4 : ℝ)⁻¹ *
        (f (p.1 - 1, p.2) + f (p.1 + 1, p.2) + f (p.1, p.2 - 1) + f (p.1, p.2 + 1)) := by
  rw [hasDiscreteMeanValueAt_def, one_div]

/-- A function on `ℤ × ℤ` has the discrete mean value property on a subset `G` if it has the
discrete mean value property at every point of `G`. -/
def HasDiscreteMeanValueOn (f : ℤ × ℤ → ℝ) (G : Set (ℤ × ℤ)) : Prop :=
  ∀ p ∈ G, HasDiscreteMeanValueAt f p

theorem hasDiscreteMeanValueOn_def (f : ℤ × ℤ → ℝ) (G : Set (ℤ × ℤ)) :
    HasDiscreteMeanValueOn f G ↔ ∀ p ∈ G, HasDiscreteMeanValueAt f p :=
  Iff.rfl

@[simp]
theorem hasDiscreteMeanValueOn_iff (f : ℤ × ℤ → ℝ) (G : Set (ℤ × ℤ)) :
    HasDiscreteMeanValueOn f G ↔ ∀ p ∈ G, HasDiscreteMeanValueAt f p :=
  Iff.rfl

/-- A function on `ℤ × ℤ` has the global discrete mean value property if it has the discrete mean
value property at every point of `ℤ × ℤ`. -/
def HasDiscreteMeanValue (f : ℤ × ℤ → ℝ) : Prop :=
  ∀ p : ℤ × ℤ, HasDiscreteMeanValueAt f p

theorem hasDiscreteMeanValue_def (f : ℤ × ℤ → ℝ) :
    HasDiscreteMeanValue f ↔ ∀ p : ℤ × ℤ, HasDiscreteMeanValueAt f p :=
  Iff.rfl

@[simp]
theorem hasDiscreteMeanValue_iff (f : ℤ × ℤ → ℝ) :
    HasDiscreteMeanValue f ↔ ∀ p : ℤ × ℤ, HasDiscreteMeanValueAt f p :=
  Iff.rfl

/-- A real-valued function on the `d`-dimensional integer lattice `Fin d → ℤ` (`1 ≤ d`) satisfies
the lattice mean value property if its value at every lattice point equals the average over its
`2 d` coordinate neighbors. -/
def HasLatticeMeanValue {d : ℕ} (f : (Fin d → ℤ) → ℝ) : Prop :=
  1 ≤ d ∧ ∀ x : Fin d → ℤ,
    f x = (1 / (2 * (d : ℝ))) *
      ∑ k : Fin d, (f (x - Pi.single k 1) + f (x + Pi.single k 1))

theorem hasLatticeMeanValue_def {d : ℕ} (f : (Fin d → ℤ) → ℝ) :
    HasLatticeMeanValue f ↔
      1 ≤ d ∧ ∀ x : Fin d → ℤ,
        f x = (1 / (2 * (d : ℝ))) *
          ∑ k : Fin d, (f (x - Pi.single k 1) + f (x + Pi.single k 1)) :=
  Iff.rfl

@[simp]
theorem hasLatticeMeanValue_iff {d : ℕ} (f : (Fin d → ℤ) → ℝ) :
    HasLatticeMeanValue f ↔
      1 ≤ d ∧ ∀ x : Fin d → ℤ,
        f x = (2 * (d : ℝ))⁻¹ *
          ∑ k : Fin d, (f (x - Pi.single k 1) + f (x + Pi.single k 1)) := by
  simp only [hasLatticeMeanValue_def, one_div]

theorem hasLatticeMeanValue_const {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    HasLatticeMeanValue (fun _ : Fin d → ℤ ↦ c) := by
  rw [hasLatticeMeanValue_def]
  refine ⟨hd, fun _ ↦ ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd_ne]
  ring

theorem HasLatticeMeanValue.add {d : ℕ} {f g : (Fin d → ℤ) → ℝ}
    (hf : HasLatticeMeanValue f) (hg : HasLatticeMeanValue g) :
    HasLatticeMeanValue (f + g) := by
  rw [hasLatticeMeanValue_def] at hf hg ⊢
  refine ⟨hf.1, fun x ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [hf.2 x, hg.2 x, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem HasLatticeMeanValue.smul {d : ℕ} {f : (Fin d → ℤ) → ℝ} (c : ℝ)
    (hf : HasLatticeMeanValue f) :
    HasLatticeMeanValue (c • f) := by
  rw [hasLatticeMeanValue_def] at hf ⊢
  refine ⟨hf.1, fun x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf.2 x, ← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- First-coordinate projection `f(i, j) = i` on `ℤ × ℤ`, used to show that the discrete mean
value property without boundedness does not force a function to be constant. -/
def coordProjFst (p : ℤ × ℤ) : ℝ :=
  (p.1 : ℝ)

theorem coordProjFst_def :
    coordProjFst = fun p : ℤ × ℤ ↦ (p.1 : ℝ) := by
  ext p
  simp only [coordProjFst]

@[simp]
theorem coordProjFst_apply (p : ℤ × ℤ) :
    coordProjFst p = (p.1 : ℝ) := by
  simp only [coordProjFst]

theorem hasDiscreteMeanValue_coordProjFst : HasDiscreteMeanValue coordProjFst := by
  intro p
  rw [hasDiscreteMeanValueAt_def]
  simp only [coordProjFst_apply, Int.cast_sub, Int.cast_add, Int.cast_one]
  ring

theorem coordProjFst_zero_ne_one : coordProjFst (0, 0) ≠ coordProjFst (1, 0) := by
  simp [coordProjFst_apply]

/-! #### Linearity and Symmetry Invariance -/

theorem HasDiscreteMeanValueAt.add {f g : ℤ × ℤ → ℝ} {p : ℤ × ℤ}
    (hf : HasDiscreteMeanValueAt f p) (hg : HasDiscreteMeanValueAt g p) :
    HasDiscreteMeanValueAt (f + g) p := by
  rw [hasDiscreteMeanValueAt_def] at hf hg ⊢
  simp only [Pi.add_apply]
  linarith

theorem HasDiscreteMeanValueAt.neg {f : ℤ × ℤ → ℝ} {p : ℤ × ℤ}
    (hf : HasDiscreteMeanValueAt f p) :
    HasDiscreteMeanValueAt (-f) p := by
  rw [hasDiscreteMeanValueAt_def] at hf ⊢
  simp only [Pi.neg_apply]
  linarith

theorem HasDiscreteMeanValueAt.sub {f g : ℤ × ℤ → ℝ} {p : ℤ × ℤ}
    (hf : HasDiscreteMeanValueAt f p) (hg : HasDiscreteMeanValueAt g p) :
    HasDiscreteMeanValueAt (f - g) p := by
  rw [hasDiscreteMeanValueAt_def] at hf hg ⊢
  simp only [Pi.sub_apply]
  linarith

theorem HasDiscreteMeanValueAt.smul {f : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (c : ℝ)
    (hf : HasDiscreteMeanValueAt f p) :
    HasDiscreteMeanValueAt (c • f) p := by
  rw [hasDiscreteMeanValueAt_def] at hf ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf]
  ring

theorem hasDiscreteMeanValueAt_const (c : ℝ) (p : ℤ × ℤ) :
    HasDiscreteMeanValueAt (fun _ : ℤ × ℤ ↦ c) p := by
  rw [hasDiscreteMeanValueAt_def]
  ring

theorem HasDiscreteMeanValueOn.add {f g : ℤ × ℤ → ℝ} {G : Set (ℤ × ℤ)}
    (hf : HasDiscreteMeanValueOn f G) (hg : HasDiscreteMeanValueOn g G) :
    HasDiscreteMeanValueOn (f + g) G :=
  fun p hp ↦ (hf p hp).add (hg p hp)

theorem HasDiscreteMeanValueOn.neg {f : ℤ × ℤ → ℝ} {G : Set (ℤ × ℤ)}
    (hf : HasDiscreteMeanValueOn f G) :
    HasDiscreteMeanValueOn (-f) G :=
  fun p hp ↦ (hf p hp).neg

theorem HasDiscreteMeanValueOn.sub {f g : ℤ × ℤ → ℝ} {G : Set (ℤ × ℤ)}
    (hf : HasDiscreteMeanValueOn f G) (hg : HasDiscreteMeanValueOn g G) :
    HasDiscreteMeanValueOn (f - g) G :=
  fun p hp ↦ (hf p hp).sub (hg p hp)

theorem HasDiscreteMeanValueOn.smul {f : ℤ × ℤ → ℝ} {G : Set (ℤ × ℤ)} (c : ℝ)
    (hf : HasDiscreteMeanValueOn f G) :
    HasDiscreteMeanValueOn (c • f) G :=
  fun p hp ↦ (hf p hp).smul c

theorem hasDiscreteMeanValueOn_const (c : ℝ) (G : Set (ℤ × ℤ)) :
    HasDiscreteMeanValueOn (fun _ : ℤ × ℤ ↦ c) G :=
  fun p _ ↦ hasDiscreteMeanValueAt_const c p

theorem HasDiscreteMeanValue.add {f g : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hg : HasDiscreteMeanValue g) :
    HasDiscreteMeanValue (f + g) :=
  fun p ↦ (hf p).add (hg p)

theorem HasDiscreteMeanValue.neg {f : ℤ × ℤ → ℝ} (hf : HasDiscreteMeanValue f) :
    HasDiscreteMeanValue (-f) :=
  fun p ↦ (hf p).neg

theorem HasDiscreteMeanValue.sub {f g : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hg : HasDiscreteMeanValue g) :
    HasDiscreteMeanValue (f - g) :=
  fun p ↦ (hf p).sub (hg p)

theorem HasDiscreteMeanValue.smul {f : ℤ × ℤ → ℝ} (c : ℝ) (hf : HasDiscreteMeanValue f) :
    HasDiscreteMeanValue (c • f) :=
  fun p ↦ (hf p).smul c

theorem hasDiscreteMeanValue_const (c : ℝ) :
    HasDiscreteMeanValue (fun _ : ℤ × ℤ ↦ c) :=
  fun p ↦ hasDiscreteMeanValueAt_const c p

theorem HasDiscreteMeanValueAt.translate {f : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (a b : ℤ)
    (hf : HasDiscreteMeanValueAt f (p.1 + a, p.2 + b)) :
    HasDiscreteMeanValueAt (fun q : ℤ × ℤ ↦ f (q.1 + a, q.2 + b)) p := by
  rw [hasDiscreteMeanValueAt_def] at hf ⊢
  have h1 : (p.1 - 1 + a, p.2 + b) = (p.1 + a - 1, p.2 + b) := by
    ext <;> ring
  have h2 : (p.1 + 1 + a, p.2 + b) = (p.1 + a + 1, p.2 + b) := by
    ext <;> ring
  have h3 : (p.1 + a, p.2 - 1 + b) = (p.1 + a, p.2 + b - 1) := by
    ext <;> ring
  have h4 : (p.1 + a, p.2 + 1 + b) = (p.1 + a, p.2 + b + 1) := by
    ext <;> ring
  rw [h1, h2, h3, h4]
  exact hf

theorem HasDiscreteMeanValue.translate {f : ℤ × ℤ → ℝ} (a b : ℤ)
    (hf : HasDiscreteMeanValue f) :
    HasDiscreteMeanValue (fun q : ℤ × ℤ ↦ f (q.1 + a, q.2 + b)) :=
  fun p ↦ (hf (p.1 + a, p.2 + b)).translate a b

theorem HasDiscreteMeanValueAt.rotate90 {f : ℤ × ℤ → ℝ} {p : ℤ × ℤ}
    (hf : HasDiscreteMeanValueAt f (-p.2, p.1)) :
    HasDiscreteMeanValueAt (fun q : ℤ × ℤ ↦ f (-q.2, q.1)) p := by
  rw [hasDiscreteMeanValueAt_def] at hf ⊢
  have h3 : (-(p.2 - 1), p.1) = (-p.2 + 1, p.1) := by
    ext <;> ring
  have h4 : (-(p.2 + 1), p.1) = (-p.2 - 1, p.1) := by
    ext <;> ring
  rw [h3, h4]
  linarith

theorem HasDiscreteMeanValue.rotate90 {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) :
    HasDiscreteMeanValue (fun q : ℤ × ℤ ↦ f (-q.2, q.1)) :=
  fun p ↦ (hf (-p.2, p.1)).rotate90

/-! ### Section 2: Lattice Regions, Boundaries, and Maximum Principles -/

/-- Four-neighbor (edge) adjacency on the planar integer lattice `ℤ × ℤ`. -/
def GridAdj (p q : ℤ × ℤ) : Prop :=
  (q = (p.1 - 1, p.2)) ∨ (q = (p.1 + 1, p.2)) ∨
    (q = (p.1, p.2 - 1)) ∨ (q = (p.1, p.2 + 1))

theorem gridAdj_def (p q : ℤ × ℤ) :
    GridAdj p q ↔
      (q = (p.1 - 1, p.2)) ∨ (q = (p.1 + 1, p.2)) ∨
        (q = (p.1, p.2 - 1)) ∨ (q = (p.1, p.2 + 1)) :=
  Iff.rfl

@[simp]
theorem gridAdj_iff (p q : ℤ × ℤ) :
    GridAdj p q ↔
      (q = (p.1 - 1, p.2)) ∨ (q = (p.1 + 1, p.2)) ∨
        (q = (p.1, p.2 - 1)) ∨ (q = (p.1, p.2 + 1)) :=
  Iff.rfl

theorem GridAdj.symm {p q : ℤ × ℤ} (h : GridAdj p q) : GridAdj q p := by
  rw [gridAdj_def] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · right; left; ext <;> ring
  · left; ext <;> ring
  · right; right; right; ext <;> ring
  · right; right; left; ext <;> ring

theorem gridAdj_comm {p q : ℤ × ℤ} : GridAdj p q ↔ GridAdj q p :=
  ⟨GridAdj.symm, GridAdj.symm⟩

/-- Reachability between lattice points by 4-neighbor steps remaining inside `G`. -/
def GridWalkIn (G : Set (ℤ × ℤ)) : ℤ × ℤ → ℤ × ℤ → Prop :=
  Relation.ReflTransGen (fun a b ↦ a ∈ G ∧ b ∈ G ∧ GridAdj a b)

theorem gridWalkIn_def (G : Set (ℤ × ℤ)) :
    GridWalkIn G = Relation.ReflTransGen (fun a b ↦ a ∈ G ∧ b ∈ G ∧ GridAdj a b) := by
  ext p q
  simp only [GridWalkIn]

@[simp]
theorem gridWalkIn_iff (G : Set (ℤ × ℤ)) (p q : ℤ × ℤ) :
    GridWalkIn G p q ↔
      Relation.ReflTransGen (fun a b ↦ a ∈ G ∧ b ∈ G ∧ GridAdj a b) p q := by
  simp only [GridWalkIn]

theorem GridWalkIn.refl {G : Set (ℤ × ℤ)} (p : ℤ × ℤ) : GridWalkIn G p p :=
  Relation.ReflTransGen.refl

theorem GridWalkIn.step {G : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (ha : a ∈ G) (hb : b ∈ G) (hadj : GridAdj a b) : GridWalkIn G a b :=
  Relation.ReflTransGen.single ⟨ha, hb, hadj⟩

theorem GridWalkIn.trans {G : Set (ℤ × ℤ)} {p q r : ℤ × ℤ}
    (hpq : GridWalkIn G p q) (hqr : GridWalkIn G q r) : GridWalkIn G p r :=
  Relation.ReflTransGen.trans hpq hqr

theorem GridWalkIn.symm {G : Set (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hpq : GridWalkIn G p q) : GridWalkIn G q p := by
  induction hpq with
  | refl => exact GridWalkIn.refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, hadj⟩
    exact (GridWalkIn.step hb ha hadj.symm).trans ih

/-- A subset `G` of `ℤ × ℤ` is a lattice region if it is nonempty and any two points of `G` can be
connected by a 4-neighbor walk inside `G`. -/
def IsGridRegion (G : Set (ℤ × ℤ)) : Prop :=
  G.Nonempty ∧ ∀ p ∈ G, ∀ q ∈ G, GridWalkIn G p q

theorem isGridRegion_def (G : Set (ℤ × ℤ)) :
    IsGridRegion G ↔ G.Nonempty ∧ ∀ p ∈ G, ∀ q ∈ G, GridWalkIn G p q :=
  Iff.rfl

@[simp]
theorem isGridRegion_iff (G : Set (ℤ × ℤ)) :
    IsGridRegion G ↔ G.Nonempty ∧ ∀ p ∈ G, ∀ q ∈ G, GridWalkIn G p q :=
  Iff.rfl

/-- The exterior boundary `∂G` of `G ⊆ ℤ × ℤ`, consisting of lattice points outside `G` that are
4-neighbor adjacent to at least one point of `G`. -/
def gridBoundary (G : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {q | q ∉ G ∧ ∃ p ∈ G, GridAdj p q}

theorem gridBoundary_def (G : Set (ℤ × ℤ)) :
    gridBoundary G = {q | q ∉ G ∧ ∃ p ∈ G, GridAdj p q} := by
  ext q
  simp only [gridBoundary]

@[simp]
theorem mem_gridBoundary_iff (G : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    q ∈ gridBoundary G ↔ q ∉ G ∧ ∃ p ∈ G, GridAdj p q := by
  simp only [gridBoundary, Set.mem_ofPred_eq]

private def gridNeighbors (p : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1)}

private theorem gridNeighbors_finite (p : ℤ × ℤ) : (gridNeighbors p).Finite := by
  unfold gridNeighbors
  exact (((Set.finite_singleton _).insert _).insert _).insert _

theorem gridBoundary_finite {G : Set (ℤ × ℤ)} (hG : G.Finite) :
    (gridBoundary G).Finite := by
  refine (hG.biUnion (fun p _ ↦ gridNeighbors_finite p)).subset ?_
  intro q hq
  rw [mem_gridBoundary_iff] at hq
  rcases hq with ⟨_, p, hp, hadj⟩
  refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
  rw [gridAdj_def] at hadj
  unfold gridNeighbors
  rcases hadj with rfl | rfl | rfl | rfl <;> simp

theorem gridBoundary_nonempty {G : Set (ℤ × ℤ)} (hG : G.Finite) (hne : G.Nonempty) :
    (gridBoundary G).Nonempty := by
  obtain ⟨p₀, hp₀f, hmax⟩ := hG.toFinset.exists_max_image Prod.fst (hG.toFinset_nonempty.mpr hne)
  have hp₀ : p₀ ∈ G := hG.mem_toFinset.mp hp₀f
  refine ⟨(p₀.1 + 1, p₀.2), ?_⟩
  rw [mem_gridBoundary_iff]
  refine ⟨?_, p₀, hp₀, ?_⟩
  · intro hmem
    have hle := hmax (p₀.1 + 1, p₀.2) (hG.mem_toFinset.mpr hmem)
    dsimp at hle
    linarith
  · rw [gridAdj_def]
    right; left; rfl

/-! #### Neighbor Propagation and Global Maximum/Minimum Principles (Theorem 1) -/

private theorem eq_of_hasDiscreteMeanValueAt_of_le {f : ℤ × ℤ → ℝ} {p q : ℤ × ℤ} {M : ℝ}
    (hf : HasDiscreteMeanValueAt f p)
    (hle : ∀ r, GridAdj p r → f r ≤ M)
    (hpM : f p = M) (hadj : GridAdj p q) :
    f q = M := by
  rw [hasDiscreteMeanValueAt_def] at hf
  have h1 : f (p.1 - 1, p.2) ≤ M := hle _ (by rw [gridAdj_def]; left; rfl)
  have h2 : f (p.1 + 1, p.2) ≤ M := hle _ (by rw [gridAdj_def]; right; left; rfl)
  have h3 : f (p.1, p.2 - 1) ≤ M := hle _ (by rw [gridAdj_def]; right; right; left; rfl)
  have h4 : f (p.1, p.2 + 1) ≤ M := hle _ (by rw [gridAdj_def]; right; right; right; rfl)
  rw [gridAdj_def] at hadj
  rcases hadj with rfl | rfl | rfl | rfl <;> linarith

private theorem walk_eq_of_le {G : Set (ℤ × ℤ)} {f : ℤ × ℤ → ℝ} {p₀ p : ℤ × ℤ} {M : ℝ}
    (hf : HasDiscreteMeanValueOn f G)
    (hbound : ∀ q ∈ G ∪ gridBoundary G, f q ≤ M)
    (hp₀M : f p₀ = M) (hwalk : GridWalkIn G p₀ p) :
    f p = M := by
  induction hwalk with
  | refl => exact hp₀M
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, _, hadj⟩
    refine eq_of_hasDiscreteMeanValueAt_of_le (hf _ ha) ?_ ih hadj
    intro r har
    by_cases hrG : r ∈ G
    · exact hbound r (Or.inl hrG)
    · exact hbound r (Or.inr ⟨hrG, _, ha, har⟩)

private theorem gridWalkIn_univ_horizontal (a b y : ℤ) :
    GridWalkIn Set.univ (a, y) (b, y) := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (b - a)
  · have hb : b = a + (n : ℤ) := by linarith
    clear hn
    subst hb
    induction n with
    | zero =>
      simpa using GridWalkIn.refl (G := Set.univ) (a, y)
    | succ k ih =>
      have hstep : GridWalkIn Set.univ (a + (k : ℤ), y) (a + ((k + 1 : ℕ) : ℤ), y) := by
        refine GridWalkIn.step (Set.mem_univ _) (Set.mem_univ _) ?_
        rw [gridAdj_def]
        right; left
        ext <;> push_cast <;> ring
      exact ih.trans hstep
  · have hb : b = a - (n : ℤ) := by linarith
    clear hn
    subst hb
    induction n with
    | zero =>
      simpa using GridWalkIn.refl (G := Set.univ) (a, y)
    | succ k ih =>
      have hstep : GridWalkIn Set.univ (a - (k : ℤ), y) (a - ((k + 1 : ℕ) : ℤ), y) := by
        refine GridWalkIn.step (Set.mem_univ _) (Set.mem_univ _) ?_
        rw [gridAdj_def]
        left
        ext <;> push_cast <;> ring
      exact ih.trans hstep

private theorem gridWalkIn_univ_vertical (x a b : ℤ) :
    GridWalkIn Set.univ (x, a) (x, b) := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (b - a)
  · have hb : b = a + (n : ℤ) := by linarith
    clear hn
    subst hb
    induction n with
    | zero =>
      simpa using GridWalkIn.refl (G := Set.univ) (x, a)
    | succ k ih =>
      have hstep : GridWalkIn Set.univ (x, a + (k : ℤ)) (x, a + ((k + 1 : ℕ) : ℤ)) := by
        refine GridWalkIn.step (Set.mem_univ _) (Set.mem_univ _) ?_
        rw [gridAdj_def]
        right; right; right
        ext <;> push_cast <;> ring
      exact ih.trans hstep
  · have hb : b = a - (n : ℤ) := by linarith
    clear hn
    subst hb
    induction n with
    | zero =>
      simpa using GridWalkIn.refl (G := Set.univ) (x, a)
    | succ k ih =>
      have hstep : GridWalkIn Set.univ (x, a - (k : ℤ)) (x, a - ((k + 1 : ℕ) : ℤ)) := by
        refine GridWalkIn.step (Set.mem_univ _) (Set.mem_univ _) ?_
        rw [gridAdj_def]
        right; right; left
        ext <;> push_cast <;> ring
      exact ih.trans hstep

theorem gridWalkIn_univ (p q : ℤ × ℤ) : GridWalkIn Set.univ p q :=
  (gridWalkIn_univ_horizontal p.1 q.1 p.2).trans (gridWalkIn_univ_vertical q.1 p.2 q.2)

/-- Theorem 1 (Maximum Principle): if `f : ℤ × ℤ → ℝ` satisfies the discrete mean value property
on all of `ℤ × ℤ` and attains a global maximum, then `f` is constant. -/
theorem discrete_max_principle {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hmax : ∃ p₀ : ℤ × ℤ, ∀ p : ℤ × ℤ, f p ≤ f p₀) :
    ∀ p q : ℤ × ℤ, f p = f q := by
  rcases hmax with ⟨p₀, hp₀⟩
  have hconst : ∀ p : ℤ × ℤ, f p = f p₀ := fun p ↦
    walk_eq_of_le (G := Set.univ) (fun r _ ↦ hf r) (fun r _ ↦ hp₀ r) rfl (gridWalkIn_univ p₀ p)
  intro p q
  rw [hconst p, hconst q]

/-- Theorem 1 (Minimum Principle): if `f : ℤ × ℤ → ℝ` satisfies the discrete mean value property
on all of `ℤ × ℤ` and attains a global minimum, then `f` is constant. -/
theorem discrete_min_principle {f : ℤ × ℤ → ℝ}
    (hf : HasDiscreteMeanValue f) (hmin : ∃ p₀ : ℤ × ℤ, ∀ p : ℤ × ℤ, f p₀ ≤ f p) :
    ∀ p q : ℤ × ℤ, f p = f q := by
  have hmax : ∃ p₀ : ℤ × ℤ, ∀ p : ℤ × ℤ, (-f) p ≤ (-f) p₀ := by
    rcases hmin with ⟨p₀, hp₀⟩
    exact ⟨p₀, fun p ↦ neg_le_neg (hp₀ p)⟩
  intro p q
  have hneg := discrete_max_principle hf.neg hmax p q
  simp only [Pi.neg_apply, neg_inj] at hneg
  exact hneg

private theorem exists_global_max_of_tendsto_cofinite_of_gt {f : ℤ × ℤ → ℝ} {α : ℝ}
    (ht : Filter.Tendsto f Filter.cofinite (nhds α))
    {p₀ : ℤ × ℤ} (hgt : α < f p₀) :
    ∃ p₁ : ℤ × ℤ, ∀ p : ℤ × ℤ, f p ≤ f p₁ := by
  set ε : ℝ := (f p₀ - α) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hev : ∀ᶠ p : ℤ × ℤ in Filter.cofinite, f p < α + ε :=
    ht (Iio_mem_nhds (by linarith))
  have hfin : {p : ℤ × ℤ | α + ε ≤ f p}.Finite := by
    rw [Filter.eventually_cofinite] at hev
    simpa only [not_lt] using hev
  have hne : {p : ℤ × ℤ | α + ε ≤ f p}.Nonempty :=
    ⟨p₀, by dsimp [ε]; linarith⟩
  obtain ⟨p₁, hp₁f, hp₁max⟩ := hfin.toFinset.exists_max_image f (hfin.toFinset_nonempty.mpr hne)
  have hp₁S : α + ε ≤ f p₁ := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hp₁f
  refine ⟨p₁, fun p ↦ ?_⟩
  by_cases hpS : α + ε ≤ f p
  · exact hp₁max p (hfin.mem_toFinset.mpr hpS)
  · push Not at hpS
    exact le_trans (le_of_lt hpS) hp₁S

/-- Corollary of Theorem 1: if `f : ℤ × ℤ → ℝ` satisfies the discrete mean value property on
`ℤ × ℤ` and converges to `α` along the cofinite filter, then `f p = α` for all `p`. -/
theorem constant_of_discreteMeanValue_tendsto_cofinite {f : ℤ × ℤ → ℝ} {α : ℝ}
    (hf : HasDiscreteMeanValue f)
    (ht : Filter.Tendsto f Filter.cofinite (nhds α)) :
    ∀ p : ℤ × ℤ, f p = α := by
  intro p
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨p₁, hp₁⟩ := exists_global_max_of_tendsto_cofinite_of_gt ht.neg (by simp; linarith)
    have hconst : ∀ q : ℤ × ℤ, f q = f p₁ := by
      intro q
      have h := discrete_max_principle hf.neg ⟨p₁, hp₁⟩ q p₁
      simp only [Pi.neg_apply, neg_inj] at h
      exact h
    have hev : ∀ᶠ q : ℤ × ℤ in Filter.cofinite, f q ≠ f p₁ :=
      ht (IsOpen.mem_nhds isOpen_ne (by rw [← hconst p]; exact Ne.symm hne))
    obtain ⟨q, hq⟩ := hev.exists
    exact hq (hconst q)
  · obtain ⟨p₁, hp₁⟩ := exists_global_max_of_tendsto_cofinite_of_gt ht hgt
    have hconst : ∀ q : ℤ × ℤ, f q = f p₁ := fun q ↦
      discrete_max_principle hf ⟨p₁, hp₁⟩ q p₁
    have hev : ∀ᶠ q : ℤ × ℤ in Filter.cofinite, f q ≠ f p₁ :=
      ht (IsOpen.mem_nhds isOpen_ne (by rw [← hconst p]; exact Ne.symm hne))
    obtain ⟨q, hq⟩ := hev.exists
    exact hq (hconst q)

/-! #### Theorem 2: Finite-Region Maximum/Minimum Principles & Dirichlet Uniqueness -/

/-- Theorem 2 (Finite-Region Maximum Principle): if `f` has the discrete mean value property on a
finite lattice region `G` and attains its maximum over `G ∪ gridBoundary G` at a point of `G`,
then `f` is constant on `G ∪ gridBoundary G`. -/
theorem finite_region_discrete_max_principle {G : Set (ℤ × ℤ)} {f : ℤ × ℤ → ℝ}
    (_hG : G.Finite) (hreg : IsGridRegion G) (hf : HasDiscreteMeanValueOn f G)
    (hmax : ∃ p₀ ∈ G, ∀ q ∈ G ∪ gridBoundary G, f q ≤ f p₀) :
    ∀ p ∈ G ∪ gridBoundary G, ∀ q ∈ G ∪ gridBoundary G, f p = f q := by
  rcases hmax with ⟨p₀, hp₀G, hp₀max⟩
  have hconst : ∀ q ∈ G ∪ gridBoundary G, f q = f p₀ := by
    intro q hq
    rcases hq with hqG | hqB
    · exact walk_eq_of_le hf hp₀max rfl (hreg.2 p₀ hp₀G q hqG)
    · rw [mem_gridBoundary_iff] at hqB
      rcases hqB with ⟨_, r, hrG, har⟩
      have hr : f r = f p₀ := walk_eq_of_le hf hp₀max rfl (hreg.2 p₀ hp₀G r hrG)
      refine eq_of_hasDiscreteMeanValueAt_of_le (hf r hrG) ?_ hr har
      intro s hrs
      by_cases hsG : s ∈ G
      · exact hp₀max s (Or.inl hsG)
      · exact hp₀max s (Or.inr ⟨hsG, r, hrG, hrs⟩)
  intro p hp q hq
  rw [hconst p hp, hconst q hq]

/-- Theorem 2 (Finite-Region Minimum Principle): if `f` has the discrete mean value property on a
finite lattice region `G` and attains its minimum over `G ∪ gridBoundary G` at a point of `G`,
then `f` is constant on `G ∪ gridBoundary G`. -/
theorem finite_region_discrete_min_principle {G : Set (ℤ × ℤ)} {f : ℤ × ℤ → ℝ}
    (hG : G.Finite) (hreg : IsGridRegion G) (hf : HasDiscreteMeanValueOn f G)
    (hmin : ∃ p₀ ∈ G, ∀ q ∈ G ∪ gridBoundary G, f p₀ ≤ f q) :
    ∀ p ∈ G ∪ gridBoundary G, ∀ q ∈ G ∪ gridBoundary G, f p = f q := by
  have hmax : ∃ p₀ ∈ G, ∀ q ∈ G ∪ gridBoundary G, (-f) q ≤ (-f) p₀ := by
    rcases hmin with ⟨p₀, hp₀G, hp₀min⟩
    exact ⟨p₀, hp₀G, fun q hq ↦ neg_le_neg (hp₀min q hq)⟩
  intro p hp q hq
  have hneg := finite_region_discrete_max_principle hG hreg hf.neg hmax p hp q hq
  simp only [Pi.neg_apply, neg_inj] at hneg
  exact hneg

/-- Every value of a discrete-harmonic function on a finite lattice region `G` is bounded above
by the maximum of `f` on the exterior boundary `gridBoundary G`. -/
theorem max_le_boundary_of_discreteMeanValueOn {G : Set (ℤ × ℤ)} {f : ℤ × ℤ → ℝ}
    (hG : G.Finite) (hreg : IsGridRegion G) (hbne : (gridBoundary G).Nonempty)
    (hf : HasDiscreteMeanValueOn f G) :
    ∃ b ∈ gridBoundary G, ∀ p ∈ G, f p ≤ f b := by
  have hB_fin : (gridBoundary G).Finite := gridBoundary_finite hG
  have hunion_fin : (G ∪ gridBoundary G).Finite := hG.union hB_fin
  have hunion_ne : (G ∪ gridBoundary G).Nonempty := hreg.1.inl
  obtain ⟨m, hm_f, hm_max⟩ :=
    hunion_fin.toFinset.exists_max_image f (hunion_fin.toFinset_nonempty.mpr hunion_ne)
  have hm_mem : m ∈ G ∪ gridBoundary G := hunion_fin.mem_toFinset.mp hm_f
  obtain ⟨b, hb_f, hb_max⟩ :=
    hB_fin.toFinset.exists_max_image f (hB_fin.toFinset_nonempty.mpr hbne)
  have hbB : b ∈ gridBoundary G := hB_fin.mem_toFinset.mp hb_f
  refine ⟨b, hbB, fun p hpG ↦ ?_⟩
  rcases hm_mem with hmG | hmB
  · have hm_ub : ∀ q ∈ G ∪ gridBoundary G, f q ≤ f m := fun q hq ↦
      hm_max q (hunion_fin.mem_toFinset.mpr hq)
    have hconst := finite_region_discrete_max_principle hG hreg hf ⟨m, hmG, hm_ub⟩
    have hpm : f p = f m := hconst p (Or.inl hpG) m (Or.inl hmG)
    have hbm : f b = f m := hconst b (Or.inr hbB) m (Or.inl hmG)
    linarith
  · exact le_trans (hm_max p (hunion_fin.mem_toFinset.mpr (Or.inl hpG)))
      (hb_max m (hB_fin.mem_toFinset.mpr hmB))

/-- Every value of a discrete-harmonic function on a finite lattice region `G` is bounded below
by the minimum of `f` on the exterior boundary `gridBoundary G`. -/
theorem min_ge_boundary_of_discreteMeanValueOn {G : Set (ℤ × ℤ)} {f : ℤ × ℤ → ℝ}
    (hG : G.Finite) (hreg : IsGridRegion G) (hbne : (gridBoundary G).Nonempty)
    (hf : HasDiscreteMeanValueOn f G) :
    ∃ b ∈ gridBoundary G, ∀ p ∈ G, f b ≤ f p := by
  obtain ⟨b, hbB, hb_max⟩ := max_le_boundary_of_discreteMeanValueOn hG hreg hbne hf.neg
  refine ⟨b, hbB, fun p hpG ↦ ?_⟩
  have h := hb_max p hpG
  simp only [Pi.neg_apply, neg_le_neg_iff] at h
  exact h

/-- A function with the discrete mean value property on a finite lattice region `G` that vanishes
on `gridBoundary G` must vanish identically on `G ∪ gridBoundary G`. -/
theorem discrete_dirichlet_eq_zero_of_boundary_eq_zero {G : Set (ℤ × ℤ)} {f : ℤ × ℤ → ℝ}
    (hG : G.Finite) (hreg : IsGridRegion G) (hbne : (gridBoundary G).Nonempty)
    (hf : HasDiscreteMeanValueOn f G)
    (hbdry : ∀ q ∈ gridBoundary G, f q = 0) :
    ∀ p ∈ G ∪ gridBoundary G, f p = 0 := by
  intro p hp
  rcases hp with hpG | hpB
  · obtain ⟨b₁, hb₁B, hb₁_max⟩ := max_le_boundary_of_discreteMeanValueOn hG hreg hbne hf
    obtain ⟨b₂, hb₂B, hb₂_min⟩ := min_ge_boundary_of_discreteMeanValueOn hG hreg hbne hf
    have hle : f p ≤ 0 := hbdry b₁ hb₁B ▸ hb₁_max p hpG
    have hge : 0 ≤ f p := hbdry b₂ hb₂B ▸ hb₂_min p hpG
    linarith
  · exact hbdry p hpB

/-- Uniqueness of the discrete Dirichlet problem: two functions with the discrete mean value
property on a finite lattice region `G` that agree on `gridBoundary G` must agree on all of
`G ∪ gridBoundary G`. -/
theorem discrete_dirichlet_unique {G : Set (ℤ × ℤ)} {f₁ f₂ : ℤ × ℤ → ℝ}
    (hG : G.Finite) (hreg : IsGridRegion G) (hbne : (gridBoundary G).Nonempty)
    (hf₁ : HasDiscreteMeanValueOn f₁ G) (hf₂ : HasDiscreteMeanValueOn f₂ G)
    (hbdry : Set.EqOn f₁ f₂ (gridBoundary G)) :
    Set.EqOn f₁ f₂ (G ∪ gridBoundary G) := by
  intro p hp
  have hzero := discrete_dirichlet_eq_zero_of_boundary_eq_zero hG hreg hbne (hf₁.sub hf₂)
    (fun q hq ↦ sub_eq_zero.mpr (hbdry hq)) p hp
  simp only [Pi.sub_apply, sub_eq_zero] at hzero
  exact hzero

end Papers.arxiv_2502_17471
