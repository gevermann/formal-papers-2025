module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Akitaya, Matias Korman, Frederick
   Stock, "Input-Sensitive Reconfiguration of Sliding Cubes", arXiv:2507.04170,
   https://arxiv.org/abs/2507.04170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Sliding Cubes: Core Definitions and Basic Properties

Core definitions from Section 2 (`sec:def`) and Section 3.3 (`sec:fix`) of Hugo Akitaya,
Matias Korman, and Frederick Stock, *"Input-Sensitive Reconfiguration of Sliding Cubes"*
(`arXiv:2507.04170`, `main.tex`).

## Main definitions

- `Cell`, `Config`, `Dir`: 3D integer lattice cells, finite cube configurations, and axis steps.
- `l1Norm`, `l1Dist`, `Adjacent`, `adjGraph`, `IsConnected`, `IsArticulate`, `IsNonarticulate`:
  $L_1$ metric, face-adjacency graph, connectivity, and articulation (`main.tex:224-254`).
- `IsSlide`, `IsConvexTransition`, `ValidMove`, `IsValidTrace`, `InPlaceTrace`:
  single-backbone sliding and convex-transition moves and in-place traces (`main.tex:200,236-249`).
- `IsPositiveOrthant`, `HasOriginCorner`, `InBBox`, `DistLeOneBBox`: orthant and bounding-box
  predicates (`main.tex:200,256`).
- `Dominates`, `IsBelow`, `IsCompactCell`, `IsQuasiCompactCell`, `IsCompact`, `IsQuasiCompact`:
  dominance, compactness, and quasi-compactness (`main.tex:267-271`).
- `InUnboundedComp`, `IsOuterBoundary`: unbounded complement component and outer boundary
  (`main.tex:231-232`).
- `slice`, `IsCluster`, `IsExtremalCluster`, `HorizSquare`, `IsFixable`: slice graph clusters,
  extremal clusters, horizontal squares $\square(p)$, and fixable stragglers
  (`main.tex:258-271,558-559`).

## Main results

- Reversibility (`ValidMove.symm`, `IsValidTrace.reverse`), cardinality preservation,
  direction characterizations of slides and convex transitions, connectivity of nonempty compact
  configurations (`IsCompact.isConnected`), and unconditional movability of every nonarticulate
  module with an empty neighbor (`IsNonarticulate.isMovable_of_empty_neighbor`).
-/

public section

namespace Papers.arxiv_2507_04170

/-- A unit-cube cell in the 3D integer lattice `ℤ³`, indexed by its corner closest to the origin. -/
public abbrev Cell : Type := ℤ × ℤ × ℤ

/-- A finite configuration of unit-cube modules in `ℤ³`. -/
public abbrev Config : Type := Finset Cell

/-- The six cardinal axis directions in `ℤ³`. -/
inductive Dir : Type
  | posX
  | negX
  | posY
  | negY
  | posZ
  | negZ
  deriving DecidableEq, Repr

namespace Dir

/-- The list of all six cardinal directions. -/
def all : List Dir := [posX, negX, posY, negY, posZ, negZ]

/-- Every direction belongs to `Dir.all`. -/
theorem mem_all (d : Dir) : d ∈ all := by
  cases d <;> simp [all]

/-- The opposite direction of `d`. -/
def neg : Dir → Dir
  | posX => negX
  | negX => posX
  | posY => negY
  | negY => posY
  | posZ => negZ
  | negZ => posZ

@[simp] theorem neg_neg (d : Dir) : d.neg.neg = d := by
  cases d <;> rfl

theorem neg_ne_self (d : Dir) : d.neg ≠ d := by
  cases d <;> decide

/-- Two cardinal directions are orthogonal iff they are neither equal nor opposite. -/
def Perp (d₁ d₂ : Dir) : Prop := d₁ ≠ d₂ ∧ d₁ ≠ d₂.neg

instance decidablePerp (d₁ d₂ : Dir) : Decidable (Perp d₁ d₂) :=
  inferInstanceAs (Decidable (d₁ ≠ d₂ ∧ d₁ ≠ d₂.neg))

theorem Perp.symm {d₁ d₂ : Dir} (h : Perp d₁ d₂) : Perp d₂ d₁ := by
  cases d₁ <;> cases d₂ <;> simp_all [Perp, neg]

theorem Perp.neg_left {d₁ d₂ : Dir} (h : Perp d₁ d₂) : Perp d₁.neg d₂ := by
  cases d₁ <;> cases d₂ <;> simp_all [Perp, neg]

theorem Perp.neg_right {d₁ d₂ : Dir} (h : Perp d₁ d₂) : Perp d₁ d₂.neg := by
  cases d₁ <;> cases d₂ <;> simp_all [Perp, neg]

/-- The unit lattice displacement corresponding to direction `d`. -/
def vec : Dir → Cell
  | posX => (1, 0, 0)
  | negX => (-1, 0, 0)
  | posY => (0, 1, 0)
  | negY => (0, -1, 0)
  | posZ => (0, 0, 1)
  | negZ => (0, 0, -1)

/-- Translate a cell `c` by one unit in direction `d`. -/
def step (d : Dir) (c : Cell) : Cell :=
  (c.1 + d.vec.1, c.2.1 + d.vec.2.1, c.2.2 + d.vec.2.2)

@[simp] theorem step_posX (c : Cell) : posX.step c = (c.1 + 1, c.2.1, c.2.2) := by
  simp [step, vec]

@[simp] theorem step_negX (c : Cell) : negX.step c = (c.1 - 1, c.2.1, c.2.2) := by
  simp [step, vec]; omega

@[simp] theorem step_posY (c : Cell) : posY.step c = (c.1, c.2.1 + 1, c.2.2) := by
  simp [step, vec]

@[simp] theorem step_negY (c : Cell) : negY.step c = (c.1, c.2.1 - 1, c.2.2) := by
  simp [step, vec]; omega

@[simp] theorem step_posZ (c : Cell) : posZ.step c = (c.1, c.2.1, c.2.2 + 1) := by
  simp [step, vec]

@[simp] theorem step_negZ (c : Cell) : negZ.step c = (c.1, c.2.1, c.2.2 - 1) := by
  simp [step, vec]; omega

@[simp] theorem step_neg_step (d : Dir) (c : Cell) : d.neg.step (d.step c) = c := by
  cases d <;> simp [step, vec, neg]

theorem step_comm (d₁ d₂ : Dir) (c : Cell) : d₁.step (d₂.step c) = d₂.step (d₁.step c) := by
  simp only [step]
  exact Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

theorem step_injective (d : Dir) : Function.Injective d.step := by
  intro a b h
  have := congrArg d.neg.step h
  simpa using this

theorem step_ne_self (d : Dir) (c : Cell) : d.step c ≠ c := by
  rcases c with ⟨x, y, z⟩
  cases d <;> simp only [step, vec, ne_eq, Prod.mk.injEq] <;> omega

theorem step_inj_dir {d₁ d₂ : Dir} {c : Cell} (h : d₁.step c = d₂.step c) : d₁ = d₂ := by
  rcases c with ⟨x, y, z⟩
  cases d₁ <;> cases d₂ <;> simp only [step, vec, Prod.mk.injEq] at h <;> first | rfl | omega

/-- Two orthogonal steps from `c` never return to `c`. -/
theorem step_perp_ne_self {u v : Dir} (hperp : u.Perp v) (c : Cell) : u.step (v.step c) ≠ c := by
  rcases c with ⟨x, y, z⟩
  cases u <;> cases v <;> simp [Perp, neg, step, vec, Prod.mk.injEq] at hperp ⊢

/-- Every direction admits an orthogonal direction. -/
theorem exists_perp (d : Dir) : ∃ v : Dir, Perp d v := by
  cases d with
  | posX | negX => exact ⟨posY, by decide⟩
  | posY | negY => exact ⟨posX, by decide⟩
  | posZ | negZ => exact ⟨posX, by decide⟩

end Dir

/-- The $L_1$ norm `‖m‖₁ = |x| + |y| + |z|` of a cell (`main.tex:253-254`). -/
def l1Norm (c : Cell) : ℕ :=
  c.1.natAbs + c.2.1.natAbs + c.2.2.natAbs

theorem l1Norm_mk (x y z : ℤ) : l1Norm (x, y, z) = x.natAbs + y.natAbs + z.natAbs := by
  simp [l1Norm]

/-- The $L_1$ (Manhattan) distance `‖u - v‖₁` between two cells. -/
def l1Dist (u v : Cell) : ℕ :=
  (u.1 - v.1).natAbs + (u.2.1 - v.2.1).natAbs + (u.2.2 - v.2.2).natAbs

theorem l1Dist_mk (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ) :
    l1Dist (x₁, y₁, z₁) (x₂, y₂, z₂) =
      (x₁ - x₂).natAbs + (y₁ - y₂).natAbs + (z₁ - z₂).natAbs := by
  simp [l1Dist]

@[simp] theorem l1Dist_self (u : Cell) : l1Dist u u = 0 := by
  simp [l1Dist]

theorem l1Dist_comm (u v : Cell) : l1Dist u v = l1Dist v u := by
  simp only [l1Dist]
  have h1 : (u.1 - v.1).natAbs = (v.1 - u.1).natAbs := by omega
  have h2 : (u.2.1 - v.2.1).natAbs = (v.2.1 - u.2.1).natAbs := by omega
  have h3 : (u.2.2 - v.2.2).natAbs = (v.2.2 - u.2.2).natAbs := by omega
  omega

theorem l1Dist_eq_zero_iff (u v : Cell) : l1Dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    rcases u with ⟨ux, uy, uz⟩
    rcases v with ⟨vx, vy, vz⟩
    simp only [l1Dist] at h
    have : ux = vx ∧ uy = vy ∧ uz = vz := by omega
    rcases this with ⟨rfl, rfl, rfl⟩
    rfl
  · rintro rfl; exact l1Dist_self _

theorem l1Dist_le_add_l1Norm (u v : Cell) : l1Dist u v ≤ l1Norm u + l1Norm v := by
  simp only [l1Dist, l1Norm]; omega

/-- Two cells are face-adjacent iff their $L_1$ distance is `1` (`main.tex:227`). -/
def Adjacent (u v : Cell) : Prop := l1Dist u v = 1

instance decidableAdjacent (u v : Cell) : Decidable (Adjacent u v) :=
  inferInstanceAs (Decidable (l1Dist u v = 1))

theorem adjacent_comm (u v : Cell) : Adjacent u v ↔ Adjacent v u := by
  simp [Adjacent, l1Dist_comm]

theorem Adjacent.symm {u v : Cell} (h : Adjacent u v) : Adjacent v u :=
  (adjacent_comm u v).mp h

theorem Adjacent.ne {u v : Cell} (h : Adjacent u v) : u ≠ v := by
  rintro rfl
  simp [Adjacent] at h

theorem adjacent_step (d : Dir) (c : Cell) : Adjacent c (d.step c) := by
  cases d <;> simp [Adjacent, l1Dist, Dir.step, Dir.vec]

theorem adjacent_iff_exists_dir (u v : Cell) : Adjacent u v ↔ ∃ d : Dir, v = d.step u := by
  constructor
  · intro h
    simp only [Adjacent, l1Dist] at h
    rcases u with ⟨ux, uy, uz⟩
    rcases v with ⟨vx, vy, vz⟩
    dsimp only at h
    by_cases hx : vx = ux + 1
    · refine ⟨.posX, ?_⟩; simp only [Dir.step_posX]; ext <;> dsimp <;> omega
    by_cases hx' : vx = ux - 1
    · refine ⟨.negX, ?_⟩; simp only [Dir.step_negX]; ext <;> dsimp <;> omega
    by_cases hy : vy = uy + 1
    · refine ⟨.posY, ?_⟩; simp only [Dir.step_posY]; ext <;> dsimp <;> omega
    by_cases hy' : vy = uy - 1
    · refine ⟨.negY, ?_⟩; simp only [Dir.step_negY]; ext <;> dsimp <;> omega
    by_cases hz : vz = uz + 1
    · refine ⟨.posZ, ?_⟩; simp only [Dir.step_posZ]; ext <;> dsimp <;> omega
    · refine ⟨.negZ, ?_⟩; simp only [Dir.step_negZ]; ext <;> dsimp <;> omega
  · rintro ⟨d, rfl⟩
    exact adjacent_step d u

/-- The face-adjacency graph `G_C` of a configuration `C` (`main.tex:227`). -/
def adjGraph (C : Config) : SimpleGraph C where
  Adj u v := Adjacent u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

theorem adjGraph_adj_iff (C : Config) (u v : C) :
    (adjGraph C).Adj u v ↔ Adjacent u.1 v.1 := by
  simp [adjGraph]

/-- A configuration `C` is connected iff its adjacency graph `G_C` is connected (`main.tex:228`). -/
def IsConnected (C : Config) : Prop := (adjGraph C).Connected

theorem isConnected_iff (C : Config) :
    IsConnected C ↔ C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C,
      Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) u v := by
  constructor
  · intro h
    have h' : (adjGraph C).Connected := h
    have hne : C.Nonempty := by
      rcases h'.nonempty with ⟨⟨x, hx⟩⟩
      exact ⟨x, hx⟩
    refine ⟨hne, fun u hu v hv ↦ ?_⟩
    have hreach : (adjGraph C).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := h' ⟨u, hu⟩ ⟨v, hv⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    have : ∀ (a b : C), Relation.ReflTransGen (adjGraph C).Adj a b →
        Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | @tail p q _ hstep ih => exact ih.tail ⟨p.2, q.2, (adjGraph_adj_iff C p q).mp hstep⟩
    exact this ⟨u, hu⟩ ⟨v, hv⟩ hreach
  · rintro ⟨⟨x₀, hx₀⟩, hpath⟩
    have : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have hrt := hpath u hu v hv
    have lift : ∀ {a b : Cell},
        Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) a b →
        (ha : a ∈ C) → (hb : b ∈ C) →
        Relation.ReflTransGen (adjGraph C).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | tail _ hstep ih =>
        intro ha hb
        rcases hstep with ⟨hc, _, hadj⟩
        exact (ih ha hc).tail ((adjGraph_adj_iff C _ _).mpr hadj)
    exact lift hrt hu hv

theorem IsConnected.nonempty {C : Config} (h : IsConnected C) : C.Nonempty :=
  ((isConnected_iff C).mp h).1

theorem isConnected_singleton (c : Cell) : IsConnected ({c} : Config) := by
  rw [isConnected_iff]
  refine ⟨⟨c, Finset.mem_singleton_self c⟩, ?_⟩
  intro u hu v hv
  rw [Finset.mem_singleton] at hu hv
  subst hu; subst hv
  exact .refl

/-- Inserting a cell adjacent to a connected configuration keeps it connected. -/
theorem IsConnected.insert_of_adj {C : Config} (hC : IsConnected C) {b a : Cell}
    (ha : a ∈ C) (hab : Adjacent a b) : IsConnected (insert b C) := by
  rw [isConnected_iff] at hC ⊢
  refine ⟨⟨a, Finset.mem_insert_of_mem ha⟩, fun u hu v hv ↦ ?_⟩
  have lift : ∀ {x y : Cell},
      Relation.ReflTransGen (fun p q ↦ p ∈ C ∧ q ∈ C ∧ Adjacent p q) x y →
      Relation.ReflTransGen (fun p q ↦ p ∈ insert b C ∧ q ∈ insert b C ∧ Adjacent p q) x y := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact ih.tail ⟨Finset.mem_insert_of_mem hstep.1, Finset.mem_insert_of_mem hstep.2.1,
        hstep.2.2⟩
  have to_a : ∀ w ∈ insert b C,
      Relation.ReflTransGen (fun p q ↦ p ∈ insert b C ∧ q ∈ insert b C ∧ Adjacent p q) w a := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwb | hwC
    · subst hwb
      exact Relation.ReflTransGen.single
        ⟨Finset.mem_insert_self _ C, Finset.mem_insert_of_mem ha, hab.symm⟩
    · exact lift (hC.2 w hwC a ha)
  have from_a : ∀ w ∈ insert b C,
      Relation.ReflTransGen (fun p q ↦ p ∈ insert b C ∧ q ∈ insert b C ∧ Adjacent p q) a w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwb | hwC
    · subst hwb
      exact Relation.ReflTransGen.single
        ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ C, hab⟩
    · exact lift (hC.2 a ha w hwC)
  exact (to_a u hu).trans (from_a v hv)

/-- A module is articulate (a cut vertex of `G_C`) iff removing it disconnects `C`
(`main.tex:228`). -/
def IsArticulate (C : Config) (m : Cell) : Prop :=
  m ∈ C ∧ ¬ IsConnected (C.erase m)

/-- A module is nonarticulate iff it lies in `C` and `C \ {m}` is connected (`main.tex:228`). -/
def IsNonarticulate (C : Config) (m : Cell) : Prop :=
  m ∈ C ∧ IsConnected (C.erase m)

/-- A valid slide move from `a` to `b` in configuration `C` (`main.tex:236-242`). -/
def IsSlide (C : Config) (a b : Cell) : Prop :=
  a ∈ C ∧ b ∉ C ∧ Adjacent a b ∧ IsConnected (C.erase a) ∧
    ∃ a' ∈ C.erase a, ∃ b' ∈ C.erase a,
      Adjacent a a' ∧ Adjacent b b' ∧ Adjacent a' b'

/-- A valid convex transition from `a` to `b` in configuration `C` (`main.tex:236-243`). -/
def IsConvexTransition (C : Config) (a b : Cell) : Prop :=
  a ∈ C ∧ b ∉ C ∧ a ≠ b ∧ IsConnected (C.erase a) ∧
    ∃ c ∈ C.erase a, ∃ d, d ∉ C ∧ c ≠ d ∧
      Adjacent c a ∧ Adjacent c b ∧ Adjacent d a ∧ Adjacent d b

/-- A module is movable if it can execute a slide or a convex transition (`main.tex:249`). -/
def IsMovable (C : Config) (a : Cell) : Prop :=
  ∃ b, IsSlide C a b ∨ IsConvexTransition C a b

/-- Direction characterization of slides. -/
theorem isSlide_iff_dir (C : Config) (a b : Cell) :
    IsSlide C a b ↔
      a ∈ C ∧ b ∉ C ∧ IsConnected (C.erase a) ∧
        ∃ u v : Dir, u.Perp v ∧ b = u.step a ∧ v.step a ∈ C ∧ u.step (v.step a) ∈ C := by
  constructor
  · rintro ⟨ha, hb, hab, hconn, a', ha', b', hb', haa', hbb', ha'b'⟩
    refine ⟨ha, hb, hconn, ?_⟩
    obtain ⟨u, rfl⟩ := (adjacent_iff_exists_dir a b).mp hab
    obtain ⟨v, rfl⟩ := (adjacent_iff_exists_dir a a').mp haa'
    obtain ⟨w, rfl⟩ := (adjacent_iff_exists_dir (u.step a) b').mp hbb'
    have hva : v.step a ∈ C := Finset.mem_of_mem_erase ha'
    have hwa : w.step (u.step a) ∈ C := Finset.mem_of_mem_erase hb'
    have hvu : v ≠ u := by rintro rfl; exact hb hva
    have hwu : w ≠ u.neg := by
      rintro rfl
      rw [Dir.step_neg_step] at hb'
      exact (Finset.notMem_erase a C) hb'
    have hperp_wv : u.Perp v ∧ w = v := by
      simp only [Adjacent, l1Dist] at ha'b'
      cases u <;> cases v <;> cases w <;>
        simp [Dir.Perp, Dir.neg, Dir.step, Dir.vec] at ha'b' hvu hwu ⊢
      all_goals omega
    rcases hperp_wv with ⟨hperp, hwv⟩
    subst hwv
    rw [Dir.step_comm] at hwa
    exact ⟨u, w, hperp, rfl, hva, hwa⟩
  · rintro ⟨ha, hb, hconn, u, v, hperp, rfl, hva, huva⟩
    refine ⟨ha, hb, adjacent_step u a, hconn, v.step a, ?_, u.step (v.step a), ?_,
      adjacent_step v a, ?_, adjacent_step u (v.step a)⟩
    · exact Finset.mem_erase.mpr ⟨Dir.step_ne_self v a, hva⟩
    · exact Finset.mem_erase.mpr ⟨Dir.step_perp_ne_self hperp a, huva⟩
    · rw [Dir.step_comm]
      exact adjacent_step v (u.step a)

/-- Direction characterization of convex transitions. -/
theorem isConvexTransition_iff_dir (C : Config) (a b : Cell) :
    IsConvexTransition C a b ↔
      a ∈ C ∧ b ∉ C ∧ IsConnected (C.erase a) ∧
        ∃ u v : Dir, u.Perp v ∧ u.step a ∈ C ∧ v.step a ∉ C ∧ b = u.step (v.step a) := by
  constructor
  · rintro ⟨ha, hb, hab, hconn, c, hc, d, hd, hcd, hca, hcb, hda, hdb⟩
    refine ⟨ha, hb, hconn, ?_⟩
    obtain ⟨u, rfl⟩ := (adjacent_iff_exists_dir a c).mp hca.symm
    obtain ⟨v, rfl⟩ := (adjacent_iff_exists_dir a d).mp hda.symm
    obtain ⟨w, rfl⟩ := (adjacent_iff_exists_dir (u.step a) b).mp hcb
    have huC : u.step a ∈ C := Finset.mem_of_mem_erase hc
    have huv : u ≠ v := by rintro rfl; exact hd huC
    have hperp_w : u.Perp v ∧ w = v := by
      simp only [Adjacent, l1Dist] at hdb
      cases u <;> cases v <;> cases w <;>
        simp [Dir.Perp, Dir.neg, Dir.step, Dir.vec] at hdb hab hcd huv ⊢
      all_goals omega
    rcases hperp_w with ⟨hperp, hwv⟩
    subst hwv
    refine ⟨u, w, hperp, huC, hd, ?_⟩
    rw [Dir.step_comm]
  · rintro ⟨ha, hb, hconn, u, v, hperp, huC, hvC, rfl⟩
    have hba : u.step (v.step a) ≠ a := Dir.step_perp_ne_self hperp a
    have hcd : u.step a ≠ v.step a := by
      intro h; exact hvC (h ▸ huC)
    refine ⟨ha, hb, hba.symm, hconn, u.step a,
      Finset.mem_erase.mpr ⟨Dir.step_ne_self u a, huC⟩,
      v.step a, hvC, hcd,
      (adjacent_step u a).symm, ?_, (adjacent_step v a).symm, adjacent_step u (v.step a)⟩
    rw [Dir.step_comm]
    exact adjacent_step v (u.step a)

/-- Every nonarticulate module with at least one empty neighbor is unconditionally movable. -/
theorem IsNonarticulate.isMovable_of_empty_neighbor {C : Config} {a : Cell}
    (hna : IsNonarticulate C a) (hconn : IsConnected C) {e : Cell}
    (heC : e ∉ C) (hae : Adjacent a e) : IsMovable C a := by
  obtain ⟨u, rfl⟩ := (adjacent_iff_exists_dir a e).mp hae
  obtain ⟨x, hx⟩ := hna.2.nonempty
  have hxC : x ∈ C := Finset.mem_of_mem_erase hx
  have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
  have hreach := ((isConnected_iff C).mp hconn).2 a hna.1 x hxC
  have hex_nbr : ∃ w : Dir, w.step a ∈ C := by
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd rfl hxa
    | head hstep _ =>
      obtain ⟨w, hw⟩ := (adjacent_iff_exists_dir a _).mp hstep.2.2
      exact ⟨w, hw ▸ hstep.2.1⟩
  obtain ⟨w, hwC⟩ := hex_nbr
  have hwu : w ≠ u := by rintro rfl; exact heC hwC
  by_cases hperp : u.Perp w
  · by_cases hduw : u.step (w.step a) ∈ C
    · exact ⟨u.step a, Or.inl ((isSlide_iff_dir C a (u.step a)).mpr
        ⟨hna.1, heC, hna.2, u, w, hperp, rfl, hwC, hduw⟩)⟩
    · exact ⟨w.step (u.step a), Or.inr ((isConvexTransition_iff_dir C a (w.step (u.step a))).mpr
        ⟨hna.1, by rwa [Dir.step_comm], hna.2, w, u, hperp.symm, hwC, heC, rfl⟩)⟩
  · have hweq : w = u.neg := by
      cases u <;> cases w <;> simp [Dir.Perp, Dir.neg] at hperp hwu ⊢
    subst hweq
    obtain ⟨v, huv⟩ := Dir.exists_perp u
    by_cases hvC : v.step a ∈ C
    · by_cases hduv : u.step (v.step a) ∈ C
      · exact ⟨u.step a, Or.inl ((isSlide_iff_dir C a (u.step a)).mpr
          ⟨hna.1, heC, hna.2, u, v, huv, rfl, hvC, hduv⟩)⟩
      · exact ⟨v.step (u.step a), Or.inr ((isConvexTransition_iff_dir C a (v.step (u.step a))).mpr
          ⟨hna.1, by rwa [Dir.step_comm], hna.2, v, u, huv.symm, hvC, heC, rfl⟩)⟩
    · by_cases hdv : v.step (u.neg.step a) ∈ C
      · exact ⟨v.step a, Or.inl ((isSlide_iff_dir C a (v.step a)).mpr
          ⟨hna.1, hvC, hna.2, v, u.neg, huv.symm.neg_right, rfl, hwC, hdv⟩)⟩
      · exact ⟨u.neg.step (v.step a),
          Or.inr ((isConvexTransition_iff_dir C a (u.neg.step (v.step a))).mpr
            ⟨hna.1, by rwa [Dir.step_comm], hna.2, u.neg, v, huv.neg_left, hwC, hvC, rfl⟩)⟩

/-- A single valid move in the sliding-cube model (`main.tex:236-244`). -/
def ValidMove (C C' : Config) : Prop :=
  ∃ a b, (IsSlide C a b ∨ IsConvexTransition C a b) ∧ C' = insert b (C.erase a)

theorem ValidMove.card_eq {C C' : Config} (h : ValidMove C C') : C'.card = C.card := by
  rcases h with ⟨a, b, hmv, rfl⟩
  have ha : a ∈ C := by rcases hmv with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact ha
  have hb : b ∉ C := by rcases hmv with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> exact hb
  have hbe : b ∉ C.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hbe, Finset.card_erase_of_mem ha]
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

theorem ValidMove.isConnected_target {C C' : Config} (h : ValidMove C C') : IsConnected C' := by
  rcases h with ⟨a, b, hmv, rfl⟩
  rcases hmv with ⟨_, _, _, hconn, _, _, b', hb', _, hbb', _⟩ |
      ⟨_, _, _, hconn, c, hc, _, _, _, _, hcb, _, _⟩
  · exact hconn.insert_of_adj hb' hbb'.symm
  · exact hconn.insert_of_adj hc hcb

theorem ValidMove.isConnected_inter {C C' : Config} (h : ValidMove C C') :
    IsConnected (C ∩ C') := by
  rcases h with ⟨a, b, hmv, rfl⟩
  have hb : b ∉ C := by rcases hmv with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> exact hb
  have hconn : IsConnected (C.erase a) := by
    rcases hmv with ⟨_, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> exact hc
  have hinter : C ∩ insert b (C.erase a) = C.erase a := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxC, rfl | ⟨hxa, _⟩⟩
      · exact absurd hxC hb
      · exact ⟨hxa, hxC⟩
    · rintro ⟨hxa, hxC⟩
      exact ⟨hxC, Or.inr ⟨hxa, hxC⟩⟩
  rwa [hinter]

/-- Every valid sliding-cube move is reversible (`main.tex:275`). -/
theorem ValidMove.symm {C C' : Config} (h : ValidMove C C') : ValidMove C' C := by
  rcases h with ⟨a, b, hmv, rfl⟩
  have hswap : ∀ {x y : Cell}, x ∈ C → y ∉ C →
      (insert y (C.erase x)).erase y = C.erase x ∧ insert x (C.erase x) = C := by
    intro x y hx hy
    constructor
    · exact Finset.erase_insert (fun h ↦ hy (Finset.mem_of_mem_erase h))
    · exact Finset.insert_erase hx
  rcases hmv with hslide | hconv
  · obtain ⟨ha, hb, hconn, u, v, hperp, rfl, hva, huva⟩ := (isSlide_iff_dir C a b).mp hslide
    have ⟨her, hins⟩ := hswap ha hb
    refine ⟨u.step a, a, Or.inl ?_, ?_⟩
    · rw [isSlide_iff_dir]
      refine ⟨Finset.mem_insert_self _ _, ?_, by rwa [her], u.neg, v, hperp.neg_left,
        by simp, ?_, ?_⟩
      · intro ha'
        rcases Finset.mem_insert.mp ha' with heq | hmem
        · exact Dir.step_ne_self u a heq.symm
        · exact Finset.notMem_erase a C hmem
      · rw [Dir.step_comm]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨Dir.step_perp_ne_self hperp a, huva⟩)
      · rw [Dir.step_comm, Dir.step_neg_step]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Dir.step_ne_self v a, hva⟩)
    · rw [her, hins]
  · obtain ⟨ha, hb, hconn, u, v, hperp, huC, hvC, rfl⟩ :=
      (isConvexTransition_iff_dir C a b).mp hconv
    have ⟨her, hins⟩ := hswap ha hb
    refine ⟨u.step (v.step a), a, Or.inr ?_, ?_⟩
    · rw [isConvexTransition_iff_dir]
      have hba : u.step (v.step a) ≠ a := Dir.step_perp_ne_self hperp a
      refine ⟨Finset.mem_insert_self _ _, ?_, by rwa [her], v.neg, u.neg,
        hperp.symm.neg_left.neg_right, ?_, ?_, ?_⟩
      · intro ha'
        rcases Finset.mem_insert.mp ha' with heq | hmem
        · exact hba heq.symm
        · exact Finset.notMem_erase a C hmem
      · rw [Dir.step_comm, Dir.step_neg_step]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Dir.step_ne_self u a, huC⟩)
      · rw [Dir.step_neg_step]
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her'
        · exact Dir.step_ne_self u (v.step a) heq.symm
        · exact hvC (Finset.mem_of_mem_erase her')
      · rw [Dir.step_neg_step, Dir.step_neg_step]
    · rw [her, hins]

/-- A valid reconfiguration trace is a nonempty list of configurations whose consecutive pairs
are valid moves. -/
def IsValidTrace : List Config → Prop
  | [] => False
  | [_] => True
  | C₁ :: C₂ :: rest => ValidMove C₁ C₂ ∧ IsValidTrace (C₂ :: rest)

theorem isValidTrace_singleton (C : Config) : IsValidTrace [C] := trivial

theorem isValidTrace_cons_cons {C₁ C₂ : Config} {rest : List Config} :
    IsValidTrace (C₁ :: C₂ :: rest) ↔ ValidMove C₁ C₂ ∧ IsValidTrace (C₂ :: rest) := Iff.rfl

theorem IsValidTrace.nonempty {trace : List Config} (h : IsValidTrace trace) : trace ≠ [] := by
  rintro rfl; exact h

/-- Concatenating two valid traces that meet at a common endpoint yields a valid trace. -/
theorem IsValidTrace.append_tail {t₁ t₂ : List Config} {C : Config}
    (h₁ : IsValidTrace t₁) (h₂ : IsValidTrace t₂)
    (hend : t₁.getLast? = some C) (hstart : t₂.head? = some C) :
    IsValidTrace (t₁ ++ t₂.tail) := by
  induction t₁ with
  | nil => exact False.elim h₁
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hend
      subst hend
      cases t₂ with
      | nil => exact False.elim h₂
      | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hstart
        subst hstart
        simpa using h₂
    | cons b bs =>
      rcases h₁ with ⟨hstep, hrest⟩
      have hend' : (b :: bs).getLast? = some C := by simpa using hend
      have hrec := ih hrest hend'
      cases t₂ with
      | nil => exact False.elim h₂
      | cons c cs =>
        exact ⟨hstep, hrec⟩

/-- Reversing a valid trace yields a valid trace. -/
theorem IsValidTrace.reverse {trace : List Config} (h : IsValidTrace trace) :
    IsValidTrace trace.reverse := by
  induction trace with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil => exact trivial
    | cons b bs =>
      rcases h with ⟨hab, hrest⟩
      have hrev := ih hrest
      have hlast : (b :: bs).reverse.getLast? = some b := by simp
      have hpair : IsValidTrace [b, a] := ⟨hab.symm, trivial⟩
      have hcat := hrev.append_tail hpair hlast (by simp)
      simpa [List.reverse_cons] using hcat

/-- Number of moves in a trace (`length - 1`). -/
def traceMoves (trace : List Config) : ℕ := trace.length - 1

theorem traceMoves_append_tail {t₁ t₂ : List Config} (h₁ : t₁ ≠ []) (h₂ : t₂ ≠ []) :
    traceMoves (t₁ ++ t₂.tail) = traceMoves t₁ + traceMoves t₂ := by
  cases t₁ with
  | nil => exact absurd rfl h₁
  | cons _ _ =>
    cases t₂ with
    | nil => exact absurd rfl h₂
    | cons _ _ => simp [traceMoves]

/-- All cells lie in the nonnegative orthant `x, y, z ≥ 0` (`main.tex:256`). -/
def IsPositiveOrthant (C : Config) : Prop :=
  ∀ c ∈ C, 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2

/-- Nonnegative orthant with the minimum corner of the bounding box at `(0,0,0)`
(`main.tex:256`). -/
def HasOriginCorner (C : Config) : Prop :=
  IsPositiveOrthant C ∧
    (∃ c ∈ C, c.1 = 0) ∧ (∃ c ∈ C, c.2.1 = 0) ∧ (∃ c ∈ C, c.2.2 = 0)

/-- Cell `c` lies inside the axis-aligned bounding box of `S`. -/
def InBBox (S : Config) (c : Cell) : Prop :=
  (∃ a ∈ S, a.1 ≤ c.1) ∧ (∃ b ∈ S, c.1 ≤ b.1) ∧
  (∃ a ∈ S, a.2.1 ≤ c.2.1) ∧ (∃ b ∈ S, c.2.1 ≤ b.2.1) ∧
  (∃ a ∈ S, a.2.2 ≤ c.2.2) ∧ (∃ b ∈ S, c.2.2 ≤ b.2.2)

instance decidableInBBox (S : Config) (c : Cell) : Decidable (InBBox S c) :=
  inferInstanceAs (Decidable
    ((∃ a ∈ S, a.1 ≤ c.1) ∧ (∃ b ∈ S, c.1 ≤ b.1) ∧
     (∃ a ∈ S, a.2.1 ≤ c.2.1) ∧ (∃ b ∈ S, c.2.1 ≤ b.2.1) ∧
     (∃ a ∈ S, a.2.2 ≤ c.2.2) ∧ (∃ b ∈ S, c.2.2 ≤ b.2.2)))

/-- Cell `c` lies within $L_\infty$ distance `1` of the bounding box of `S` (`main.tex:200`). -/
def DistLeOneBBox (S : Config) (c : Cell) : Prop :=
  (∃ a ∈ S, a.1 - 1 ≤ c.1) ∧ (∃ b ∈ S, c.1 ≤ b.1 + 1) ∧
  (∃ a ∈ S, a.2.1 - 1 ≤ c.2.1) ∧ (∃ b ∈ S, c.2.1 ≤ b.2.1 + 1) ∧
  (∃ a ∈ S, a.2.2 - 1 ≤ c.2.2) ∧ (∃ b ∈ S, c.2.2 ≤ b.2.2 + 1)

theorem InBBox.distLeOneBBox {S : Config} {c : Cell} (h : InBBox S c) : DistLeOneBBox S c := by
  rcases h with ⟨⟨a1, ha1, h1⟩, ⟨b1, hb1, h2⟩, ⟨a2, ha2, h3⟩, ⟨b2, hb2, h4⟩,
    ⟨a3, ha3, h5⟩, ⟨b3, hb3, h6⟩⟩
  exact ⟨⟨a1, ha1, by omega⟩, ⟨b1, hb1, by omega⟩, ⟨a2, ha2, by omega⟩,
    ⟨b2, hb2, by omega⟩, ⟨a3, ha3, by omega⟩, ⟨b3, hb3, by omega⟩⟩

theorem InBBox.mono {S T : Config} (hST : S ⊆ T) {c : Cell} (h : InBBox S c) : InBBox T c := by
  rcases h with ⟨⟨a1, ha1, h1⟩, ⟨b1, hb1, h2⟩, ⟨a2, ha2, h3⟩, ⟨b2, hb2, h4⟩,
    ⟨a3, ha3, h5⟩, ⟨b3, hb3, h6⟩⟩
  exact ⟨⟨a1, hST ha1, h1⟩, ⟨b1, hST hb1, h2⟩, ⟨a2, hST ha2, h3⟩,
    ⟨b2, hST hb2, h4⟩, ⟨a3, hST ha3, h5⟩, ⟨b3, hST hb3, h6⟩⟩

theorem mem_inBBox {S : Config} {c : Cell} (hc : c ∈ S) : InBBox S c :=
  ⟨⟨c, hc, le_rfl⟩, ⟨c, hc, le_rfl⟩, ⟨c, hc, le_rfl⟩,
    ⟨c, hc, le_rfl⟩, ⟨c, hc, le_rfl⟩, ⟨c, hc, le_rfl⟩⟩

/-- In-place reconfiguration trace with at most `K` modules outside the bounding box of `C₁ ∪ C₂`,
all at distance at most `1` from that bounding box (`main.tex:200`). -/
def InPlaceTrace (C₁ C₂ : Config) (K : ℕ) (trace : List Config) : Prop :=
  ∀ C ∈ trace,
    (∀ c ∈ C, DistLeOneBBox (C₁ ∪ C₂) c) ∧
    (C.filter (fun c ↦ ¬ InBBox (C₁ ∪ C₂) c)).card ≤ K

/-- Cell `c` dominates cell `c'` if `c'` lies in the axis-aligned box spanned by `(0,0,0)` and
`c` (`main.tex:267`). -/
def Dominates (c c' : Cell) : Prop :=
  min 0 c.1 ≤ c'.1 ∧ c'.1 ≤ max 0 c.1 ∧
  min 0 c.2.1 ≤ c'.2.1 ∧ c'.2.1 ≤ max 0 c.2.1 ∧
  min 0 c.2.2 ≤ c'.2.2 ∧ c'.2.2 ≤ max 0 c.2.2

instance decidableDominates (c c' : Cell) : Decidable (Dominates c c') :=
  inferInstanceAs (Decidable (min 0 c.1 ≤ c'.1 ∧ c'.1 ≤ max 0 c.1 ∧
    min 0 c.2.1 ≤ c'.2.1 ∧ c'.2.1 ≤ max 0 c.2.1 ∧
    min 0 c.2.2 ≤ c'.2.2 ∧ c'.2.2 ≤ max 0 c.2.2))

theorem dominates_iff_of_nonneg {c c' : Cell}
    (hx : 0 ≤ c.1) (hy : 0 ≤ c.2.1) (hz : 0 ≤ c.2.2) :
    Dominates c c' ↔
      0 ≤ c'.1 ∧ c'.1 ≤ c.1 ∧ 0 ≤ c'.2.1 ∧ c'.2.1 ≤ c.2.1 ∧ 0 ≤ c'.2.2 ∧ c'.2.2 ≤ c.2.2 := by
  simp [Dominates, min_eq_left hx, max_eq_right hx, min_eq_left hy, max_eq_right hy,
    min_eq_left hz, max_eq_right hz]

theorem dominates_refl (c : Cell) : Dominates c c := by
  simp only [Dominates]
  refine ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _,
    min_le_right _ _, le_max_right _ _⟩

theorem dominates_trans {a b c : Cell} (hab : Dominates a b) (hbc : Dominates b c) :
    Dominates a c := by
  simp only [Dominates] at hab hbc ⊢
  omega

theorem l1Norm_le_of_dominates {a b : Cell} (h : Dominates a b) : l1Norm b ≤ l1Norm a := by
  simp only [Dominates] at h
  simp only [l1Norm]
  omega

theorem l1Norm_lt_of_dominates_ne {a b : Cell} (h : Dominates a b) (hne : b ≠ a) :
    l1Norm b < l1Norm a := by
  simp only [Dominates] at h
  simp only [l1Norm]
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by_, bz⟩
  dsimp only at h ⊢
  by_contra hge
  have : bx = ax ∧ by_ = ay ∧ bz = az := by omega
  rcases this with ⟨rfl, rfl, rfl⟩
  exact hne rfl

/-- Cell `c'` is strictly below `c` (`main.tex:267`). -/
def IsBelow (c' c : Cell) : Prop :=
  c'.1 = c.1 ∧ c'.2.1 = c.2.1 ∧ c'.2.2 < c.2.2

instance decidableIsBelow (c' c : Cell) : Decidable (IsBelow c' c) :=
  inferInstanceAs (Decidable (c'.1 = c.1 ∧ c'.2.1 = c.2.1 ∧ c'.2.2 < c.2.2))

/-- A module `m` is compact if every cell dominated by `m` is occupied (`main.tex:269`). -/
def IsCompactCell (C : Config) (m : Cell) : Prop :=
  ∀ c', Dominates m c' → c' ∈ C

/-- A module `m` is quasi-compact if every cell dominated by `m` and not below `m` is occupied
(`main.tex:270`). -/
def IsQuasiCompactCell (C : Config) (m : Cell) : Prop :=
  ∀ c', Dominates m c' → ¬ IsBelow c' m → c' ∈ C

theorem IsCompactCell.isQuasiCompactCell {C : Config} {m : Cell} (h : IsCompactCell C m) :
    IsQuasiCompactCell C m := fun c' hd _ ↦ h c' hd

/-- A configuration is compact if every module in it is compact (`main.tex:270`). -/
def IsCompact (C : Config) : Prop := ∀ m ∈ C, IsCompactCell C m

/-- A configuration is quasi-compact if every module in it is quasi-compact (`main.tex:270`). -/
def IsQuasiCompact (C : Config) : Prop := ∀ m ∈ C, IsQuasiCompactCell C m

theorem IsCompact.isQuasiCompact {C : Config} (h : IsCompact C) : IsQuasiCompact C :=
  fun m hm ↦ (h m hm).isQuasiCompactCell

/-- Every nonempty compact configuration in the nonnegative orthant contains `(0,0,0)`. -/
theorem IsCompact.origin_mem {C : Config} (hC : IsCompact C) (hne : C.Nonempty) :
    (0, 0, 0) ∈ C := by
  obtain ⟨m, hm⟩ := hne
  apply hC m hm
  simp only [Dominates]
  omega

/-- Every nonempty compact configuration in the nonnegative orthant is connected. -/
theorem IsCompact.isConnected {C : Config} (hC : IsCompact C) (hpos : IsPositiveOrthant C)
    (hne : C.Nonempty) : IsConnected C := by
  rw [isConnected_iff]
  have h0 : (0, 0, 0) ∈ C := hC.origin_mem hne
  refine ⟨hne, fun u hu v hv ↦ ?_⟩
  have to_origin : ∀ k : ℕ, ∀ w ∈ C, l1Norm w = k →
      Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) w (0, 0, 0) := by
    intro k
    induction k with
    | zero =>
      intro w hw hk
      have hw0 : w = (0, 0, 0) := by
        rcases w with ⟨wx, wy, wz⟩
        simp only [l1Norm] at hk
        have : wx = 0 ∧ wy = 0 ∧ wz = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl⟩; rfl
      subst hw0; exact .refl
    | succ k ih =>
      intro w hw hk
      obtain ⟨hx, hy, hz⟩ := hpos w hw
      have hstep : ∃ w', w' ∈ C ∧ Adjacent w w' ∧ l1Norm w' = k := by
        by_cases hx0 : 0 < w.1
        · refine ⟨(w.1 - 1, w.2.1, w.2.2), hC w hw _ ?_, ?_, ?_⟩
          · rw [dominates_iff_of_nonneg hx hy hz]; dsimp only; omega
          · simp [Adjacent, l1Dist]
          · simp only [l1Norm] at hk ⊢; omega
        · by_cases hy0 : 0 < w.2.1
          · refine ⟨(w.1, w.2.1 - 1, w.2.2), hC w hw _ ?_, ?_, ?_⟩
            · rw [dominates_iff_of_nonneg hx hy hz]; dsimp only; omega
            · simp [Adjacent, l1Dist]
            · simp only [l1Norm] at hk ⊢; omega
          · refine ⟨(w.1, w.2.1, w.2.2 - 1), hC w hw _ ?_, ?_, ?_⟩
            · rw [dominates_iff_of_nonneg hx hy hz]
              simp only [l1Norm] at hk; dsimp only; omega
            · simp [Adjacent, l1Dist]
            · simp only [l1Norm] at hk ⊢; omega
      obtain ⟨w', hw'C, hadj, hk'⟩ := hstep
      exact Relation.ReflTransGen.head ⟨hw, hw'C, hadj⟩ (ih w' hw'C hk')
  have hsymm : ∀ {a b : Cell},
      Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) a b →
      Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih
  exact (to_origin (l1Norm u) u hu rfl).trans (hsymm (to_origin (l1Norm v) v hv rfl))

/-- Face-adjacency restricted to empty cells outside `C`. -/
def EmptyAdj (C : Config) (u v : Cell) : Prop :=
  u ∉ C ∧ v ∉ C ∧ Adjacent u v

/-- Two empty cells lie in the same connected component of `ℤ³ \ C`. -/
def SameEmptyComp (C : Config) (u v : Cell) : Prop :=
  u ∉ C ∧ v ∉ C ∧ Relation.ReflTransGen (EmptyAdj C) u v

theorem SameEmptyComp.refl {C : Config} {u : Cell} (hu : u ∉ C) : SameEmptyComp C u u :=
  ⟨hu, hu, .refl⟩

theorem SameEmptyComp.symm {C : Config} {u v : Cell} (h : SameEmptyComp C u v) :
    SameEmptyComp C v u := by
  rcases h with ⟨hu, hv, hrt⟩
  refine ⟨hv, hu, ?_⟩
  clear hu hv
  induction hrt with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

theorem SameEmptyComp.trans {C : Config} {u v w : Cell}
    (h₁ : SameEmptyComp C u v) (h₂ : SameEmptyComp C v w) : SameEmptyComp C u w :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem SameEmptyComp.of_adj {C : Config} {u v : Cell}
    (hu : u ∉ C) (hv : v ∉ C) (hadj : Adjacent u v) : SameEmptyComp C u v :=
  ⟨hu, hv, Relation.ReflTransGen.single ⟨hu, hv, hadj⟩⟩

/-- Every two cells strictly to the right (`+x`) of `C` lie in the same empty component. -/
theorem sameEmptyComp_of_gt_max_x {C : Config} {p q : Cell}
    (hp : ∀ c ∈ C, c.1 < p.1) (hq : ∀ c ∈ C, c.1 < q.1) : SameEmptyComp C p q := by
  let M : ℤ := max p.1 q.1
  have hgt : ∀ c : Cell, M ≤ c.1 → c ∉ C := by
    intro c hc hmem
    have h1 := hp c hmem
    have h2 := hq c hmem
    omega
  have walkX : ∀ (n : ℕ) (x y z : ℤ), (∀ c ∈ C, c.1 < x) →
      SameEmptyComp C (x, y, z) (x + n, y, z) := by
    intro n
    induction n with
    | zero => intro x y z hx; simpa using SameEmptyComp.refl (fun hm ↦ by linarith [hx _ hm])
    | succ n ih =>
      intro x y z hx
      have h1 : SameEmptyComp C (x, y, z) (x + n, y, z) := ih x y z hx
      have h2 : SameEmptyComp C (x + n, y, z) (x + (n + 1 : ℕ), y, z) :=
        SameEmptyComp.of_adj (fun hm ↦ by have := hx _ hm; omega)
          (fun hm ↦ by have := hx _ hm; omega)
          (by simp [Adjacent, l1Dist])
      exact h1.trans h2
  have walkY : ∀ (n : ℕ) (x y z : ℤ), M ≤ x → SameEmptyComp C (x, y, z) (x, y + n, z) := by
    intro n
    induction n with
    | zero => intro x y z hx; simpa using SameEmptyComp.refl (hgt _ hx)
    | succ n ih =>
      intro x y z hx
      exact (ih x y z hx).trans (SameEmptyComp.of_adj (hgt _ hx) (hgt _ hx)
        (by simp [Adjacent, l1Dist]))
  have walkZ : ∀ (n : ℕ) (x y z : ℤ), M ≤ x → SameEmptyComp C (x, y, z) (x, y, z + n) := by
    intro n
    induction n with
    | zero => intro x y z hx; simpa using SameEmptyComp.refl (hgt _ hx)
    | succ n ih =>
      intro x y z hx
      exact (ih x y z hx).trans (SameEmptyComp.of_adj (hgt _ hx) (hgt _ hx)
        (by simp [Adjacent, l1Dist]))
  have hpx : SameEmptyComp C p (M, p.2.1, p.2.2) := by
    have hle : p.1 ≤ M := le_max_left _ _
    have := walkX (M - p.1).toNat p.1 p.2.1 p.2.2 hp
    have heq : p.1 + ((M - p.1).toNat : ℤ) = M := by omega
    rwa [heq] at this
  have hqx : SameEmptyComp C q (M, q.2.1, q.2.2) := by
    have hle : q.1 ≤ M := le_max_right _ _
    have := walkX (M - q.1).toNat q.1 q.2.1 q.2.2 hq
    have heq : q.1 + ((M - q.1).toNat : ℤ) = M := by omega
    rwa [heq] at this
  have hy : SameEmptyComp C (M, p.2.1, p.2.2) (M, q.2.1, p.2.2) := by
    by_cases h : p.2.1 ≤ q.2.1
    · have := walkY (q.2.1 - p.2.1).toNat M p.2.1 p.2.2 le_rfl
      have heq : p.2.1 + ((q.2.1 - p.2.1).toNat : ℤ) = q.2.1 := by omega
      rwa [heq] at this
    · have := walkY (p.2.1 - q.2.1).toNat M q.2.1 p.2.2 le_rfl
      have heq : q.2.1 + ((p.2.1 - q.2.1).toNat : ℤ) = p.2.1 := by omega
      rw [heq] at this
      exact this.symm
  have hz : SameEmptyComp C (M, q.2.1, p.2.2) (M, q.2.1, q.2.2) := by
    by_cases h : p.2.2 ≤ q.2.2
    · have := walkZ (q.2.2 - p.2.2).toNat M q.2.1 p.2.2 le_rfl
      have heq : p.2.2 + ((q.2.2 - p.2.2).toNat : ℤ) = q.2.2 := by omega
      rwa [heq] at this
    · have := walkZ (p.2.2 - q.2.2).toNat M q.2.1 q.2.2 le_rfl
      have heq : q.2.2 + ((p.2.2 - q.2.2).toNat : ℤ) = p.2.2 := by omega
      rw [heq] at this
      exact this.symm
  exact ((hpx.trans hy).trans hz).trans hqx.symm

/-- An empty cell lies in the unbounded component of `ℤ³ \ C` (`main.tex:231`). -/
def InUnboundedComp (C : Config) (e : Cell) : Prop :=
  ∃ p, (∀ c ∈ C, c.1 < p.1) ∧ SameEmptyComp C e p

theorem InUnboundedComp.notMem {C : Config} {e : Cell} (h : InUnboundedComp C e) : e ∉ C :=
  let ⟨_, _, hse⟩ := h; hse.1

theorem InUnboundedComp.of_gt_max_x {C : Config} {e : Cell} (h : ∀ c ∈ C, c.1 < e.1) :
    InUnboundedComp C e :=
  ⟨e, h, SameEmptyComp.refl (fun hm ↦ lt_irrefl _ (h e hm))⟩

theorem InUnboundedComp.of_sameEmptyComp {C : Config} {e₁ e₂ : Cell}
    (h₁ : InUnboundedComp C e₁) (h : SameEmptyComp C e₁ e₂) : InUnboundedComp C e₂ :=
  let ⟨p, hp, hsep⟩ := h₁
  ⟨p, hp, h.symm.trans hsep⟩

theorem InUnboundedComp.sameEmptyComp {C : Config} {e₁ e₂ : Cell}
    (h₁ : InUnboundedComp C e₁) (h₂ : InUnboundedComp C e₂) : SameEmptyComp C e₁ e₂ := by
  rcases h₁ with ⟨p₁, hp₁, hs₁⟩
  rcases h₂ with ⟨p₂, hp₂, hs₂⟩
  exact (hs₁.trans (sameEmptyComp_of_gt_max_x hp₁ hp₂)).trans hs₂.symm

/-- A module lies in the outer boundary of `C` if at least one face touches the unbounded
component of `ℤ³ \ C` (`main.tex:231-232`). -/
def IsOuterBoundary (C : Config) (m : Cell) : Prop :=
  m ∈ C ∧ ∃ e, Adjacent m e ∧ InUnboundedComp C e

/-- The horizontal slice of `C` at height `z₀` (`main.tex:258`). -/
def slice (C : Config) (z₀ : ℤ) : Config :=
  C.filter (fun c ↦ c.2.2 = z₀)

/-- A cluster is a maximally connected component of `slice C z₀` (`main.tex:258`). -/
def IsCluster (C : Config) (z₀ : ℤ) (S : Config) : Prop :=
  S ⊆ slice C z₀ ∧ IsConnected S ∧
    ∀ u ∈ S, ∀ v ∈ slice C z₀, Adjacent u v → v ∈ S

/-- An extremal cluster has at least one non-quasi-compact module, and every occupied module
directly above it is quasi-compact (`main.tex:271`). -/
def IsExtremalCluster (C : Config) (z₀ : ℤ) (S : Config) : Prop :=
  IsCluster C z₀ S ∧
    (∃ m ∈ S, ¬ IsQuasiCompactCell C m) ∧
    (∀ m ∈ S, (m.1, m.2.1, z₀ + 1) ∈ C → IsQuasiCompactCell C (m.1, m.2.1, z₀ + 1))

/-- The horizontal rectangle `□(p)` of cells `(x, y, z_p)` with `0 ≤ x ≤ x_p` and `0 ≤ y ≤ y_p`
(`main.tex:558`). -/
def HorizSquare (p c : Cell) : Prop :=
  0 ≤ c.1 ∧ c.1 ≤ p.1 ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ p.2.1 ∧ c.2.2 = p.2.2

/-- A straggler `m ∈ S` is fixable if every module in `□(m) \ {m}` in the same cluster `S` is
quasi-compact (`main.tex:559`). -/
def IsFixable (C : Config) (z₀ : ℤ) (S : Config) (m : Cell) : Prop :=
  IsCluster C z₀ S ∧ m ∈ S ∧
    ∀ w ∈ S, HorizSquare m w → w ≠ m → IsQuasiCompactCell C w

/-- Sum of $L_1$ norms of all modules in a configuration `C`. -/
def totalL1Norm (C : Config) : ℕ :=
  C.sum l1Norm

/-! ### Semantic API Lemmas -/

@[simp] theorem Dir.neg_posX : Dir.posX.neg = Dir.negX := by simp [Dir.neg]
@[simp] theorem Dir.neg_negX : Dir.negX.neg = Dir.posX := by simp [Dir.neg]
@[simp] theorem Dir.neg_posY : Dir.posY.neg = Dir.negY := by simp [Dir.neg]
@[simp] theorem Dir.neg_negY : Dir.negY.neg = Dir.posY := by simp [Dir.neg]
@[simp] theorem Dir.neg_posZ : Dir.posZ.neg = Dir.negZ := by simp [Dir.neg]
@[simp] theorem Dir.neg_negZ : Dir.negZ.neg = Dir.posZ := by simp [Dir.neg]

theorem Dir.perp_iff (d₁ d₂ : Dir) : d₁.Perp d₂ ↔ d₁ ≠ d₂ ∧ d₁ ≠ d₂.neg := Iff.rfl

theorem Dir.all_eq : Dir.all = [.posX, .negX, .posY, .negY, .posZ, .negZ] := by simp [Dir.all]

theorem Dir.all_nodup : Dir.all.Nodup := by decide

theorem l1Norm_eq_sum (c : Cell) : l1Norm c = c.1.natAbs + c.2.1.natAbs + c.2.2.natAbs := by
  simp [l1Norm]

theorem l1Dist_eq_sum (u v : Cell) :
    l1Dist u v = (u.1 - v.1).natAbs + (u.2.1 - v.2.1).natAbs + (u.2.2 - v.2.2).natAbs := by
  simp [l1Dist]

theorem adjacent_iff_l1Dist (u v : Cell) : Adjacent u v ↔ l1Dist u v = 1 := Iff.rfl

theorem isArticulate_iff (C : Config) (m : Cell) :
    IsArticulate C m ↔ m ∈ C ∧ ¬ IsConnected (C.erase m) := Iff.rfl

theorem isNonarticulate_iff (C : Config) (m : Cell) :
    IsNonarticulate C m ↔ m ∈ C ∧ IsConnected (C.erase m) := Iff.rfl

theorem isMovable_iff (C : Config) (a : Cell) :
    IsMovable C a ↔ ∃ b, IsSlide C a b ∨ IsConvexTransition C a b := Iff.rfl

theorem validMove_iff (C C' : Config) :
    ValidMove C C' ↔ ∃ a b, (IsSlide C a b ∨ IsConvexTransition C a b) ∧
      C' = insert b (C.erase a) := Iff.rfl

theorem ValidMove.of_slide {C : Config} {a b : Cell} (h : IsSlide C a b) :
    ValidMove C (insert b (C.erase a)) := ⟨a, b, Or.inl h, rfl⟩

theorem ValidMove.of_convexTransition {C : Config} {a b : Cell} (h : IsConvexTransition C a b) :
    ValidMove C (insert b (C.erase a)) := ⟨a, b, Or.inr h, rfl⟩

@[simp] theorem traceMoves_singleton (C : Config) : traceMoves [C] = 0 := by
  simp [traceMoves]

@[simp] theorem traceMoves_cons_cons (C₁ C₂ : Config) (rest : List Config) :
    traceMoves (C₁ :: C₂ :: rest) = traceMoves (C₂ :: rest) + 1 := by
  simp [traceMoves]

theorem isPositiveOrthant_iff (C : Config) :
    IsPositiveOrthant C ↔ ∀ c ∈ C, 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2 := Iff.rfl

theorem hasOriginCorner_iff (C : Config) :
    HasOriginCorner C ↔ IsPositiveOrthant C ∧
      (∃ c ∈ C, c.1 = 0) ∧ (∃ c ∈ C, c.2.1 = 0) ∧ (∃ c ∈ C, c.2.2 = 0) := Iff.rfl

theorem inBBox_iff (S : Config) (c : Cell) :
    InBBox S c ↔
      (∃ a ∈ S, a.1 ≤ c.1) ∧ (∃ b ∈ S, c.1 ≤ b.1) ∧
      (∃ a ∈ S, a.2.1 ≤ c.2.1) ∧ (∃ b ∈ S, c.2.1 ≤ b.2.1) ∧
      (∃ a ∈ S, a.2.2 ≤ c.2.2) ∧ (∃ b ∈ S, c.2.2 ≤ b.2.2) := Iff.rfl

theorem distLeOneBBox_iff (S : Config) (c : Cell) :
    DistLeOneBBox S c ↔
      (∃ a ∈ S, a.1 - 1 ≤ c.1) ∧ (∃ b ∈ S, c.1 ≤ b.1 + 1) ∧
      (∃ a ∈ S, a.2.1 - 1 ≤ c.2.1) ∧ (∃ b ∈ S, c.2.1 ≤ b.2.1 + 1) ∧
      (∃ a ∈ S, a.2.2 - 1 ≤ c.2.2) ∧ (∃ b ∈ S, c.2.2 ≤ b.2.2 + 1) := Iff.rfl

theorem inPlaceTrace_iff (C₁ C₂ : Config) (K : ℕ) (trace : List Config) :
    InPlaceTrace C₁ C₂ K trace ↔
      ∀ C ∈ trace,
        (∀ c ∈ C, DistLeOneBBox (C₁ ∪ C₂) c) ∧
        (C.filter (fun c ↦ ¬ InBBox (C₁ ∪ C₂) c)).card ≤ K := Iff.rfl

theorem inPlaceTrace_zero_of_inBBox {C₁ C₂ : Config} {trace : List Config}
    (h : ∀ C ∈ trace, ∀ c ∈ C, InBBox (C₁ ∪ C₂) c) :
    InPlaceTrace C₁ C₂ 0 trace := by
  rw [inPlaceTrace_iff]
  intro C hC
  refine ⟨fun c hc ↦ (h C hC c hc).distLeOneBBox, ?_⟩
  have hemp : C.filter (fun c ↦ ¬ InBBox (C₁ ∪ C₂) c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun c hc hn ↦ hn (h C hC c hc)
  simp [hemp]

theorem dominates_iff (c c' : Cell) :
    Dominates c c' ↔
      min 0 c.1 ≤ c'.1 ∧ c'.1 ≤ max 0 c.1 ∧
      min 0 c.2.1 ≤ c'.2.1 ∧ c'.2.1 ≤ max 0 c.2.1 ∧
      min 0 c.2.2 ≤ c'.2.2 ∧ c'.2.2 ≤ max 0 c.2.2 := Iff.rfl

theorem isBelow_iff (c' c : Cell) :
    IsBelow c' c ↔ c'.1 = c.1 ∧ c'.2.1 = c.2.1 ∧ c'.2.2 < c.2.2 := Iff.rfl

theorem isCompactCell_iff (C : Config) (m : Cell) :
    IsCompactCell C m ↔ ∀ c', Dominates m c' → c' ∈ C := Iff.rfl

theorem isQuasiCompactCell_iff (C : Config) (m : Cell) :
    IsQuasiCompactCell C m ↔ ∀ c', Dominates m c' → ¬ IsBelow c' m → c' ∈ C := Iff.rfl

theorem isCompact_iff (C : Config) : IsCompact C ↔ ∀ m ∈ C, IsCompactCell C m := Iff.rfl

theorem isQuasiCompact_iff (C : Config) :
    IsQuasiCompact C ↔ ∀ m ∈ C, IsQuasiCompactCell C m := Iff.rfl

theorem emptyAdj_iff (C : Config) (u v : Cell) :
    EmptyAdj C u v ↔ u ∉ C ∧ v ∉ C ∧ Adjacent u v := Iff.rfl

theorem sameEmptyComp_iff (C : Config) (u v : Cell) :
    SameEmptyComp C u v ↔ u ∉ C ∧ v ∉ C ∧ Relation.ReflTransGen (EmptyAdj C) u v := Iff.rfl

theorem inUnboundedComp_iff (C : Config) (e : Cell) :
    InUnboundedComp C e ↔ ∃ p, (∀ c ∈ C, c.1 < p.1) ∧ SameEmptyComp C e p := Iff.rfl

theorem isOuterBoundary_iff (C : Config) (m : Cell) :
    IsOuterBoundary C m ↔ m ∈ C ∧ ∃ e, Adjacent m e ∧ InUnboundedComp C e := Iff.rfl

theorem mem_slice_iff (C : Config) (z₀ : ℤ) (c : Cell) :
    c ∈ slice C z₀ ↔ c ∈ C ∧ c.2.2 = z₀ := by
  simp [slice]

theorem isCluster_iff (C : Config) (z₀ : ℤ) (S : Config) :
    IsCluster C z₀ S ↔ S ⊆ slice C z₀ ∧ IsConnected S ∧
      ∀ u ∈ S, ∀ v ∈ slice C z₀, Adjacent u v → v ∈ S := Iff.rfl

theorem isExtremalCluster_iff (C : Config) (z₀ : ℤ) (S : Config) :
    IsExtremalCluster C z₀ S ↔
      IsCluster C z₀ S ∧
      (∃ m ∈ S, ¬ IsQuasiCompactCell C m) ∧
      (∀ m ∈ S, (m.1, m.2.1, z₀ + 1) ∈ C → IsQuasiCompactCell C (m.1, m.2.1, z₀ + 1)) := Iff.rfl

theorem horizSquare_iff (p c : Cell) :
    HorizSquare p c ↔ 0 ≤ c.1 ∧ c.1 ≤ p.1 ∧ 0 ≤ c.2.1 ∧ c.2.1 ≤ p.2.1 ∧ c.2.2 = p.2.2 := Iff.rfl

theorem isFixable_iff (C : Config) (z₀ : ℤ) (S : Config) (m : Cell) :
    IsFixable C z₀ S m ↔
      IsCluster C z₀ S ∧ m ∈ S ∧
        ∀ w ∈ S, HorizSquare m w → w ≠ m → IsQuasiCompactCell C w := Iff.rfl

theorem totalL1Norm_eq_sum (C : Config) : totalL1Norm C = C.sum l1Norm := by
  simp [totalL1Norm]

/-- Removing `m` from a connected configuration leaves `C.erase m` connected whenever `C.erase m`
is nonempty and all neighbors of `m` in `C` remain mutually reachable inside `C.erase m`. -/
theorem IsConnected.erase_of_neighbors_connected {C : Config} (hC : IsConnected C) {m : Cell}
    (hne : (C.erase m).Nonempty)
    (hnbr : ∀ u ∈ C.erase m, ∀ v ∈ C.erase m, Adjacent m u → Adjacent m v →
      Relation.ReflTransGen (fun x y ↦ x ∈ C.erase m ∧ y ∈ C.erase m ∧ Adjacent x y) u v) :
    IsConnected (C.erase m) := by
  rw [isConnected_iff] at hC ⊢
  refine ⟨hne, fun u hu v hv ↦ ?_⟩
  have hreach := hC.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  -- Induction on a walk in `C` from `u` to `v`: split around occurrences of `m`.
  suffices hgen : ∀ a b : Cell,
      Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ Adjacent x y) a b →
      a ∈ C.erase m →
      (b ∈ C.erase m →
        Relation.ReflTransGen (fun x y ↦ x ∈ C.erase m ∧ y ∈ C.erase m ∧ Adjacent x y) a b) ∧
      (b = m → ∃ w ∈ C.erase m, Adjacent m w ∧
        Relation.ReflTransGen (fun x y ↦ x ∈ C.erase m ∧ y ∈ C.erase m ∧ Adjacent x y) a w) by
    exact (hgen u v hreach hu).1 hv
  intro a b hab
  induction hab with
  | refl =>
    intro ha
    exact ⟨fun _ ↦ .refl, fun h ↦ absurd h (Finset.mem_erase.mp ha).1⟩
  | @tail x y _ hstep ih =>
    intro ha
    obtain ⟨ih_er, ih_m⟩ := ih ha
    rcases hstep with ⟨hxC, hyC, hxy⟩
    constructor
    · intro hyer
      by_cases hxm : x = m
      · subst hxm
        obtain ⟨w, hwer, hmw, haw⟩ := ih_m rfl
        exact haw.trans (hnbr w hwer y hyer hmw hxy)
      · have hxer : x ∈ C.erase m := Finset.mem_erase.mpr ⟨hxm, hxC⟩
        exact (ih_er hxer).tail ⟨hxer, hyer, hxy⟩
    · intro hym
      subst hym
      have hxm : x ≠ y := hxy.ne
      have hxer : x ∈ C.erase y := Finset.mem_erase.mpr ⟨hxm, hxC⟩
      exact ⟨x, hxer, hxy.symm, ih_er hxer⟩

/-- Every connected configuration of at least `2` modules has a nonarticulate module. -/
theorem IsConnected.exists_nonarticulate_of_two_le {C : Config} (hC : IsConnected C)
    (hcard : 2 ≤ C.card) : ∃ m ∈ C, IsNonarticulate C m := by
  classical
  -- Take a root `r ∈ C` and pick `m ∈ C` maximizing graph distance from `r`.
  have hC' : (adjGraph C).Connected := hC
  obtain ⟨r, hr⟩ := hC.nonempty
  have hex_dist : ∀ (u : Cell) (hu : u ∈ C),
      ∃ k : ℕ, ∃ p : (adjGraph C).Walk ⟨r, hr⟩ ⟨u, hu⟩, p.length = k := by
    intro u hu
    have hreach : (adjGraph C).Reachable ⟨r, hr⟩ ⟨u, hu⟩ := hC' ⟨r, hr⟩ ⟨u, hu⟩
    obtain ⟨p⟩ := hreach
    exact ⟨p.length, p, rfl⟩
  let dist (u : Cell) : ℕ :=
    if hu : u ∈ C then Nat.find (hex_dist u hu) else 0
  have hdist_spec : ∀ u (hu : u ∈ C), ∃ p : (adjGraph C).Walk ⟨r, hr⟩ ⟨u, hu⟩,
      p.length = dist u := by
    intro u hu
    simp only [dist, dite_eq_left, hu]
    exact Nat.find_spec (hex_dist u hu)
  have hdist_min : ∀ u (hu : u ∈ C) (p : (adjGraph C).Walk ⟨r, hr⟩ ⟨u, hu⟩),
      dist u ≤ p.length := by
    intro u hu p
    simp only [dist, dite_eq_left, hu]
    exact Nat.find_min' (hex_dist u hu) ⟨p, rfl⟩
  obtain ⟨m, hmC, hm_max⟩ := Finset.exists_max_image C dist hC.nonempty
  have hmr : m ≠ r := by
    intro heq
    subst heq
    have hcard_er : 0 < (C.erase m).card := by
      rw [Finset.card_erase_of_mem hmC]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_er
    have huC : u ∈ C := Finset.mem_of_mem_erase hu
    have hum : u ≠ m := (Finset.mem_erase.mp hu).1
    have hdm : dist m = 0 := by
      have h0 := hdist_min m hmC SimpleGraph.Walk.nil
      simpa using h0
    have hdu : dist u ≤ 0 := hdm ▸ hm_max u huC
    obtain ⟨p, hp⟩ := hdist_spec u huC
    have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero (hp ▸ hdu)
    cases p with
    | nil => exact hum rfl
    | cons _ _ => simp at hp0
  refine ⟨m, hmC, hmC, ?_⟩
  rw [isConnected_iff]
  have hrer : r ∈ C.erase m := Finset.mem_erase.mpr ⟨hmr.symm, hr⟩
  have to_r : ∀ u ∈ C.erase m,
      Relation.ReflTransGen (fun x y ↦ x ∈ C.erase m ∧ y ∈ C.erase m ∧ Adjacent x y) r u := by
    intro u hu
    have huC : u ∈ C := Finset.mem_of_mem_erase hu
    have hum : u ≠ m := (Finset.mem_erase.mp hu).1
    obtain ⟨p, hp⟩ := hdist_spec u huC
    -- No vertex of shortest walk `p` can equal `m` since `dist m ≥ dist u` and `u ≠ m`.
    have hno_m : ∀ v ∈ p.support, v.1 ≠ m := by
      intro v hv hvm
      have hv_eq : v = ⟨m, hmC⟩ := Subtype.ext hvm
      subst hv_eq
      have htake_le := p.length_takeUntil_le_length hv
      have hdm_le : dist m ≤ (p.takeUntil ⟨m, hmC⟩ hv).length :=
        hdist_min m hmC (p.takeUntil ⟨m, hmC⟩ hv)
      have hdu_le_dm : dist u ≤ dist m := hm_max u huC
      have htake_eq : (p.takeUntil ⟨m, hmC⟩ hv).length = p.length := by omega
      have hdrop_len : (p.dropUntil ⟨m, hmC⟩ hv).length = 0 := by
        have hspec := p.take_spec hv
        have hlen := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hlen
        omega
      cases hdrop : p.dropUntil ⟨m, hmC⟩ hv with
      | nil => exact hum rfl
      | cons _ _ => rw [hdrop] at hdrop_len; simp at hdrop_len
    have walk_lift : ∀ {x y : C} (q : (adjGraph C).Walk x y),
        (∀ v ∈ q.support, v.1 ≠ m) →
        Relation.ReflTransGen
          (fun a b ↦ a ∈ C.erase m ∧ b ∈ C.erase m ∧ Adjacent a b) x.1 y.1 := by
      intro x y q
      induction q with
      | nil => intro _; exact .refl
      | @cons a b c hab q' ih =>
        intro hq
        have ha : a.1 ∈ C.erase m :=
          Finset.mem_erase.mpr ⟨hq a (by simp), a.2⟩
        have hb : b.1 ∈ C.erase m :=
          Finset.mem_erase.mpr ⟨hq b (by simp), b.2⟩
        have hstep : a.1 ∈ C.erase m ∧ b.1 ∈ C.erase m ∧ Adjacent a.1 b.1 :=
          ⟨ha, hb, (adjGraph_adj_iff C a b).mp hab⟩
        exact Relation.ReflTransGen.head hstep (ih (fun v hv ↦ hq v (by simp [hv])))
    exact walk_lift p hno_m
  have hsymm : ∀ {a b : Cell},
      Relation.ReflTransGen (fun x y ↦ x ∈ C.erase m ∧ y ∈ C.erase m ∧ Adjacent x y) a b →
      Relation.ReflTransGen (fun x y ↦ x ∈ C.erase m ∧ y ∈ C.erase m ∧ Adjacent x y) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih
  exact ⟨⟨r, hrer⟩, fun u hu v hv ↦ (hsymm (to_r u hu)).trans (to_r v hv)⟩

end Papers.arxiv_2507_04170
