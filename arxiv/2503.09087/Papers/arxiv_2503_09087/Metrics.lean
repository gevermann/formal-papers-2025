module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_09087.Homology

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Edge Metrics, `L^1` Norms, Direction Consistency, and Length--Norm Inequality

This module formalizes circuit abelianizations `C^{ab}`, edge metrics `μ`, walk and circuit
`μ`-lengths `τ_μ`, the weighted and unweighted `L^1` norms (`D:L1`), direction consistency,
Homological Circuit Detection Problems (`Pr:HCDP`), and the length--norm lower bound `L:ineq`.

## Main declarations

- `Circuit.ab`, `Circuit.ab_mem_H1`, `Circuit.ab_translate`: circuit abelianizations in `H_1(G, ℤ)`.
- `IsMetric`, `pathLength`, `Circuit.lengthMetric`, `l1Norm`, `edgeNorm`: edge metrics,
  `μ`-lengths, and `L^1` norms (`D:L1`).
- `l1Norm_pathAb_le_pathLength`, `edgeNorm_pathAb_le_length`, `l1Norm_circuitAb_le_lengthMetric`,
  `l1Norm_pathAb_eq_pathLength_iff`: length--norm inequality (`L:ineq`) and equality criterion.
- `IsAdmissible`, `IsDirectionConsistent`, `isDirectionConsistent_iff_no_rev`: admissibility and
  direction consistency.
- `circuitSetOfLen`, `circuitSetOfClass`, `circuitSetOfClassLen`, `IsMinLengthCircuit`,
  `IsMinMetricCircuit`: sets `C_G(l)`, `C_G(α)`, `C_G(α, l)` and optimization problems `Pr:HCDP`.

## Source correspondence

- `DCC-arxiv.tex`, Section 1 (`L156--177`), `Pr:HCDP` (`L162--170`).
- `DCC-arxiv.tex`, Section 2 (`D:L1` at `L196--198`, `L:ineq` at `L202--204`).
-/

public section

open Set
open scoped BigOperators Graph

namespace Papers.arxiv_2503_09087

universe u v

section Metrics

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Abelianization `C^{ab}` of a circuit `C`. -/
noncomputable def Circuit.ab {G : Graph α β} (C : Circuit G) : Chain1 G :=
  pathAb G C.path

theorem Circuit.ab_def (C : Circuit G) : C.ab = pathAb G C.path := by
  rw [Circuit.ab]

theorem Circuit.ab_mem_H1 (C : Circuit G) : C.ab ∈ H1 G := by
  rw [Circuit.ab_def]
  exact pathAb_mem_H1_of_closed G C.path

theorem Circuit.ab_translate (k : ℤ) (C : Circuit G) :
    (C.translate k).ab = C.ab := by
  rw [Circuit.ab_def, Circuit.ab_def, pathAb_eq_sum_darts, pathAb_eq_sum_darts]
  rw [← Circuit.darts_def, ← Circuit.darts_def, Circuit.darts_translate, List.map_rotate]
  exact List.Perm.sum_eq (List.rotate_perm _ _)

/-- A graph metric assigns a strictly positive real length `μ(e) > 0` to every edge `e ∈ E(G)`. -/
def IsMetric (μ : β → ℝ) : Prop :=
  ∀ e ∈ E(G), 0 < μ e

theorem isMetric_def (μ : β → ℝ) : IsMetric G μ ↔ ∀ e ∈ E(G), 0 < μ e :=
  Iff.rfl

/-- The `μ`-length `τ_μ(P)` of a Serre walk `P`. -/
noncomputable def pathLength (μ : β → ℝ) {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) : ℝ :=
  ((TauCeti.SerreGraph.Path.darts G.toSerreGraph p).map fun d ↦ μ d.1.1).sum

theorem pathLength_def (μ : β → ℝ) {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    pathLength G μ p =
      ((TauCeti.SerreGraph.Path.darts G.toSerreGraph p).map fun d ↦ μ d.1.1).sum := by
  rw [pathLength]

@[simp] theorem pathLength_nil (μ : β → ℝ) (a : G.toSerreGraph.V) :
    pathLength G μ (Quiver.Path.nil : G.toSerreGraph.Path a a) = 0 := by
  simp [pathLength, TauCeti.SerreGraph.Path.darts_nil]

@[simp] theorem pathLength_cons (μ : β → ℝ) {a b c : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (e : Quiver.Hom (V := G.toSerreGraph.V) b c) :
    pathLength G μ (p.cons e) = pathLength G μ p + μ e.1.1.1 := by
  simp [pathLength, TauCeti.SerreGraph.Path.darts_cons]

@[simp] theorem pathLength_comp (μ : β → ℝ) {a b c : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (q : G.toSerreGraph.Path b c) :
    pathLength G μ (p.comp q) = pathLength G μ p + pathLength G μ q := by
  simp [pathLength, TauCeti.SerreGraph.Path.darts_comp]

@[simp] theorem pathLength_one {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    pathLength G (fun _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  rw [pathLength, ← TauCeti.SerreGraph.Path.length_darts G.toSerreGraph p]
  simp

/-- The `μ`-length `τ_μ(C)` of a circuit `C`. -/
noncomputable def Circuit.lengthMetric {G : Graph α β} (μ : β → ℝ) (C : Circuit G) : ℝ :=
  pathLength G μ C.path

theorem Circuit.lengthMetric_def (μ : β → ℝ) (C : Circuit G) :
    C.lengthMetric μ = pathLength G μ C.path := by
  rw [Circuit.lengthMetric]

@[simp] theorem Circuit.lengthMetric_one (C : Circuit G) :
    C.lengthMetric (fun _ ↦ (1 : ℝ)) = (C.length : ℝ) := by
  rw [Circuit.lengthMetric, pathLength_one, Circuit.length_eq_path_length]

theorem Circuit.lengthMetric_translate (μ : β → ℝ) (k : ℤ) (C : Circuit G) :
    (C.translate k).lengthMetric μ = C.lengthMetric μ := by
  rw [Circuit.lengthMetric, Circuit.lengthMetric, pathLength, pathLength]
  rw [← Circuit.darts_def, ← Circuit.darts_def, Circuit.darts_translate, List.map_rotate]
  exact List.Perm.sum_eq (List.rotate_perm _ _)

/-- Weighted `L^1` norm `‖α‖_μ` on `C_1(G, ℤ)` (`D:L1`). -/
noncomputable def l1Norm (μ : β → ℝ) (c : Chain1 G) : ℝ :=
  c.sum fun e val ↦ |(val : ℝ)| * μ e.1.1.1

theorem l1Norm_def (μ : β → ℝ) (c : Chain1 G) :
    l1Norm G μ c = c.sum fun e val ↦ |(val : ℝ)| * μ e.1.1.1 := by
  rw [l1Norm]

/-- Unweighted `L^1` norm `‖α‖` on `C_1(G, ℤ)` (`D:L1`). -/
noncomputable def edgeNorm (c : Chain1 G) : ℕ :=
  c.sum fun _ val ↦ val.natAbs

theorem edgeNorm_def (c : Chain1 G) :
    edgeNorm G c = c.sum fun _ val ↦ val.natAbs := by
  rw [edgeNorm]

@[simp] theorem l1Norm_one_eq_edgeNorm (c : Chain1 G) :
    l1Norm G (fun _ ↦ (1 : ℝ)) c = (edgeNorm G c : ℝ) := by
  simp only [l1Norm, edgeNorm, mul_one, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private noncomputable def toCanonDart (d : G.toSerreGraph.E) : canonOrient G :=
  if hd : d.2 = true then ⟨d, hd⟩
  else ⟨G.toSerreGraph.rev d, by simp [Bool.eq_false_of_not_eq_true hd]⟩

private theorem toCanonDart_edge (d : G.toSerreGraph.E) :
    (toCanonDart G d).1.1 = d.1 := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [toCanonDart]

private theorem toCanonDart_eq_iff (d : G.toSerreGraph.E) (e : canonOrient G) :
    toCanonDart G d = e ↔ d = e.1 ∨ d = G.toSerreGraph.rev e.1 := by
  obtain ⟨e₀, b⟩ := d
  obtain ⟨⟨e₁, b₁⟩, hb₁⟩ := e
  have hb₁' : b₁ = true := hb₁
  subst hb₁'
  cases b
  · simp only [toCanonDart, Bool.false_eq_true, ↓reduceDIte, G.toSerreGraph_rev,
      Bool.not_false, Bool.not_true, Subtype.ext_iff]
    constructor
    · intro h
      have he : e₀ = e₁ := congrArg (fun p : G.edgeSet × Bool ↦ p.1) h
      subst he
      exact .inr rfl
    · rintro (h | h)
      · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
      · have he : e₀ = e₁ := congrArg (fun p : G.edgeSet × Bool ↦ p.1) h
        subst he
        rfl
  · simp only [toCanonDart, ↓reduceDIte, G.toSerreGraph_rev, Bool.not_true, Subtype.ext_iff]
    constructor
    · intro h
      exact .inl h
    · rintro (h | h)
      · exact h
      · exact absurd (congrArg Prod.snd h) Bool.false_ne_true.symm

private theorem dartCount_pathAb [DecidableEq G.toSerreGraph.E] {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (e : canonOrient G) :
    let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
    pathAb G p e = (ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ) := by
  induction p with
  | nil => simp
  | @cons b' c' p' f ih =>
    rw [pathAb_cons, Finsupp.add_apply, ih]
    dsimp only
    rw [TauCeti.SerreGraph.Path.darts_cons]
    have hne : G.toSerreGraph.rev e.1 ≠ e.1 := G.toSerreGraph.rev_ne e.1
    by_cases hf1 : f.1 = e.1
    · have hf2 : f.1 ≠ G.toSerreGraph.rev e.1 := hf1 ▸ hne.symm
      have he_eq : e.1 = (e.1.1, true) := Prod.ext rfl e.2
      have hsub : (⟨(e.1.1, true), rfl⟩ : canonOrient G) = e := Subtype.ext he_eq.symm
      have hdc : dartChain G f.1 e = 1 := by
        rw [hf1, he_eq, dartChain_pos, hsub, Finsupp.single_eq_same]
      have h1 : ([f.1] : List G.toSerreGraph.E).count e.1 = 1 := by
        rw [hf1, List.count_cons_self, List.count_nil]
      have h2 : ([f.1] : List G.toSerreGraph.E).count (G.toSerreGraph.rev e.1) = 0 := by
        rw [List.count_cons_of_ne hf2, List.count_nil]
      rw [hdc, List.count_append, h1, List.count_append, h2]
      omega
    · by_cases hf2 : f.1 = G.toSerreGraph.rev e.1
      · have hrev : dartChain G f.1 = -Finsupp.single e 1 := by
          rw [hf2, dartChain_rev]
          have he2 : e.1.2 = true := e.2
          have he_eq : e.1 = (e.1.1, true) := Prod.ext rfl he2
          rw [he_eq, dartChain_pos]
          have hsub : (⟨(e.1.1, true), rfl⟩ : canonOrient G) = e := Subtype.ext he_eq.symm
          rw [hsub]
        have hdc : dartChain G f.1 e = -1 := by
          rw [hrev, Finsupp.neg_apply, Finsupp.single_eq_same]
        have h1 : ([f.1] : List G.toSerreGraph.E).count e.1 = 0 := by
          rw [List.count_cons_of_ne hf1, List.count_nil]
        have h2 : ([f.1] : List G.toSerreGraph.E).count (G.toSerreGraph.rev e.1) = 1 := by
          rw [hf2, List.count_cons_self, List.count_nil]
        rw [hdc, List.count_append, h1, List.count_append, h2]
        omega
      · have hzero : dartChain G f.1 e = 0 := by
          have := dartDeg_dartChain_of_ne G (d₁ := f.1) (d₂ := e.1)
            (Ne.symm hf1) (fun h ↦ hf2 (by simpa using congrArg G.toSerreGraph.rev h.symm))
          simpa [dartDeg_pos] using this
        have h1 : ([f.1] : List G.toSerreGraph.E).count e.1 = 0 := by
          rw [List.count_cons_of_ne hf1, List.count_nil]
        have h2 : ([f.1] : List G.toSerreGraph.E).count (G.toSerreGraph.rev e.1) = 0 := by
          rw [List.count_cons_of_ne hf2, List.count_nil]
        rw [hzero, List.count_append, h1, List.count_append, h2]
        omega

private theorem pathAb_support_subset_darts [DecidableEq (canonOrient G)]
    (a b : G.toSerreGraph.V) (p : G.toSerreGraph.Path a b) :
    (pathAb G p).support ⊆
      ((TauCeti.SerreGraph.Path.darts G.toSerreGraph p).map (toCanonDart G)).toFinset := by
  classical
  intro e he
  rw [Finsupp.mem_support_iff] at he
  let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
  have hcount := dartCount_pathAb G p e
  have hne : ds.count e.1 ≠ 0 ∨ ds.count (G.toSerreGraph.rev e.1) ≠ 0 := by
    by_contra h0
    have h01 : ds.count e.1 = 0 := not_not.mp (not_or.mp h0).1
    have h02 : ds.count (G.toSerreGraph.rev e.1) = 0 := not_not.mp (not_or.mp h0).2
    change pathAb G p e = (ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ) at hcount
    rw [h01, h02, Int.ofNat_zero, sub_self] at hcount
    exact he hcount
  rw [List.mem_toFinset, List.mem_map]
  rcases hne with h1 | h2
  · exact ⟨e.1, List.count_pos_iff.mp (Nat.pos_of_ne_zero h1),
      (toCanonDart_eq_iff G e.1 e).mpr (.inl rfl)⟩
  · exact ⟨G.toSerreGraph.rev e.1, List.count_pos_iff.mp (Nat.pos_of_ne_zero h2),
      (toCanonDart_eq_iff G (G.toSerreGraph.rev e.1) e).mpr (.inr rfl)⟩

private theorem l1Norm_pathAb_eq_sum_darts [DecidableEq (canonOrient G)] (μ : β → ℝ)
    {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    l1Norm G μ (pathAb G p) =
      ∑ e ∈ ((TauCeti.SerreGraph.Path.darts G.toSerreGraph p).map (toCanonDart G)).toFinset,
        |(pathAb G p e : ℝ)| * μ e.1.1.1 := by
  rw [l1Norm, Finsupp.sum]
  exact Finset.sum_subset (pathAb_support_subset_darts G a b p) fun e _ he ↦ by
    rw [Finsupp.notMem_support_iff.mp he]; simp

private theorem pathLength_eq_sum_darts [DecidableEq G.toSerreGraph.E]
    [DecidableEq (canonOrient G)] (μ : β → ℝ)
    {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
    pathLength G μ p =
      ∑ e ∈ (ds.map (toCanonDart G)).toFinset,
        ((ds.count e.1 + ds.count (G.toSerreGraph.rev e.1) : ℕ) : ℝ) * μ e.1.1.1 := by
  let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
  let S : Finset (canonOrient G) := (ds.map (toCanonDart G)).toFinset
  rw [pathLength]
  have hmap : ds.map (fun d ↦ μ d.1.1) = ds.map (fun d ↦ μ (toCanonDart G d).1.1.1) := by
    congr 1; ext d; simp [toCanonDart_edge]
  change (ds.map (fun d ↦ μ d.1.1)).sum = _
  rw [hmap]
  have hgroup : ∀ (l : List G.toSerreGraph.E),
      (∀ d ∈ l, toCanonDart G d ∈ S) →
      (l.map (fun d ↦ μ (toCanonDart G d).1.1.1)).sum =
        ∑ e ∈ S, (l.countP (fun d ↦ decide (toCanonDart G d = e)) : ℝ) * μ e.1.1.1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons d l ih =>
      have hmem : toCanonDart G d ∈ S := hl d List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ih (fun x hx ↦ hl x (List.mem_cons_of_mem d hx))]
      have hsplit : ∑ e ∈ S, (((d :: l).countP (fun x ↦ decide (toCanonDart G x = e)) : ℕ) : ℝ) *
          μ e.1.1.1 =
          ∑ e ∈ S, (((l.countP (fun x ↦ decide (toCanonDart G x = e)) : ℕ) : ℝ) +
            if e = toCanonDart G d then 1 else 0) * μ e.1.1.1 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        congr 1
        rw [List.countP_cons]
        by_cases hde : toCanonDart G d = e
        · have h1 : decide (toCanonDart G d = e) = true := decide_eq_true hde
          have h2 : (if e = toCanonDart G d then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun h ↦ absurd hde.symm h
          rw [h1, h2]
          norm_num
        · have h1 : decide (toCanonDart G d = e) = false := decide_eq_false hde
          have h2 : (if e = toCanonDart G d then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hde
          rw [h1, h2]
          norm_num
      rw [hsplit]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hitem : ∑ e ∈ S, (if e = toCanonDart G d then (1 : ℝ) else 0) * μ e.1.1.1 =
          μ (toCanonDart G d).1.1.1 := by
        rw [Finset.sum_eq_single (toCanonDart G d)]
        · simp
        · intro e _ hne
          simp [hne]
        · intro habs
          exact absurd hmem habs
      rw [hitem]
      ring
  have hmain := hgroup ds (fun d hd ↦ List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩))
  rw [hmain]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  have hfilt : ∀ l : List G.toSerreGraph.E,
      l.countP (fun d ↦ decide (toCanonDart G d = e)) =
        l.count e.1 + l.count (G.toSerreGraph.rev e.1) := by
    have hne : e.1 ≠ G.toSerreGraph.rev e.1 := (G.toSerreGraph.rev_ne e.1).symm
    intro l
    induction l with
    | nil => simp
    | cons d t ih =>
      by_cases h1 : d = e.1
      · have h2 : d ≠ G.toSerreGraph.rev e.1 := h1 ▸ hne
        have hd : toCanonDart G d = e := (toCanonDart_eq_iff G d e).mpr (.inl h1)
        have hcp : (d :: t).countP (fun d ↦ decide (toCanonDart G d = e)) =
            t.countP (fun d ↦ decide (toCanonDart G d = e)) + 1 := by
          simp [hd]
        rw [hcp, List.count_cons_of_ne h2, h1, List.count_cons_self, ih]
        omega
      · by_cases h2 : d = G.toSerreGraph.rev e.1
        · have hd : toCanonDart G d = e := (toCanonDart_eq_iff G d e).mpr (.inr h2)
          have hcp : (d :: t).countP (fun d ↦ decide (toCanonDart G d = e)) =
              t.countP (fun d ↦ decide (toCanonDart G d = e)) + 1 := by
            simp [hd]
          rw [hcp, List.count_cons_of_ne h1, h2, List.count_cons_self, ih]
          omega
        · have hd : toCanonDart G d ≠ e := fun h ↦
            ((toCanonDart_eq_iff G d e).mp h).elim h1 h2
          have hcp : (d :: t).countP (fun d ↦ decide (toCanonDart G d = e)) =
              t.countP (fun d ↦ decide (toCanonDart G d = e)) := by
            simp [hd]
          rw [hcp, List.count_cons_of_ne h1, List.count_cons_of_ne h2, ih]
  rw [hfilt ds]

/-- Triangle inequality `‖P^{ab}‖_μ ≤ τ_μ(P)` for every Serre walk `P` (`L:ineq`). -/
theorem l1Norm_pathAb_le_pathLength (μ : β → ℝ) (hμ : ∀ e ∈ E(G), 0 ≤ μ e)
    {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    l1Norm G μ (pathAb G p) ≤ pathLength G μ p := by
  classical
  rw [l1Norm_pathAb_eq_sum_darts G μ p, pathLength_eq_sum_darts G μ p]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hμ e.1.1.1 e.1.1.2)
  rw [dartCount_pathAb G p e]
  push_cast
  let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
  calc |(ds.count e.1 : ℝ) - (ds.count (G.toSerreGraph.rev e.1) : ℝ)|
      ≤ |(ds.count e.1 : ℝ)| + |(ds.count (G.toSerreGraph.rev e.1) : ℝ)| := abs_sub _ _
    _ = (ds.count e.1 : ℝ) + (ds.count (G.toSerreGraph.rev e.1) : ℝ) := by simp

/-- Unweighted norm bound `‖P^{ab}‖ ≤ τ(P)` (`L:ineq`). -/
theorem edgeNorm_pathAb_le_length {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    edgeNorm G (pathAb G p) ≤ p.length := by
  have h := l1Norm_pathAb_le_pathLength G (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) p
  rw [l1Norm_one_eq_edgeNorm, pathLength_one] at h
  exact_mod_cast h

/-- Length--norm inequality `τ_μ(C) ≥ ‖C^{ab}‖_μ` for all circuits `C ∈ C_G` (`L:ineq`). -/
theorem l1Norm_circuitAb_le_lengthMetric (μ : β → ℝ) (hμ : IsMetric G μ) (C : Circuit G) :
    l1Norm G μ C.ab ≤ C.lengthMetric μ :=
  l1Norm_pathAb_le_pathLength G μ (fun e he ↦ (hμ e he).le) C.path

/-- Equality `‖P^{ab}‖_μ = τ_μ(P)` holds under a positive metric iff every dart of `P` has
positive degree in `P^{ab}`. -/
theorem l1Norm_pathAb_eq_pathLength_iff (μ : β → ℝ) (hμ : IsMetric G μ)
    {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    l1Norm G μ (pathAb G p) = pathLength G μ p ↔
      ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph p,
        0 < dartDeg G (pathAb G p) d := by
  classical
  let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
  let S : Finset (canonOrient G) := (ds.map (toCanonDart G)).toFinset
  have hterm : ∀ e ∈ S,
      |(pathAb G p e : ℝ)| * μ e.1.1.1 ≤
        ((ds.count e.1 + ds.count (G.toSerreGraph.rev e.1) : ℕ) : ℝ) * μ e.1.1.1 := by
    intro e _
    refine mul_le_mul_of_nonneg_right ?_ (hμ e.1.1.1 e.1.1.2).le
    rw [dartCount_pathAb G p e]
    push_cast
    calc |(ds.count e.1 : ℝ) - (ds.count (G.toSerreGraph.rev e.1) : ℝ)|
        ≤ |(ds.count e.1 : ℝ)| + |(ds.count (G.toSerreGraph.rev e.1) : ℝ)| := abs_sub _ _
      _ = (ds.count e.1 : ℝ) + (ds.count (G.toSerreGraph.rev e.1) : ℝ) := by simp
  rw [l1Norm_pathAb_eq_sum_darts G μ p, pathLength_eq_sum_darts G μ p]
  change (∑ e ∈ S, |(pathAb G p e : ℝ)| * μ e.1.1.1 =
      ∑ e ∈ S, ((ds.count e.1 + ds.count (G.toSerreGraph.rev e.1) : ℕ) : ℝ) * μ e.1.1.1) ↔ _
  rw [Finset.sum_eq_sum_iff_of_le hterm]
  constructor
  · intro heq d hd
    let e := toCanonDart G d
    have heS : e ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
    have hmul := mul_right_cancel₀ (hμ e.1.1.1 e.1.1.2).ne' (heq e heS)
    rw [dartCount_pathAb G p e] at hmul
    have ha : |(ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ)| =
        ((ds.count e.1 + ds.count (G.toSerreGraph.rev e.1) : ℕ) : ℤ) := by
      exact_mod_cast hmul
    have hzero : ds.count e.1 = 0 ∨ ds.count (G.toSerreGraph.rev e.1) = 0 := by
      rcases abs_cases ((ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ)) with
        ⟨habs, _⟩ | ⟨habs, _⟩
      · rw [habs] at ha; omega
      · rw [habs] at ha; omega
    rcases (toCanonDart_eq_iff G d e).mp rfl with hd1 | hd2
    · rw [hd1, dartDeg_pos, dartCount_pathAb]
      have hpos : 0 < ds.count e.1 := List.count_pos_iff.mpr (hd1 ▸ hd)
      rcases hzero with h0 | h0
      · exact absurd h0 hpos.ne'
      · change 0 < (ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ)
        rw [h0]; omega
    · rw [hd2, dartDeg_rev, dartDeg_pos, dartCount_pathAb]
      have hpos : 0 < ds.count (G.toSerreGraph.rev e.1) := List.count_pos_iff.mpr (hd2 ▸ hd)
      rcases hzero with h0 | h0
      · change 0 < -((ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ))
        rw [h0]; omega
      · exact absurd h0 hpos.ne'
  · intro hpos e _
    congr 1
    have hcount := dartCount_pathAb G p e
    change pathAb G p e = (ds.count e.1 : ℤ) - (ds.count (G.toSerreGraph.rev e.1) : ℤ) at hcount
    have hdisj : ds.count e.1 = 0 ∨ ds.count (G.toSerreGraph.rev e.1) = 0 := by
      by_contra hboth
      have h1 := hpos e.1 (List.count_pos_iff.mp (Nat.pos_of_ne_zero (not_or.mp hboth).1))
      have h2 := hpos (G.toSerreGraph.rev e.1)
        (List.count_pos_iff.mp (Nat.pos_of_ne_zero (not_or.mp hboth).2))
      rw [dartDeg_pos, hcount] at h1
      rw [dartDeg_rev, dartDeg_pos, hcount] at h2
      omega
    rcases hdisj with h0 | h0
    · rw [hcount, h0]
      simp [abs_of_nonpos]
    · rw [hcount, h0]
      simp

/-- A Serre walk `P` is `O`-admissible if every dart of `P` belongs to `O`. -/
def IsAdmissible (O : Set G.toSerreGraph.E) {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) : Prop :=
  ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph p, d ∈ O

theorem isAdmissible_def (O : Set G.toSerreGraph.E) {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) :
    IsAdmissible G O p ↔
      ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph p, d ∈ O :=
  Iff.rfl

/-- A Serre walk `P` is direction-consistent if it is `O`-admissible for some orientation `O`. -/
def IsDirectionConsistent {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) : Prop :=
  ∃ O : Set G.toSerreGraph.E, G.toSerreGraph.IsOrientation O ∧ IsAdmissible G O p

theorem isDirectionConsistent_def {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    IsDirectionConsistent G p ↔
      ∃ O : Set G.toSerreGraph.E, G.toSerreGraph.IsOrientation O ∧ IsAdmissible G O p :=
  Iff.rfl

/-- A walk is direction-consistent iff it never traverses both a dart `d` and its reverse `d⁻¹`. -/
theorem isDirectionConsistent_iff_no_rev {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) :
    IsDirectionConsistent G p ↔
      ∀ d ∈ TauCeti.SerreGraph.Path.darts G.toSerreGraph p,
        G.toSerreGraph.rev d ∉ TauCeti.SerreGraph.Path.darts G.toSerreGraph p := by
  classical
  constructor
  · rintro ⟨O, hO, hadm⟩ d hd hrev
    exact TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem G.toSerreGraph hO d (hadm d hd)
      (hadm (G.toSerreGraph.rev d) hrev)
  · intro hno
    let ds := TauCeti.SerreGraph.Path.darts G.toSerreGraph p
    refine ⟨{d : G.toSerreGraph.E | d ∈ ds ∨ (G.toSerreGraph.rev d ∉ ds ∧ d.2 = true)}, ?_, ?_⟩
    · rw [TauCeti.SerreGraph.isOrientation_iff]
      intro d
      obtain ⟨e, b⟩ := d
      cases b
      · simp only [mem_ofPred_eq, G.toSerreGraph_rev, Bool.not_false, Bool.false_eq_true,
          and_false, or_false, and_true]
        constructor
        · intro hd hmem
          rcases hmem with hrev | hnot
          · exact hno (e, false) hd hrev
          · exact hnot hd
        · intro hnot
          by_contra hnf
          exact hnot (Or.inr hnf)
      · simp only [mem_ofPred_eq, G.toSerreGraph_rev, Bool.not_true, Bool.false_eq_true,
          and_false, or_false, and_true]
        constructor
        · rintro (hd | hrev)
          · exact fun h ↦ hno (e, true) hd h
          · exact hrev
        · intro hrev
          by_cases hd : (e, true) ∈ ds
          · exact Or.inl hd
          · exact Or.inr hrev
    · intro d hd
      exact Or.inl hd

/-- `C_G(l)`: the set of circuits of length `l`. -/
def circuitSetOfLen (l : ℕ) : Set (Circuit G) :=
  {C | C.length = l}

@[simp] theorem mem_circuitSetOfLen_iff (l : ℕ) (C : Circuit G) :
    C ∈ circuitSetOfLen G l ↔ C.length = l :=
  Iff.rfl

/-- `C_G(α)`: the set of circuits with abelianization `α`. -/
def circuitSetOfClass (c : Chain1 G) : Set (Circuit G) :=
  {C | C.ab = c}

@[simp] theorem mem_circuitSetOfClass_iff (c : Chain1 G) (C : Circuit G) :
    C ∈ circuitSetOfClass G c ↔ C.ab = c :=
  Iff.rfl

/-- `C_G(α, l)`: the set of circuits of length `l` with abelianization `α`. -/
def circuitSetOfClassLen (c : Chain1 G) (l : ℕ) : Set (Circuit G) :=
  {C | C.length = l ∧ C.ab = c}

@[simp] theorem mem_circuitSetOfClassLen_iff (c : Chain1 G) (l : ℕ) (C : Circuit G) :
    C ∈ circuitSetOfClassLen G c l ↔ C.length = l ∧ C.ab = c :=
  Iff.rfl

/-- Problem `Pr:HCDP` (iii): `C` is a shortest circuit in `C_G(α)` with respect to edge count. -/
def IsMinLengthCircuit (c : Chain1 G) (C : Circuit G) : Prop :=
  C ∈ circuitSetOfClass G c ∧ ∀ C' ∈ circuitSetOfClass G c, C.length ≤ C'.length

theorem isMinLengthCircuit_def (c : Chain1 G) (C : Circuit G) :
    IsMinLengthCircuit G c C ↔
      C ∈ circuitSetOfClass G c ∧ ∀ C' ∈ circuitSetOfClass G c, C.length ≤ C'.length :=
  Iff.rfl

/-- Problem `Pr:HCDP` (iv) (HSCDP): `C` is a shortest circuit in `C_G(α)` with respect to `μ`. -/
def IsMinMetricCircuit (μ : β → ℝ) (c : Chain1 G) (C : Circuit G) : Prop :=
  C ∈ circuitSetOfClass G c ∧
    ∀ C' ∈ circuitSetOfClass G c, C.lengthMetric μ ≤ C'.lengthMetric μ

theorem isMinMetricCircuit_def (μ : β → ℝ) (c : Chain1 G) (C : Circuit G) :
    IsMinMetricCircuit G μ c C ↔
      C ∈ circuitSetOfClass G c ∧
        ∀ C' ∈ circuitSetOfClass G c, C.lengthMetric μ ≤ C'.lengthMetric μ :=
  Iff.rfl

end Metrics

end Papers.arxiv_2503_09087
