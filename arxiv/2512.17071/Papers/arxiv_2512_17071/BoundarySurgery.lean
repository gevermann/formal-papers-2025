module

public import Papers.arxiv_2512_17071.BalancedGadgets
public import Papers.arxiv_2512_17071.EdgeColorGadgets
public import Papers.arxiv_2512_17071.FiniteCirculations
public import Papers.arxiv_2512_17071.GadSubdivision
public import Papers.arxiv_2512_17071.SchreierGadgets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Boundary Surgery Flow, Balanced Orientation, Schreier, and Coloring Extensions

Formalizes flow, circulation, and combinatorial decoration extensions across `gadSubdivGraph`
(Kun–Tóth `arXiv:2512.17071`, Section 3.3.2 and Section 4):
1. Unified lift operator `gadSubdivLift` with antisymmetry and vertex-sum formulas.
2. Unit spine flow `gadUnitFlow` and rational flow routing `gadSubdivFlow`.
3. Bipartite 2-colorings (`gadSubdivColor`), balanced orientations (`gadSubdivBalancedOrient`),
   Schreier `d`-label flows (`gadSubdivSchreierFlow`), and proper `d`-edge-colorings
   (`gadSubdivEdgeColor`, `isProperEdgeColoring_gadSubdivEdgeColor`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section GadSubdivisionExtensions

/-- Unified edge-function extension on `gadSubdivGraph` combining surviving `H`-edges, linking
edges carrying `α (eU r, eV r)`, and internal gadget edge functions `g r`. -/
noncomputable def gadSubdivLift {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ) :
    GadSubdivVert V d R m × GadSubdivVert V d R m → ℝ
  | (Sum.inl a, Sum.inl b) => by
      classical exact if H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r) then α (a, b) else 0
  | (Sum.inl a, Sum.inr ⟨r, z⟩) => by
      classical
      exact if a = eU r ∧ z = gadLeft d (m r) then α (eU r, eV r)
        else if a = eV r ∧ z = gadRight d (m r) then -α (eU r, eV r) else 0
  | (Sum.inr ⟨r, z⟩, Sum.inl a) => by
      classical
      exact if a = eU r ∧ z = gadLeft d (m r) then -α (eU r, eV r)
        else if a = eV r ∧ z = gadRight d (m r) then α (eU r, eV r) else 0
  | (Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₂, z₂⟩) => by
      classical exact if h : r₁ = r₂ then g r₁ z₁ (h ▸ z₂) else 0

lemma gadSubdivLift_antisymm {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v))
    (hg : ∀ r z₁ z₂, g r z₂ z₁ = -g r z₁ z₂) (x y : GadSubdivVert V d R m) :
    gadSubdivLift H eU eV α g (y, x) = -gadSubdivLift H eU eV α g (x, y) := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · dsimp only [gadSubdivLift]
    by_cases h : H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)
    · rw [ite_eq_left ⟨h.1.symm, fun r hr ↦ h.2 r (by rwa [Sym2.eq_swap] at hr)⟩,
        ite_eq_left h, hα a b h.1]
    · rw [ite_eq_right (fun ⟨hb, hr⟩ ↦
          h ⟨hb.symm, fun r hr' ↦ hr r (by rwa [Sym2.eq_swap] at hr')⟩),
        ite_eq_right h, neg_zero]
  · dsimp only [gadSubdivLift]; split_ifs <;> ring
  · dsimp only [gadSubdivLift]; split_ifs <;> ring
  · dsimp only [gadSubdivLift]
    by_cases h : r₁ = r₂
    · subst h; rw [dite_eq_left rfl, dite_eq_left rfl, hg r₁ z₁ z₂]
    · rw [dite_eq_right (Ne.symm h), dite_eq_right h, neg_zero]

lemma gadSubdivLift_eq_zero_of_not_adj {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    (hg : ∀ r z₁ z₂, ¬(gadGraph d (m r) (hm r)).Adj z₁ z₂ → g r z₁ z₂ = 0)
    {x y : GadSubdivVert V d R m} (hnot : ¬(gadSubdivGraph H eU eV hm).Adj x y) :
    gadSubdivLift H eU eV α g (x, y) = 0 := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · dsimp only [gadSubdivLift]; exact ite_eq_right (by simpa using hnot)
  · rw [gadSubdivGraph_adj_inl_inr, not_or] at hnot
    dsimp only [gadSubdivLift]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2]
  · rw [gadSubdivGraph_adj_inr_inl, not_or] at hnot
    dsimp only [gadSubdivLift]; rw [ite_eq_right hnot.1, ite_eq_right hnot.2]
  · dsimp only [gadSubdivLift]
    by_cases h : r₁ = r₂
    · subst h; rw [dite_eq_left rfl, hg r₁ z₁ z₂ (by simpa using hnot)]
    · rw [dite_eq_right h]

private lemma gadSubdivLift_inl_edge_val {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (a : V)
    (nb : H.neighborSet a) :
    gadSubdivLift H eU eV α g (Sum.inl a, (gadSubdivNeighborEquiv H eU eV hadj hinj hm a nb).1) =
      α (a, nb.1) := by
  let nb' := gadSubdivNeighborEquiv (d := d) H eU eV hadj hinj hm a nb
  have hval := gadSubdivNeighborEquiv_symm_val (d := d) H eU eV hadj hinj hm a nb'
  rw [(gadSubdivNeighborEquiv (d := d) H eU eV hadj hinj hm a).symm_apply_apply nb] at hval
  change gadSubdivLift H eU eV α g (Sum.inl a, nb'.1) = α (a, nb.1)
  have hadj' := nb'.2
  rcases hnb' : nb'.1 with b' | ⟨r, z⟩
  · simp only [hnb'] at hadj' hval
    change (gadSubdivGraph (d := d) H eU eV hm).Adj (Sum.inl a) (Sum.inl b') at hadj'
    rw [gadSubdivGraph_adj_inl_inl] at hadj'
    dsimp only [gadSubdivLift]
    rw [ite_eq_left hadj', hval]
  · simp only [hnb'] at hval
    rcases hval with ⟨rfl, rfl, hb⟩ | ⟨rfl, rfl, hb⟩
    · dsimp only [gadSubdivLift]
      rw [ite_eq_left ⟨rfl, rfl⟩, hb]
    · have hne : eV r ≠ eU r := (hadj r).ne.symm
      dsimp only [gadSubdivLift]
      rw [ite_eq_right (fun h ↦ hne h.1), ite_eq_left ⟨rfl, rfl⟩, hb, hα _ _ (hadj r)]

lemma gadSubdivLift_inl_sum {V : Type*} [Fintype V] {d : ℕ} {R : Type*} [Fintype R]
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (a : V) :
    finiteVertexSum (gadSubdivGraph H eU eV hm) (gadSubdivLift H eU eV α g) (Sum.inl a) =
      finiteVertexSum H α a := by
  classical
  rw [finiteVertexSum_eq_sum_neighborFinset, finiteVertexSum_eq_sum_neighborFinset,
    ← Finset.sum_coe_sort (H.neighborFinset a),
    ← Finset.sum_coe_sort ((gadSubdivGraph H eU eV hm).neighborFinset (Sum.inl a))]
  let e1 : H.neighborSet a ≃ {b // b ∈ H.neighborFinset a} :=
    Equiv.subtypeEquivRight fun b ↦ (H.mem_neighborFinset a b).symm
  let e2 : (gadSubdivGraph (d := d) H eU eV hm).neighborSet (Sum.inl a) ≃
      {y // y ∈ (gadSubdivGraph (d := d) H eU eV hm).neighborFinset (Sum.inl a)} :=
    Equiv.subtypeEquivRight fun y ↦
      ((gadSubdivGraph (d := d) H eU eV hm).mem_neighborFinset (Sum.inl a) y).symm
  rw [← Equiv.sum_comp e1, ← Equiv.sum_comp e2,
    ← Equiv.sum_comp (gadSubdivNeighborEquiv (d := d) H eU eV hadj hinj hm a)]
  exact Finset.sum_congr rfl fun nb _ ↦ gadSubdivLift_inl_edge_val H eU eV hadj hinj hm α g hα a nb

lemma gadSubdivLift_inr_sum {V : Type*} [Fintype V] {d : ℕ} {R : Type*} [Fintype R]
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (α : V × V → ℝ)
    (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    (hg0 : ∀ r z₁ z₂, ¬(gadGraph d (m r) (hm r)).Adj z₁ z₂ → g r z₁ z₂ = 0)
    (hsum : ∀ r z, ∑ z' : GadVert d (m r), g r z z' =
      if z = gadLeft d (m r) then α (eU r, eV r)
      else if z = gadRight d (m r) then -α (eU r, eV r) else 0)
    (r : R) (z : GadVert d (m r)) :
    finiteVertexSum (gadSubdivGraph H eU eV hm) (gadSubdivLift H eU eV α g)
      (Sum.inr ⟨r, z⟩) = 0 := by
  classical
  rw [finiteVertexSum_def, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hinl : (∑ a : V, if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z⟩) (Sum.inl a)
      then gadSubdivLift H eU eV α g (Sum.inr ⟨r, z⟩, Sum.inl a) else 0) =
      if z = gadLeft d (m r) then -α (eU r, eV r)
      else if z = gadRight d (m r) then α (eU r, eV r) else 0 := by
    induction z using gadVert_cases with
    | hL =>
      rw [ite_eq_left rfl, Finset.sum_eq_single (eU r)]
      · rw [ite_eq_left (by simp)]
        dsimp only [gadSubdivLift]; rw [ite_eq_left ⟨rfl, rfl⟩]
      · intro a _ ha
        exact ite_eq_right (by simp [ha, gadLeft_ne_gadRight])
      · intro h; exact absurd (Finset.mem_univ _) h
    | hR =>
      rw [ite_eq_right (gadRight_ne_gadLeft d (m r)), ite_eq_left rfl, Finset.sum_eq_single (eV r)]
      · rw [ite_eq_left (by simp)]
        dsimp only [gadSubdivLift]
        rw [ite_eq_right (fun h ↦ (hadj r).ne.symm h.1), ite_eq_left ⟨rfl, rfl⟩]
      · intro a _ ha
        exact ite_eq_right (by simp [ha, gadRight_ne_gadLeft])
      · intro h; exact absurd (Finset.mem_univ _) h
    | hM l j =>
      rw [ite_eq_right (gadLayer_ne_gadLeft l j), ite_eq_right (gadLayer_ne_gadRight l j)]
      exact Finset.sum_eq_zero fun a _ ↦
        ite_eq_right (by simp [gadLayer_ne_gadLeft l j, gadLayer_ne_gadRight l j])
  have hinr : (∑ r' : R, ∑ z' : GadVert d (m r'),
      if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z⟩) (Sum.inr ⟨r', z'⟩)
      then gadSubdivLift H eU eV α g (Sum.inr ⟨r, z⟩, Sum.inr ⟨r', z'⟩) else 0) =
      if z = gadLeft d (m r) then α (eU r, eV r)
      else if z = gadRight d (m r) then -α (eU r, eV r) else 0 := by
    rw [Finset.sum_eq_single r]
    · have hterm : ∀ z' : GadVert d (m r),
          (if (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z⟩) (Sum.inr ⟨r, z'⟩)
           then gadSubdivLift H eU eV α g (Sum.inr ⟨r, z⟩, Sum.inr ⟨r, z'⟩) else 0) =
          g r z z' := fun z' ↦ by
        by_cases hadjz : (gadGraph d (m r) (hm r)).Adj z z'
        · rw [ite_eq_left ((gadSubdivGraph_adj_inr_inr_same hm r z z').mpr hadjz)]
          dsimp only [gadSubdivLift]; rw [dite_eq_left rfl]
        · rw [ite_eq_right (by simpa using hadjz), hg0 r z z' hadjz]
      simp_rw [hterm, hsum r z]
    · intro r' _ hr'; exact Finset.sum_eq_zero fun z' _ ↦
        ite_eq_right (by simp [gadSubdivGraph_adj_inr_inr, hr'.symm])
    · intro h; exact absurd (Finset.mem_univ r) h
  calc _ =
      (if z = gadLeft d (m r) then -α (eU r, eV r)
        else if z = gadRight d (m r) then α (eU r, eV r) else 0) +
      (if z = gadLeft d (m r) then α (eU r, eV r)
        else if z = gadRight d (m r) then -α (eU r, eV r) else 0) :=
      congrArg₂ (· + ·) (by convert hinl) (by convert hinr)
    _ = 0 := by split_ifs <;> ring

/-- Explicit `{-1, 0, 1}`-valued flow on `GadVert d m` routing unit flow from `gadLeft` to
`gadRight` along spine index `j₀ = 0`. -/
def gadUnitFlow {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) : ℤ :=
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  ∑ k : Fin (2 * m + 1),
    ((if x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
        then (1 : ℤ) else 0) -
     (if y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
        then (1 : ℤ) else 0))

lemma gadUnitFlow_antisymm {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) :
    gadUnitFlow hd y x = -gadUnitFlow hd x y := by
  dsimp only [gadUnitFlow]; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

lemma gadUnitFlow_mem {d m : ℕ} (hd : 3 ≤ d) (x y : GadVert d m) :
    gadUnitFlow hd x y ∈ ({-1, 0, 1} : Set ℤ) := by
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  have hinj : ∀ k : Fin (2 * m + 1),
      x = gadSpineVertex j0 ⟨k.1, by omega⟩ → k.1 = gadDepth x := fun k hx ↦ by
    rw [hx, gadSpineVertex_depth]
  have h1 : (∑ k : Fin (2 * m + 1),
      if x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
      then (1 : ℤ) else 0) ∈ ({0, 1} : Set ℤ) := by
    by_cases hex : ∃ k : Fin (2 * m + 1),
        x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
    · obtain ⟨k₀, hk₀⟩ := hex; rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hk
        refine ite_eq_right fun h ↦ hk (Fin.ext ?_); rw [hinj k h.1, hinj k₀ hk₀.1]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun ⟨h1, h2⟩ ↦ hex k h1 h2)]
      simp
  have h2 : (∑ k : Fin (2 * m + 1),
      if y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
      then (1 : ℤ) else 0) ∈ ({0, 1} : Set ℤ) := by
    by_cases hex : ∃ k : Fin (2 * m + 1),
        y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
    · obtain ⟨k₀, hk₀⟩ := hex; rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hk; refine ite_eq_right fun h ↦ hk (Fin.ext ?_)
        have := congrArg gadDepth (h.1.symm.trans hk₀.1)
        simpa [gadSpineVertex_depth] using this
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right (fun ⟨h1, h2⟩ ↦ hex k h1 h2)]
      simp
  dsimp only [gadUnitFlow]; rw [Finset.sum_sub_distrib]
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] <;> simp

lemma gadUnitFlow_eq_zero_of_not_adj {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    {x y : GadVert d m} (hnot : ¬(gadGraph d m hm).Adj x y) :
    gadUnitFlow hd x y = 0 := by
  dsimp only [gadUnitFlow]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hadj := gadSpineVertex_adj (d := d) hm ⟨0, by omega⟩ k
  rw [ite_eq_right (fun ⟨hx, hy⟩ ↦ hnot (hx ▸ hy ▸ hadj)),
    ite_eq_right (fun ⟨hy, hx⟩ ↦ hnot (hx ▸ hy ▸ hadj.symm)), sub_zero]

lemma gadUnitFlow_sum {d m : ℕ} (hd : 3 ≤ d) (x : GadVert d m) :
    ∑ y : GadVert d m, gadUnitFlow hd x y =
      if x = gadLeft d m then 1 else if x = gadRight d m then -1 else 0 := by
  classical
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  dsimp only [gadUnitFlow]; rw [Finset.sum_comm]
  have hterm : ∀ k : Fin (2 * m + 1),
      (∑ y : GadVert d m,
        ((if x = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ y = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
            then (1 : ℤ) else 0) -
         (if y = gadSpineVertex j0 ⟨k.1, by omega⟩ ∧ x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩
            then (1 : ℤ) else 0))) =
      (if x = gadSpineVertex j0 ⟨k.1, by omega⟩ then (1 : ℤ) else 0) -
      (if x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0) := fun k ↦ by
    rw [Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_eq_single (gadSpineVertex j0 ⟨k.1 + 1, by omega⟩)] <;> simp_all
    · rw [Finset.sum_eq_single (gadSpineVertex j0 ⟨k.1, by omega⟩)] <;> simp_all
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  have htel : ∀ n (hn : n ≤ 2 * m + 1) (f : ℕ → ℤ),
      ∑ k : Fin n, (f k.1 - f (k.1 + 1)) = f 0 - f n := fun n _ f ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [ih (by omega)]; ring
  have hfn := htel (2 * m + 1) le_rfl (fun i ↦
    if h : i ≤ 2 * m + 1 then (if x = gadSpineVertex j0 ⟨i, by omega⟩ then (1 : ℤ) else 0) else 0)
  have hcongr : ∑ k : Fin (2 * m + 1),
      ((if x = gadSpineVertex j0 ⟨k.1, by omega⟩ then (1 : ℤ) else 0) -
       (if x = gadSpineVertex j0 ⟨k.1 + 1, by omega⟩ then (1 : ℤ) else 0)) =
      (if x = gadLeft d m then (1 : ℤ) else 0) -
      (if x = gadRight d m then (1 : ℤ) else 0) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hfn.trans ?_)
    · simp only [show k.1 ≤ 2 * m + 1 by omega, show k.1 + 1 ≤ 2 * m + 1 by omega, ↓reduceDIte]
    · simp only [Nat.zero_le, le_rfl, ↓reduceDIte, gadSpineVertex_zero, gadSpineVertex_last]
  rw [hcongr]
  by_cases hL : x = gadLeft d m
  · subst hL; simp [gadLeft_ne_gadRight]
  · simp [hL]; split_ifs <;> rfl

/-- Flow extension of an antisymmetric edge function `α : V × V → ℝ` across `gadSubdivGraph`. -/
noncomputable def gadSubdivFlow {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (α : V × V → ℝ) :
    GadSubdivVert V d R m × GadSubdivVert V d R m → ℝ :=
  gadSubdivLift H eU eV α (fun r z₁ z₂ ↦ α (eU r, eV r) * (gadUnitFlow hd z₁ z₂ : ℝ))

lemma gadSubdivFlow_antisymm {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (α : V × V → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (x y : GadSubdivVert V d R m) :
    gadSubdivFlow hd H eU eV α (y, x) = -gadSubdivFlow hd H eU eV α (x, y) :=
  gadSubdivLift_antisymm H eU eV α _ hα
    (fun _ z₁ z₂ ↦ by rw [gadUnitFlow_antisymm hd z₁ z₂, Int.cast_neg]; ring) x y

lemma gadSubdivFlow_eq_zero_of_not_adj {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (α : V × V → ℝ)
    {x y : GadSubdivVert V d R m} (hnot : ¬(gadSubdivGraph H eU eV hm).Adj x y) :
    gadSubdivFlow hd H eU eV α (x, y) = 0 :=
  gadSubdivLift_eq_zero_of_not_adj H eU eV hm α _
    (fun r _ _ h ↦ by rw [gadUnitFlow_eq_zero_of_not_adj hd (hm r) h, Int.cast_zero, mul_zero]) hnot

lemma gadSubdivFlow_val_mem {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ}
    (α : V × V → ℝ) (x y : GadSubdivVert V d R m) :
    gadSubdivFlow hd H eU eV α (x, y) = 0 ∨
    ∃ a b : V, H.Adj a b ∧
      (gadSubdivFlow hd H eU eV α (x, y) = α (a, b) ∨
       gadSubdivFlow hd H eU eV α (x, y) = -α (a, b)) := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · dsimp only [gadSubdivFlow, gadSubdivLift]; split_ifs with h
    exacts [Or.inr ⟨a, b, h.1, Or.inl rfl⟩, Or.inl rfl]
  · dsimp only [gadSubdivFlow, gadSubdivLift]; split_ifs
    exacts [Or.inr ⟨eU r₂, eV r₂, hadj r₂, Or.inl rfl⟩,
      Or.inr ⟨eU r₂, eV r₂, hadj r₂, Or.inr rfl⟩, Or.inl rfl]
  · dsimp only [gadSubdivFlow, gadSubdivLift]; split_ifs
    exacts [Or.inr ⟨eU r₁, eV r₁, hadj r₁, Or.inr rfl⟩,
      Or.inr ⟨eU r₁, eV r₁, hadj r₁, Or.inl rfl⟩, Or.inl rfl]
  · dsimp only [gadSubdivFlow, gadSubdivLift]; split_ifs with h
    · subst h; dsimp only
      have hmem := gadUnitFlow_mem hd z₁ z₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hneg | h0 | hpos
      · rw [hneg]; exact Or.inr ⟨eU r₁, eV r₁, hadj r₁, Or.inr (by norm_num)⟩
      · exact Or.inl (by simp [h0])
      · rw [hpos]; exact Or.inr ⟨eU r₁, eV r₁, hadj r₁, Or.inl (by norm_num)⟩
    · exact Or.inl rfl

theorem abs_gadSubdivFlow_le {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ}
    {α : V × V → ℝ} {B : ℝ} (hB : 0 ≤ B) (hα : ∀ a b, H.Adj a b → |α (a, b)| ≤ B)
    (x y : GadSubdivVert V d R m) :
    |gadSubdivFlow hd H eU eV α (x, y)| ≤ B := by
  rcases gadSubdivFlow_val_mem hd H eU eV hadj α x y with h0 | ⟨a, b, hab, h1 | h1⟩
  · simpa [h0]
  · rw [h1]; exact hα a b hab
  · rw [h1, abs_neg]; exact hα a b hab

theorem gadSubdivFlow_denom {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ}
    {α : V × V → ℝ} {D : ℝ}
    (hD : ∀ a b, H.Adj a b → ∃ k : ℤ, α (a, b) = (k : ℝ) / D)
    (x y : GadSubdivVert V d R m) :
    ∃ k : ℤ, gadSubdivFlow hd H eU eV α (x, y) = (k : ℝ) / D := by
  rcases gadSubdivFlow_val_mem hd H eU eV hadj α x y with h0 | ⟨a, b, hab, h1 | h1⟩
  · exact ⟨0, by simp [h0]⟩
  · obtain ⟨k, hk⟩ := hD a b hab; exact ⟨k, h1.trans hk⟩
  · obtain ⟨k, hk⟩ := hD a b hab; exact ⟨-k, by rw [h1, hk, Int.cast_neg, neg_div]⟩

theorem gadSubdivFlow_inl_sum {V : Type*} [Fintype V] {d : ℕ} (hd : 3 ≤ d)
    {R : Type*} [Fintype R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) (hinj : Function.Injective fun r ↦ s(eU r, eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (α : V × V → ℝ)
    (hα : ∀ u v, H.Adj u v → α (v, u) = -α (u, v)) (a : V) :
    finiteVertexSum (gadSubdivGraph H eU eV hm) (gadSubdivFlow hd H eU eV α) (Sum.inl a) =
      finiteVertexSum H α a :=
  gadSubdivLift_inl_sum H eU eV hadj hinj hm α _ hα a

theorem gadSubdivFlow_inr_sum {V : Type*} [Fintype V] {d : ℕ} (hd : 3 ≤ d)
    {R : Type*} [Fintype R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (α : V × V → ℝ)
    (r : R) (z : GadVert d (m r)) :
    finiteVertexSum (gadSubdivGraph H eU eV hm) (gadSubdivFlow hd H eU eV α) (Sum.inr ⟨r, z⟩) =
      0 :=
  gadSubdivLift_inr_sum H eU eV hadj hm α _
    (fun r _ _ h ↦ by rw [gadUnitFlow_eq_zero_of_not_adj hd (hm r) h, Int.cast_zero, mul_zero])
    (fun r z ↦ by rw [← Finset.mul_sum, ← Int.cast_sum, gadUnitFlow_sum hd z]; split_ifs <;> simp)
    r z

theorem isFiniteCirculation_gadSubdivFlow {V : Type*} [Fintype V] {d : ℕ} (hd : 3 ≤ d)
    {R : Type*} [Fintype R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) (hinj : Function.Injective fun r ↦ s(eU r, eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) {α : V × V → ℝ} (hα : IsFiniteCirculation H α) :
    IsFiniteCirculation (gadSubdivGraph H eU eV hm) (gadSubdivFlow hd H eU eV α) :=
  let hα' := isFiniteCirculation_iff.mp hα
  isFiniteCirculation_iff.mpr ⟨fun x y _ ↦ gadSubdivFlow_antisymm hd H eU eV α hα'.1 x y, fun x ↦ by
    rcases x with a | ⟨r, z⟩
    · rw [gadSubdivFlow_inl_sum hd H eU eV hadj hinj hm α hα'.1 a, hα'.2 a]
    · exact gadSubdivFlow_inr_sum hd H eU eV hadj hm α r z⟩

/-- Proper 2-coloring extension of `col : V → Bool` across `gadSubdivGraph`. -/
def gadSubdivColor {V : Type*} {d : ℕ} {R : Type*} (eU : R → V) (m : R → ℕ)
    (col : V → Bool) : GadSubdivVert V d R m → Bool
  | Sum.inl a => col a
  | Sum.inr ⟨r, z⟩ => xor (col (eU r)) (gadBipartiteColor z)

theorem gadSubdivBipartite {V : Type*} {d : ℕ} {R : Type*} {H : SimpleGraph V}
    {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    {col : V → Bool} (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    {x y : GadSubdivVert V d R m} (hxy : (gadSubdivGraph H eU eV hm).Adj x y) :
    gadSubdivColor eU m col x ≠ gadSubdivColor eU m col y := by
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · exact hcol a b ((gadSubdivGraph_adj_inl_inl hm a b).mp hxy).1
  · rcases (gadSubdivGraph_adj_inl_inr hm a r₂ z₂).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [gadSubdivColor, gadBipartiteColor_left]
    · simpa [gadSubdivColor, gadBipartiteColor_right] using (hcol _ _ (hadj r₂)).symm
  · rcases (gadSubdivGraph_adj_inr_inl hm r₁ z₁ b).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [gadSubdivColor, gadBipartiteColor_left]
    · simpa [gadSubdivColor, gadBipartiteColor_right] using hcol _ _ (hadj r₁)
  · rcases (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp hxy with ⟨rfl, hz⟩
    dsimp only at hz
    intro heq; apply gadBipartiteColor_ne_of_adj (hm r₁) hz
    rcases Bool.eq_false_or_eq_true (col (eU r₁)) with hcol1 | hcol1 <;>
      cases h1 : gadBipartiteColor z₁ <;> cases h2 : gadBipartiteColor z₂ <;>
      simp only [gadSubdivColor, hcol1, h1, h2] at heq <;>
      first | rfl | exact absurd heq (by decide)

/-- Balanced orientation extension of `β : V × V → ℝ` across `gadSubdivGraph` of degree `2 * d`. -/
noncomputable def gadSubdivBalancedOrient {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (β : V × V → ℝ) :
    GadSubdivVert V (2 * d) R m × GadSubdivVert V (2 * d) R m → ℝ :=
  gadSubdivLift H eU eV β (fun r z₁ z₂ ↦ β (eU r, eV r) * gadBalancedOrient d (m r) z₁ z₂)

theorem gadSubdivBalancedOrient_antisymm {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (β : V × V → ℝ)
    (hβ : ∀ u v, H.Adj u v → β (v, u) = -β (u, v)) (x y : GadSubdivVert V (2 * d) R m) :
    gadSubdivBalancedOrient H eU eV β (y, x) = -gadSubdivBalancedOrient H eU eV β (x, y) :=
  gadSubdivLift_antisymm H eU eV β _ hβ
    (fun _ z₁ z₂ ↦ by rw [gadBalancedOrient_antisymm]; ring) x y

theorem gadSubdivBalancedOrient_mem_pm_one {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) {β : V × V → ℝ}
    (hβ_pm : ∀ u v, H.Adj u v → β (u, v) ∈ ({1, -1} : Set ℝ))
    {x y : GadSubdivVert V (2 * d) R m} (hxy : (gadSubdivGraph H eU eV hm).Adj x y) :
    gadSubdivBalancedOrient H eU eV β (x, y) ∈ ({1, -1} : Set ℝ) := by
  classical
  rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
  · rw [gadSubdivGraph_adj_inl_inl] at hxy
    dsimp only [gadSubdivBalancedOrient, gadSubdivLift]; rw [ite_eq_left hxy]; exact hβ_pm _ _ hxy.1
  · rcases (gadSubdivGraph_adj_inl_inr hm a r₂ z₂).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [gadSubdivBalancedOrient, gadSubdivLift]; rw [ite_eq_left ⟨rfl, rfl⟩]
      exact hβ_pm _ _ (hadj r₂)
    · dsimp only [gadSubdivBalancedOrient, gadSubdivLift]
      rw [ite_eq_right (fun h ↦ (hadj r₂).ne.symm h.1), ite_eq_left ⟨rfl, rfl⟩]
      have hpm := hβ_pm _ _ (hadj r₂)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpm
      rcases hpm with h | h <;> simp [h]
  · rcases (gadSubdivGraph_adj_inr_inl hm r₁ z₁ b).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [gadSubdivBalancedOrient, gadSubdivLift]; rw [ite_eq_left ⟨rfl, rfl⟩]
      have hpm := hβ_pm _ _ (hadj r₁)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpm
      rcases hpm with h | h <;> simp [h]
    · dsimp only [gadSubdivBalancedOrient, gadSubdivLift]
      rw [ite_eq_right (fun h ↦ (hadj r₁).ne.symm h.1), ite_eq_left ⟨rfl, rfl⟩]
      exact hβ_pm _ _ (hadj r₁)
  · rcases (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp hxy with ⟨rfl, hz⟩
    dsimp only at hz
    dsimp only [gadSubdivBalancedOrient, gadSubdivLift]; rw [dite_eq_left rfl]
    have h1 := hβ_pm _ _ (hadj r₁)
    have h2 := gadBalancedOrient_mem_pm_one (hm r₁) hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

theorem gadSubdivBalancedOrient_inl_sum {V : Type*} [Fintype V] {d : ℕ} {R : Type*} [Fintype R]
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (β : V × V → ℝ) (hβ : ∀ u v, H.Adj u v → β (v, u) = -β (u, v)) (a : V) :
    finiteVertexSum (gadSubdivGraph H eU eV hm)
        (gadSubdivBalancedOrient (d := d) H eU eV β) (Sum.inl a) =
      finiteVertexSum H β a :=
  gadSubdivLift_inl_sum H eU eV hadj hinj hm β _ hβ a

theorem gadSubdivBalancedOrient_inr_sum {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [Fintype R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (β : V × V → ℝ)
    (r : R) (z : GadVert (2 * d) (m r)) :
    finiteVertexSum (gadSubdivGraph H eU eV hm)
        (gadSubdivBalancedOrient (d := d) H eU eV β) (Sum.inr ⟨r, z⟩) = 0 :=
  gadSubdivLift_inr_sum H eU eV hadj hm β _
    (fun r _ _ h ↦ by rw [gadBalancedOrient_eq_zero_of_not_adj (hm r) h, mul_zero])
    (fun r z ↦ by
      rw [← Finset.mul_sum]
      induction z using gadVert_cases with
      | hL => rw [gadBalancedOrient_left_sum hd (hm r)]; simp
      | hR => rw [gadBalancedOrient_right_sum hd (hm r)]; simp
      | hM l j => rw [gadBalancedOrient_layer_sum hd (hm r) l j]; simp) r z

/-- Schreier `d`-label flow extension across `gadSubdivGraph` of degree `2 * d`. -/
noncomputable def gadSubdivSchreierFlow {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d) :
    GadSubdivVert V (2 * d) R m × GadSubdivVert V (2 * d) R m → ℝ :=
  gadSubdivLift H eU eV (α c) (fun r z₁ z₂ ↦ sgn r * gadSchreierFlow d (m r) (lbl r) c z₁ z₂)

theorem gadSubdivSchreierFlow_antisymm {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    (hα : ∀ u v, H.Adj u v → α c (v, u) = -α c (u, v)) (x y : GadSubdivVert V (2 * d) R m) :
    gadSubdivSchreierFlow H eU eV lbl sgn α c (y, x) =
      -gadSubdivSchreierFlow H eU eV lbl sgn α c (x, y) :=
  gadSubdivLift_antisymm H eU eV (α c) _ hα
    (fun r z₁ z₂ ↦ by rw [gadSchreierFlow_antisymm]; ring) x y

theorem gadSubdivSchreierFlow_eq_zero_of_not_adj {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    {x y : GadSubdivVert V (2 * d) R m} (hnot : ¬(gadSubdivGraph H eU eV hm).Adj x y) :
    gadSubdivSchreierFlow H eU eV lbl sgn α c (x, y) = 0 :=
  gadSubdivLift_eq_zero_of_not_adj H eU eV hm (α c) _
    (fun r _ _ h ↦ by rw [gadSchreierFlow_eq_zero_of_not_adj (hm r) (lbl r) c h, mul_zero]) hnot

theorem gadSubdivSchreierFlow_inl_sum {V : Type*} [Fintype V] {d : ℕ} {R : Type*} [Fintype R]
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    (hα : ∀ u v, H.Adj u v → α c (v, u) = -α c (u, v)) (a : V) :
    finiteVertexSum (gadSubdivGraph H eU eV hm)
        (gadSubdivSchreierFlow H eU eV lbl sgn α c) (Sum.inl a) =
      finiteVertexSum H (α c) a :=
  gadSubdivLift_inl_sum H eU eV hadj hinj hm (α c) _ hα a

theorem gadSubdivSchreierFlow_inr_sum {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [Fintype R] (H : SimpleGraph V) (eU eV : R → V)
    (hadj : ∀ r, H.Adj (eU r) (eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    (hsgn : ∀ r c', α c' (eU r, eV r) = if c' = lbl r then sgn r else 0)
    (r : R) (z : GadVert (2 * d) (m r)) :
    finiteVertexSum (gadSubdivGraph H eU eV hm)
        (gadSubdivSchreierFlow H eU eV lbl sgn α c) (Sum.inr ⟨r, z⟩) = 0 :=
  gadSubdivLift_inr_sum H eU eV hadj hm (α c) _
    (fun r _ _ h ↦ by rw [gadSchreierFlow_eq_zero_of_not_adj (hm r) (lbl r) c h, mul_zero])
    (fun r z ↦ by
      rw [← Finset.mul_sum, hsgn r c]
      induction z using gadVert_cases with
      | hL =>
        rw [gadSchreierFlow_left_sum (hm r) (lbl r) c, ite_eq_left rfl]
        split_ifs <;> ring
      | hR =>
        rw [gadSchreierFlow_right_sum (hm r) (lbl r) c,
          ite_eq_right (gadRight_ne_gadLeft (2 * d) (m r)), ite_eq_left rfl]
        split_ifs <;> ring
      | hM l j =>
        rw [gadSchreierFlow_layer_sum hd (hm r) (lbl r) c l j, mul_zero,
          ite_eq_right (gadLayer_ne_gadLeft l j), ite_eq_right (gadLayer_ne_gadRight l j)])
    r z

theorem gadSubdivSchreierFlow_unique_val {V : Type*} {d : ℕ} (hd : 2 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ)
    (hα_anti : ∀ c u v, H.Adj u v → α c (v, u) = -α c (u, v))
    (hsgn_pm : ∀ r, sgn r = 1 ∨ sgn r = -1)
    (hsgn : ∀ r c, α c (eU r, eV r) = if c = lbl r then sgn r else 0)
    (huniq_H : ∀ (c : Fin d) (a : V) (v : ℝ), v = 1 ∨ v = -1 →
      ∃! b : V, H.Adj a b ∧ α c (a, b) = v)
    (c : Fin d) (x : GadSubdivVert V (2 * d) R m) (v : ℝ) (hv : v = 1 ∨ v = -1) :
    ∃! y : GadSubdivVert V (2 * d) R m,
      (gadSubdivGraph H eU eV hm).Adj x y ∧
      gadSubdivSchreierFlow H eU eV lbl sgn α c (x, y) = v := by
  classical
  rcases x with a | ⟨r, z⟩
  · let φ := gadSubdivNeighborEquiv (d := 2 * d) H eU eV hadj hinj hm a
    obtain ⟨b₀, ⟨hb₀, hα₀⟩, hub₀⟩ := huniq_H c a v hv
    refine ⟨(φ ⟨b₀, hb₀⟩).1, ⟨(φ ⟨b₀, hb₀⟩).2,
      (gadSubdivLift_inl_edge_val H eU eV hadj hinj hm (α c) _ (hα_anti c) a ⟨b₀, hb₀⟩).trans
        hα₀⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
    let nb := φ.symm ⟨y, hy⟩
    have hny : (φ nb).1 = y := congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
    have hval : gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inl a, (φ nb).1) = α c (a, nb.1) :=
      gadSubdivLift_inl_edge_val H eU eV hadj hinj hm (α c) _ (hα_anti c) a nb
    rw [← hny, hval] at hfy
    exact hny.symm.trans (congrArg (fun z : H.neighborSet a ↦ (φ z).1)
      (Subtype.ext (hub₀ nb.1 ⟨nb.2, hfy⟩)))
  · have hmul_inv : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ z',
        (s * gadSchreierFlow d (m r) (lbl r) c z z' = v ↔
          gadSchreierFlow d (m r) (lbl r) c z z' = s * v) := by
      rintro s (rfl | rfl) z' <;> constructor <;> intro h <;> linarith
    have hsv_pm : sgn r * v = 1 ∨ sgn r * v = -1 := by
      rcases hsgn_pm r with hs | hs <;> rcases hv with hv' | hv' <;> simp [hs, hv']
    have h_inr : (∀ a', (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z⟩) (Sum.inl a') →
          gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, z⟩, Sum.inl a') ≠ v) →
        (∃! z₀ : GadVert (2 * d) (m r),
          (gadGraph (2 * d) (m r) (hm r)).Adj z z₀ ∧
          gadSchreierFlow d (m r) (lbl r) c z z₀ = sgn r * v) →
        ∃! y : GadSubdivVert V (2 * d) R m,
          (gadSubdivGraph H eU eV hm).Adj (Sum.inr ⟨r, z⟩) y ∧
          gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, z⟩, y) = v := by
      intro hno_inl ⟨z₀, ⟨hz₀, hfz₀⟩, huz₀⟩
      refine ⟨Sum.inr ⟨r, z₀⟩, ⟨by simp [hz₀], by
        dsimp only [gadSubdivSchreierFlow, gadSubdivLift]; rw [dite_eq_left rfl]
        exact (hmul_inv _ (hsgn_pm r) z₀).mpr hfz₀⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
      rcases y with a' | ⟨r', z'⟩
      · exact absurd hfy (hno_inl a' hy)
      · rcases (gadSubdivGraph_adj_inr_inr hm r r' _ z').mp hy with ⟨rfl, hgz⟩
        dsimp only at hgz
        dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
        rw [dite_eq_left rfl, hmul_inv _ (hsgn_pm r)] at hfy
        exact congrArg (fun q : GadVert (2 * d) (m r) ↦
          (Sum.inr ⟨r, q⟩ : GadSubdivVert V (2 * d) R m)) (huz₀ z' ⟨hgz, hfy⟩)
    induction z using gadVert_cases with
    | hL =>
      by_cases hc : c = lbl r
      · subst hc; by_cases hsv : sgn r * v = 1
        · refine h_inr (fun a' hy hfy ↦ ?_)
            (hsv ▸ gadSchreierFlow_left_out_unique (hm r) (lbl r) (lbl r))
          rcases (gadSubdivGraph_adj_inr_inl hm r _ a').mp hy with ⟨rfl, _⟩ | ⟨_, hbad⟩
          · dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
            rw [ite_eq_left ⟨rfl, rfl⟩, hsgn r (lbl r), ite_eq_left rfl] at hfy
            rcases hsgn_pm r with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hfy hsv <;> linarith
          · exact gadLeft_ne_gadRight (2 * d) (m r) hbad
        · have hsv_neg : sgn r * v = -1 := hsv_pm.resolve_left hsv
          refine ⟨Sum.inl (eU r), ⟨by simp, by
            dsimp only [gadSubdivSchreierFlow, gadSubdivLift]
            rw [ite_eq_left ⟨rfl, rfl⟩, hsgn r (lbl r), ite_eq_left rfl]
            rcases hsgn_pm r with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hsv_neg ⊢ <;> linarith⟩,
            fun y ⟨hy, hfy⟩ ↦ ?_⟩
          rcases y with a' | ⟨r', z'⟩
          · rcases (gadSubdivGraph_adj_inr_inl hm r _ a').mp hy with ⟨rfl, _⟩ | ⟨_, hbad⟩
            · rfl
            · exact absurd hbad (gadLeft_ne_gadRight (2 * d) (m r))
          · exfalso; rcases (gadSubdivGraph_adj_inr_inr hm r r' _ z').mp hy with ⟨rfl, _⟩
            dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
            rw [dite_eq_left rfl, hmul_inv _ (hsgn_pm r)] at hfy
            exact gadSchreierFlow_left_in_eq_zero (hm r) (lbl r) z' (hfy.trans hsv_neg)
      · refine h_inr (fun a' _ hfy ↦ ?_) ?_
        · dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
          rw [hsgn r c, ite_eq_right hc] at hfy; split_ifs at hfy <;>
            rcases hv with rfl | rfl <;> norm_num at hfy
        · rcases hsv_pm with h | h <;> rw [h]
          exacts [gadSchreierFlow_left_out_unique (hm r) (lbl r) c,
            gadSchreierFlow_left_in_unique (hm r) hc]
    | hR =>
      by_cases hc : c = lbl r
      · subst hc; by_cases hsv : sgn r * v = -1
        · refine h_inr (fun a' hy hfy ↦ ?_)
            (hsv ▸ gadSchreierFlow_right_in_unique (hm r) (lbl r) (lbl r))
          rcases (gadSubdivGraph_adj_inr_inl hm r _ a').mp hy with ⟨_, hbad⟩ | ⟨rfl, _⟩
          · exact gadRight_ne_gadLeft (2 * d) (m r) hbad
          · dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
            rw [ite_eq_right (fun h ↦ gadRight_ne_gadLeft (2 * d) (m r) h.2),
              ite_eq_left ⟨rfl, rfl⟩, hsgn r (lbl r), ite_eq_left rfl] at hfy
            rcases hsgn_pm r with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hfy hsv <;> linarith
        · have hsv_pos : sgn r * v = 1 := hsv_pm.resolve_right hsv
          refine ⟨Sum.inl (eV r), ⟨by simp, by
            dsimp only [gadSubdivSchreierFlow, gadSubdivLift]
            rw [ite_eq_right (fun h ↦ gadRight_ne_gadLeft (2 * d) (m r) h.2),
              ite_eq_left ⟨rfl, rfl⟩, hsgn r (lbl r), ite_eq_left rfl]
            rcases hsgn_pm r with hs | hs <;> rcases hv with hv' | hv' <;>
              rw [hs, hv'] at hsv_pos ⊢ <;> linarith⟩,
            fun y ⟨hy, hfy⟩ ↦ ?_⟩
          rcases y with a' | ⟨r', z'⟩
          · rcases (gadSubdivGraph_adj_inr_inl hm r _ a').mp hy with ⟨_, hbad⟩ | ⟨rfl, _⟩
            · exact absurd hbad (gadRight_ne_gadLeft (2 * d) (m r))
            · rfl
          · exfalso; rcases (gadSubdivGraph_adj_inr_inr hm r r' _ z').mp hy with ⟨rfl, _⟩
            dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
            rw [dite_eq_left rfl, hmul_inv _ (hsgn_pm r)] at hfy
            exact gadSchreierFlow_right_out_eq_zero (hm r) (lbl r) z' (hfy.trans hsv_pos)
      · refine h_inr (fun a' _ hfy ↦ ?_) ?_
        · dsimp only [gadSubdivSchreierFlow, gadSubdivLift] at hfy
          rw [hsgn r c, ite_eq_right hc] at hfy; split_ifs at hfy <;>
            rcases hv with rfl | rfl <;> norm_num at hfy
        · rcases hsv_pm with h | h <;> rw [h]
          exacts [gadSchreierFlow_right_out_unique (hm r) hc,
            gadSchreierFlow_right_in_unique (hm r) (lbl r) c]
    | hM l j =>
      refine h_inr (fun a' hy _ ↦ ?_) ?_
      · rcases (gadSubdivGraph_adj_inr_inl hm r _ a').mp hy with ⟨_, h⟩ | ⟨_, h⟩
        exacts [gadLayer_ne_gadLeft l j h, gadLayer_ne_gadRight l j h]
      · rcases hsv_pm with h | h <;> rw [h]
        exacts [gadSchreierFlow_layer_out_unique hd (hm r) (lbl r) c l j,
          gadSchreierFlow_layer_in_unique hd (hm r) (lbl r) c l j]

/-- Proper `d`-edge coloring extension across `gadSubdivGraph`. -/
noncomputable def gadSubdivEdgeColor {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (col : H.EdgeLabeling (Fin d)) :
    (gadSubdivGraph (d := d) H eU eV hm).EdgeLabeling (Fin d) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y h ↦ match x, y, h with
      | Sum.inl a, Sum.inl b, h => col.get a b ((gadSubdivGraph_adj_inl_inl hm a b).mp h).1
      | Sum.inl _, Sum.inr ⟨r, _⟩, _ => col.get (eU r) (eV r) (hadj r)
      | Sum.inr ⟨r, _⟩, Sum.inl _, _ => col.get (eU r) (eV r) (hadj r)
      | Sum.inr ⟨r₁, z₁⟩, Sum.inr ⟨r₂, z₂⟩, h =>
          have h' := (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp h
          have hr : r₁ = r₂ := h'.1
          have hz : (gadGraph d (m r₁) (hm r₁)).Adj z₁ (hr ▸ z₂) := h'.2
          (gadEdgeColor d (m r₁) (hm r₁) (col.get (eU r₁) (eV r₁) (hadj r₁))).get z₁ (hr ▸ z₂) hz)
    (fun x y h ↦ by
      rcases x with a | ⟨r₁, z₁⟩ <;> rcases y with b | ⟨r₂, z₂⟩
      · exact congrArg col (Subtype.ext Sym2.eq_swap)
      · rfl
      · rfl
      · rcases (gadSubdivGraph_adj_inr_inr hm r₁ r₂ z₁ z₂).mp h with ⟨rfl, hz⟩
        dsimp only at hz ⊢
        exact congrArg (gadEdgeColor d (m r₁) (hm r₁) (col.get (eU r₁) (eV r₁) (hadj r₁)))
          (Subtype.ext Sym2.eq_swap))

theorem isProperEdgeColoring_gadSubdivEdgeColor {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r))
    (hinj : Function.Injective fun r ↦ s(eU r, eV r)) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r)
    {col : H.EdgeLabeling (Fin d)} (hcol : H.IsProperEdgeColoring col) :
    (gadSubdivGraph H eU eV hm).IsProperEdgeColoring (gadSubdivEdgeColor hadj hm col) := by
  classical
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hcol ⊢
  intro x y₁ y₂ h₁ h₂ heq
  rcases x with a | ⟨r, z⟩
  · let φ := gadSubdivNeighborEquiv (d := d) H eU eV hadj hinj hm a
    have hval : ∀ nb : (gadSubdivGraph (d := d) H eU eV hm).neighborSet (Sum.inl a),
        ∀ (h : (gadSubdivGraph H eU eV hm).Adj (Sum.inl a) nb.1),
          (gadSubdivEdgeColor hadj hm col).get (Sum.inl a) nb.1 h =
            col.get a (φ.symm nb).1 (φ.symm nb).2 := fun nb h ↦ by
      have hsym := gadSubdivNeighborEquiv_symm_val (d := d) H eU eV hadj hinj hm a nb
      rcases nb with ⟨b | ⟨r, z⟩, hy⟩
      · dsimp only at hsym
        change col.get a b ((gadSubdivGraph_adj_inl_inl hm a b).mp h).1 = col.get a _ _
        congr 1; exact hsym.symm
      · rcases hsym with ⟨rfl, rfl, hsym⟩ | ⟨rfl, rfl, hsym⟩
        · change col.get (eU r) (eV r) (hadj r) = col.get (eU r) _ _; congr 1; exact hsym.symm
        · change col.get (eU r) (eV r) (hadj r) = col.get (eV r) _ _
          rw [show col.get (eU r) (eV r) (hadj r) = col.get (eV r) (eU r) (hadj r).symm from
            congrArg col (Subtype.ext Sym2.eq_swap)]
          congr 1; exact hsym.symm
    change (gadSubdivEdgeColor hadj hm col).get (Sum.inl a) y₁ h₁ =
      (gadSubdivEdgeColor hadj hm col).get (Sum.inl a) y₂ h₂ at heq
    rw [hval ⟨y₁, h₁⟩ h₁, hval ⟨y₂, h₂⟩ h₂] at heq
    exact congrArg Subtype.val (φ.symm.injective (Subtype.ext
      (hcol a _ _ (φ.symm ⟨y₁, h₁⟩).2 (φ.symm ⟨y₂, h₂⟩).2 heq)))
  · rcases y₁ with a₁ | ⟨r₁, z₁⟩ <;> rcases y₂ with a₂ | ⟨r₂, z₂⟩
    · rcases (gadSubdivGraph_adj_inr_inl hm r z a₁).mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases (gadSubdivGraph_adj_inr_inl hm r _ a₂).mp h₂ with ⟨h2, hbad⟩ | ⟨h2, hbad⟩
      exacts [congrArg Sum.inl h2.symm, absurd hbad (gadLeft_ne_gadRight d (m r)),
        absurd hbad (gadRight_ne_gadLeft d (m r)), congrArg Sum.inl h2.symm]
    · exfalso; rcases (gadSubdivGraph_adj_inr_inr hm r r₂ z z₂).mp h₂ with ⟨rfl, hz₂⟩
      dsimp only at hz₂
      rcases (gadSubdivGraph_adj_inr_inl hm r z a₁).mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [gadEdgeColor_left_ne (hm r) _ hz₂ heq.symm,
        gadEdgeColor_right_ne (hm r) _ hz₂ heq.symm]
    · exfalso; rcases (gadSubdivGraph_adj_inr_inr hm r r₁ z z₁).mp h₁ with ⟨rfl, hz₁⟩
      dsimp only at hz₁
      rcases (gadSubdivGraph_adj_inr_inl hm r z a₂).mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [gadEdgeColor_left_ne (hm r) _ hz₁ heq,
        gadEdgeColor_right_ne (hm r) _ hz₁ heq]
    · rcases (gadSubdivGraph_adj_inr_inr hm r r₁ z z₁).mp h₁ with ⟨rfl, hz₁⟩
      rcases (gadSubdivGraph_adj_inr_inr hm r r₂ z z₂).mp h₂ with ⟨rfl, hz₂⟩
      dsimp only at hz₁ hz₂
      have hp := isProperEdgeColoring_gadEdgeColor (hm r) (col.get (eU r) (eV r) (hadj r))
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hp
      exact congrArg (fun q : GadVert d (m r) ↦
        (Sum.inr ⟨r, q⟩ : GadSubdivVert V d R m)) (hp z z₁ z₂ hz₁ hz₂ heq)

lemma gadUnitFlow_layer_layer_ne_zero {d m : ℕ} (hd : 3 ≤ d)
    (l₁ l₂ : Fin (2 * m)) (j₁ j₂ : Fin (d - 1)) (hj : j₁.1 ≠ 0 ∨ j₂.1 ≠ 0) :
    gadUnitFlow hd (gadLayer l₁ j₁) (gadLayer l₂ j₂) = 0 := by
  dsimp only [gadUnitFlow]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : ∀ (l : Fin (2 * m)) (j : Fin (d - 1)) (i : Fin (2 * m + 2)),
      j.1 ≠ 0 → gadLayer l j ≠ gadSpineVertex (⟨0, by omega⟩ : Fin (d - 1)) i := by
    intro l j i hj0 heq
    have hi0 : i.1 ≠ 0 := fun h0 ↦ by
      have := congrArg gadDepth heq
      rw [gadDepth_layer, gadSpineVertex_depth, h0] at this; omega
    have hiL : i.1 ≠ 2 * m + 1 := fun hL ↦ by
      have := congrArg gadDepth heq
      rw [gadDepth_layer, gadSpineVertex_depth, hL] at this; omega
    have hsp := gadSpineVertex_mid (d := d) (m := m) (⟨0, by omega⟩ : Fin (d - 1))
      ⟨i.1 - 1, by omega⟩
    have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (2 * m)).1 + 1, by omega⟩ : Fin (2 * m + 2)) = i :=
      Fin.ext (by dsimp; omega)
    rw [hi_eq] at hsp
    rw [hsp] at heq
    exact hj0 (congrArg Fin.val (gadLayer_inj.mp heq).2)
  rcases hj with hj1 | hj2
  · rw [ite_eq_right (fun h ↦ hne l₁ j₁ _ hj1 h.1),
      ite_eq_right (fun h ↦ hne l₁ j₁ _ hj1 h.2), sub_zero]
  · rw [ite_eq_right (fun h ↦ hne l₂ j₂ _ hj2 h.2),
      ite_eq_right (fun h ↦ hne l₂ j₂ _ hj2 h.1), sub_zero]

lemma gadSubdivLift_inl_inl {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    {a b : V} (h : H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)) :
    gadSubdivLift H eU eV α g (Sum.inl a, Sum.inl b) = α (a, b) := by
  classical dsimp only [gadSubdivLift]; exact ite_eq_left h

lemma gadSubdivLift_inr_inr_same {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (α : V × V → ℝ) (g : ∀ r : R, GadVert d (m r) → GadVert d (m r) → ℝ)
    (r : R) (z₁ z₂ : GadVert d (m r)) :
    gadSubdivLift H eU eV α g (Sum.inr ⟨r, z₁⟩, Sum.inr ⟨r, z₂⟩) = g r z₁ z₂ := by
  classical dsimp only [gadSubdivLift]; exact dite_eq_left rfl

lemma gadSubdivFlow_inl_inl {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (m : R → ℕ) (α : V × V → ℝ)
    {a b : V} (h : H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)) :
    gadSubdivFlow hd H eU eV (m := m) α (Sum.inl a, Sum.inl b) = α (a, b) :=
  gadSubdivLift_inl_inl H eU eV α _ h

lemma gadSubdivFlow_inr_inr_same {V : Type*} {d : ℕ} (hd : 3 ≤ d) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (α : V × V → ℝ)
    (r : R) (z₁ z₂ : GadVert d (m r)) :
    gadSubdivFlow hd H eU eV α (Sum.inr ⟨r, z₁⟩, Sum.inr ⟨r, z₂⟩) =
      α (eU r, eV r) * (gadUnitFlow hd z₁ z₂ : ℝ) :=
  gadSubdivLift_inr_inr_same H eU eV α _ r z₁ z₂

lemma gadSubdivBalancedOrient_inl_inl {V : Type*} (d : ℕ) {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (m : R → ℕ) (β : V × V → ℝ)
    {a b : V} (h : H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)) :
    gadSubdivBalancedOrient (d := d) H eU eV (m := m) β (Sum.inl a, Sum.inl b) = β (a, b) :=
  gadSubdivLift_inl_inl H eU eV β _ h

lemma gadSubdivBalancedOrient_inr_inr_same {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (β : V × V → ℝ)
    (r : R) (z₁ z₂ : GadVert (2 * d) (m r)) :
    gadSubdivBalancedOrient H eU eV β (Sum.inr ⟨r, z₁⟩, Sum.inr ⟨r, z₂⟩) =
      β (eU r, eV r) * gadBalancedOrient d (m r) z₁ z₂ :=
  gadSubdivLift_inr_inr_same H eU eV β _ r z₁ z₂

lemma gadSubdivBalancedOrient_eq_zero_of_not_adj {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (β : V × V → ℝ)
    {x y : GadSubdivVert V (2 * d) R m} (hnot : ¬(gadSubdivGraph H eU eV hm).Adj x y) :
    gadSubdivBalancedOrient H eU eV β (x, y) = 0 :=
  gadSubdivLift_eq_zero_of_not_adj H eU eV hm β _
    (fun r _ _ h ↦ by rw [gadBalancedOrient_eq_zero_of_not_adj (hm r) h, mul_zero]) hnot

lemma gadSubdivSchreierFlow_inl_inl {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) (m : R → ℕ)
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    {a b : V} (h : H.Adj a b ∧ ∀ r, s(a, b) ≠ s(eU r, eV r)) :
    gadSubdivSchreierFlow H eU eV (m := m) lbl sgn α c (Sum.inl a, Sum.inl b) = α c (a, b) :=
  gadSubdivLift_inl_inl H eU eV (α c) _ h

lemma gadSubdivSchreierFlow_inr_inr_same {V : Type*} {d : ℕ} {R : Type*}
    (H : SimpleGraph V) (eU eV : R → V) {m : R → ℕ}
    (lbl : R → Fin d) (sgn : R → ℝ) (α : Fin d → V × V → ℝ) (c : Fin d)
    (r : R) (z₁ z₂ : GadVert (2 * d) (m r)) :
    gadSubdivSchreierFlow H eU eV lbl sgn α c (Sum.inr ⟨r, z₁⟩, Sum.inr ⟨r, z₂⟩) =
      sgn r * gadSchreierFlow d (m r) (lbl r) c z₁ z₂ :=
  gadSubdivLift_inr_inr_same H eU eV (α c) _ r z₁ z₂

lemma gadSubdivEdgeColor_get_inl_inl {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (col : H.EdgeLabeling (Fin d))
    {a b : V} (h : (gadSubdivGraph (d := d) H eU eV hm).Adj (Sum.inl a) (Sum.inl b)) :
    (gadSubdivEdgeColor hadj hm col).get (Sum.inl a) (Sum.inl b) h =
      col.get a b ((gadSubdivGraph_adj_inl_inl hm a b).mp h).1 := by
  dsimp only [gadSubdivEdgeColor]; rw [SimpleGraph.EdgeLabeling.get_mk]

lemma gadSubdivEdgeColor_get_inr_inr_same {V : Type*} {d : ℕ} {R : Type*}
    {H : SimpleGraph V} {eU eV : R → V} (hadj : ∀ r, H.Adj (eU r) (eV r))
    {m : R → ℕ} (hm : ∀ r, 1 ≤ m r) (col : H.EdgeLabeling (Fin d))
    (r : R) {z₁ z₂ : GadVert d (m r)}
    (h : (gadSubdivGraph (d := d) H eU eV hm).Adj (Sum.inr ⟨r, z₁⟩) (Sum.inr ⟨r, z₂⟩)) :
    (gadSubdivEdgeColor hadj hm col).get (Sum.inr ⟨r, z₁⟩) (Sum.inr ⟨r, z₂⟩) h =
      (gadEdgeColor d (m r) (hm r) (col.get (eU r) (eV r) (hadj r))).get z₁ z₂
        ((gadSubdivGraph_adj_inr_inr_same hm r z₁ z₂).mp h) := by
  dsimp only [gadSubdivEdgeColor]; rw [SimpleGraph.EdgeLabeling.get_mk]

end GadSubdivisionExtensions

end Papers.arxiv_2512_17071
