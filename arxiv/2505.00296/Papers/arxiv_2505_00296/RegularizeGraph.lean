module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.ChainSwap

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Regularization Gadget for `Clique`

Constructs an `N`-regular graph `regularizeGraph G` on `2N + 2N^3` vertices from any `N`-vertex
graph `G` without changing the existence of cliques of size `k ≥ 3`, and proves that its
adjacency predicate is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-! ## Step 1: Regularizing a Graph Without Changing Cliques of Size `≥ 3` -/

/-- Number of vertices in the `N`-regularized graph `R(G)` for an `N`-vertex graph `G`:
`2 * N` vertices for two copies of `G` plus `2 * N^3` vertices for `N^2` bipartite
`K_{N, N}` gadgets. -/
@[expose] def regNumVerts (N : ℕ) : ℕ :=
  2 * N + 2 * N * N * N

theorem regNumVerts_eq (N : ℕ) : regNumVerts N = 2 * N + 2 * N * N * N :=
  rfl

/-- Adjacency predicate on `Fin (regNumVerts N)` (written on `ℕ` indices for polynomial-time
computability):
- `[0, 2N)`: copy `s = x / N ∈ {0, 1}`, vertex `u = x % N ∈ [0, N)`.
- `[2N, 2N + 2N^3)`: offset `t = x - 2N`, decoded as `(v, w, s, i)` with `v, w, i < N`, `s < 2`,
  via `t = ((v * N + w) * 2 + s) * N + i`. -/
@[expose] def regularizeAdjNat (N : ℕ) (adjG : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  if N = 0 then false
  else if x < 2 * N && y < 2 * N then
    decide (x / N = y / N) && adjG (x % N) (y % N)
  else if x < 2 * N && 2 * N ≤ y then
    let s := x / N
    let u := x % N
    let t := y - 2 * N
    let i := t % N
    let q1 := t / N
    let s' := q1 % 2
    let q2 := q1 / 2
    let v := q2 / N
    let w := q2 % N
    decide (s = s' ∧ u = v ∧ i = 0) && !(adjG v w)
  else if 2 * N ≤ x && y < 2 * N then
    let s := y / N
    let u := y % N
    let t := x - 2 * N
    let i := t % N
    let q1 := t / N
    let s' := q1 % 2
    let q2 := q1 / 2
    let v := q2 / N
    let w := q2 % N
    decide (s = s' ∧ u = v ∧ i = 0) && !(adjG v w)
  else
    let tx := x - 2 * N
    let ix := tx % N
    let qx1 := tx / N
    let sx := qx1 % 2
    let qx2 := qx1 / 2
    let vx := qx2 / N
    let wx := qx2 % N
    let ty := y - 2 * N
    let iy := ty % N
    let qy1 := ty / N
    let sy := qy1 % 2
    let qy2 := qy1 / 2
    let vy := qy2 / N
    let wy := qy2 % N
    decide (vx = vy ∧ wx = wy ∧ sx ≠ sy) && (adjG vx wx || decide (ix ≠ 0 || iy ≠ 0))

/-- Helper: build the `N`-regular `SimpleGraph (Fin (regNumVerts N))` from
`G : SimpleGraph (Fin N)`. -/
@[expose] def regularizeGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    SimpleGraph (Fin (regNumVerts N)) where
  Adj x y :=
    regularizeAdjNat N (fun u v =>
      if hu : u < N then if hv : v < N then decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) else false
      else false) x.val y.val = true
  symm := ⟨by
    intro x y h
    unfold regularizeAdjNat at h ⊢
    by_cases hN : N = 0
    · simp [hN] at h
    · simp only [hN, ↓reduceIte] at h ⊢
      by_cases hx : x.val < 2 * N <;> by_cases hy : y.val < 2 * N
      · simp only [hx, hy, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        refine ⟨h.1.symm, ?_⟩
        have h1 : x.val % N < N := Nat.mod_lt _ (Nat.pos_of_ne_zero hN)
        have h2 : y.val % N < N := Nat.mod_lt _ (Nat.pos_of_ne_zero hN)
        simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq] at h ⊢
        exact (G.adj_comm _ _).mp h.2
      · have hy' : 2 * N ≤ y.val := Nat.le_of_not_lt hy
        simpa [hx, hy, hy'] using h
      · have hx' : 2 * N ≤ x.val := Nat.le_of_not_lt hx
        simpa [hx, hy, hx'] using h
      · have hx' : 2 * N ≤ x.val := Nat.le_of_not_lt hx
        have hy' : 2 * N ≤ y.val := Nat.le_of_not_lt hy
        simp only [hx, hy, false_and, and_false, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq, Bool.or_eq_true] at h ⊢
        obtain ⟨⟨hv, hw, hs⟩, hor⟩ := h
        refine ⟨⟨hv.symm, hw.symm, hs.symm⟩, ?_⟩
        rcases hor with hadj | hne
        · left; rw [← hv, ← hw]; exact hadj
        · right; tauto⟩
  loopless := ⟨by
    intro x h
    unfold regularizeAdjNat at h
    by_cases hN : N = 0
    · simp [hN] at h
    · simp only [hN, ↓reduceIte] at h
      by_cases hx : x.val < 2 * N
      · simp only [hx, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        have h1 : x.val % N < N := Nat.mod_lt _ (Nat.pos_of_ne_zero hN)
        simp only [h1, ↓reduceDIte, decide_eq_true_eq] at h
        exact G.loopless.irrefl _ h.2
      · simp only [hx, false_and, and_false, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at h
        exact h.1.2.2 rfl⟩

instance instDecidableRelRegularizeGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    DecidableRel (regularizeGraph G).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

/-- Encode a copy vertex `(s, u) : Fin 2 × Fin N` into `Fin (regNumVerts N)`. -/
@[expose] def regCopyVert {N : ℕ} (s : Fin 2) (u : Fin N) : Fin (regNumVerts N) :=
  ⟨s.val * N + u.val, by
    unfold regNumVerts
    have h1 : (s.val + 1) * N ≤ 2 * N := Nat.mul_le_mul_right N s.isLt
    have h2 : 0 ≤ 2 * N * N * N := Nat.zero_le _
    nlinarith [u.isLt]⟩

/-- Encode a gadget vertex `(v, w, s, i)` into `Fin (regNumVerts N)`. -/
@[expose] def regGadgetVert {N : ℕ} (v w : Fin N) (s : Fin 2) (i : Fin N) : Fin (regNumVerts N) :=
  ⟨2 * N + (((v.val * N + w.val) * 2 + s.val) * N + i.val), by
    unfold regNumVerts
    have h1 : v.val * N + w.val < N * N := by
      have : (v.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N v.isLt
      nlinarith [w.isLt]
    have h2 : (v.val * N + w.val) * 2 + s.val < 2 * N * N := by nlinarith [s.isLt]
    have h3 : ((v.val * N + w.val) * 2 + s.val) * N + i.val < 2 * N * N * N := by
      have : ((v.val * N + w.val) * 2 + s.val + 1) * N ≤ (2 * N * N) * N :=
        Nat.mul_le_mul_right N h2
      nlinarith [i.isLt]
    omega⟩

private theorem regCopyVert_div_mod {N : ℕ} (s : Fin 2) (u : Fin N) :
    (regCopyVert s u).val < 2 * N ∧
    (regCopyVert s u).val / N = s.val ∧
    (regCopyVert s u).val % N = u.val := by
  have hNp : 0 < N := u.pos
  refine ⟨?_, ?_, ?_⟩
  · simp only [regCopyVert]
    have : (s.val + 1) * N ≤ 2 * N := Nat.mul_le_mul_right N s.isLt
    nlinarith [u.isLt]
  · simp only [regCopyVert]
    rw [Nat.mul_comm s.val N, Nat.mul_add_div hNp, Nat.div_eq_of_lt u.isLt, add_zero]
  · simp only [regCopyVert]
    rw [Nat.mul_comm s.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]

private theorem regGadgetVert_coords {N : ℕ} (v w : Fin N) (s : Fin 2) (i : Fin N) :
    let t := (regGadgetVert v w s i).val - 2 * N
    2 * N ≤ (regGadgetVert v w s i).val ∧
    t % N = i.val ∧
    (t / N) % 2 = s.val ∧
    ((t / N) / 2) / N = v.val ∧
    ((t / N) / 2) % N = w.val := by
  have hNp : 0 < N := v.pos
  intro t
  have ht : t = ((v.val * N + w.val) * 2 + s.val) * N + i.val := by
    simp [t, regGadgetVert]
  have hq1 : t / N = (v.val * N + w.val) * 2 + s.val := by
    rw [ht, Nat.mul_comm _ N, Nat.mul_add_div hNp, Nat.div_eq_of_lt i.isLt, add_zero]
  have hq2 : (t / N) / 2 = v.val * N + w.val := by
    rw [hq1, Nat.mul_comm _ 2, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt s.isLt,
      add_zero]
  refine ⟨by simp [regGadgetVert], ?_, ?_, ?_, ?_⟩
  · rw [ht, Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  · rw [hq1, Nat.mul_comm _ 2, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
  · rw [hq2, Nat.mul_comm v.val N, Nat.mul_add_div hNp, Nat.div_eq_of_lt w.isLt, add_zero]
  · rw [hq2, Nat.mul_comm v.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]

/-- Every vertex of `regularizeGraph` is either a copy vertex or a gadget vertex. -/
theorem regVert_cases {N : ℕ} (x : Fin (regNumVerts N)) :
    (∃ s u, x = regCopyVert s u) ∨ (∃ v w s i, x = regGadgetVert v w s i) := by
  by_cases hN0 : N = 0
  · subst hN0; have := x.isLt; simp [regNumVerts] at this
  · have hNp : 0 < N := Nat.pos_of_ne_zero hN0
    by_cases hx : x.val < 2 * N
    · left
      let s : Fin 2 := ⟨x.val / N, (Nat.div_lt_iff_lt_mul hNp).mpr (by omega)⟩
      let u : Fin N := ⟨x.val % N, Nat.mod_lt _ hNp⟩
      refine ⟨s, u, Fin.ext ?_⟩
      simp only [regCopyVert, s, u]
      have := Nat.div_add_mod x.val N
      linarith
    · right
      let t := x.val - 2 * N
      have ht_lt : t < 2 * N * N * N := by
        have := x.isLt; unfold regNumVerts at this; omega
      let i : Fin N := ⟨t % N, Nat.mod_lt _ hNp⟩
      let q1 := t / N
      have hq1_lt : q1 < 2 * N * N := (Nat.div_lt_iff_lt_mul hNp).mpr ht_lt
      let s : Fin 2 := ⟨q1 % 2, Nat.mod_lt _ (by decide)⟩
      let q2 := q1 / 2
      have hq2_lt : q2 < N * N := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by nlinarith)
      let v : Fin N := ⟨q2 / N, (Nat.div_lt_iff_lt_mul hNp).mpr hq2_lt⟩
      let w : Fin N := ⟨q2 % N, Nat.mod_lt _ hNp⟩
      refine ⟨v, w, s, i, Fin.ext ?_⟩
      simp only [regGadgetVert, v, w, s, i, q2, q1]
      have h1 := Nat.div_add_mod t N
      have h2 := Nat.div_add_mod (t / N) 2
      have h3 := Nat.div_add_mod ((t / N) / 2) N
      have hxt : 2 * N + t = x.val := by dsimp only [t]; omega
      nlinarith

private theorem regularizeGraph_adj_copy_copy {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s₁ s₂ : Fin 2) (u₁ u₂ : Fin N) :
    (regularizeGraph G).Adj (regCopyVert s₁ u₁) (regCopyVert s₂ u₂) ↔
      s₁ = s₂ ∧ G.Adj u₁ u₂ := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt u₁.pos
  have h1 := regCopyVert_div_mod s₁ u₁
  have h2 := regCopyVert_div_mod s₂ u₂
  simp only [regularizeGraph, regularizeAdjNat, hN0, ↓reduceIte, h1.1, h2.1, and_self,
    h1.2.1, h2.2.1, h1.2.2, h2.2.2, u₁.isLt, u₂.isLt, ↓reduceDIte,
    Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]

private theorem regularizeGraph_adj_copy_gadget {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (s₁ : Fin 2) (u v w : Fin N) (s₂ : Fin 2) (i : Fin N) :
    (regularizeGraph G).Adj (regCopyVert s₁ u) (regGadgetVert v w s₂ i) ↔
      s₁ = s₂ ∧ u = v ∧ i.val = 0 ∧ ¬ G.Adj v w := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt u.pos
  have h1 := regCopyVert_div_mod s₁ u
  have h2 := regGadgetVert_coords v w s₂ i
  have hnl : ¬ (regGadgetVert v w s₂ i).val < 2 * N := by omega
  simp only [regularizeGraph, regularizeAdjNat, hN0, ↓reduceIte, h1.1, hnl, h2.1, and_false,
    and_self, h1.2.1, h1.2.2, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, v.isLt, w.isLt,
    ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Fin.ext_iff, and_assoc]

private theorem regularizeGraph_adj_gadget_copy {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (v w : Fin N) (s₂ : Fin 2) (i : Fin N) (s₁ : Fin 2) (u : Fin N) :
    (regularizeGraph G).Adj (regGadgetVert v w s₂ i) (regCopyVert s₁ u) ↔
      s₁ = s₂ ∧ u = v ∧ i.val = 0 ∧ ¬ G.Adj v w := by
  rw [(regularizeGraph G).adj_comm, regularizeGraph_adj_copy_gadget]

private theorem regularizeGraph_adj_gadget_gadget {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (v₁ w₁ : Fin N) (s₁ : Fin 2) (i₁ : Fin N)
    (v₂ w₂ : Fin N) (s₂ : Fin 2) (i₂ : Fin N) :
    (regularizeGraph G).Adj (regGadgetVert v₁ w₁ s₁ i₁) (regGadgetVert v₂ w₂ s₂ i₂) ↔
      v₁ = v₂ ∧ w₁ = w₂ ∧ s₁ ≠ s₂ ∧ (G.Adj v₁ w₁ ∨ i₁.val ≠ 0 ∨ i₂.val ≠ 0) := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt v₁.pos
  have h1 := regGadgetVert_coords v₁ w₁ s₁ i₁
  have h2 := regGadgetVert_coords v₂ w₂ s₂ i₂
  have hnl1 : ¬ (regGadgetVert v₁ w₁ s₁ i₁).val < 2 * N := by omega
  have hnl2 : ¬ (regGadgetVert v₂ w₂ s₂ i₂).val < 2 * N := by omega
  simp only [regularizeGraph, regularizeAdjNat, hN0, ↓reduceIte, hnl1, hnl2, false_and, and_false,
    h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2,
    v₁.isLt, w₁.isLt, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Fin.ext_iff, ne_eq, and_assoc]

/-- Every vertex of `regularizeGraph G` has degree `N` (when `N ≥ 1`). -/
theorem regularizeGraph_degree {N : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (x : Fin (regNumVerts N)) :
    (regularizeGraph G).degree x = N := by
  have hNp : 0 < N := by omega
  rw [SimpleGraph.degree]
  rcases regVert_cases x with ⟨s, u, rfl⟩ | ⟨v, w, s, i, rfl⟩
  · let f : Fin N → Fin (regNumVerts N) := fun w =>
      if G.Adj u w then regCopyVert s w else regGadgetVert u w s ⟨0, hNp⟩
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ heq
      simp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · have hmod := congrArg (fun z : Fin (regNumVerts N) => z.val % N) heq
        rw [(regCopyVert_div_mod s w₁).2.2, (regCopyVert_div_mod s w₂).2.2] at hmod
        exact Fin.ext hmod
      · exfalso
        have hlt := (regCopyVert_div_mod s w₁).1
        have hge := (regGadgetVert_coords u w₂ s ⟨0, hNp⟩).1
        rw [heq] at hlt; omega
      · exfalso
        have hlt := (regCopyVert_div_mod s w₂).1
        have hge := (regGadgetVert_coords u w₁ s ⟨0, hNp⟩).1
        rw [← heq] at hlt; omega
      · have hw := (regGadgetVert_coords u w₁ s ⟨0, hNp⟩).2.2.2.2
        have hw' := (regGadgetVert_coords u w₂ s ⟨0, hNp⟩).2.2.2.2
        rw [heq] at hw
        exact Fin.ext (hw.symm.trans hw')
    have himg : Finset.univ.image f = (regularizeGraph G).neighborFinset (regCopyVert s u) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨w, rfl⟩
        simp only [f]
        split_ifs with hadj
        · exact (regularizeGraph_adj_copy_copy G s s u w).mpr ⟨rfl, hadj⟩
        · exact (regularizeGraph_adj_copy_gadget G s u u w s ⟨0, hNp⟩).mpr ⟨rfl, rfl, rfl, hadj⟩
      · intro hadj
        rcases regVert_cases y with ⟨s', w, rfl⟩ | ⟨v', w', s', i', rfl⟩
        · obtain ⟨rfl, hGw⟩ := (regularizeGraph_adj_copy_copy G s s' u w).mp hadj
          exact ⟨w, by simp [f, hGw]⟩
        · obtain ⟨rfl, rfl, hi0, hnotadj⟩ :=
            (regularizeGraph_adj_copy_gadget G s u v' w' s' i').mp hadj
          have hi' : i' = ⟨0, hNp⟩ := Fin.ext hi0
          subst hi'
          exact ⟨w', by simp [f, hnotadj]⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  · let sOpp : Fin 2 := ⟨1 - s.val, by omega⟩
    have hs_ne : s ≠ sOpp := by intro h; have := congrArg Fin.val h; dsimp [sOpp] at this; omega
    let f : Fin N → Fin (regNumVerts N) := fun j =>
      if ¬ G.Adj v w ∧ i.val = 0 ∧ j.val = 0 then regCopyVert s v
      else regGadgetVert v w sOpp j
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      simp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (h1.2.2.trans h2.2.2.symm)
      · exfalso
        have hlt := (regCopyVert_div_mod s v).1
        have hge := (regGadgetVert_coords v w sOpp j₂).1
        rw [heq] at hlt; omega
      · exfalso
        have hlt := (regCopyVert_div_mod s v).1
        have hge := (regGadgetVert_coords v w sOpp j₁).1
        rw [← heq] at hlt; omega
      · have hj1 := (regGadgetVert_coords v w sOpp j₁).2.1
        have hj2 := (regGadgetVert_coords v w sOpp j₂).2.1
        rw [heq] at hj1
        exact Fin.ext (hj1.symm.trans hj2)
    have himg : Finset.univ.image f =
        (regularizeGraph G).neighborFinset (regGadgetVert v w s i) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨j, rfl⟩
        simp only [f]
        split_ifs with hcase
        · exact (regularizeGraph_adj_gadget_copy G v w s i s v).mpr
            ⟨rfl, rfl, hcase.2.1, hcase.1⟩
        · refine (regularizeGraph_adj_gadget_gadget G v w s i v w sOpp j).mpr
            ⟨rfl, rfl, hs_ne, ?_⟩
          by_cases hadj : G.Adj v w
          · exact Or.inl hadj
          · right
            by_cases hi0 : i.val = 0
            · right; intro hj0; exact hcase ⟨hadj, hi0, hj0⟩
            · left; exact hi0
      · intro hadj
        rcases regVert_cases y with ⟨s', u', rfl⟩ | ⟨v', w', s', j', rfl⟩
        · obtain ⟨rfl, rfl, hi0, hnotadj⟩ :=
            (regularizeGraph_adj_gadget_copy G v w s i s' u').mp hadj
          refine ⟨⟨0, hNp⟩, ?_⟩
          simp [f, hnotadj, hi0]
        · obtain ⟨rfl, rfl, hs', hor⟩ :=
            (regularizeGraph_adj_gadget_gadget G v w s i v' w' s' j').mp hadj
          have hs'_eq : s' = sOpp := by
            apply Fin.ext; dsimp [sOpp]
            have : s.val ≠ s'.val := fun h => hs' (Fin.ext h)
            omega
          subst hs'_eq
          refine ⟨j', ?_⟩
          have hnot : ¬ (¬ G.Adj v w ∧ i.val = 0 ∧ j'.val = 0) := by
            rintro ⟨h1, h2, h3⟩
            rcases hor with h | h | h
            · exact h1 h
            · exact h h2
            · exact h h3
          simp [f, hnot]
    rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- For every `k ≥ 3`, `regularizeGraph G` has a `k`-clique if and only if `G` has a `k`-clique. -/
theorem regularizeGraph_clique_iff {N k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    (∃ S : Finset (Fin (regNumVerts N)), (regularizeGraph G).IsNClique k S) ↔
      ∃ T : Finset (Fin N), G.IsNClique k T := by
  by_cases hN0 : N = 0
  · subst hN0
    constructor
    · rintro ⟨S, _, hcard⟩
      have hle : S.card ≤ Fintype.card (Fin (regNumVerts 0)) := S.card_le_univ
      have h0 : regNumVerts 0 = 0 := rfl
      rw [Fintype.card_fin] at hle; omega
    · rintro ⟨T, _, hcard⟩
      have hle : T.card ≤ Fintype.card (Fin 0) := T.card_le_univ
      rw [Fintype.card_fin] at hle; omega
  · constructor
    · rintro ⟨S, hcl, hcard⟩
      have hno_gadget : ∀ x ∈ S, x.val < 2 * N := by
        intro x hx
        by_contra hge
        push Not at hge
        rcases regVert_cases x with ⟨s, u, rfl⟩ | ⟨v, w, s, i, rfl⟩
        · have := (regCopyVert_div_mod s u).1; omega
        · have hge2 : 2 ≤ (S.erase (regGadgetVert v w s i)).card := by
            rw [Finset.card_erase_of_mem hx]; omega
          obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 <
            (S.erase (regGadgetVert v w s i)).card)
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          have hzS : z ∈ S := Finset.mem_of_mem_erase hz
          have hxy : regGadgetVert v w s i ≠ y := (Finset.ne_of_mem_erase hy).symm
          have hxz : regGadgetVert v w s i ≠ z := (Finset.ne_of_mem_erase hz).symm
          have hadj_xy : (regularizeGraph G).Adj (regGadgetVert v w s i) y := hcl hx hyS hxy
          have hadj_xz : (regularizeGraph G).Adj (regGadgetVert v w s i) z := hcl hx hzS hxz
          have hadj_yz : (regularizeGraph G).Adj y z := hcl hyS hzS hyz
          have hnbr : ∀ q, (regularizeGraph G).Adj (regGadgetVert v w s i) q →
              q = regCopyVert s v ∨
              ∃ j : Fin N, q = regGadgetVert v w ⟨1 - s.val, by omega⟩ j := by
            intro q hq
            rcases regVert_cases q with ⟨s', u', rfl⟩ | ⟨v', w', s', j', rfl⟩
            · obtain ⟨rfl, rfl, _, _⟩ :=
                (regularizeGraph_adj_gadget_copy G v w s i s' u').mp hq
              exact Or.inl rfl
            · obtain ⟨rfl, rfl, hs', _⟩ :=
                (regularizeGraph_adj_gadget_gadget G v w s i v' w' s' j').mp hq
              right
              refine ⟨j', ?_⟩
              congr 1; apply Fin.ext; dsimp only
              have : s.val ≠ s'.val := fun h => hs' (Fin.ext h)
              omega
          rcases hnbr y hadj_xy with rfl | ⟨jy, rfl⟩ <;>
          rcases hnbr z hadj_xz with rfl | ⟨jz, rfl⟩
          · exact hyz rfl
          · obtain ⟨hs, _, _, _⟩ :=
              (regularizeGraph_adj_copy_gadget G s v v w ⟨1 - s.val, by omega⟩ jz).mp hadj_yz
            have := congrArg Fin.val hs; dsimp only at this; omega
          · obtain ⟨hs, _, _, _⟩ :=
              (regularizeGraph_adj_gadget_copy G v w ⟨1 - s.val, by omega⟩ jy s v).mp hadj_yz
            have := congrArg Fin.val hs; dsimp only at this; omega
          · obtain ⟨_, _, hs, _⟩ := (regularizeGraph_adj_gadget_gadget G
              v w ⟨1 - s.val, by omega⟩ jy v w ⟨1 - s.val, by omega⟩ jz).mp hadj_yz
            exact hs rfl
      have hNp : 0 < N := Nat.pos_of_ne_zero hN0
      let modFin : Fin (regNumVerts N) → Fin N := fun x => ⟨x.val % N, Nat.mod_lt _ hNp⟩
      refine ⟨S.image modFin, ?_, ?_⟩
      · intro u hu v hv huv
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨y, hy, rfl⟩ := hv
        have hxy : x ≠ y := fun h => huv (by rw [h])
        have hadj := hcl hx hy hxy
        rcases regVert_cases x with ⟨sx, ux, rfl⟩ | ⟨v', w', s', i', rfl⟩
        · rcases regVert_cases y with ⟨sy, uy, rfl⟩ | ⟨v'', w'', s'', i'', rfl⟩
          · obtain ⟨_, hG⟩ := (regularizeGraph_adj_copy_copy G sx sy ux uy).mp hadj
            have h1 : modFin (regCopyVert sx ux) = ux :=
              Fin.ext (regCopyVert_div_mod sx ux).2.2
            have h2 : modFin (regCopyVert sy uy) = uy :=
              Fin.ext (regCopyVert_div_mod sy uy).2.2
            rw [h1, h2]; exact hG
          · have := hno_gadget _ hy
            have := (regGadgetVert_coords v'' w'' s'' i'').1; omega
        · have := hno_gadget _ hx
          have := (regGadgetVert_coords v' w' s' i').1; omega
      · rw [Finset.card_image_of_injOn, hcard]
        intro x hx y hy hmod
        by_contra hxy
        have hadj := hcl hx hy hxy
        rcases regVert_cases x with ⟨sx, ux, rfl⟩ | ⟨v', w', s', i', rfl⟩
        · rcases regVert_cases y with ⟨sy, uy, rfl⟩ | ⟨v'', w'', s'', i'', rfl⟩
          · obtain ⟨rfl, _⟩ := (regularizeGraph_adj_copy_copy G sx sy ux uy).mp hadj
            have h1 : modFin (regCopyVert sx ux) = ux :=
              Fin.ext (regCopyVert_div_mod sx ux).2.2
            have h2 : modFin (regCopyVert sx uy) = uy :=
              Fin.ext (regCopyVert_div_mod sx uy).2.2
            rw [h1, h2] at hmod
            exact hxy (by rw [hmod])
          · have := hno_gadget _ hy
            have := (regGadgetVert_coords v'' w'' s'' i'').1; omega
        · have := hno_gadget _ hx
          have := (regGadgetVert_coords v' w' s' i').1; omega
    · rintro ⟨T, hcl, hcard⟩
      refine ⟨T.image (regCopyVert ⟨0, by decide⟩), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        have huv : u ≠ v := fun h => hxy (by rw [h])
        exact (regularizeGraph_adj_copy_copy G _ _ u v).mpr ⟨rfl, hcl hu hv huv⟩
      · rw [Finset.card_image_of_injOn, hcard]
        intro u _ v _ heq
        have := congrArg (fun z : Fin (regNumVerts N) => z.val % N) heq
        rw [(regCopyVert_div_mod _ u).2.2, (regCopyVert_div_mod _ v).2.2] at this
        exact Fin.ext this

theorem computableInPolyTime_regularizeAdjNat_clique :
    ComputableInPolyTime
    (fun q : CliqueInstance × (ℕ × ℕ) =>
      let vs := q.1.graph.distinctVertices
      let N := vs.length
      let adjG : ℕ → ℕ → Bool := fun u v =>
        if decide (u < N) && decide (v < N) then
          q.1.graph.adjBool (vs.getD u 0) (vs.getD v 0)
        else false
      regularizeAdjNat N adjG q.2.1 q.2.2)
    (encPair encCliqueInstance (encPair encUnary encUnary)) encBool := by
  have hdiv_u {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
      (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
      ComputableInPolyTime (fun c => a c / b c) enc encUnary :=
    computableInPolyTime_unary_div.comp (ha.prod hb)
  have hmod_u {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
      (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
      ComputableInPolyTime (fun c => a c % b c) enc encUnary :=
    computableInPolyTime_unary_mod.comp (ha.prod hb)
  unfold regularizeAdjNat
  let encQ := encPair encCliqueInstance (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.1.graph)
      encQ encGraph := by fun_prop
  have hvs : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) => q.1.graph.distinctVertices)
      encQ (encList encNat) := by fun_prop
  have hN : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) => q.1.graph.distinctVertices.length)
      encQ encUnary := by fun_prop
  have hx : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.2.1)
      encQ encUnary := by fun_prop
  have hy : ComputableInPolyTime (fun q : CliqueInstance × (ℕ × ℕ) => q.2.2)
      encQ encUnary := by fun_prop
  have hadjG_fn {u v : CliqueInstance × (ℕ × ℕ) → ℕ}
      (hu : ComputableInPolyTime u encQ encUnary)
      (hv : ComputableInPolyTime v encQ encUnary) :
      ComputableInPolyTime (fun q =>
        if decide (u q < q.1.graph.distinctVertices.length) &&
           decide (v q < q.1.graph.distinctVertices.length) then
          q.1.graph.adjBool (q.1.graph.distinctVertices.getD (u q) 0)
            (q.1.graph.distinctVertices.getD (v q) 0)
        else false) encQ encBool := by
    have hc : ComputableInPolyTime (fun q =>
        decide (u q < q.1.graph.distinctVertices.length) &&
        decide (v q < q.1.graph.distinctVertices.length)) encQ encBool := by fun_prop
    have hgetu := ComputableInPolyTime.listGetDWithInput hvs hu 0
    have hgetv := ComputableInPolyTime.listGetDWithInput hvs hv 0
    have ha := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG hgetu hgetv
    exact hc.ite ha (ComputableInPolyTime.const false)
  have hsubx : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) => q.2.1 - 2 * q.1.graph.distinctVertices.length)
      encQ encUnary := by fun_prop
  have hsuby : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) => q.2.2 - 2 * q.1.graph.distinctVertices.length)
      encQ encUnary := by fun_prop
  have hix := hmod_u hsubx hN
  have hqx1 := hdiv_u hsubx hN
  have hsx := hmod_u hqx1 (ComputableInPolyTime.const 2)
  have hqx2 := hdiv_u hqx1 (ComputableInPolyTime.const 2)
  have hvx := hdiv_u hqx2 hN
  have hwx := hmod_u hqx2 hN
  have hiy := hmod_u hsuby hN
  have hqy1 := hdiv_u hsuby hN
  have hsy := hmod_u hqy1 (ComputableInPolyTime.const 2)
  have hqy2 := hdiv_u hqy1 (ComputableInPolyTime.const 2)
  have hvy := hdiv_u hqy2 hN
  have hwy := hmod_u hqy2 hN
  have hs_x := hdiv_u hx hN
  have hu_x := hmod_u hx hN
  have hs_y := hdiv_u hy hN
  have hu_y := hmod_u hy hN
  have hbr1 := (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_beq hs_x hs_y) (hadjG_fn hu_x hu_y))
  have hbr2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hs_x hsy)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hu_x hvy)
        (ComputableInPolyTime.unary_beq hiy (ComputableInPolyTime.const 0))))
    (ComputableInPolyTime.bool_not.comp (hadjG_fn hvy hwy))
  have hbr3 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hs_y hsx)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hu_y hvx)
        (ComputableInPolyTime.unary_beq hix (ComputableInPolyTime.const 0))))
    (ComputableInPolyTime.bool_not.comp (hadjG_fn hvx hwx))
  have hbr4 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hvx hvy)
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hwx hwy)
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hsx hsy))))
    (ComputableInPolyTime.bool_or'
      (hadjG_fn hvx hwx)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_beq hix (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_beq hiy (ComputableInPolyTime.const 0)))))
  have hc0 : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) => decide (q.1.graph.distinctVertices.length = 0))
      encQ encBool := by fun_prop
  have hc1 : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) =>
        decide (q.2.1 < 2 * q.1.graph.distinctVertices.length) &&
        decide (q.2.2 < 2 * q.1.graph.distinctVertices.length)) encQ encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) =>
        decide (q.2.1 < 2 * q.1.graph.distinctVertices.length) &&
        decide (2 * q.1.graph.distinctVertices.length ≤ q.2.2)) encQ encBool := by fun_prop
  have hc3 : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) =>
        decide (2 * q.1.graph.distinctVertices.length ≤ q.2.1) &&
        decide (q.2.2 < 2 * q.1.graph.distinctVertices.length)) encQ encBool := by fun_prop
  have hcomb := hc0.ite (ComputableInPolyTime.const false)
    (hc1.ite hbr1 (hc2.ite hbr2 (hc3.ite hbr3 hbr4)))
  convert hcomb using 1
  funext q
  simp only [Function.comp_apply]
  by_cases h0 : q.1.graph.distinctVertices.length = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, decide_false, Bool.false_eq_true]
    by_cases h1 : q.2.1 < 2 * q.1.graph.distinctVertices.length ∧
        q.2.2 < 2 * q.1.graph.distinctVertices.length
    · refine Bool.eq_iff_iff.mpr ?_
      simp [h1.1, h1.2, beq_iff_eq]
    · by_cases h2 : q.2.1 < 2 * q.1.graph.distinctVertices.length ∧
          2 * q.1.graph.distinctVertices.length ≤ q.2.2
      · refine Bool.eq_iff_iff.mpr ?_
        simp [h2.1, h2.2, not_lt.mpr h2.2, beq_iff_eq, and_assoc]
      · by_cases h3 : 2 * q.1.graph.distinctVertices.length ≤ q.2.1 ∧
            q.2.2 < 2 * q.1.graph.distinctVertices.length
        · refine Bool.eq_iff_iff.mpr ?_
          simp [h3.1, h3.2, not_lt.mpr h3.1, beq_iff_eq, and_assoc]
        · simp only [not_and_or, not_lt, not_le] at h1 h2 h3
          have hxge : 2 * q.1.graph.distinctVertices.length ≤ q.2.1 := by omega
          have hyge : 2 * q.1.graph.distinctVertices.length ≤ q.2.2 := by omega
          refine Bool.eq_iff_iff.mpr ?_
          simp [not_lt.mpr hxge, not_lt.mpr hyge, beq_iff_eq, and_assoc]

end Papers.arxiv_2505_00296
