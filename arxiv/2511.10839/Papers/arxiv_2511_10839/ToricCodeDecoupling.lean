module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10839.ToricCode
import Mathlib.Tactic.Ring

/-!
# 2D Toric Code Spanning-Tree Decoupling Circuit (Section 4, Theorem 1)

This module compiles the primal and dual BFS spanning trees from `ToricCode` into strict
disjoint-qubit torus-local (`toricDist ≤ 2`) circuits using the 9-color `toricColor3` schedule and
proves Theorem 1 for the 2D Toric Code (`main.tex:66-68, 255-291`):
- `toricPrimalCircuit L` (`depth ≤ 27 * L`, `toricDist ≤ 2`): decouples all non-root stars `A_u` to
  `X_{primalEdge u}` and the root star to `∏_{q ∈ toricSX L} X_q`.
- `toricDualCircuit L` (`depth ≤ 27 * L`, `toricDist ≤ 2`): decouples all non-root plaquettes `B_p`
  to `Z_{dualEdge p}` and the root plaquette to `∏_{q ∈ toricTStar L} Z_q` while fixing `toricSX L`.
- `toricWCircuit L` (`depth ≤ 54 * L + 1`, `toricDist ≤ 2`): conjugates `toricHamiltonian L` to
  `parityCheckHam (toricSX L) + parityCheckHam (toricTStar L)`.

## Main definitions

* `Papers.arxiv_2511_10839.toricPrimalCircuit`, `toricDualCircuit`, `toricWCircuit`:
  torus-local `O(L)`-depth decoupling circuits.

## Main results

* `Papers.arxiv_2511_10839.toricPrimalCircuit_props`, `toricDualCircuit_props`:
  validity, depth `≤ 27 * L`, locality `toricDist ≤ 2`, and matrix equivalence.
* `Papers.arxiv_2511_10839.toricWCircuit_conj_hamiltonian`: Theorem 1 for the 2D Toric Code
  (`L ≥ 2`).
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section ToricDecouplingCircuits

/-- All `Fin L × Fin L` vertices listed in deterministic canonical order (no duplicates). -/
def allToricCoords (L : ℕ) : List (Fin L × Fin L) :=
  ((List.finRange L).map fun i ↦ (List.finRange L).map fun j ↦ (i, j)).flatten

theorem mem_allToricCoords {L : ℕ} (u : Fin L × Fin L) : u ∈ allToricCoords L := by
  simp [allToricCoords, List.mem_flatten, List.mem_map]

private theorem nodup_flatten_map {α β : Type*} {l : List α} (hl : l.Nodup)
    (f : α → List β) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ x ∈ f a₁, x ∉ f a₂) :
    (l.map f).flatten.Nodup := by
  rw [List.nodup_flatten]
  refine ⟨fun s hs ↦ by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs; exact hf a ha, ?_⟩
  rw [List.pairwise_map]
  have hgen : ∀ m : List α, m.Nodup → (∀ a ∈ m, a ∈ l) →
      m.Pairwise fun a₁ a₂ ↦ List.Disjoint (f a₁) (f a₂) := by
    intro m; induction m with
    | nil => intros; simp
    | cons a rs ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons]
      refine ⟨fun b hb ↦ fun x hx1 hx2 ↦
          hdisj a (hsub a (List.mem_cons_self ..)) b (hsub b (List.mem_cons_of_mem _ hb))
            (fun h ↦ hnd.1 (h ▸ hb)) x hx1 hx2,
        ih hnd.2 fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)⟩
  exact hgen l hl fun _ h ↦ h

theorem nodup_allToricCoords (L : ℕ) : (allToricCoords L).Nodup := by
  rw [allToricCoords]
  refine nodup_flatten_map (List.nodup_finRange L)
    (fun i ↦ (List.finRange L).map fun j ↦ (i, j))
    (fun _ _ ↦ (List.nodup_finRange L).map fun _ _ h ↦ (Prod.mk.inj h).2)
    (fun i₁ _ i₂ _ hne u h1 h2 ↦ ?_)
  rw [List.mem_map] at h1 h2
  obtain ⟨j₁, _, rfl⟩ := h1; obtain ⟨j₂, _, h⟩ := h2
  exact hne (Prod.mk.inj h).1.symm

/-- All 9 `Fin 3 × Fin 3` color classes in canonical order. -/
def allColors3 : List (Fin 3 × Fin 3) :=
  ((List.finRange 3).map fun c₁ ↦ (List.finRange 3).map fun c₂ ↦ (c₁, c₂)).flatten

theorem mem_allColors3 (c : Fin 3 × Fin 3) : c ∈ allColors3 := by
  simp [allColors3, List.mem_flatten, List.mem_map]

theorem nodup_allColors3 : allColors3.Nodup := nodup_allToricCoords 3

theorem length_allColors3 : allColors3.length = 9 := by decide

/-- Gates for a single primal star `u` (at most 3 `CX` gates `(primalEdge u, q)` for
`q ∈ toricAList u \ {primalEdge u}`). -/
def primalStarCX {L : ℕ} (u : Fin L × Fin L) : CXLayer (ToricQubit L) :=
  ((toricAList u).filter fun q ↦ decide (q ≠ primalEdge u)).map fun q ↦ (primalEdge u, q)

/-- Depth-`≤ 3` circuit for a single primal star `u`. -/
noncomputable def primalStarCircuit {L : ℕ} (u : Fin L × Fin L) : LayeredCircuit (ToricQubit L) :=
  (primalStarCX u).filterMap fun p ↦ if h : p.1 ≠ p.2 then some [cxGate p.1 p.2 h] else none

/-- Commuting `CXLayer` for primal BFS depth `d` (`1 ≤ d ≤ L`), grouped by `toricColor3`. -/
def toricPrimalStepCX (L d : ℕ) : CXLayer (ToricQubit L) :=
  (allColors3.map fun c ↦
    (((allToricCoords L).filter fun u ↦
      decide (primalDepth u = d ∧ toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2)).map
        primalStarCX).flatten).flatten

/-- Strict disjoint-qubit `toricDist ≤ 2` compilation of primal BFS depth `d` (`depth ≤ 27`). -/
noncomputable def toricPrimalStepCircuit (L d : ℕ) : LayeredCircuit (ToricQubit L) :=
  (allColors3.map fun c ↦
    zipAllLayers
      (((allToricCoords L).filter fun u ↦
        decide (primalDepth u = d ∧ toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2)).map
          primalStarCircuit)).flatten

/-- Full primal decoupling `CXLayer` (`d = 1, ..., L`). -/
def toricPrimalCX (L : ℕ) : CXLayer (ToricQubit L) :=
  (List.ofFn fun d : Fin L ↦ toricPrimalStepCX L (d.1 + 1)).flatten

/-- Full primal decoupling layered circuit (`depth ≤ 27 * L`, `toricDist ≤ 2`). -/
noncomputable def toricPrimalCircuit (L : ℕ) : LayeredCircuit (ToricQubit L) :=
  (List.ofFn fun d : Fin L ↦ toricPrimalStepCircuit L (d.1 + 1)).flatten

/-- Gates for a single dual plaquette `p` (`CX(q, dualEdge p)` for
`q ∈ (toricBList p \ S_X) \ {dualEdge p}`). -/
def dualPlaqCX {L : ℕ} (p : Fin L × Fin L) : CXLayer (ToricQubit L) :=
  ((toricBList p).filter fun q ↦ decide (q ∉ toricSX L ∧ q ≠ dualEdge p)).map fun q ↦
    (q, dualEdge p)

/-- Depth-`≤ 3` circuit for a single dual plaquette `p`. -/
noncomputable def dualPlaqCircuit {L : ℕ} (p : Fin L × Fin L) : LayeredCircuit (ToricQubit L) :=
  (dualPlaqCX p).filterMap fun e ↦ if h : e.1 ≠ e.2 then some [cxGate e.1 e.2 h] else none

/-- Commuting `CXLayer` for dual BFS depth `d` (`1 ≤ d ≤ L`), grouped by `toricColor3`. -/
def toricDualStepCX (L d : ℕ) : CXLayer (ToricQubit L) :=
  (allColors3.map fun c ↦
    (((allToricCoords L).filter fun p ↦
      decide (dualDepth p = d ∧ toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2)).map
        dualPlaqCX).flatten).flatten

/-- Strict disjoint-qubit `toricDist ≤ 2` compilation of dual BFS depth `d` (`depth ≤ 27`). -/
noncomputable def toricDualStepCircuit (L d : ℕ) : LayeredCircuit (ToricQubit L) :=
  (allColors3.map fun c ↦
    zipAllLayers
      (((allToricCoords L).filter fun p ↦
        decide (dualDepth p = d ∧ toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2)).map
          dualPlaqCircuit)).flatten

/-- Full dual decoupling `CXLayer` (`d = 1, ..., L`). -/
def toricDualCX (L : ℕ) : CXLayer (ToricQubit L) :=
  (List.ofFn fun d : Fin L ↦ toricDualStepCX L (d.1 + 1)).flatten

/-- Full dual decoupling layered circuit (`depth ≤ 27 * L`, `toricDist ≤ 2`). -/
noncomputable def toricDualCircuit (L : ℕ) : LayeredCircuit (ToricQubit L) :=
  (List.ofFn fun d : Fin L ↦ toricDualStepCircuit L (d.1 + 1)).flatten

/-- Full Toric Code decoupling circuit `W = H_{S_X} · U*_TC · U_TC` (`main.tex:255-291`,
depth `≤ 54 * L + 1`, `toricDist ≤ 2`). -/
noncomputable def toricWCircuit (L : ℕ) : LayeredCircuit (ToricQubit L) :=
  toricPrimalCircuit L ++ toricDualCircuit L ++ [hadamardLayerOfList (toricSX L).toList]

private theorem length_filter_lt_of_mem_false {α : Type*} (l : List α) (p : α → Bool) {x : α}
    (hx : x ∈ l) (hpx : p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      have hle := List.length_filter_le p rest
      omega
    · have hlt := ih hmem
      split_ifs
      · rw [List.length_cons]; omega
      · omega

private theorem cxLayerToCircuit_props {Q : Type*} [Fintype Q] [DecidableEq Q]
    {dist : Q → Q → ℕ} {r : ℕ} (l : CXLayer Q)
    (hne : ∀ p ∈ l, p.1 ≠ p.2) (hloc : ∀ p ∈ l, dist p.1 p.2 ≤ r) :
    let C : LayeredCircuit Q :=
      l.filterMap fun p ↦ if h : p.1 ≠ p.2 then some [cxGate p.1 p.2 h] else none
    IsValidLayeredCircuit C ∧ C.depth ≤ l.length ∧ IsLocalLayeredCircuit dist r C ∧
    C.matrix = cxLayerMatrix l ∧
    (∀ L ∈ C, ∀ g ∈ L, ∀ q ∈ g.support, ∃ p ∈ l, q = p.1 ∨ q = p.2) := by
  induction l with
  | nil =>
    refine ⟨(by rw [isValidLayeredCircuit_iff]; intro _ h; cases h), (by simp),
      (by rw [isLocalLayeredCircuit_iff]; intro _ h; cases h), (by simp),
      (fun _ h ↦ by cases h)⟩
  | cons p rest ih =>
    have hp := hne p (List.mem_cons_self ..)
    obtain ⟨hv, hd, hl, hm, hs⟩ := ih
      (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hloc x (List.mem_cons_of_mem _ hx))
    dsimp only at hv hd hl hm hs ⊢
    rw [List.filterMap_cons, dite_eq_left hp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isValidLayeredCircuit_iff] at hv ⊢; intro L hL
      rcases List.mem_cons.mp hL with rfl | hL
      · simp [isDisjointLayer_iff]
      · exact hv L hL
    · simp only [LayeredCircuit.depth_cons, List.length_cons]; omega
    · rw [isLocalLayeredCircuit_iff] at hl ⊢; intro L hL g hg q₁ q₂ _ U hEq
      rcases List.mem_cons.mp hL with rfl | hL
      · rw [List.mem_singleton] at hg; subst hg; rw [cxGate_eq] at hEq; cases hEq
        exact hloc p (List.mem_cons_self ..)
      · exact hl L hL g hg q₁ q₂ _ U hEq
    · rw [LayeredCircuit.matrix_cons, hm, cxLayerMatrix_cons, dite_eq_left hp]; simp
    · intro L hL g hg q hq
      rcases List.mem_cons.mp hL with rfl | hL
      · rw [List.mem_singleton] at hg; subst hg
        simp only [cxGate_eq, LocalGate.support_two, Finset.mem_insert, Finset.mem_singleton] at hq
        exact ⟨p, List.mem_cons_self .., hq⟩
      · obtain ⟨x, hx, hxq⟩ := hs L hL g hg q hq
        exact ⟨x, List.mem_cons_of_mem _ hx, hxq⟩

private theorem flatten_circuit_props {Q : Type*} [Fintype Q] [DecidableEq Q]
    {dist : Q → Q → ℕ} {r bound : ℕ} (cs : List (LayeredCircuit Q)) (xs : List (CXLayer Q))
    (hlen : cs.length = xs.length)
    (hitem : ∀ i : ℕ, (h1 : i < cs.length) → (h2 : i < xs.length) →
      IsValidLayeredCircuit cs[i] ∧ cs[i].depth ≤ bound ∧
      IsLocalLayeredCircuit dist r cs[i] ∧ cs[i].matrix = cxLayerMatrix xs[i]) :
    IsValidLayeredCircuit cs.flatten ∧
    LayeredCircuit.depth cs.flatten ≤ cs.length * bound ∧
    IsLocalLayeredCircuit dist r cs.flatten ∧
    LayeredCircuit.matrix cs.flatten = cxLayerMatrix xs.flatten := by
  induction cs generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      refine ⟨(by rw [isValidLayeredCircuit_iff]; intro _ h; cases h), (by simp),
        (by rw [isLocalLayeredCircuit_iff]; intro _ h; cases h), (by simp)⟩
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨hvc, hdc, hlc, hmc⟩ := hitem 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hvc hdc hlc hmc
      obtain ⟨hv, hd, hl, hm⟩ := ih xs (by simpa using hlen)
        (fun i h1 h2 ↦ hitem (i + 1) (by simpa using h1) (by simpa using h2))
      rw [List.flatten_cons, List.flatten_cons]
      refine ⟨hvc.append hv, ?_, hlc.append hl, ?_⟩
      · rw [LayeredCircuit.depth_append, List.length_cons]
        have : (cs.length + 1) * bound = bound + cs.length * bound := by ring
        omega
      · rw [LayeredCircuit.matrix_append, hmc, hm, cxLayerMatrix_append]

/-- `toricPrimalCircuit L` is valid, has depth `≤ 27 * L`, `toricDist ≤ 2`, and implements
`cxLayerMatrix (toricPrimalCX L)`. -/
theorem toricPrimalCircuit_props {L : ℕ} (hL : 2 ≤ L) :
    IsValidLayeredCircuit (toricPrimalCircuit L) ∧
    (toricPrimalCircuit L).depth ≤ 27 * L ∧
    IsLocalLayeredCircuit toricDist 2 (toricPrimalCircuit L) ∧
    (toricPrimalCircuit L).matrix = cxLayerMatrix (toricPrimalCX L) := by
  have hstar_props : ∀ u : Fin L × Fin L,
      IsValidLayeredCircuit (primalStarCircuit u) ∧ (primalStarCircuit u).depth ≤ 3 ∧
      IsLocalLayeredCircuit toricDist 2 (primalStarCircuit u) ∧
      (primalStarCircuit u).matrix = cxLayerMatrix (primalStarCX u) ∧
      (∀ layer ∈ primalStarCircuit u, ∀ g ∈ layer, ∀ q ∈ g.support, q ∈ toricAList u) := by
    intro u
    obtain ⟨hv, hd, hl, hm, hs⟩ := cxLayerToCircuit_props (dist := toricDist) (r := 2)
      (primalStarCX u)
      (fun p hp ↦ by
        simp only [primalStarCX, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
        obtain ⟨q, ⟨_, hne⟩, rfl⟩ := hp; exact hne.symm)
      (fun p hp ↦ by
        simp only [primalStarCX, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
        obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hp
        exact toricDist_of_mem_toricAList hL (primalEdge_mem_toricAList u) hq)
    have hlen : (primalStarCX u).length ≤ 3 := by
      have hmem : primalEdge u ∈ toricAList u := primalEdge_mem_toricAList u
      have h4 : (toricAList u).length = 4 := toricAList_length u
      have hlt : ((toricAList u).filter fun q ↦ decide (q ≠ primalEdge u)).length <
          (toricAList u).length :=
        length_filter_lt_of_mem_false (toricAList u) _ hmem (by simp)
      simp only [primalStarCX, List.length_map]; omega
    refine ⟨hv, le_trans hd hlen, hl, hm, fun layer hL' g hg q hq ↦ ?_⟩
    obtain ⟨p, hp, hqp⟩ := hs layer hL' g hg q hq
    simp only [primalStarCX, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨q', ⟨hq', _⟩, rfl⟩ := hp
    rcases hqp with rfl | rfl
    · exact primalEdge_mem_toricAList u
    · exact hq'
  have hcolor_props : ∀ (d : ℕ) (c : Fin 3 × Fin 3),
      let us := (allToricCoords L).filter fun u ↦
        decide (primalDepth u = d ∧ toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2)
      IsValidLayeredCircuit (zipAllLayers (us.map primalStarCircuit)) ∧
      (zipAllLayers (us.map primalStarCircuit)).depth ≤ 3 ∧
      IsLocalLayeredCircuit toricDist 2 (zipAllLayers (us.map primalStarCircuit)) ∧
      (zipAllLayers (us.map primalStarCircuit)).matrix =
        cxLayerMatrix (us.map primalStarCX).flatten := by
    intro d c; dsimp only
    let us := (allToricCoords L).filter fun u ↦
      decide (primalDepth u = d ∧ toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2)
    have hund : us.Nodup := (nodup_allToricCoords L).filter _
    have hdisj : (us.map primalStarCircuit).Pairwise fun C₁ C₂ ↦
        ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
      rw [List.pairwise_map]
      have hsub : ∀ u ∈ us, toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2 := fun u hu ↦ by
        have := (List.mem_filter.mp hu).2; simp only [decide_eq_true_eq] at this; exact this.2
      have hpw_gen : ∀ m : List (Fin L × Fin L), m.Nodup →
          (∀ u ∈ m, toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2) →
          m.Pairwise fun u₁ u₂ ↦
            u₁ ≠ u₂ ∧ toricColor3 u₁.1 = toricColor3 u₂.1 ∧
              toricColor3 u₁.2 = toricColor3 u₂.2 := by
        intro m; induction m with
        | nil => intros; simp
        | cons u rest ih =>
          intro hnd hsub'
          rw [List.nodup_cons] at hnd
          rw [List.pairwise_cons]
          refine ⟨fun v hv ↦ ?_, ih hnd.2 fun x hx ↦ hsub' x (List.mem_cons_of_mem _ hx)⟩
          have hu := hsub' u (List.mem_cons_self ..)
          have hv' := hsub' v (List.mem_cons_of_mem _ hv)
          exact ⟨fun heq ↦ hnd.1 (heq ▸ hv), hu.1.trans hv'.1.symm, hu.2.trans hv'.2.symm⟩
      exact (hpw_gen us hund hsub).imp fun ⟨hne, hc1, hc2⟩ L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ ↦
        Finset.disjoint_left.mpr fun q hq1 hq2 ↦
          disjoint_toricAList_of_same_color hL hne hc1 hc2 q
            ((hstar_props _).2.2.2.2 L₁ hL₁ g₁ hg₁ q hq1)
            ((hstar_props _).2.2.2.2 L₂ hL₂ g₂ hg₂ q hq2)
    refine ⟨isValidLayeredCircuit_zipAllLayers _
        (fun C hC ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hC; exact (hstar_props u).1) hdisj,
      depth_zipAllLayers_le _ 3 (fun C hC ↦ by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hC; exact (hstar_props u).2.1),
      isLocalLayeredCircuit_zipAllLayers _
        (fun C hC ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hC; exact (hstar_props u).2.2.1), ?_⟩
    rw [matrix_zipAllLayers_of_disjoint _ hdisj]
    have hmat_gen : ∀ m : List (Fin L × Fin L),
        ((m.map primalStarCircuit).reverse.map LayeredCircuit.matrix).prod =
          cxLayerMatrix (m.map primalStarCX).flatten := by
      intro m; induction m with
      | nil => simp
      | cons u rest ih =>
        rw [List.map_cons, List.reverse_cons, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton, List.map_cons, List.flatten_cons,
          cxLayerMatrix_append, ih, (hstar_props u).2.2.2.1]
    exact hmat_gen us
  have hstep_props : ∀ d : ℕ,
      IsValidLayeredCircuit (toricPrimalStepCircuit L d) ∧
      (toricPrimalStepCircuit L d).depth ≤ 27 ∧
      IsLocalLayeredCircuit toricDist 2 (toricPrimalStepCircuit L d) ∧
      (toricPrimalStepCircuit L d).matrix = cxLayerMatrix (toricPrimalStepCX L d) := by
    intro d
    obtain ⟨hv, hd, hl, hm⟩ := flatten_circuit_props (dist := toricDist) (r := 2) (bound := 3)
      (allColors3.map fun c ↦ zipAllLayers
        (((allToricCoords L).filter fun u ↦
          decide (primalDepth u = d ∧ toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2)).map
            primalStarCircuit))
      (allColors3.map fun c ↦
        (((allToricCoords L).filter fun u ↦
          decide (primalDepth u = d ∧ toricColor3 u.1 = c.1 ∧ toricColor3 u.2 = c.2)).map
            primalStarCX).flatten)
      (by simp)
      (fun i h1 h2 ↦ by
        simp only [List.getElem_map]
        exact hcolor_props d allColors3[i])
    refine ⟨hv, ?_, hl, hm⟩
    simp only [List.length_map, length_allColors3] at hd; exact hd
  obtain ⟨hv, hd, hl, hm⟩ := flatten_circuit_props (dist := toricDist) (r := 2) (bound := 27)
    (List.ofFn fun d : Fin L ↦ toricPrimalStepCircuit L (d.1 + 1))
    (List.ofFn fun d : Fin L ↦ toricPrimalStepCX L (d.1 + 1))
    (by simp)
    (fun i h1 h2 ↦ by
      simp only [List.getElem_ofFn]; exact hstep_props (i + 1))
  refine ⟨hv, ?_, hl, hm⟩
  simp only [List.length_ofFn] at hd
  exact le_trans hd (by rw [mul_comm])

/-- `toricDualCircuit L` is valid, has depth `≤ 27 * L`, `toricDist ≤ 2`, and implements
`cxLayerMatrix (toricDualCX L)`. -/
theorem toricDualCircuit_props {L : ℕ} (hL : 2 ≤ L) :
    IsValidLayeredCircuit (toricDualCircuit L) ∧
    (toricDualCircuit L).depth ≤ 27 * L ∧
    IsLocalLayeredCircuit toricDist 2 (toricDualCircuit L) ∧
    (toricDualCircuit L).matrix = cxLayerMatrix (toricDualCX L) := by
  have hplaq_props : ∀ p : Fin L × Fin L,
      IsValidLayeredCircuit (dualPlaqCircuit p) ∧ (dualPlaqCircuit p).depth ≤ 3 ∧
      IsLocalLayeredCircuit toricDist 2 (dualPlaqCircuit p) ∧
      (dualPlaqCircuit p).matrix = cxLayerMatrix (dualPlaqCX p) ∧
      (∀ layer ∈ dualPlaqCircuit p, ∀ g ∈ layer, ∀ q ∈ g.support, q ∈ toricBList p) := by
    intro p
    obtain ⟨hv, hd, hl, hm, hs⟩ := cxLayerToCircuit_props (dist := toricDist) (r := 2)
      (dualPlaqCX p)
      (fun e he ↦ by
        simp only [dualPlaqCX, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
        obtain ⟨q, ⟨_, _, hne⟩, rfl⟩ := he; exact hne)
      (fun e he ↦ by
        simp only [dualPlaqCX, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
        obtain ⟨q, ⟨hq, _, _⟩, rfl⟩ := he
        exact toricDist_of_mem_toricBList hL hq (dualEdge_mem_toricBList p))
    have hlen : (dualPlaqCX p).length ≤ 3 := by
      have hmem : dualEdge p ∈ toricBList p := dualEdge_mem_toricBList p
      have h4 : (toricBList p).length = 4 := toricBList_length p
      have hlt : ((toricBList p).filter fun q ↦ decide (q ∉ toricSX L ∧ q ≠ dualEdge p)).length <
          (toricBList p).length :=
        length_filter_lt_of_mem_false (toricBList p) _ hmem (by simp)
      simp only [dualPlaqCX, List.length_map]; omega
    refine ⟨hv, le_trans hd hlen, hl, hm, fun layer hL' g hg q hq ↦ ?_⟩
    obtain ⟨e, he, hqe⟩ := hs layer hL' g hg q hq
    simp only [dualPlaqCX, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨q', ⟨hq', _, _⟩, rfl⟩ := he
    rcases hqe with rfl | rfl
    · exact hq'
    · exact dualEdge_mem_toricBList p
  have hcolor_props : ∀ (d : ℕ) (c : Fin 3 × Fin 3),
      let ps := (allToricCoords L).filter fun p ↦
        decide (dualDepth p = d ∧ toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2)
      IsValidLayeredCircuit (zipAllLayers (ps.map dualPlaqCircuit)) ∧
      (zipAllLayers (ps.map dualPlaqCircuit)).depth ≤ 3 ∧
      IsLocalLayeredCircuit toricDist 2 (zipAllLayers (ps.map dualPlaqCircuit)) ∧
      (zipAllLayers (ps.map dualPlaqCircuit)).matrix =
        cxLayerMatrix (ps.map dualPlaqCX).flatten := by
    intro d c; dsimp only
    let ps := (allToricCoords L).filter fun p ↦
      decide (dualDepth p = d ∧ toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2)
    have hpnd : ps.Nodup := (nodup_allToricCoords L).filter _
    have hdisj : (ps.map dualPlaqCircuit).Pairwise fun C₁ C₂ ↦
        ∀ L₁ ∈ C₁, ∀ L₂ ∈ C₂, ∀ g₁ ∈ L₁, ∀ g₂ ∈ L₂, Disjoint g₁.support g₂.support := by
      rw [List.pairwise_map]
      have hsub : ∀ p ∈ ps, toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2 := fun p hp ↦ by
        have := (List.mem_filter.mp hp).2; simp only [decide_eq_true_eq] at this; exact this.2
      have hpw_gen : ∀ m : List (Fin L × Fin L), m.Nodup →
          (∀ p ∈ m, toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2) →
          m.Pairwise fun p₁ p₂ ↦
            p₁ ≠ p₂ ∧ toricColor3 p₁.1 = toricColor3 p₂.1 ∧
              toricColor3 p₁.2 = toricColor3 p₂.2 := by
        intro m; induction m with
        | nil => intros; simp
        | cons p rest ih =>
          intro hnd hsub'
          rw [List.nodup_cons] at hnd
          rw [List.pairwise_cons]
          refine ⟨fun v hv ↦ ?_, ih hnd.2 fun x hx ↦ hsub' x (List.mem_cons_of_mem _ hx)⟩
          have hp := hsub' p (List.mem_cons_self ..)
          have hv' := hsub' v (List.mem_cons_of_mem _ hv)
          exact ⟨fun heq ↦ hnd.1 (heq ▸ hv), hp.1.trans hv'.1.symm, hp.2.trans hv'.2.symm⟩
      exact (hpw_gen ps hpnd hsub).imp fun ⟨hne, hc1, hc2⟩ L₁ hL₁ L₂ hL₂ g₁ hg₁ g₂ hg₂ ↦
        Finset.disjoint_left.mpr fun q hq1 hq2 ↦
          disjoint_toricBList_of_same_color hL hne hc1 hc2 q
            ((hplaq_props _).2.2.2.2 L₁ hL₁ g₁ hg₁ q hq1)
            ((hplaq_props _).2.2.2.2 L₂ hL₂ g₂ hg₂ q hq2)
    refine ⟨isValidLayeredCircuit_zipAllLayers _
        (fun C hC ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hC; exact (hplaq_props p).1) hdisj,
      depth_zipAllLayers_le _ 3 (fun C hC ↦ by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hC; exact (hplaq_props p).2.1),
      isLocalLayeredCircuit_zipAllLayers _
        (fun C hC ↦ by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hC; exact (hplaq_props p).2.2.1), ?_⟩
    rw [matrix_zipAllLayers_of_disjoint _ hdisj]
    have hmat_gen : ∀ m : List (Fin L × Fin L),
        ((m.map dualPlaqCircuit).reverse.map LayeredCircuit.matrix).prod =
          cxLayerMatrix (m.map dualPlaqCX).flatten := by
      intro m; induction m with
      | nil => simp
      | cons p rest ih =>
        rw [List.map_cons, List.reverse_cons, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton, List.map_cons, List.flatten_cons,
          cxLayerMatrix_append, ih, (hplaq_props p).2.2.2.1]
    exact hmat_gen ps
  have hstep_props : ∀ d : ℕ,
      IsValidLayeredCircuit (toricDualStepCircuit L d) ∧
      (toricDualStepCircuit L d).depth ≤ 27 ∧
      IsLocalLayeredCircuit toricDist 2 (toricDualStepCircuit L d) ∧
      (toricDualStepCircuit L d).matrix = cxLayerMatrix (toricDualStepCX L d) := by
    intro d
    obtain ⟨hv, hd, hl, hm⟩ := flatten_circuit_props (dist := toricDist) (r := 2) (bound := 3)
      (allColors3.map fun c ↦ zipAllLayers
        (((allToricCoords L).filter fun p ↦
          decide (dualDepth p = d ∧ toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2)).map
            dualPlaqCircuit))
      (allColors3.map fun c ↦
        (((allToricCoords L).filter fun p ↦
          decide (dualDepth p = d ∧ toricColor3 p.1 = c.1 ∧ toricColor3 p.2 = c.2)).map
            dualPlaqCX).flatten)
      (by simp)
      (fun i h1 h2 ↦ by
        simp only [List.getElem_map]
        exact hcolor_props d allColors3[i])
    refine ⟨hv, ?_, hl, hm⟩
    simp only [List.length_map, length_allColors3] at hd; exact hd
  obtain ⟨hv, hd, hl, hm⟩ := flatten_circuit_props (dist := toricDist) (r := 2) (bound := 27)
    (List.ofFn fun d : Fin L ↦ toricDualStepCircuit L (d.1 + 1))
    (List.ofFn fun d : Fin L ↦ toricDualStepCX L (d.1 + 1))
    (by simp)
    (fun i h1 h2 ↦ by
      simp only [List.getElem_ofFn]; exact hstep_props (i + 1))
  refine ⟨hv, ?_, hl, hm⟩
  simp only [List.length_ofFn] at hd
  exact le_trans hd (by rw [mul_comm])

private theorem cxLayerZAction_flatten_ofFn_single {Q : Type*} [DecidableEq Q] {n : ℕ}
    (steps : Fin n → CXLayer Q) (k₀ : Fin n) (a b : Q → Bool)
    (hbefore : ∀ k : Fin n, k.1 < k₀.1 → ∀ p ∈ steps k, a p.2 = false)
    (hat : cxLayerZAction (steps k₀) a = b)
    (hafter : ∀ k : Fin n, k₀.1 < k.1 → ∀ p ∈ steps k, b p.2 = false) :
    cxLayerZAction ((List.ofFn steps).flatten) a = b := by
  have hgen : ∀ j : ℕ, (hj : j ≤ n) →
      cxLayerZAction ((List.ofFn fun k : Fin j ↦ steps ⟨k.1, by omega⟩).flatten) a =
        if j ≤ k₀.1 then a else b := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ihj =>
      intro hj
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
        cxLayerZAction_append]
      have hcast : (List.ofFn fun k : Fin j ↦ steps ⟨(Fin.castSucc k).1, by omega⟩) =
          List.ofFn fun k : Fin j ↦ steps ⟨k.1, by omega⟩ := rfl
      rw [hcast, ihj (by omega)]; simp only [Fin.val_last]
      by_cases hlt : j < k₀.1
      · have h1 : j ≤ k₀.1 := by omega
        have h2 : j + 1 ≤ k₀.1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact cxLayerZAction_of_tgt_false (hbefore ⟨j, by omega⟩ hlt)
      · by_cases heq : j = k₀.1
        · have h1 : j ≤ k₀.1 := by omega
          have h2 : ¬ (j + 1 ≤ k₀.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hfin : (⟨j, by omega⟩ : Fin n) = k₀ := Fin.ext heq
          rw [hfin, hat]
        · have h1 : ¬ (j ≤ k₀.1) := by omega
          have h2 : ¬ (j + 1 ≤ k₀.1) := by omega
          simp only [h1, h2, ↓reduceIte]
          have hgt : k₀.1 < (⟨j, by omega⟩ : Fin n).1 := by dsimp; omega
          exact cxLayerZAction_of_tgt_false (hafter ⟨j, by omega⟩ hgt)
  have h := hgen n le_rfl; have hnot : ¬ (n ≤ k₀.1) := by omega
  simpa [hnot] using h

private theorem mem_toricPrimalStepCX_iff {L d : ℕ} {e : ToricQubit L × ToricQubit L} :
    e ∈ toricPrimalStepCX L d ↔
      ∃ u : Fin L × Fin L, primalDepth u = d ∧ e.1 = primalEdge u ∧
        e.2 ∈ toricAList u ∧ e.2 ≠ primalEdge u := by
  constructor
  · intro h
    rw [toricPrimalStepCX, List.mem_flatten] at h
    obtain ⟨l1, hl1, he1⟩ := h
    rw [List.mem_map] at hl1; obtain ⟨c, _, rfl⟩ := hl1
    rw [List.mem_flatten] at he1; obtain ⟨l2, hl2, he2⟩ := he1
    rw [List.mem_map] at hl2; obtain ⟨u, hu, rfl⟩ := hl2
    rw [List.mem_filter] at hu; simp only [decide_eq_true_eq] at hu
    rw [primalStarCX, List.mem_map] at he2; obtain ⟨q, hq, rfl⟩ := he2
    rw [List.mem_filter] at hq; simp only [decide_eq_true_eq] at hq
    exact ⟨u, hu.2.1, rfl, hq.1, hq.2⟩
  · rintro ⟨u, hd, h1, h2, hne⟩
    rw [toricPrimalStepCX, List.mem_flatten]
    refine ⟨_, List.mem_map.mpr ⟨(toricColor3 u.1, toricColor3 u.2), mem_allColors3 _, rfl⟩, ?_⟩
    rw [List.mem_flatten]
    refine ⟨primalStarCX u, List.mem_map.mpr ⟨u, List.mem_filter.mpr
      ⟨mem_allToricCoords u, decide_eq_true ⟨hd, rfl, rfl⟩⟩, rfl⟩, ?_⟩
    rw [primalStarCX, List.mem_map]
    exact ⟨e.2, List.mem_filter.mpr ⟨h2, decide_eq_true hne⟩, Prod.ext h1.symm rfl⟩

private theorem mem_toricDualStepCX_iff {L d : ℕ} {e : ToricQubit L × ToricQubit L} :
    e ∈ toricDualStepCX L d ↔
      ∃ p : Fin L × Fin L, dualDepth p = d ∧ e.2 = dualEdge p ∧
        e.1 ∈ toricBList p ∧ e.1 ∉ toricSX L ∧ e.1 ≠ dualEdge p := by
  constructor
  · intro h
    rw [toricDualStepCX, List.mem_flatten] at h
    obtain ⟨l1, hl1, he1⟩ := h
    rw [List.mem_map] at hl1; obtain ⟨c, _, rfl⟩ := hl1
    rw [List.mem_flatten] at he1; obtain ⟨l2, hl2, he2⟩ := he1
    rw [List.mem_map] at hl2; obtain ⟨p, hp, rfl⟩ := hl2
    rw [List.mem_filter] at hp; simp only [decide_eq_true_eq] at hp
    rw [dualPlaqCX, List.mem_map] at he2; obtain ⟨q, hq, rfl⟩ := he2
    rw [List.mem_filter] at hq; simp only [decide_eq_true_eq] at hq
    exact ⟨p, hp.2.1, rfl, hq.1, hq.2.1, hq.2.2⟩
  · rintro ⟨p, hd, h2, h1, hnsx, hne⟩
    rw [toricDualStepCX, List.mem_flatten]
    refine ⟨_, List.mem_map.mpr ⟨(toricColor3 p.1, toricColor3 p.2), mem_allColors3 _, rfl⟩, ?_⟩
    rw [List.mem_flatten]
    refine ⟨dualPlaqCX p, List.mem_map.mpr ⟨p, List.mem_filter.mpr
      ⟨mem_allToricCoords p, decide_eq_true ⟨hd, rfl, rfl⟩⟩, rfl⟩, ?_⟩
    rw [dualPlaqCX, List.mem_map]
    exact ⟨e.1, List.mem_filter.mpr ⟨h1, decide_eq_true ⟨hnsx, hne⟩⟩, Prod.ext rfl h2.symm⟩

private theorem isCommutingCXLayer_toricPrimalStepCX {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) :
    IsCommutingCXLayer (toricPrimalStepCX L d) := by
  refine ⟨fun e he heq ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨u, _, h1, _, hne⟩ := mem_toricPrimalStepCX_iff.mp he
    exact hne (heq.symm.trans h1)
  · obtain ⟨u₁, hd₁, h1, _, _⟩ := mem_toricPrimalStepCX_iff.mp he₁
    obtain ⟨u₂, hd₂, _, h2, hne2⟩ := mem_toricPrimalStepCX_iff.mp he₂
    have hmem : primalEdge u₁ ∈ toricAList u₂ := h1 ▸ heq ▸ h2
    rcases (primalEdge_mem_toricAList_iff u₁ u₂).mp hmem with rfl | hpar
    · exact hne2 (heq.symm.trans h1)
    · have hp := primalDepth_parent hL (by omega : primalDepth u₁ ≠ 0)
      rw [← hpar, hd₁, hd₂] at hp; omega

private theorem isCommutingCXLayer_toricDualStepCX {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) :
    IsCommutingCXLayer (toricDualStepCX L d) := by
  refine ⟨fun e he heq ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨p, _, h2, _, _, hne⟩ := mem_toricDualStepCX_iff.mp he
    exact hne (heq.trans h2)
  · obtain ⟨p₁, hd₁, _, h1, _, hne1⟩ := mem_toricDualStepCX_iff.mp he₁
    obtain ⟨p₂, hd₂, h2, _, _, _⟩ := mem_toricDualStepCX_iff.mp he₂
    have hmem : dualEdge p₂ ∈ toricBList p₁ := h2 ▸ heq ▸ h1
    rcases (dualEdge_mem_toricBList_iff p₂ p₁).mp hmem with rfl | hpar
    · exact hne1 (heq.trans h2)
    · have hp := dualDepth_parent hL (by omega : dualDepth p₂ ≠ 0)
      rw [← hpar, hd₁, hd₂] at hp; omega

private theorem nodup_toricPrimalStepCX {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) :
    (toricPrimalStepCX L d).Nodup := by
  rw [toricPrimalStepCX]
  refine nodup_flatten_map nodup_allColors3 _ (fun c _ ↦ ?_) (fun c₁ _ c₂ _ hne e he1 he2 ↦ ?_)
  · refine nodup_flatten_map ((nodup_allToricCoords L).filter _) primalStarCX
      (fun v _ ↦ ((toricAList_nodup hL v).filter _).map fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun v₁ hv₁ v₂ hv₂ hne e he1 he2 ↦ ?_)
    have hd1 : primalDepth v₁ = d :=
      (decide_eq_true_eq.mp (List.mem_filter.mp hv₁).2).1
    have hd2 : primalDepth v₂ = d :=
      (decide_eq_true_eq.mp (List.mem_filter.mp hv₂).2).1
    simp only [primalStarCX, List.mem_map] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1; obtain ⟨_, _, h⟩ := he2
    exact hne (primalEdge_injOn hL (by omega) (by omega) (Prod.mk.inj h).1.symm)
  · rw [List.mem_flatten] at he1 he2
    obtain ⟨_, hs1, he1⟩ := he1; obtain ⟨_, hs2, he2⟩ := he2
    rw [List.mem_map] at hs1 hs2
    obtain ⟨v₁, hv₁, rfl⟩ := hs1; obtain ⟨v₂, hv₂, rfl⟩ := hs2
    have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hv₁).2
    have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hv₂).2
    simp only [primalStarCX, List.mem_map] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1; obtain ⟨_, _, h⟩ := he2
    have hv := primalEdge_injOn hL (by omega) (by omega) (Prod.mk.inj h).1.symm
    subst hv
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

private theorem nodup_toricDualStepCX {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) :
    (toricDualStepCX L d).Nodup := by
  rw [toricDualStepCX]
  refine nodup_flatten_map nodup_allColors3 _ (fun c _ ↦ ?_) (fun c₁ _ c₂ _ hne e he1 he2 ↦ ?_)
  · refine nodup_flatten_map ((nodup_allToricCoords L).filter _) dualPlaqCX
      (fun p _ ↦ ((toricBList_nodup hL p).filter _).map fun _ _ h ↦ (Prod.mk.inj h).1)
      (fun p₁ hp₁ p₂ hp₂ hne e he1 he2 ↦ ?_)
    have hd1 : dualDepth p₁ = d :=
      (decide_eq_true_eq.mp (List.mem_filter.mp hp₁).2).1
    have hd2 : dualDepth p₂ = d :=
      (decide_eq_true_eq.mp (List.mem_filter.mp hp₂).2).1
    simp only [dualPlaqCX, List.mem_map] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1; obtain ⟨_, _, h⟩ := he2
    exact hne (dualEdge_injOn hL (by omega) (by omega) (Prod.mk.inj h).2.symm)
  · rw [List.mem_flatten] at he1 he2
    obtain ⟨_, hs1, he1⟩ := he1; obtain ⟨_, hs2, he2⟩ := he2
    rw [List.mem_map] at hs1 hs2
    obtain ⟨p₁, hp₁, rfl⟩ := hs1; obtain ⟨p₂, hp₂, rfl⟩ := hs2
    have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hp₁).2
    have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hp₂).2
    simp only [dualPlaqCX, List.mem_map] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1; obtain ⟨_, _, h⟩ := he2
    have hp := dualEdge_injOn hL (by omega) (by omega) (Prod.mk.inj h).2.symm
    subst hp
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))

/-- Every non-root star `A(u)` (`u ≠ (0, 0)`) is decoupled by `toricPrimalCX L` to single-qubit
`X_{primalEdge u}` (`main.tex:255-268`). -/
theorem toricPrimalCX_xAction_nonroot {L : ℕ} (hL : 2 ≤ L) {u : Fin L × Fin L}
    (hu : primalDepth u ≠ 0) :
    cxLayerXAction (toricPrimalCX L) (toricAMask u) = Pi.single (primalEdge u) true := by
  have hd_le : primalDepth u ≤ L := primalDepth_le u
  let k₀ : Fin L := ⟨primalDepth u - 1, by omega⟩
  rw [toricPrimalCX]
  refine cxLayerXAction_flatten_ofFn_single (fun d : Fin L ↦ toricPrimalStepCX L (d.1 + 1)) k₀ _ _
    (fun d hd e he ↦ ?_) ?_ (fun d hd e he ↦ ?_)
  · obtain ⟨v, hdv, h1, _, _⟩ := mem_toricPrimalStepCX_iff.mp he
    rw [h1, toricAMask_apply, decide_eq_false_iff_not, primalEdge_mem_toricAList_iff v u]
    rintro (rfl | hpar)
    · dsimp [k₀] at hd; omega
    · have hp := primalDepth_parent hL (by omega : primalDepth v ≠ 0)
      rw [← hpar, hdv] at hp; dsimp [k₀] at hd; omega
  · have hcomm := isCommutingCXLayer_toricPrimalStepCX hL (d := k₀.1 + 1) (by omega)
    funext q
    rw [cxLayerXAction_commuting_apply hcomm]
    have hactive : ∀ e ∈ toricPrimalStepCX L (k₀.1 + 1),
        toricAMask u e.1 = true ↔
          (e.1 = primalEdge u ∧ e.2 ∈ toricAList u ∧ e.2 ≠ primalEdge u) := by
      intro e he
      obtain ⟨v, hdv, h1, h2, hne⟩ := mem_toricPrimalStepCX_iff.mp he
      constructor
      · intro hm
        rw [h1, toricAMask_apply, decide_eq_true_eq, primalEdge_mem_toricAList_iff v u] at hm
        rcases hm with rfl | hpar
        · exact ⟨h1, h2, hne⟩
        · have hp := primalDepth_parent hL (by omega : primalDepth v ≠ 0)
          rw [← hpar, hdv] at hp; dsimp [k₀] at hp; omega
      · rintro ⟨h1', _, _⟩
        rw [h1', toricAMask_apply, decide_eq_true_eq]; exact primalEdge_mem_toricAList u
    have hfold_filter_eq : ∀ (l : CXLayer (ToricQubit L)),
        (l.filter fun e ↦ decide (e.2 = q)).foldr (fun e acc ↦ toricAMask u e.1 + acc) false =
          decide ((l.filter fun e ↦
            decide (e.2 = q ∧ toricAMask u e.1 = true)).length % 2 = 1) := by
      intro l; induction l with
      | nil => rfl
      | cons e rest ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hq : e.2 = q
        · simp only [hq, true_and, decide_true, ↓reduceIte, List.foldr_cons, ih]
          cases ha : toricAMask u e.1 <;>
            simp only [Bool.false_eq_true, decide_false, decide_true, ↓reduceIte]
          · change (false ^^ _) = _; simp
          · rw [List.length_cons]
            generalize (rest.filter _).length = n
            by_cases hn : n % 2 = 1
            · have hn1 : (n + 1) % 2 ≠ 1 := by omega
              simp [hn, hn1]; rfl
            · have hn1 : (n + 1) % 2 = 1 := by omega
              simp [hn, hn1]; rfl
        · simp only [hq, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    have hnodup : (toricPrimalStepCX L (k₀.1 + 1)).Nodup :=
      nodup_toricPrimalStepCX hL (by omega)
    rw [hfold_filter_eq]
    by_cases hqe : q = primalEdge u
    · rw [hqe, Pi.single_eq_same, toricAMask_apply, decide_eq_true (primalEdge_mem_toricAList u)]
      have hnil : (toricPrimalStepCX L (k₀.1 + 1)).filter
          (fun e ↦ decide (e.2 = primalEdge u ∧ toricAMask u e.1 = true)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he ↦ by
          simp only [decide_eq_true_eq, not_and]; intro h2 hm
          exact ((hactive e he).mp hm).2.2 h2
      rw [hnil]; rfl
    · rw [bool_single_eq_false hqe]
      by_cases hqin : q ∈ toricAList u
      · rw [toricAMask_apply, decide_eq_true hqin]
        have hsing : ((toricPrimalStepCX L (k₀.1 + 1)).filter
            fun e ↦ decide (e.2 = q ∧ toricAMask u e.1 = true)).length = 1 := by
          have hmem : (primalEdge u, q) ∈ (toricPrimalStepCX L (k₀.1 + 1)).filter
              fun e ↦ decide (e.2 = q ∧ toricAMask u e.1 = true) :=
            List.mem_filter.mpr ⟨mem_toricPrimalStepCX_iff.mpr
              ⟨u, by dsimp [k₀]; omega, rfl, hqin, hqe⟩,
              decide_eq_true ⟨rfl, by
                rw [toricAMask_apply]; exact decide_eq_true (primalEdge_mem_toricAList u)⟩⟩
          have hall : ∀ e ∈ (toricPrimalStepCX L (k₀.1 + 1)).filter
              fun e ↦ decide (e.2 = q ∧ toricAMask u e.1 = true), e = (primalEdge u, q) := by
            intro e he
            have ⟨he1, he2⟩ := List.mem_filter.mp he
            simp only [decide_eq_true_eq] at he2
            exact Prod.ext ((hactive e he1).mp he2.2).1 he2.1
          have hndf := hnodup.filter (fun e ↦ decide (e.2 = q ∧ toricAMask u e.1 = true))
          cases hf : (toricPrimalStepCX L (k₀.1 + 1)).filter
              (fun e ↦ decide (e.2 = q ∧ toricAMask u e.1 = true)) with
          | nil => rw [hf] at hmem; cases hmem
          | cons x xs =>
            rw [hf] at hall hndf
            cases xs with
            | nil => rfl
            | cons y ys =>
              have hx := hall x (List.mem_cons_self ..)
              have hy := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              rw [hx, ← hy, List.nodup_cons] at hndf
              exact absurd (List.mem_cons_self ..) hndf.1
        rw [hsing]; rfl
      · rw [toricAMask_apply, decide_eq_false hqin]
        have hnil : (toricPrimalStepCX L (k₀.1 + 1)).filter
            (fun e ↦ decide (e.2 = q ∧ toricAMask u e.1 = true)) = [] :=
          List.filter_eq_nil_iff.mpr fun e he ↦ by
            simp only [decide_eq_true_eq, not_and]; intro h2 hm
            exact hqin (h2 ▸ ((hactive e he).mp hm).2.1)
        rw [hnil]; rfl
  · obtain ⟨v, hdv, h1, _, _⟩ := mem_toricPrimalStepCX_iff.mp he
    rw [h1]; refine bool_single_eq_false fun heq ↦ ?_
    have huv := primalEdge_injOn hL (by omega : primalDepth v ≠ 0) hu heq
    subst huv; dsimp [k₀] at hd; omega

/-- Every `Z`-mask commuting with all stars `A(u)` is restricted by `toricPrimalCX L` to
`(toricSX L)ᶜ`. -/
theorem toricPrimalCX_zAction_of_commute {L : ℕ} (hL : 2 ≤ L) (b : ToricQubit L → Bool)
    (hcomm : ∀ u : Fin L × Fin L, Commute (pauliXPow (toricAMask u)) (pauliZPow b)) :
    cxLayerZAction (toricPrimalCX L) b = fun q ↦ if q ∈ toricSX L then false else b q := by
  funext q
  by_cases hq : q ∈ toricSX L
  · simp only [hq, ↓reduceIte]
    obtain ⟨u, hu, rfl⟩ := exists_primalEdge_eq hL hq
    have hX : cxLayerMatrix (toricPrimalCX L) * pauliXPow (toricAMask u) *
        (cxLayerMatrix (toricPrimalCX L))ᴴ = pauliXAt (primalEdge u) := by
      rw [cxLayerMatrix_conj_pauliXPow, toricPrimalCX_xAction_nonroot hL hu, pauliXAt_eq_pauliXPow]
    have hc : Commute (pauliXAt (primalEdge u))
        (pauliZPow (cxLayerZAction (toricPrimalCX L) b)) := by
      rw [← hX, ← cxLayerMatrix_conj_pauliZPow]
      exact conj_commute (cxLayerMatrix_mem_unitaryGroup _) (hcomm u)
    exact (commute_pauliXAt_pauliZPow_iff _ _).mp hc
  · simp only [hq, ↓reduceIte]
    exact cxLayerZAction_apply_of_not_ctrl (fun e he heq ↦ hq (by
      rw [toricPrimalCX, List.mem_flatten] at he; obtain ⟨seg, hseg, he⟩ := he
      rw [List.mem_ofFn] at hseg; obtain ⟨d, rfl⟩ := hseg
      obtain ⟨u, hdu, h1, _, _⟩ := mem_toricPrimalStepCX_iff.mp he
      rw [← heq, h1]; exact primalEdge_mem_toricSX hL (by omega))) b

/-- Every non-root plaquette `B(p)` (`p ≠ (0, L/2)`), after `toricPrimalCX L`, is decoupled by
`toricDualCX L` to single-qubit `Z_{dualEdge p}` (`main.tex:270-291`). -/
theorem toricDualCX_zAction_nonroot {L : ℕ} (hL : 2 ≤ L) {p : Fin L × Fin L}
    (hp : dualDepth p ≠ 0) :
    cxLayerZAction (toricDualCX L) (fun q ↦ if q ∈ toricSX L then false else toricBMask p q) =
      Pi.single (dualEdge p) true := by
  have hd_le : dualDepth p ≤ L := dualDepth_le p
  let k₀ : Fin L := ⟨dualDepth p - 1, by omega⟩
  let b₀ : ToricQubit L → Bool := fun q ↦ if q ∈ toricSX L then false else toricBMask p q
  have hdp_not_SX : dualEdge p ∉ toricSX L :=
    Finset.disjoint_right.mp (toricEdge_partition hL).1 (dualEdge_mem_toricTStar hL hp)
  rw [toricDualCX]
  refine cxLayerZAction_flatten_ofFn_single (fun d : Fin L ↦ toricDualStepCX L (d.1 + 1)) k₀ b₀ _
    (fun d hd e he ↦ ?_) ?_ (fun d hd e he ↦ ?_)
  · obtain ⟨p', hdp', h2, _, _, _⟩ := mem_toricDualStepCX_iff.mp he
    simp only [b₀, h2]
    split_ifs with hsx
    · rfl
    · rw [toricBMask_apply, decide_eq_false_iff_not, dualEdge_mem_toricBList_iff p' p]
      rintro (rfl | hpar)
      · dsimp [k₀] at hd; omega
      · have hpp := dualDepth_parent hL (by omega : dualDepth p' ≠ 0)
        rw [← hpar, hdp'] at hpp; dsimp [k₀] at hd; omega
  · have hcomm := isCommutingCXLayer_toricDualStepCX hL (d := k₀.1 + 1) (by omega)
    funext q
    rw [cxLayerZAction_commuting_apply hcomm]
    have hactive : ∀ e ∈ toricDualStepCX L (k₀.1 + 1),
        b₀ e.2 = true ↔ (e.2 = dualEdge p ∧ e.1 ∈ toricBList p ∧ e.1 ∉ toricSX L ∧
          e.1 ≠ dualEdge p) := by
      intro e he
      obtain ⟨p', hdp', h2, h1, hnsx, hne⟩ := mem_toricDualStepCX_iff.mp he
      constructor
      · intro hm
        have hdp'_not_SX : dualEdge p' ∉ toricSX L :=
          Finset.disjoint_right.mp (toricEdge_partition hL).1
            (dualEdge_mem_toricTStar hL (by omega))
        simp only [b₀, h2, hdp'_not_SX, ↓reduceIte, toricBMask_apply, decide_eq_true_eq,
          dualEdge_mem_toricBList_iff p' p] at hm
        rcases hm with rfl | hpar
        · exact ⟨h2, h1, hnsx, hne⟩
        · have hpp := dualDepth_parent hL (by omega : dualDepth p' ≠ 0)
          rw [← hpar, hdp'] at hpp; dsimp [k₀] at hpp; omega
      · rintro ⟨h2', _, _, _⟩
        simp [b₀, h2', hdp_not_SX, toricBMask_apply, dualEdge_mem_toricBList p]
    have hfold_filter_eq : ∀ (l : CXLayer (ToricQubit L)),
        (l.filter fun e ↦ decide (e.1 = q)).foldr (fun e acc ↦ b₀ e.2 + acc) false =
          decide ((l.filter fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true)).length % 2 = 1) := by
      intro l; induction l with
      | nil => rfl
      | cons e rest ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hq : e.1 = q
        · simp only [hq, true_and, decide_true, ↓reduceIte, List.foldr_cons, ih]
          cases ha : b₀ e.2 <;>
            simp only [Bool.false_eq_true, decide_false, decide_true, ↓reduceIte]
          · change (false ^^ _) = _; simp
          · rw [List.length_cons]
            generalize (rest.filter _).length = n
            by_cases hn : n % 2 = 1
            · have hn1 : (n + 1) % 2 ≠ 1 := by omega
              simp [hn, hn1]; rfl
            · have hn1 : (n + 1) % 2 = 1 := by omega
              simp [hn, hn1]; rfl
        · simp only [hq, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    have hnodup : (toricDualStepCX L (k₀.1 + 1)).Nodup :=
      nodup_toricDualStepCX hL (by omega)
    rw [hfold_filter_eq]
    by_cases hqe : q = dualEdge p
    · rw [hqe, Pi.single_eq_same]
      have hb0 : b₀ (dualEdge p) = true := by
        simp [b₀, hdp_not_SX, toricBMask_apply, dualEdge_mem_toricBList p]
      have hnil : (toricDualStepCX L (k₀.1 + 1)).filter
          (fun e ↦ decide (e.1 = dualEdge p ∧ b₀ e.2 = true)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he ↦ by
          simp only [decide_eq_true_eq, not_and]; intro h1 hm
          exact ((hactive e he).mp hm).2.2.2 h1
      rw [hb0, hnil]; rfl
    · rw [bool_single_eq_false hqe]
      by_cases hqin : q ∈ toricBList p ∧ q ∉ toricSX L
      · have hb0 : b₀ q = true := by simp [b₀, hqin.2, toricBMask_apply, hqin.1]
        have hsing : ((toricDualStepCX L (k₀.1 + 1)).filter
            fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true)).length = 1 := by
          have hmem : (q, dualEdge p) ∈ (toricDualStepCX L (k₀.1 + 1)).filter
              fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true) :=
            List.mem_filter.mpr ⟨mem_toricDualStepCX_iff.mpr
              ⟨p, by dsimp [k₀]; omega, rfl, hqin.1, hqin.2, hqe⟩,
              decide_eq_true ⟨rfl, by simp [b₀, hdp_not_SX, toricBMask_apply,
                dualEdge_mem_toricBList p]⟩⟩
          have hall : ∀ e ∈ (toricDualStepCX L (k₀.1 + 1)).filter
              fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true), e = (q, dualEdge p) := by
            intro e he
            have ⟨he1, he2⟩ := List.mem_filter.mp he
            simp only [decide_eq_true_eq] at he2
            exact Prod.ext he2.1 ((hactive e he1).mp he2.2).1
          have hndf := hnodup.filter (fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true))
          cases hf : (toricDualStepCX L (k₀.1 + 1)).filter
              (fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true)) with
          | nil => rw [hf] at hmem; cases hmem
          | cons x xs =>
            rw [hf] at hall hndf
            cases xs with
            | nil => rfl
            | cons y ys =>
              have hx := hall x (List.mem_cons_self ..)
              have hy := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              rw [hx, ← hy, List.nodup_cons] at hndf
              exact absurd (List.mem_cons_self ..) hndf.1
        rw [hb0, hsing]; rfl
      · have hb0 : b₀ q = false := by
          simp only [b₀, toricBMask_apply]
          by_cases hsx : q ∈ toricSX L
          · simp [hsx]
          · simp only [hsx, ↓reduceIte, decide_eq_false_iff_not]
            exact fun hmem ↦ hqin ⟨hmem, hsx⟩
        have hnil : (toricDualStepCX L (k₀.1 + 1)).filter
            (fun e ↦ decide (e.1 = q ∧ b₀ e.2 = true)) = [] :=
          List.filter_eq_nil_iff.mpr fun e he ↦ by
            simp only [decide_eq_true_eq, not_and]; intro h1 hm
            have ha := (hactive e he).mp hm
            exact hqin ⟨h1 ▸ ha.2.1, h1 ▸ ha.2.2.1⟩
        rw [hb0, hnil]; rfl
  · obtain ⟨p', hdp', h2, _, _, _⟩ := mem_toricDualStepCX_iff.mp he
    rw [h2]; refine bool_single_eq_false fun heq ↦ ?_
    have hpp := dualEdge_injOn hL (by omega : dualDepth p' ≠ 0) hp heq
    subst hpp; dsimp [k₀] at hd; omega

/-- `cxLayerXAction` is linear over `BooleanRing` addition (`+`). -/
theorem cxLayerXAction_add {Q : Type*} [DecidableEq Q] (l : CXLayer Q) (a₁ a₂ : Q → Bool) :
    cxLayerXAction l (a₁ + a₂) = cxLayerXAction l a₁ + cxLayerXAction l a₂ := by
  induction l generalizing a₁ a₂ with
  | nil => simp [cxLayerXAction_nil]
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerXAction_cons, cxLayerXAction_cons, cxLayerXAction_cons]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, ← ih]
      congr 1; funext q; rw [Pi.add_apply, cxPerm_apply, cxPerm_apply, cxPerm_apply]
      by_cases hqt : q = t
      · rw [hqt, Function.update_self, Function.update_self, Function.update_self]
        change ((a₁ t ^^ a₂ t) ^^ (a₁ c ^^ a₂ c)) = ((a₁ t ^^ a₁ c) ^^ (a₂ t ^^ a₂ c))
        cases a₁ t <;> cases a₂ t <;> cases a₁ c <;> cases a₂ c <;> decide
      · rw [Function.update_of_ne hqt, Function.update_of_ne hqt, Function.update_of_ne hqt]; rfl
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]; exact ih a₁ a₂

/-- `cxLayerZAction` is linear over `BooleanRing` addition (`+`). -/
theorem cxLayerZAction_add {Q : Type*} [DecidableEq Q] (l : CXLayer Q) (b₁ b₂ : Q → Bool) :
    cxLayerZAction l (b₁ + b₂) = cxLayerZAction l b₁ + cxLayerZAction l b₂ := by
  induction l generalizing b₁ b₂ with
  | nil => simp [cxLayerZAction_nil]
  | cons p rest ih =>
    rcases p with ⟨c, t⟩
    rw [cxLayerZAction_cons, cxLayerZAction_cons, cxLayerZAction_cons]
    by_cases h : c ≠ t
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, ← ih]
      congr 1; funext q; rw [Pi.add_apply, cxPerm_apply, cxPerm_apply, cxPerm_apply]
      by_cases hqc : q = c
      · rw [hqc, Function.update_self, Function.update_self, Function.update_self]
        change ((b₁ c ^^ b₂ c) ^^ (b₁ t ^^ b₂ t)) = ((b₁ c ^^ b₁ t) ^^ (b₂ c ^^ b₂ t))
        cases b₁ c <;> cases b₂ c <;> cases b₁ t <;> cases b₂ t <;> decide
      · rw [Function.update_of_ne hqc, Function.update_of_ne hqc, Function.update_of_ne hqc]; rfl
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]; exact ih b₁ b₂

theorem cxLayerXAction_sum {Q ι : Type*} [DecidableEq Q] (l : CXLayer Q) (s : Finset ι)
    (f : ι → Q → Bool) :
    cxLayerXAction l (∑ i ∈ s, f i) = ∑ i ∈ s, cxLayerXAction l (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact cxLayerXAction_of_ctrl_false fun _ _ ↦ rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, cxLayerXAction_add, ih]

theorem cxLayerZAction_sum {Q ι : Type*} [DecidableEq Q] (l : CXLayer Q) (s : Finset ι)
    (f : ι → Q → Bool) :
    cxLayerZAction l (∑ i ∈ s, f i) = ∑ i ∈ s, cxLayerZAction l (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact cxLayerZAction_of_tgt_false fun _ _ ↦ rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, cxLayerZAction_add, ih]

theorem sum_single_eq_maskOfFinset {Q : Type*} [DecidableEq Q] (S : Finset Q) :
    (∑ q ∈ S, (Pi.single q true : Q → Bool)) = maskOfFinset S := by
  funext x
  rw [Finset.sum_apply, maskOfFinset_apply]
  by_cases hx : x ∈ S
  · rw [decide_eq_true hx, Finset.sum_eq_single x
      (fun q _ hq ↦ bool_single_eq_false (Ne.symm hq)) (fun h ↦ absurd hx h),
      Pi.single_eq_same]
  · rw [decide_eq_false hx]
    exact Finset.sum_eq_zero fun q hq ↦ bool_single_eq_false fun h ↦ hx (h ▸ hq)

private theorem toricU12_conj_xHam {L : ℕ} (hL : 2 ≤ L) :
    cxLayerMatrix (toricPrimalCX L ++ toricDualCX L) * toricXHam L *
        (cxLayerMatrix (toricPrimalCX L ++ toricDualCX L))ᴴ =
      -(∑ q ∈ toricSX L, pauliXAt q) - pauliXPow (maskOfFinset (toricSX L)) := by
  let r₀ : Fin L × Fin L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hdual_not_SX : ∀ e ∈ toricDualCX L, e.1 ∉ toricSX L := by
    intro e he
    rw [toricDualCX, List.mem_flatten] at he; obtain ⟨seg, hseg, he⟩ := he
    rw [List.mem_ofFn] at hseg; obtain ⟨d, rfl⟩ := hseg
    obtain ⟨_, _, _, _, hnsx, _⟩ := mem_toricDualStepCX_iff.mp he
    exact hnsx
  have hrootA : toricAMask r₀ = ∑ u ∈ Finset.univ.erase r₀, toricAMask u := by
    have h0 := sum_toricAMask_eq_zero hL
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at h0
    have h1 := congr_arg (fun v ↦ v + toricAMask r₀) h0
    rw [zero_add, add_comm (toricAMask r₀), add_assoc, boolVec_add_self, add_zero] at h1
    exact h1.symm
  have hX_nonroot_sum : ∑ u ∈ Finset.univ.erase r₀,
      cxLayerXAction (toricPrimalCX L) (toricAMask u) = maskOfFinset (toricSX L) := by
    have hcongr : ∑ u ∈ Finset.univ.erase r₀,
        cxLayerXAction (toricPrimalCX L) (toricAMask u) =
        ∑ u ∈ Finset.univ.erase r₀, (Pi.single (primalEdge u) true : ToricQubit L → Bool) :=
      Finset.sum_congr rfl fun u hu ↦ toricPrimalCX_xAction_nonroot hL
        (mt (primalDepth_eq_zero_iff hL u).mp (Finset.mem_erase.mp hu).1)
    rw [hcongr, ← sum_single_eq_maskOfFinset]
    refine Finset.sum_bij (fun u _ ↦ primalEdge u)
      (fun u hu ↦ primalEdge_mem_toricSX hL
        (mt (primalDepth_eq_zero_iff hL u).mp (Finset.mem_erase.mp hu).1))
      (fun u₁ hu₁ u₂ hu₂ h ↦ primalEdge_injOn hL
        (mt (primalDepth_eq_zero_iff hL u₁).mp (Finset.mem_erase.mp hu₁).1)
        (mt (primalDepth_eq_zero_iff hL u₂).mp (Finset.mem_erase.mp hu₂).1) h)
      (fun q hq ↦ by
        obtain ⟨u, hu, rfl⟩ := exists_primalEdge_eq hL hq
        exact ⟨u, Finset.mem_erase.mpr
          ⟨mt (primalDepth_eq_zero_iff hL u).mpr hu, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hX_root : cxLayerXAction (toricPrimalCX L) (toricAMask r₀) = maskOfFinset (toricSX L) := by
    rw [hrootA, cxLayerXAction_sum, hX_nonroot_sum]
  let U12 := cxLayerMatrix (toricPrimalCX L ++ toricDualCX L)
  rw [toricXHam_eq, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hnonroot : ∑ u ∈ Finset.univ.erase r₀, U12 * pauliXPow (toricAMask u) * U12ᴴ =
      ∑ q ∈ toricSX L, pauliXAt q := by
    refine Finset.sum_bij (fun u _ ↦ primalEdge u)
      (fun u hu ↦ primalEdge_mem_toricSX hL
        (mt (primalDepth_eq_zero_iff hL u).mp (Finset.mem_erase.mp hu).1))
      (fun u₁ hu₁ u₂ hu₂ h ↦ primalEdge_injOn hL
        (mt (primalDepth_eq_zero_iff hL u₁).mp (Finset.mem_erase.mp hu₁).1)
        (mt (primalDepth_eq_zero_iff hL u₂).mp (Finset.mem_erase.mp hu₂).1) h)
      (fun q hq ↦ by
        obtain ⟨u, hu, rfl⟩ := exists_primalEdge_eq hL hq
        exact ⟨u, Finset.mem_erase.mpr ⟨mt (primalDepth_eq_zero_iff hL u).mpr hu,
          Finset.mem_univ _⟩, rfl⟩)
      (fun u hu ↦ by
        have hne := mt (primalDepth_eq_zero_iff hL u).mp (Finset.mem_erase.mp hu).1
        rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append,
          toricPrimalCX_xAction_nonroot hL hne,
          cxLayerXAction_of_ctrl_false fun e he ↦ bool_single_eq_false fun h ↦
            hdual_not_SX e he (h ▸ primalEdge_mem_toricSX hL hne),
          pauliXAt_eq_pauliXPow])
  have hr : U12 * pauliXPow (toricAMask r₀) * U12ᴴ = pauliXPow (maskOfFinset (toricSX L)) := by
    rw [cxLayerMatrix_conj_pauliXPow, cxLayerXAction_append, hX_root,
      cxLayerXAction_of_ctrl_false fun e he ↦ by
        rw [maskOfFinset_apply, decide_eq_false (hdual_not_SX e he)]]
  rw [hnonroot, hr, neg_add, add_comm, ← sub_eq_add_neg]

private theorem toricU12_conj_zHam {L : ℕ} (hL : 2 ≤ L) :
    cxLayerMatrix (toricPrimalCX L ++ toricDualCX L) * toricZHam L *
        (cxLayerMatrix (toricPrimalCX L ++ toricDualCX L))ᴴ =
      parityCheckHam (toricTStar L) := by
  let p₀ : Fin L × Fin L := (⟨0, by omega⟩, ⟨L / 2, by omega⟩)
  have hrootB : toricBMask p₀ = ∑ p ∈ Finset.univ.erase p₀, toricBMask p := by
    have h0 := sum_toricBMask_eq_zero hL
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)] at h0
    have h1 := congr_arg (fun v ↦ v + toricBMask p₀) h0
    rw [zero_add, add_comm (toricBMask p₀), add_assoc, boolVec_add_self, add_zero] at h1
    exact h1.symm
  have hZ_nonroot_sum : ∑ p ∈ Finset.univ.erase p₀,
      cxLayerZAction (toricPrimalCX L ++ toricDualCX L) (toricBMask p) =
      maskOfFinset (toricTStar L) := by
    have hcongr : ∑ p ∈ Finset.univ.erase p₀,
        cxLayerZAction (toricPrimalCX L ++ toricDualCX L) (toricBMask p) =
        ∑ p ∈ Finset.univ.erase p₀, (Pi.single (dualEdge p) true : ToricQubit L → Bool) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [cxLayerZAction_append, toricPrimalCX_zAction_of_commute hL _
          (fun u ↦ toric_stabilizers_commute u p),
          toricDualCX_zAction_nonroot hL
            (mt (dualDepth_eq_zero_iff hL p).mp (Finset.mem_erase.mp hp).1)]
    rw [hcongr, ← sum_single_eq_maskOfFinset]
    refine Finset.sum_bij (fun p _ ↦ dualEdge p)
      (fun p hp ↦ dualEdge_mem_toricTStar hL
        (mt (dualDepth_eq_zero_iff hL p).mp (Finset.mem_erase.mp hp).1))
      (fun p₁ hp₁ p₂ hp₂ h ↦ dualEdge_injOn hL
        (mt (dualDepth_eq_zero_iff hL p₁).mp (Finset.mem_erase.mp hp₁).1)
        (mt (dualDepth_eq_zero_iff hL p₂).mp (Finset.mem_erase.mp hp₂).1) h)
      (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := exists_dualEdge_eq hL hq
        exact ⟨p, Finset.mem_erase.mpr ⟨mt (dualDepth_eq_zero_iff hL p).mpr hp, Finset.mem_univ _⟩,
          rfl⟩)
      (fun _ _ ↦ rfl)
  have hZ_root : cxLayerZAction (toricPrimalCX L ++ toricDualCX L) (toricBMask p₀) =
      maskOfFinset (toricTStar L) := by
    rw [hrootB, cxLayerZAction_sum, hZ_nonroot_sum]
  let U12 := cxLayerMatrix (toricPrimalCX L ++ toricDualCX L)
  rw [toricZHam_eq, cxLayerMatrix_conj_neg, cxLayerMatrix_conj_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀), parityCheckHam_eq]
  have hnonroot : ∑ p ∈ Finset.univ.erase p₀, U12 * pauliZPow (toricBMask p) * U12ᴴ =
      ∑ q ∈ toricTStar L, pauliZAt q := by
    refine Finset.sum_bij (fun p _ ↦ dualEdge p)
      (fun p hp ↦ dualEdge_mem_toricTStar hL
        (mt (dualDepth_eq_zero_iff hL p).mp (Finset.mem_erase.mp hp).1))
      (fun p₁ hp₁ p₂ hp₂ h ↦ dualEdge_injOn hL
        (mt (dualDepth_eq_zero_iff hL p₁).mp (Finset.mem_erase.mp hp₁).1)
        (mt (dualDepth_eq_zero_iff hL p₂).mp (Finset.mem_erase.mp hp₂).1) h)
      (fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := exists_dualEdge_eq hL hq
        exact ⟨p, Finset.mem_erase.mpr ⟨mt (dualDepth_eq_zero_iff hL p).mpr hp,
          Finset.mem_univ _⟩, rfl⟩)
      (fun p hp ↦ by
        have hne := mt (dualDepth_eq_zero_iff hL p).mp (Finset.mem_erase.mp hp).1
        rw [cxLayerMatrix_conj_pauliZPow, cxLayerZAction_append,
          toricPrimalCX_zAction_of_commute hL _ (fun u ↦ toric_stabilizers_commute u p),
          toricDualCX_zAction_nonroot hL hne, pauliZAt_eq_pauliZPow])
  have hr : U12 * pauliZPow (toricBMask p₀) * U12ᴴ =
      pauliZPow (maskOfFinset (toricTStar L)) := by
    rw [cxLayerMatrix_conj_pauliZPow, hZ_root]
  rw [hnonroot, hr, neg_add, add_comm, ← sub_eq_add_neg]

private theorem toricH3_conj_decoupled {L : ℕ} (hL : 2 ≤ L) :
    (hadamardLayerOfList (toricSX L).toList).matrix *
        ((-(∑ q ∈ toricSX L, pauliXAt q) - pauliXPow (maskOfFinset (toricSX L))) +
          parityCheckHam (toricTStar L)) *
        (hadamardLayerOfList (toricSX L).toList).matrixᴴ =
      parityCheckHam (toricSX L) + parityCheckHam (toricTStar L) := by
  rw [Matrix.mul_add, Matrix.add_mul, parityCheckHam_eq (toricSX L),
    parityCheckHam_eq (toricTStar L)]
  congr 1
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [pauliXAt_eq_pauliXPow, pauliZAt_eq_pauliZPow]
      refine hadamardLayerOfList_conj_pauliXPow (Finset.nodup_toList _) fun r hr ↦ ?_
      by_cases hrq : r = q
      · exact hrq ▸ Finset.mem_toList.mpr hq
      · rw [bool_single_eq_false hrq] at hr; cases hr
    · refine hadamardLayerOfList_conj_pauliXPow (Finset.nodup_toList _) fun r hr ↦ ?_
      rw [maskOfFinset_apply, decide_eq_true_eq] at hr
      exact Finset.mem_toList.mpr hr
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    have hdisj := (toricEdge_partition hL).1
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [pauliZAt_eq_pauliZPow]
      refine hadamardLayerOfList_conj_pauliZPow_of_disjoint fun r hr ↦
        bool_single_eq_false fun h ↦
          Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hr) (h ▸ hq)
    · refine hadamardLayerOfList_conj_pauliZPow_of_disjoint fun r hr ↦ ?_
      rw [maskOfFinset_apply, decide_eq_false]
      exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hr)

/-- **Theorem 1 (2D Toric Code, all `L ≥ 2`, `main.tex:66-68, 255-291`)**: `toricWCircuit L` is a
strict disjoint-qubit circuit of depth `≤ 54 * L + 1` and torus locality `toricDist ≤ 2` that
conjugates `toricHamiltonian L` to two decoupled `(L² - 1)`-qubit parity-check Hamiltonians
`parityCheckHam (toricSX L) + parityCheckHam (toricTStar L)` on disjoint supports `toricSX L`
and `toricTStar L`, leaving the two logical ancillas `toricAncilla1 L hL` and `toricAncilla2 L hL`
completely decoupled. -/
theorem toricWCircuit_conj_hamiltonian {L : ℕ} (hL : 2 ≤ L) :
    IsValidLayeredCircuit (toricWCircuit L) ∧
    (toricWCircuit L).depth ≤ 54 * L + 1 ∧
    IsLocalLayeredCircuit toricDist 2 (toricWCircuit L) ∧
    (toricWCircuit L).matrix * toricHamiltonian L * (toricWCircuit L).matrixᴴ =
      parityCheckHam (toricSX L) + parityCheckHam (toricTStar L) := by
  obtain ⟨hv1, hd1, hl1, hm1⟩ := toricPrimalCircuit_props hL
  obtain ⟨hv2, hd2, hl2, hm2⟩ := toricDualCircuit_props hL
  have hvH : IsValidLayeredCircuit [hadamardLayerOfList (toricSX L).toList] := by
    rw [isValidLayeredCircuit_iff]; intro layer hlayer
    rw [List.mem_singleton] at hlayer; subst hlayer
    exact isDisjointLayer_hadamardLayerOfList (Finset.nodup_toList _)
  have hlH : IsLocalLayeredCircuit toricDist 2 [hadamardLayerOfList (toricSX L).toList] :=
    isLocalLayeredCircuit_hadamardLayerOfList _
  refine ⟨(hv1.append hv2).append hvH, ?_, (hl1.append hl2).append hlH, ?_⟩
  · simp only [toricWCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_cons,
      LayeredCircuit.depth_nil]; omega
  let U12 := cxLayerMatrix (toricPrimalCX L ++ toricDualCX L)
  let H3 := (hadamardLayerOfList (toricSX L).toList).matrix
  have hMat : (toricWCircuit L).matrix = H3 * U12 := by
    rw [toricWCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_append,
      LayeredCircuit.matrix_cons, LayeredCircuit.matrix_nil, Matrix.one_mul, hm1, hm2,
      ← cxLayerMatrix_append]
  have hU12_H : U12 * toricHamiltonian L * U12ᴴ =
      (-(∑ q ∈ toricSX L, pauliXAt q) - pauliXPow (maskOfFinset (toricSX L))) +
        parityCheckHam (toricTStar L) := by
    rw [toricHamiltonian_eq, cxLayerMatrix_conj_add, toricU12_conj_xHam hL, toricU12_conj_zHam hL]
  calc (toricWCircuit L).matrix * toricHamiltonian L * (toricWCircuit L).matrixᴴ
      = (H3 * U12) * toricHamiltonian L * (U12ᴴ * H3ᴴ) := by rw [hMat, conjTranspose_mul]
    _ = H3 * (U12 * toricHamiltonian L * U12ᴴ) * H3ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = parityCheckHam (toricSX L) + parityCheckHam (toricTStar L) := by
        rw [hU12_H]; exact toricH3_conj_decoupled hL

end ToricDecouplingCircuits

end Papers.arxiv_2511_10839
