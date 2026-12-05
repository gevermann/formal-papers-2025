module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10758.Defs

/-!
# Cycle Automorphisms and Parity Invariant for `EL(n)`

This module provides multiplicative `(ℤ / nℤ)ˣ` symmetries, tour checking (`checkTourList`),
and the even-`n` odd-edge parity invariant for `EL(n)` in Samuel C. Gutekunst, *"Circulant TSP:
Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds"* (`arXiv:2506.10758v1`),
proved under standard Lean axioms.

## Main declarations

* `natListToRealVec`, `cycleDistNat`, `computeTourHist`, `checkTourList`, `unitLengthAction`:
  computational checkers exposed for `decide`.
* `unitLengthEquiv`, `unitLengthEquiv_apply`, `mem_elCycleGenerators_unit`,
  `mem_edgeLengthPolytope_unit`, `sum_unitLengthEquiv_ge_of_forall`: `(ℤ / nℤ)ˣ` automorphisms of
  Hamiltonian cycle generators and `EL(n)`.
* `even_sum_odd_lengths_of_mem_elCycleGenerators`: even count of odd-length edges for even `n`.
* `mem_elCycleGenerators_of_checkTourList`: soundness of explicit vertex-order tour lists.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_10758

section ComputationalSymmetry

/-- Real vector `Fin d → ℝ` obtained from a list `v` of edge-length counts. -/
def natListToRealVec (d : ℕ) (v : List ℕ) : Fin d → ℝ :=
  fun i ↦ (v.getD i.val 0 : ℝ)

/-- Circular edge distance between residues `u, v < n`. -/
def cycleDistNat (n u v : ℕ) : ℕ :=
  let d1 := (u + n - v) % n
  let d2 := (v + n - u) % n
  min d1 d2

/-- Edge-length histogram of a closed tour `pts : List ℕ` on `n` vertices. -/
def computeTourHist (n : ℕ) (pts : List ℕ) : List ℕ :=
  let m := pts.length
  let dists := (List.range m).map fun i ↦
    cycleDistNat n (pts.getD i 0) (pts.getD ((i + 1) % m) 0)
  (List.range (n / 2)).map fun k ↦ dists.count (k + 1)

/-- Certified check that `pts` is a valid Hamiltonian tour on `Fin n` with edge-length vector
`target`. -/
def checkTourList (n : ℕ) (pts target : List ℕ) : Bool :=
  pts.length == n && pts.all (· < n) && pts.Nodup &&
    target.length == n / 2 && computeTourHist n pts == target

/-- Unit multiplication action on edge lengths `Fin (n / 2)` for `k` coprime to `n`. -/
def unitLengthAction (n k : ℕ) (target : List ℕ) : List ℕ :=
  (List.range (n / 2)).map fun l ↦
    let entries := (List.range (n / 2)).filter fun i ↦
      cycleDistNat n 0 ((k * (i + 1)) % n) == l + 1
    (entries.map fun i ↦ target.getD i 0).foldl (· + ·) 0

end ComputationalSymmetry

end Papers.arxiv_2506_10758

public section

namespace Papers.arxiv_2506_10758

section SharedHelpers

/-- Definitional unfolding of `natListToRealVec`. -/
theorem natListToRealVec_def (d : ℕ) (v : List ℕ) :
    natListToRealVec d v = fun i ↦ (v.getD i.val 0 : ℝ) := by
  rfl

/-- Coordinate evaluation of `natListToRealVec`. -/
@[simp, grind =]
theorem natListToRealVec_apply (d : ℕ) (v : List ℕ) (i : Fin d) :
    natListToRealVec d v i = (v.getD i.val 0 : ℝ) := by
  rfl

private lemma fin_val_one' {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 :=
  Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)

private lemma getD_of_length_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

lemma cycleDistNat_eq {n : ℕ} (a b : Fin n) :
    cycleDistNat n a.val b.val = cycleDist n a b := by
  have h1 : (a - b).val = (a.val + n - b.val) % n := by
    rw [Fin.sub_def]
    rcases le_or_gt b.val a.val with h | h
    · have ha1 : a.val + n - b.val = n + (a.val - b.val) := by omega
      have ha2 : n - b.val + a.val = n + (a.val - b.val) := by omega
      calc (n - b.val + a.val) % n = (n + (a.val - b.val)) % n := by rw [ha2]
        _ = (a.val - b.val) % n := Nat.add_mod_left n _
        _ = (n + (a.val - b.val)) % n := (Nat.add_mod_left n _).symm
        _ = (a.val + n - b.val) % n := by rw [ha1]
    · have ha : n - b.val + a.val = a.val + n - b.val := by omega
      rw [ha]
  have h2 : (b - a).val = (b.val + n - a.val) % n := by
    rw [Fin.sub_def]
    rcases le_or_gt a.val b.val with h | h
    · have hb1 : b.val + n - a.val = n + (b.val - a.val) := by omega
      have hb2 : n - a.val + b.val = n + (b.val - a.val) := by omega
      calc (n - a.val + b.val) % n = (n + (b.val - a.val)) % n := by rw [hb2]
        _ = (b.val - a.val) % n := Nat.add_mod_left n _
        _ = (n + (b.val - a.val)) % n := (Nat.add_mod_left n _).symm
        _ = (b.val + n - a.val) % n := by rw [hb1]
    · have hb : n - a.val + b.val = b.val + n - a.val := by omega
      rw [hb]
  rw [cycleDist_def, cycleDistNat, h1, h2, Nat.min_comm]

private lemma fin_val_nsmul' {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n) :
    (k • x).val = (k * x.val) % n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod]; congr 1; ring

private lemma getVert_succ_mem_edges' {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {i : ℕ} (hi : i < w.length) :
    s(w.getVert i, w.getVert (i + 1)) ∈ w.edges := by
  induction w generalizing i with
  | nil => cases hi
  | cons _ _ ih =>
    cases i
    · simp
    · exact List.mem_cons_of_mem _ (ih (Nat.succ_lt_succ_iff.mp hi))

private lemma fin_add_two_ne' {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 + 1 ≠ i := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have := congrArg (· - i) h
    simpa [add_assoc, add_sub_cancel_left] using this
  have hv := congrArg Fin.val h2
  have h1 : (1 : Fin n).val = 1 := fin_val_one' (by omega)
  have h0 : (0 : Fin n).val = 0 := rfl
  rw [Fin.val_add, h1, h0, Nat.mod_eq_of_lt (show 2 < n by omega)] at hv
  omega

private lemma edges_cycleGraph_cycle_perm' (m : ℕ) :
    (cycleGraph.cycle m).edges.Perm (List.ofFn fun j : Fin (m + 3) ↦ s(j, j + 1)) := by
  have hnd1 : (cycleGraph.cycle m).edges.Nodup := cycleGraph.isCycle_cycle.edges_nodup
  have hnd2 : (List.ofFn fun j : Fin (m + 3) ↦ s(j, j + 1)).Nodup := by
    rw [List.nodup_ofFn]; intro i j hij; rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨rfl, h2⟩
    · exact h1
    · exact False.elim (fin_add_two_ne' (by omega) j h2)
  refine List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2 (Finset.eq_of_subset_of_card_le ?_ ?_)
  · intro e he; rw [List.mem_toFinset] at he ⊢
    have hedge := Walk.edges_subset_edgeSet (cycleGraph.cycle m) he
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeSet, cycleGraph_adj'] at hedge; rw [List.mem_ofFn]
      have hon : (1 : Fin (m + 3)).val = 1 := fin_val_one' (by omega)
      rcases hedge with huv | hvu
      · exact ⟨v, by rw [sub_eq_iff_eq_add'.mp (Fin.ext (huv.trans hon.symm)), Sym2.eq_swap]⟩
      · exact ⟨u, by rw [sub_eq_iff_eq_add'.mp (Fin.ext (hvu.trans hon.symm))]⟩
  · rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
      Walk.length_edges, cycleGraph.length_cycle, List.length_ofFn]

private def permCycleWalk' {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (⊤ : SimpleGraph (Fin n)).Walk (σ 0) (σ 0) :=
  let e : Fin (n - 3 + 3) ≃ Fin n := (finCongr (by omega)).trans σ
  let f : cycleGraph (n - 3 + 3) →g (⊤ : SimpleGraph (Fin n)) := ⟨e, fun h ↦ e.injective.ne h.ne⟩
  have h0 : f 0 = σ 0 := congrArg σ (Fin.ext (by simp))
  ((cycleGraph.cycle (n - 3)).map f).copy h0 h0

private lemma isHamiltonianCycle_permCycleWalk' {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) : (permCycleWalk' hn σ).IsHamiltonianCycle := by
  dsimp only [permCycleWalk']
  exact Walk.IsHamiltonianCycle.copy _ <|
    (Walk.IsHamiltonianCycle.cycleGraph_cycle (n - 3)).map
      ((finCongr (show n - 3 + 3 = n by omega)).trans σ).bijective

private lemma sym2_map_pair_apply' {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma edges_permCycleWalk_perm' {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (permCycleWalk' hn σ).edges.Perm (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))) := by
  have hm : n - 3 + 3 = n := by omega
  let e : Fin (n - 3 + 3) ≃ Fin n := (finCongr hm).trans σ
  have hp1 : (permCycleWalk' hn σ).edges = (cycleGraph.cycle (n - 3)).edges.map (Sym2.map e) := by
    dsimp [permCycleWalk', e]; rw [Walk.edges_copy, Walk.edges_map]; rfl
  rw [hp1]
  refine ((edges_cycleGraph_cycle_perm' (n - 3)).map (Sym2.map e)).trans ?_
  rw [List.map_ofFn]
  have hsucc (j : Fin (n - 3 + 3)) : finCongr hm (j + 1) = finCongr hm j + 1 := by
    ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_add]
    have h1 : (1 : Fin (n - 3 + 3)).val = 1 := fin_val_one' (by omega)
    have h2 : (1 : Fin n).val = 1 := fin_val_one' (by omega)
    rw [h1, h2]
    exact congrArg ((j.val + 1) % ·) hm
  have hfn : ((Sym2.map e) ∘ fun j : Fin (n - 3 + 3) ↦ s(j, j + 1)) =
      fun j ↦ s(σ (finCongr hm j), σ (finCongr hm j + 1)) := by
    funext j; simp only [Function.comp_apply, sym2_map_pair_apply', e, Equiv.trans_apply, hsucc]
  rw [hfn]
  have hnd2 : (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))).Nodup := by
    rw [List.nodup_ofFn]; intro i j hij; rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact σ.injective h1
    · exact False.elim (fin_add_two_ne' hn j (σ.injective h1 ▸ σ.injective h2))
  have hnd1 : (List.ofFn fun j : Fin (n - 3 + 3) ↦
      s(σ (finCongr hm j), σ (finCongr hm j + 1))).Nodup := by
    rw [List.nodup_ofFn]; intro i j hij
    exact (finCongr hm).injective (List.nodup_ofFn.mp hnd2 hij)
  refine List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2 ?_
  ext x; simp only [List.mem_toFinset, List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨finCongr hm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨(finCongr hm).symm i, by
    have heq : finCongr hm ((finCongr hm).symm i) = i := Equiv.apply_symm_apply _ i
    have hgoal : s(σ ((finCongr hm) ((finCongr hm).symm i)),
        σ ((finCongr hm) ((finCongr hm).symm i) + 1)) = s(σ i, σ (i + 1)) := by
      rw [heq]
    exact hgoal ▸ hi⟩⟩

/-- Existence of a bijective vertex sequence for a Hamiltonian cycle `p` matching
`edgeLengthVec`. -/
theorem exists_seq_of_isHamiltonianCycle {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {u : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk u u} (hp : p.IsHamiltonianCycle) :
    ∃ v : Fin n → Fin n, Function.Injective v ∧
      ∀ k : Fin (n / 2), p.edgeLengthVec k =
        (Finset.univ.filter fun i : Fin n ↦ cycleDist n (v i) (v (i + 1)) = k.val + 1).card := by
  have hlen : p.length = n := by simpa [Fintype.card_fin] using hp.length_eq
  let g : Fin n → Fin n := fun i ↦ p.getVert i.val
  have hginj : Function.Injective g := fun i j hij ↦ Fin.ext <|
    hp.isCycle.getVert_injOn' (by rw [hlen]; exact Nat.le_sub_one_of_lt i.isLt)
      (by rw [hlen]; exact Nat.le_sub_one_of_lt j.isLt) hij
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hnd1 : p.edges.Nodup := hp.isCycle.edges_nodup
  have hnd2 : (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))).Nodup :=
    (edges_permCycleWalk_perm' hn σ).nodup_iff.mp
      (isHamiltonianCycle_permCycleWalk' hn σ).isCycle.edges_nodup
  have hperm : p.edges.Perm (List.ofFn fun i : Fin n ↦ s(σ i, σ (i + 1))) := by
    refine List.perm_of_nodup_nodup_toFinset_eq hnd1 hnd2
      (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he; rw [List.mem_toFinset, List.mem_ofFn] at he; rw [List.mem_toFinset]
      obtain ⟨i, rfl⟩ := he
      change s(p.getVert i.val, p.getVert (i + 1).val) ∈ p.edges
      have h1 : (1 : Fin n).val = 1 := fin_val_one' (by omega)
      by_cases hi : i.val + 1 < n
      · rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]
        exact getVert_succ_mem_edges' p (by omega)
      · have hi_eq : i.val = p.length - 1 := by have := i.isLt; omega
        rw [Fin.val_add, h1, show i.val + 1 = n by have := i.isLt; omega,
          Nat.mod_self, Walk.getVert_zero, hi_eq]
        have hlast : p.getVert (p.length - 1 + 1) = u := by
          rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length]
        simpa [hlast] using getVert_succ_mem_edges' p (i := p.length - 1) (by omega)
    · rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2,
        Walk.length_edges, hlen, List.length_ofFn]
  refine ⟨σ, σ.injective, fun k ↦ ?_⟩
  rw [Walk.edgeLengthVec_apply, Walk.edgeLengthCount_def, (hperm.filter _).length_eq,
    List.ofFn_eq_map, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp [cycleEdgeLength_mk]

end SharedHelpers

section UnitSymmetry

private noncomputable def mulUnitFin {n : ℕ} [NeZero n] (k : ℕ) (hk : Nat.Coprime k n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x : Fin n ↦ k • x) <|
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
      have hval := congrArg Fin.val hxy
      rw [fin_val_nsmul', fin_val_nsmul'] at hval
      exact Fin.ext <| by
        have hm := Nat.ModEq.cancel_left_of_coprime hk.symm hval
        rwa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hm)

private lemma mulUnitFin_apply {n : ℕ} [NeZero n] (k : ℕ) (hk : Nat.Coprime k n) (x : Fin n) :
    mulUnitFin k hk x = k • x := rfl

private lemma cycleDist_mulUnitFin {n : ℕ} [NeZero n] (k : ℕ) (a b : Fin n) :
    cycleDist n (k • a) (k • b) = cycleDist n 0 (k • (a - b)) := by
  rw [cycleDist_def, cycleDist_def, sub_zero, zero_sub]
  have h1 : k • a - k • b = k • (a - b) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : (k + 1) • a - (k + 1) • b = (k • a - k • b) + (a - b) := by
        rw [succ_nsmul, succ_nsmul]; abel
      rw [hk1, ih, succ_nsmul]
  have h2 : k • b - k • a = -(k • (a - b)) := by rw [← h1]; abel
  rw [h1, h2, Nat.min_comm]

/-- Permutation on edge lengths `Fin (n / 2)` induced by multiplying vertices by `k` mod `n`
(`Nat.Coprime k n`). -/
noncomputable def unitLengthEquiv (n k : ℕ) (hk : Nat.Coprime k n) : Equiv.Perm (Fin (n / 2)) :=
  if hn : 2 ≤ n then
    let _ : NeZero n := ⟨by omega⟩
    let f : Fin (n / 2) → Fin (n / 2) := fun i ↦
      ⟨cycleDist n 0 (k • ⟨i.val + 1, by omega⟩) - 1, by
        have hle := cycleDist_le_half (0 : Fin n) (k • ⟨i.val + 1, by omega⟩)
        omega⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have hn_half : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hm_lt : ∀ m : Fin (n / 2), m.val + 1 < n := fun m ↦ by
        have hm := m.isLt; omega
      have hne0 (m : Fin (n / 2)) : k • (⟨m.val + 1, hm_lt m⟩ : Fin n) ≠ 0 := by
        intro h0
        have heq := (mulUnitFin k hk).injective (by
          change mulUnitFin k hk ⟨m.val + 1, hm_lt m⟩ = mulUnitFin k hk 0
          simpa [mulUnitFin_apply] using h0)
        have hv := congrArg Fin.val heq
        have hmv : (⟨m.val + 1, hm_lt m⟩ : Fin n).val = m.val + 1 := rfl
        have h0v : (0 : Fin n).val = 0 := rfl
        rw [hmv, h0v] at hv; exact Nat.succ_ne_zero m.val hv
      have hpos (m : Fin (n / 2)) : 0 < cycleDist n 0 (k • ⟨m.val + 1, hm_lt m⟩) :=
        Nat.pos_of_ne_zero fun h0 ↦ hne0 m (cycleDist_eq_zero_iff.mp h0).symm
      have hv := congrArg Fin.val hij; dsimp [f] at hv
      have hcd : cycleDist n 0 (k • ⟨i.val + 1, hm_lt i⟩) =
          cycleDist n 0 (k • ⟨j.val + 1, hm_lt j⟩) := by
        have hi := hpos i; have hj := hpos j; omega
      have h0d : ∀ u v : Fin n, cycleDist n 0 u = cycleDist n 0 v → u = v ∨ u = -v := by
        intro u v huv
        rw [cycleDist_def, cycleDist_def, sub_zero, zero_sub, sub_zero, zero_sub] at huv
        rcases min_cases u.val (-u).val with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;>
          rcases min_cases v.val (-v).val with ⟨hv1, _⟩ | ⟨hv1, _⟩ <;>
          rw [hu1, hv1] at huv
        · exact Or.inl (Fin.ext huv)
        · exact Or.inr (Fin.ext huv)
        · exact Or.inr (neg_eq_iff_eq_neg.mp (Fin.ext huv))
        · exact Or.inl (neg_injective (Fin.ext huv))
      rcases h0d _ _ hcd with heq | hneg
      · have hinj := (mulUnitFin k hk).injective (by simpa [mulUnitFin_apply] using heq)
        have hvv := congrArg Fin.val hinj; exact Fin.ext (by dsimp at hvv; omega)
      · have hneg' : mulUnitFin k hk ⟨i.val + 1, hm_lt i⟩ =
            mulUnitFin k hk (-⟨j.val + 1, hm_lt j⟩) := by
          simp only [mulUnitFin_apply, smul_neg]; exact hneg
        have hinj := (mulUnitFin k hk).injective hneg'
        have hv2 := congrArg Fin.val hinj
        have hnz : (⟨j.val + 1, hm_lt j⟩ : Fin n) ≠ 0 := fun h0 ↦ by
          have := congrArg Fin.val h0; simp at this
        have hneg_val : (-⟨j.val + 1, hm_lt j⟩ : Fin n).val = n - (j.val + 1) := by
          rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h hnz]
        rw [hneg_val] at hv2
        dsimp at hv2
        have hi_lt : i.val < n / 2 := i.isLt
        have hj_lt : j.val < n / 2 := j.isLt
        have hi2 : 2 * (i.val + 1) ≤ n := by linarith [Nat.succ_le_of_lt hi_lt]
        have hj2 : 2 * (j.val + 1) ≤ n := by linarith [Nat.succ_le_of_lt hj_lt]
        omega
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  else
    Equiv.refl _

theorem unitLengthEquiv_apply {n k : ℕ} (hn : 2 ≤ n) (hk : Nat.Coprime k n) (i : Fin (n / 2)) :
    let _ : NeZero n := ⟨by omega⟩
    (unitLengthEquiv n k hk i).val + 1 = cycleDist n 0 (k • ⟨i.val + 1, by omega⟩) := by
  let _ : NeZero n := ⟨by omega⟩
  have hne0 : k • (⟨i.val + 1, by omega⟩ : Fin n) ≠ 0 := by
    intro h0
    have heq := (mulUnitFin k hk).injective (by
      change mulUnitFin k hk ⟨i.val + 1, by omega⟩ = mulUnitFin k hk 0
      simpa [mulUnitFin_apply] using h0)
    have hv := congrArg Fin.val heq; simp at hv
  have hpos : 0 < cycleDist n 0 (k • ⟨i.val + 1, by omega⟩) :=
    Nat.pos_of_ne_zero fun h0 ↦ hne0 (cycleDist_eq_zero_iff.mp h0).symm
  have hval : (unitLengthEquiv n k hk i).val =
      cycleDist n 0 (k • ⟨i.val + 1, by omega⟩) - 1 := by
    simp [unitLengthEquiv, hn]
  rw [hval]
  exact Nat.sub_add_cancel hpos

/-- Action of a unit `k` coprime to `n` preserves `elCycleGenerators n` by permuting edge-length
coordinates via `(unitLengthEquiv n k hk).symm`. -/
theorem mem_elCycleGenerators_unit {n k : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    {x : Fin (n / 2) → ℝ} (hx : x ∈ elCycleGenerators n) :
    (fun i ↦ x ((unitLengthEquiv n k hk).symm i)) ∈ elCycleGenerators n := by
  let _ : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  rw [mem_elCycleGenerators_iff] at hx
  obtain ⟨u, p, hp, rfl⟩ := hx
  obtain ⟨v, hv_inj, hpv⟩ := exists_seq_of_isHamiltonianCycle hn hp
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv_inj)
  let σ' : Equiv.Perm (Fin n) := σ.trans (mulUnitFin k hk)
  let q : (⊤ : SimpleGraph (Fin n)).Walk (σ' 0) (σ' 0) := permCycleWalk' hn σ'
  have hq_ham : q.IsHamiltonianCycle := isHamiltonianCycle_permCycleWalk' hn σ'
  refine mem_elCycleGenerators_iff.mpr ⟨σ' 0, q, hq_ham, ?_⟩
  ext m
  have hcd_eq : ∀ a b : Fin n, a ≠ b →
      cycleDist n (k • a) (k • b) =
        (unitLengthEquiv n k hk ⟨cycleDist n a b - 1, by
          have := cycleDist_le_half a b; omega⟩).val + 1 := by
    intro a b hab
    have hpos : 0 < cycleDist n a b := Nat.pos_of_ne_zero fun h0 ↦ hab (cycleDist_eq_zero_iff.mp h0)
    have hle : cycleDist n a b ≤ n / 2 := cycleDist_le_half a b
    let dIdx : Fin (n / 2) := ⟨cycleDist n a b - 1, by omega⟩
    have heq := unitLengthEquiv_apply hn2 hk dIdx
    have hd_val : dIdx.val + 1 = cycleDist n a b := Nat.sub_add_cancel hpos
    have hmin_eq : min (b - a).val (a - b).val = cycleDist n a b := (cycleDist_def n a b).symm
    have hv : (⟨dIdx.val + 1, by omega⟩ : Fin n) = a - b ∨
        (⟨dIdx.val + 1, by omega⟩ : Fin n) = b - a := by
      rcases min_cases (b - a).val (a - b).val with ⟨hm, _⟩ | ⟨hm, _⟩
      · right; exact Fin.ext (by dsimp; rw [hd_val, ← hmin_eq, hm])
      · left; exact Fin.ext (by dsimp; rw [hd_val, ← hmin_eq, hm])
    have hcd_mul : cycleDist n (k • a) (k • b) =
        cycleDist n 0 (k • ⟨dIdx.val + 1, by omega⟩) := by
      rw [cycleDist_mulUnitFin k a b]
      rcases hv with heq1 | heq2
      · rw [heq1]
      · rw [heq2, show b - a = -(a - b) by abel, smul_neg, cycleDist_def, sub_zero, zero_sub,
          cycleDist_def, sub_zero, zero_sub, neg_neg, Nat.min_comm]
    rw [hcd_mul, ← heq]
  have hq_count : q.edgeLengthVec m =
      (Finset.univ.filter fun i : Fin n ↦
        cycleDist n (k • σ i) (k • σ (i + 1)) = m.val + 1).card := by
    rw [Walk.edgeLengthVec_apply, Walk.edgeLengthCount_def,
      ((edges_permCycleWalk_perm' hn σ').filter _).length_eq, List.ofFn_eq_map, List.filter_map,
      List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext i; simp [σ', mulUnitFin_apply, cycleEdgeLength_mk]
  have hp_count : p.edgeLengthVec ((unitLengthEquiv n k hk).symm m) =
      (Finset.univ.filter fun i : Fin n ↦
        cycleDist n (σ i) (σ (i + 1)) = ((unitLengthEquiv n k hk).symm m).val + 1).card :=
    hpv ((unitLengthEquiv n k hk).symm m)
  change ((p.edgeLengthVec ((unitLengthEquiv n k hk).symm m) : ℕ) : ℝ) = (q.edgeLengthVec m : ℝ)
  rw [hq_count, hp_count]; congr 2; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : σ i ≠ σ (i + 1) := by
    intro heq
    have hinj := σ.injective heq
    have hv1 := congrArg Fin.val hinj
    have h1 : (1 : Fin n).val = 1 := fin_val_one' (by omega)
    by_cases hi : i.val + 1 < n
    · rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi] at hv1; omega
    · rw [Fin.val_add, h1, show i.val + 1 = n by have := i.isLt; omega, Nat.mod_self] at hv1
      omega
  rw [hcd_eq (σ i) (σ (i + 1)) hne]
  have hpos : 0 < cycleDist n (σ i) (σ (i + 1)) :=
    Nat.pos_of_ne_zero fun h0 ↦ hne (cycleDist_eq_zero_iff.mp h0)
  have hle : cycleDist n (σ i) (σ (i + 1)) ≤ n / 2 := cycleDist_le_half _ _
  constructor
  · intro h
    have hfin : (⟨cycleDist n (σ i) (σ (i + 1)) - 1, by omega⟩ : Fin (n / 2)) =
        (unitLengthEquiv n k hk).symm m := Fin.ext (by dsimp; omega)
    rw [hfin, Equiv.apply_symm_apply]
  · intro h
    have hfin : unitLengthEquiv n k hk ⟨cycleDist n (σ i) (σ (i + 1)) - 1, by omega⟩ = m :=
      Fin.ext (by omega)
    have hsym := (Equiv.eq_symm_apply _).mpr hfin
    have hval := congrArg Fin.val hsym
    dsimp at hval; omega

/-- A unit `k` coprime to `n` preserves `edgeLengthPolytope n`. -/
theorem mem_edgeLengthPolytope_unit {n k : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    {x : Fin (n / 2) → ℝ} (hx : x ∈ edgeLengthPolytope n) :
    (fun i ↦ x ((unitLengthEquiv n k hk).symm i)) ∈ edgeLengthPolytope n := by
  let L : (Fin (n / 2) → ℝ) →ₗ[ℝ] (Fin (n / 2) → ℝ) :=
    { toFun := fun y i ↦ y ((unitLengthEquiv n k hk).symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have himg : L '' elCycleGenerators n ⊆ elCycleGenerators n := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_elCycleGenerators_unit hn hk hy
  rw [edgeLengthPolytope_eq_convexHull] at hx ⊢
  have hmem : L x ∈ L '' convexHull ℝ (elCycleGenerators n) := ⟨x, hx, rfl⟩
  rw [L.image_convexHull (elCycleGenerators n)] at hmem
  exact convexHull_mono himg hmem

/-- Computational check that `unitLengthAction n k` matches `(unitLengthEquiv n k hk).symm`
coordinate action on `natListToRealVec`. -/
theorem natListToRealVec_unitLengthAction {n k : ℕ} (hn : 2 ≤ n) (hk : Nat.Coprime k n)
    (v : List ℕ) :
    natListToRealVec (n / 2) (unitLengthAction n k v) =
      fun i ↦ natListToRealVec (n / 2) v ((unitLengthEquiv n k hk).symm i) := by
  let _ : NeZero n := ⟨by omega⟩
  ext l
  simp only [natListToRealVec, unitLengthAction]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l.isLt, Option.map_some,
    Option.getD_some]
  let j := (unitLengthEquiv n k hk).symm l
  have hfilter : (List.range (n / 2)).filter (fun i ↦
      cycleDistNat n 0 ((k * (i + 1)) % n) == l.val + 1) = [j.val] := by
    have hmem : ∀ i ∈ List.range (n / 2),
        (cycleDistNat n 0 ((k * (i + 1)) % n) == l.val + 1) = true ↔ i = j.val := by
      intro i hi
      rw [List.mem_range] at hi
      have hcd : cycleDistNat n 0 ((k * (i + 1)) % n) =
          cycleDist n 0 (k • (⟨i + 1, by omega⟩ : Fin n)) := by
        rw [← cycleDistNat_eq, fin_val_nsmul']
        simp
      rw [beq_iff_eq, hcd, ← unitLengthEquiv_apply hn hk ⟨i, hi⟩]
      constructor
      · intro h
        have heq : unitLengthEquiv n k hk ⟨i, hi⟩ = l := Fin.ext (by omega)
        have hsym := (Equiv.eq_symm_apply _).mpr heq
        exact congrArg Fin.val hsym
      · intro hij
        have h1 : (⟨i, hi⟩ : Fin (n / 2)) = j := Fin.ext hij
        rw [h1, Equiv.apply_symm_apply]
    have hnd : ((List.range (n / 2)).filter fun i ↦
        cycleDistNat n 0 ((k * (i + 1)) % n) == l.val + 1).Nodup :=
      List.nodup_range.filter _
    have hperm : ((List.range (n / 2)).filter fun i ↦
        cycleDistNat n 0 ((k * (i + 1)) % n) == l.val + 1).Perm [j.val] := by
      refine List.perm_of_nodup_nodup_toFinset_eq hnd (List.nodup_singleton _) ?_
      ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.mem_singleton]
      exact ⟨fun ⟨hx, hok⟩ ↦ (hmem x (List.mem_range.mpr hx)).mp hok,
        fun hx ↦ hx ▸ ⟨j.isLt, (hmem j.val (List.mem_range.mpr j.isLt)).mpr rfl⟩⟩
    exact List.Perm.eq_singleton hperm
  rw [hfilter]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add,
    Nat.cast_inj]
  rfl

/-- Transport a linear inequality `b ≤ ∑ i, w i * x i` on `edgeLengthPolytope n` along a unit `k`
coprime to `n`. -/
theorem sum_unitLengthEquiv_ge_of_forall {n k : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n)
    (w : Fin (n / 2) → ℝ) (b : ℝ)
    (hw : ∀ x ∈ edgeLengthPolytope n, b ≤ ∑ i : Fin (n / 2), w i * x i) :
    ∀ x ∈ edgeLengthPolytope n, b ≤ ∑ i : Fin (n / 2), w (unitLengthEquiv n k hk i) * x i := by
  intro x hx
  let y : Fin (n / 2) → ℝ := fun i ↦ x ((unitLengthEquiv n k hk).symm i)
  have hy_mem : y ∈ edgeLengthPolytope n := mem_edgeLengthPolytope_unit hn hk hx
  have hby := hw y hy_mem
  have hsum : ∑ i : Fin (n / 2), w i * y i =
      ∑ i : Fin (n / 2), w (unitLengthEquiv n k hk i) * x i := by
    rw [← Equiv.sum_comp (unitLengthEquiv n k hk)
      (fun i ↦ w i * x ((unitLengthEquiv n k hk).symm i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.symm_apply_apply]
  linarith

end UnitSymmetry

section Parity

/-- On an even number of vertices `n`, any Hamiltonian cycle uses an even number of odd-length
edges (since odd-length edges toggle vertex parity `Fin.val % 2`). -/
theorem even_sum_odd_lengths_of_mem_elCycleGenerators {n : ℕ} (hn_even : Even n)
    {x : Fin (n / 2) → ℝ} (hx : x ∈ elCycleGenerators n) :
    ∃ m : ℕ, (∑ i : Fin (n / 2) with (i.val + 1) % 2 = 1, x i) = 2 * (m : ℝ) := by
  rw [mem_elCycleGenerators_iff] at hx
  obtain ⟨u, p, hp, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := hn_even
  have hodd_step : ∀ {a b : Fin (k + k)}, (⊤ : SimpleGraph (Fin (k + k))).Adj a b →
      ((a.val % 2 ≠ b.val % 2) ↔ cycleDist (k + k) a b % 2 = 1) := by
    intro a b hab
    have hle : (a - b).val + (b - a).val = k + k := by
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_le.mpr hlt.le]; omega
      · rw [Fin.coe_sub_iff_le.mpr hgt.le, Fin.coe_sub_iff_lt.mpr hgt]; omega
    have heq_par : (b - a).val % 2 = (a - b).val % 2 := by omega
    have hcd_par : cycleDist (k + k) a b % 2 = (b - a).val % 2 := by
      rw [cycleDist_def]
      rcases min_cases (b - a).val (a - b).val with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]
      · rw [hm]; exact heq_par.symm
    have hdiff_par : (b - a).val % 2 = 1 ↔ a.val % 2 ≠ b.val % 2 := by
      rcases le_or_gt a.val b.val with hle_ab | hgt_ab
      · rw [Fin.coe_sub_iff_le.mpr (show a ≤ b from hle_ab)]; omega
      · rw [Fin.coe_sub_iff_lt.mpr (show b < a from hgt_ab)]; omega
    rw [hcd_par, hdiff_par]
  have hwalk_even : ∀ {w₁ w₂ : Fin (k + k)} (q : (⊤ : SimpleGraph (Fin (k + k))).Walk w₁ w₂),
      Even ((q.edges.filter fun e ↦ cycleEdgeLength (k + k) e % 2 == 1).length +
        if w₁.val % 2 ≠ w₂.val % 2 then 1 else 0) := by
    intro w₁ w₂ q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      rw [Walk.edges_cons, List.filter_cons, cycleEdgeLength_mk]
      have hs := (hodd_step hab).symm
      by_cases hcd : (cycleDist (k + k) a b % 2 == 1) = true
      · have hcd1 : cycleDist (k + k) a b % 2 = 1 := beq_iff_eq.mp hcd
        have hne_ab : a.val % 2 ≠ b.val % 2 := hs.mp hcd1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcd h, List.length_cons]
        have ha : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
        have hb : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
        have hc : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
        have hsum_par : (if a.val % 2 ≠ c.val % 2 then 1 else 0) % 2 =
            (1 + if b.val % 2 ≠ c.val % 2 then 1 else 0) % 2 := by
          rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
            simp [ha, hb, hc] at hne_ab ⊢
        rw [Nat.even_iff] at ih ⊢
        omega
      · have hcd1 : cycleDist (k + k) a b % 2 ≠ 1 := fun h ↦ hcd (beq_iff_eq.mpr h)
        have heq_ab : a.val % 2 = b.val % 2 := by
          by_contra hne; exact hcd1 (hs.mpr hne)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcd]
        simpa [heq_ab] using ih
  have hgen : ∀ {w₁ w₂ : Fin (k + k)} (q : (⊤ : SimpleGraph (Fin (k + k))).Walk w₁ w₂),
      (∑ i : Fin ((k + k) / 2) with (i.val + 1) % 2 = 1, q.edgeLengthVec i) =
      (q.edges.filter fun e ↦ cycleEdgeLength (k + k) e % 2 == 1).length := by
    intro w₁ w₂ q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      simp_rw [Walk.edgeLengthVec_apply, Walk.edgeLengthCount_cons, Finset.sum_add_distrib]
      have hterm : (∑ i : Fin ((k + k) / 2) with (i.val + 1) % 2 = 1,
          if cycleDist (k + k) a b = i.val + 1 then 1 else 0) +
          (∑ i : Fin ((k + k) / 2) with (i.val + 1) % 2 = 1, q.edgeLengthVec i) =
          (List.filter (fun e ↦ cycleEdgeLength (k + k) e % 2 == 1)
            (Walk.cons hab q).edges).length := by
        rw [ih, Walk.edges_cons, List.filter_cons, cycleEdgeLength_mk]
        have hpos : 1 ≤ cycleDist (k + k) a b :=
          Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero fun hz ↦ hab.ne (cycleDist_eq_zero_iff.mp hz))
        have hle : cycleDist (k + k) a b ≤ (k + k) / 2 := cycleDist_le_half a b
        let j : Fin ((k + k) / 2) := ⟨cycleDist (k + k) a b - 1, by omega⟩
        have hj_val : j.val + 1 = cycleDist (k + k) a b := by dsimp [j]; omega
        by_cases hodd : (cycleDist (k + k) a b % 2 == 1) = true
        · have hodd1 : cycleDist (k + k) a b % 2 = 1 := beq_iff_eq.mp hodd
          have hsum1 : (∑ i : Fin ((k + k) / 2) with (i.val + 1) % 2 = 1,
              if cycleDist (k + k) a b = i.val + 1 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single j]
            · simp [hj_val]
            · intro i _ hij; simp [show cycleDist (k + k) a b ≠ i.val + 1 from fun h ↦
                hij (Fin.ext (by dsimp [j]; omega))]
            · intro hm; exfalso; apply hm; simp [Finset.mem_filter, hj_val, hodd1]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h, List.length_cons, hsum1]; omega
        · have hodd1 : cycleDist (k + k) a b % 2 ≠ 1 := fun h ↦ hodd (beq_iff_eq.mpr h)
          have hsum0 : (∑ i : Fin ((k + k) / 2) with (i.val + 1) % 2 = 1,
              if cycleDist (k + k) a b = i.val + 1 then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [Finset.mem_filter] at hi
              simp [show cycleDist (k + k) a b ≠ i.val + 1 from fun h ↦ hodd1 (h ▸ hi.2)]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, hsum0, zero_add]
      simpa [Walk.edgeLengthVec_apply] using hterm
  have hev := hwalk_even p
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hev
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hev
  refine ⟨m, ?_⟩
  rw [← Nat.cast_sum, hgen p, hm]
  push_cast; rfl

end Parity

section TourCertification

/-- Soundness of `checkTourList`: if `checkTourList n pts target = true` and `3 ≤ n`, then the
real vector `natListToRealVec (n / 2) target` belongs to `elCycleGenerators n`. -/
theorem mem_elCycleGenerators_of_checkTourList {n : ℕ} (hn : 3 ≤ n) (pts target : List ℕ)
    (hchk : checkTourList n pts target = true) :
    natListToRealVec (n / 2) target ∈ elCycleGenerators n := by
  let _ : NeZero n := ⟨by omega⟩
  simp only [checkTourList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hlen, hlt⟩, hnd⟩, _⟩, hhist⟩
  let v : Fin n → Fin n := fun i ↦ ⟨pts[i.val]'(hlen ▸ i.isLt), hlt _ (List.getElem_mem _)⟩
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; dsimp [v] at hval
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hidx := hinj (a₁ := ⟨i.val, hlen ▸ i.isLt⟩) (a₂ := ⟨j.val, hlen ▸ j.isLt⟩) hval
    exact Fin.ext (by simpa using congrArg Fin.val hidx)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv_inj)
  refine mem_elCycleGenerators_iff.mpr
    ⟨σ 0, permCycleWalk' hn σ, isHamiltonianCycle_permCycleWalk' hn σ, ?_⟩
  ext k
  have hperm := edges_permCycleWalk_perm' hn σ
  rw [Walk.edgeLengthVec_apply, Walk.edgeLengthCount_def, (hperm.filter _).length_eq,
    List.ofFn_eq_map, List.filter_map, List.length_map]
  have htarget_k : target.getD k.val 0 = (computeTourHist n pts).getD k.val 0 := by rw [hhist]
  dsimp [natListToRealVec]
  rw [htarget_k]
  simp only [computeTourHist]
  let dists := (List.range pts.length).map fun i ↦
    cycleDistNat n (pts.getD i 0) (pts.getD ((i + 1) % pts.length) 0)
  have hkr : k.val < ((List.range (n / 2)).map fun k ↦ dists.count (k + 1)).length := by
    simp [k.isLt]
  rw [getD_of_length_eq _ hkr, List.getElem_map, List.getElem_range]
  congr 1
  have hlist_eq :
      ((List.finRange n).map fun i : Fin n ↦ cycleEdgeLength n s(σ i, σ (i + 1))) = dists := by
    dsimp [dists]
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hin : i < n := by simpa using hi1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, cycleEdgeLength_mk]
    have hpi : pts.getD i 0 = (v ⟨i, hin⟩).val := getD_of_length_eq _ (hlen ▸ hin) 0
    have hpi1 : pts.getD ((i + 1) % pts.length) 0 = (v (⟨i, hin⟩ + 1)).val := by
      have hmod : (i + 1) % pts.length < pts.length := Nat.mod_lt _ (by omega)
      rw [getD_of_length_eq _ hmod]
      have h1 : (1 : Fin n).val = 1 := fin_val_one' (by omega)
      have hadd : (⟨i, hin⟩ + (1 : Fin n)).val = (i + 1) % n := by rw [Fin.val_add, h1]
      simp [v, hadd, hlen]
    rw [hpi, hpi1, cycleDistNat_eq]
    rfl
  rw [List.count_eq_length_filter, ← hlist_eq, List.filter_map, List.length_map]
  rfl

end TourCertification

end Papers.arxiv_2506_10758
