module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.GrayCode

import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Depth Circuit Primitives: Parallel Combination, Fanout Trees, `GL_t(𝔽_d)`, and Singer Cycles

Reusable structural primitives for Section 3.4 (`LowDepthDiag.lean`) of `arXiv:2504.12710`:
1. Layer-wise parallel combination of wire-disjoint circuits (`zipDisjointCircuits`,
   `parallelCombine`) preserving unitary evaluation while taking `max` depth and summing size.
2. Binary `SUM_d` fanout tree (`fanoutTree`) copying a source wire onto `k` fresh zero wires in
   depth `≤ Nat.clog 2 (k + 1)` and exact size `k`.
3. Elementary `GL_t(𝔽_d)` circuit synthesis (`exists_gl_circuit`) implementing any invertible
   `t × t` matrix over `ZMod d` in depth and size `≤ 7 * t^2` (independent of `d`).
4. Singer-cycle partition of `projReps d t` (`exists_projReps_singer_partition`) via
   `GaloisField d t` into `⌈|projReps d t| / s⌉` linearly independent blocks of size `≤ s`.
-/

public section

namespace Papers.arxiv_2504_12710

open scoped Matrix
open Matrix

/-! ### 1. Wire support and parallel composition of disjoint circuits -/

/-- A circuit `C` has wire support contained in `S` if every gate in `C` acts only on `S`. -/
def SupportIn {d N : ℕ} [NeZero d] (S : Finset (Fin N)) (C : QuditCircuit d N) : Prop :=
  ∀ L ∈ C, ∀ g ∈ L.gates, g.support ⊆ S

theorem supportIn_iff {d N : ℕ} [NeZero d] {S : Finset (Fin N)} {C : QuditCircuit d N} :
    SupportIn S C ↔ ∀ L ∈ C, ∀ g ∈ L.gates, g.support ⊆ S := Iff.rfl

theorem supportIn_of_allGates {d N : ℕ} [NeZero d] {S : Finset (Fin N)} {C : QuditCircuit d N}
    (h : QuditCircuit.AllGates (fun g ↦ g.support ⊆ S) C) : SupportIn S C :=
  (QuditCircuit.allGates_iff _ _).mp h

theorem supportIn_nil {d N : ℕ} [NeZero d] (S : Finset (Fin N)) :
    SupportIn S ([] : QuditCircuit d N) := fun _ hL ↦ by simp at hL

theorem supportIn_ofGate {d N : ℕ} [NeZero d] {S : Finset (Fin N)} {g : QuditGate d N}
    (h : g.support ⊆ S) : SupportIn S (QuditCircuit.ofGate g) := by
  intro L hL g' hg'
  rw [QuditCircuit.ofGate_eq, List.mem_singleton] at hL
  subst hL
  rw [QuditLayer.gates_singleton, List.mem_singleton] at hg'
  subst hg'
  exact h

theorem supportIn_append {d N : ℕ} [NeZero d] {S : Finset (Fin N)} {C₁ C₂ : QuditCircuit d N}
    (h₁ : SupportIn S C₁) (h₂ : SupportIn S C₂) : SupportIn S (C₁ ++ C₂) := by
  intro L hL g hg
  rcases List.mem_append.mp hL with h | h
  · exact h₁ L h g hg
  · exact h₂ L h g hg

theorem supportIn_mono {d N : ℕ} [NeZero d] {S₁ S₂ : Finset (Fin N)} {C : QuditCircuit d N}
    (hsub : S₁ ⊆ S₂) (h : SupportIn S₁ C) : SupportIn S₂ C :=
  fun L hL g hg ↦ Finset.Subset.trans (h L hL g hg) hsub

/-- Merge two layers whose gates have pairwise disjoint wire supports. -/
def mergeLayers {d N : ℕ} [NeZero d] (L₁ L₂ : QuditLayer d N)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) : QuditLayer d N :=
  ⟨L₁.gates ++ L₂.gates, List.pairwise_append.mpr ⟨L₁.disjoint, L₂.disjoint, hdisj⟩⟩

private theorem eval_layer_comm_of_disjoint {d N : ℕ} [NeZero d] (L₁ L₂ : QuditLayer d N)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) :
    L₁.eval * L₂.eval = L₂.eval * L₁.eval := by
  rcases L₁ with ⟨gs₁, hpw₁⟩
  rcases L₂ with ⟨gs₂, hpw₂⟩
  have hgate : ∀ (g : QuditGate d N) (gs : List (QuditGate d N))
      (hpw : gs.Pairwise fun a b ↦ Disjoint a.support b.support),
      (∀ g' ∈ gs, Disjoint g.support g'.support) →
      g.eval * (QuditLayer.mk gs hpw).eval = (QuditLayer.mk gs hpw).eval * g.eval := by
    intro g gs
    induction gs with
    | nil => intro hpw _; simp
    | cons a l ih =>
      intro hpw hd
      rw [QuditLayer.eval_gates_cons, ← mul_assoc,
        ih (List.pairwise_cons.mp hpw).2 (fun x hx ↦ hd x (List.mem_cons_of_mem _ hx)),
        mul_assoc, QuditGate.eval_comm_of_disjoint (hd a List.mem_cons_self), ← mul_assoc]
  induction gs₁ with
  | nil => simp
  | cons a l ih =>
    rw [QuditLayer.eval_gates_cons, mul_assoc,
      hgate a gs₂ hpw₂ (fun x hx ↦ hdisj a List.mem_cons_self x hx), ← mul_assoc,
      ih (List.pairwise_cons.mp hpw₁).2 (fun x hx y hy ↦ hdisj x (List.mem_cons_of_mem _ hx) y hy),
      mul_assoc]

private theorem eval_mergeLayers {d N : ℕ} [NeZero d] (L₁ L₂ : QuditLayer d N)
    (hdisj : ∀ g₁ ∈ L₁.gates, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) :
    (mergeLayers L₁ L₂ hdisj).eval = L₂.eval * L₁.eval := by
  rcases L₁ with ⟨gs₁, hpw₁⟩
  induction gs₁ with
  | nil => simp [mergeLayers]
  | cons a l ih =>
    have hpw₁' := List.pairwise_cons.mp hpw₁
    have hmerge : mergeLayers (QuditLayer.mk (a :: l) hpw₁) L₂ hdisj =
        QuditLayer.mk (a :: (l ++ L₂.gates))
          (List.pairwise_append.mpr ⟨hpw₁, L₂.disjoint, hdisj⟩) := rfl
    rw [hmerge, QuditLayer.eval_gates_cons, QuditLayer.eval_gates_cons]
    have hsub := ih hpw₁'.2 (fun x hx y hy ↦ hdisj x (List.mem_cons_of_mem _ hx) y hy)
    change (mergeLayers (QuditLayer.mk l hpw₁'.2) L₂
      (fun x hx y hy ↦ hdisj x (List.mem_cons_of_mem _ hx) y hy)).eval * a.eval = _
    rw [hsub, mul_assoc]

/-- Layer-wise parallel zip of two circuits acting on pairwise disjoint wire supports. -/
def zipDisjointCircuits {d N : ℕ} [NeZero d] :
    (C₁ C₂ : QuditCircuit d N) →
    (∀ L₁ ∈ C₁, ∀ g₁ ∈ L₁.gates, ∀ L₂ ∈ C₂, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) →
    QuditCircuit d N
  | [], C₂, _ => C₂
  | L₁ :: C₁, [], _ => L₁ :: C₁
  | L₁ :: C₁, L₂ :: C₂, hdisj =>
    mergeLayers L₁ L₂
      (fun g₁ hg₁ g₂ hg₂ ↦ hdisj L₁ List.mem_cons_self g₁ hg₁ L₂ List.mem_cons_self g₂ hg₂) ::
      zipDisjointCircuits C₁ C₂ (fun L₁' h₁ g₁ hg₁ L₂' h₂ g₂ hg₂ ↦
        hdisj L₁' (List.mem_cons_of_mem _ h₁) g₁ hg₁ L₂' (List.mem_cons_of_mem _ h₂) g₂ hg₂)

theorem depth_zipDisjointCircuits {d N : ℕ} [NeZero d] :
    ∀ (C₁ C₂ : QuditCircuit d N) (h),
      QuditCircuit.depth (zipDisjointCircuits C₁ C₂ h) =
        max (QuditCircuit.depth C₁) (QuditCircuit.depth C₂)
  | [], C₂, _ => by simp [zipDisjointCircuits]
  | L₁ :: C₁, [], _ => by simp [zipDisjointCircuits]
  | L₁ :: C₁, L₂ :: C₂, h => by
    simp only [zipDisjointCircuits, QuditCircuit.depth_cons, depth_zipDisjointCircuits C₁ C₂]
    omega

theorem size_zipDisjointCircuits {d N : ℕ} [NeZero d] :
    ∀ (C₁ C₂ : QuditCircuit d N) (h),
      QuditCircuit.size (zipDisjointCircuits C₁ C₂ h) =
        QuditCircuit.size C₁ + QuditCircuit.size C₂
  | [], C₂, _ => by simp [zipDisjointCircuits]
  | L₁ :: C₁, [], _ => by simp [zipDisjointCircuits]
  | L₁ :: C₁, L₂ :: C₂, h => by
    simp only [zipDisjointCircuits, QuditCircuit.size_cons, mergeLayers, List.length_append,
      size_zipDisjointCircuits C₁ C₂]
    ring

theorem supportIn_zipDisjointCircuits {d N : ℕ} [NeZero d] {S₁ S₂ : Finset (Fin N)} :
    ∀ {C₁ C₂ : QuditCircuit d N} (h),
      SupportIn S₁ C₁ → SupportIn S₂ C₂ →
      SupportIn (S₁ ∪ S₂) (zipDisjointCircuits C₁ C₂ h)
  | [], C₂, _, _, h₂ => supportIn_mono Finset.subset_union_right h₂
  | L₁ :: C₁, [], _, h₁, _ => supportIn_mono Finset.subset_union_left h₁
  | L₁ :: C₁, L₂ :: C₂, h, h₁, h₂ => by
    intro L hL g hg
    rcases List.mem_cons.mp hL with rfl | htail
    · rcases List.mem_append.mp hg with hg₁ | hg₂
      · exact Finset.Subset.trans (h₁ L₁ List.mem_cons_self g hg₁) Finset.subset_union_left
      · exact Finset.Subset.trans (h₂ L₂ List.mem_cons_self g hg₂) Finset.subset_union_right
    · exact supportIn_zipDisjointCircuits _
        (fun L' hL' ↦ h₁ L' (List.mem_cons_of_mem _ hL'))
        (fun L' hL' ↦ h₂ L' (List.mem_cons_of_mem _ hL')) L htail g hg

private theorem eval_comm_layer_circuit {d N : ℕ} [NeZero d] (L : QuditLayer d N)
    (C : QuditCircuit d N)
    (hdisj : ∀ g₁ ∈ L.gates, ∀ L₂ ∈ C, ∀ g₂ ∈ L₂.gates, Disjoint g₁.support g₂.support) :
    L.eval * QuditCircuit.eval C = QuditCircuit.eval C * L.eval := by
  induction C with
  | nil => simp
  | cons L₂ C' ih =>
    rw [QuditCircuit.eval_cons, ← mul_assoc,
      ih (fun g₁ hg₁ L' hL' ↦ hdisj g₁ hg₁ L' (List.mem_cons_of_mem _ hL')),
      mul_assoc, eval_layer_comm_of_disjoint L L₂ (fun g₁ hg₁ g₂ hg₂ ↦
        hdisj g₁ hg₁ L₂ List.mem_cons_self g₂ hg₂), ← mul_assoc]

theorem eval_zipDisjointCircuits {d N : ℕ} [NeZero d] :
    ∀ (C₁ C₂ : QuditCircuit d N) (h),
      QuditCircuit.eval (zipDisjointCircuits C₁ C₂ h) =
        QuditCircuit.eval C₂ * QuditCircuit.eval C₁
  | [], C₂, _ => by simp [zipDisjointCircuits]
  | L₁ :: C₁, [], _ => by simp [zipDisjointCircuits]
  | L₁ :: C₁, L₂ :: C₂, h => by
    rw [zipDisjointCircuits, QuditCircuit.eval_cons, eval_zipDisjointCircuits C₁ C₂,
      eval_mergeLayers, QuditCircuit.eval_cons L₁ C₁, QuditCircuit.eval_cons L₂ C₂]
    have hcomm : L₂.eval * QuditCircuit.eval C₁ = QuditCircuit.eval C₁ * L₂.eval :=
      eval_comm_layer_circuit L₂ C₁ fun g₂ hg₂ L₁' hL₁' g₁ hg₁ ↦
        (h L₁' (List.mem_cons_of_mem _ hL₁') g₁ hg₁ L₂ List.mem_cons_self g₂ hg₂).symm
    calc
      QuditCircuit.eval C₂ * QuditCircuit.eval C₁ * (L₂.eval * L₁.eval)
          = QuditCircuit.eval C₂ * (QuditCircuit.eval C₁ * L₂.eval) * L₁.eval := by
              simp only [mul_assoc]
      _ = QuditCircuit.eval C₂ * (L₂.eval * QuditCircuit.eval C₁) * L₁.eval := by rw [hcomm]
      _ = QuditCircuit.eval C₂ * L₂.eval * (QuditCircuit.eval C₁ * L₁.eval) := by
            simp only [mul_assoc]

/-- Combine a list of pairwise wire-disjoint circuits in parallel together with its
    `SupportIn` invariant. -/
def parallelCombineWithSupp {ι : Type*} {d N : ℕ} [NeZero d] :
    (L : List ι) → (S : ι → Finset (Fin N)) → (C : ι → QuditCircuit d N) →
    (∀ i ∈ L, SupportIn (S i) (C i)) →
    L.Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
    { Cpar : QuditCircuit d N // SupportIn (L.foldr (fun i s ↦ S i ∪ s) ∅) Cpar }
  | [], _, _, _, _ => ⟨[], supportIn_nil ∅⟩
  | a :: l, S, C, hsupp, hdisj =>
    let rest := parallelCombineWithSupp l S C
      (fun i hi ↦ hsupp i (List.mem_cons_of_mem _ hi)) (List.pairwise_cons.mp hdisj).2
    have hdisj_fold : Disjoint (S a) (l.foldr (fun i s ↦ S i ∪ s) ∅) := by
      have ha_all := (List.pairwise_cons.mp hdisj).1
      clear rest hsupp hdisj
      induction l with
      | nil => simp
      | cons b bs ih =>
        rw [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨ha_all b List.mem_cons_self, ih fun x hx ↦ ha_all x (List.mem_cons_of_mem _ hx)⟩
    ⟨zipDisjointCircuits (C a) rest.1 fun L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂ ↦
        hdisj_fold.mono (hsupp a List.mem_cons_self L₁ hL₁ g₁ hg₁) (rest.2 L₂ hL₂ g₂ hg₂),
      supportIn_zipDisjointCircuits _ (hsupp a List.mem_cons_self) rest.2⟩

theorem depth_parallelCombineWithSupp_le {ι : Type*} {d N : ℕ} [NeZero d] :
    ∀ (L : List ι) (S : ι → Finset (Fin N)) (C : ι → QuditCircuit d N)
      (hsupp : ∀ i ∈ L, SupportIn (S i) (C i))
      (hdisj : L.Pairwise fun i j ↦ Disjoint (S i) (S j)) (D : ℕ),
      (∀ i ∈ L, QuditCircuit.depth (C i) ≤ D) →
      QuditCircuit.depth (parallelCombineWithSupp L S C hsupp hdisj).1 ≤ D
  | [], _, _, _, _, _, _ => by simp [parallelCombineWithSupp]
  | a :: l, S, C, hsupp, hdisj, D, hD => by
    simp only [parallelCombineWithSupp, depth_zipDisjointCircuits, max_le_iff]
    exact ⟨hD a List.mem_cons_self,
      depth_parallelCombineWithSupp_le l S C _ _ D fun i hi ↦ hD i (List.mem_cons_of_mem _ hi)⟩

theorem size_parallelCombineWithSupp {ι : Type*} {d N : ℕ} [NeZero d] :
    ∀ (L : List ι) (S : ι → Finset (Fin N)) (C : ι → QuditCircuit d N)
      (hsupp : ∀ i ∈ L, SupportIn (S i) (C i))
      (hdisj : L.Pairwise fun i j ↦ Disjoint (S i) (S j)),
      QuditCircuit.size (parallelCombineWithSupp L S C hsupp hdisj).1 =
        (L.map fun i ↦ QuditCircuit.size (C i)).sum
  | [], _, _, _, _ => by simp [parallelCombineWithSupp]
  | a :: l, S, C, hsupp, hdisj => by
    simp only [parallelCombineWithSupp, size_zipDisjointCircuits, List.map_cons, List.sum_cons,
      size_parallelCombineWithSupp l S C]

theorem eval_parallelCombineWithSupp_eq_flatMap {ι : Type*} {d N : ℕ} [NeZero d] :
    ∀ (L : List ι) (S : ι → Finset (Fin N)) (C : ι → QuditCircuit d N)
      (hsupp : ∀ i ∈ L, SupportIn (S i) (C i))
      (hdisj : L.Pairwise fun i j ↦ Disjoint (S i) (S j)),
      QuditCircuit.eval (parallelCombineWithSupp L S C hsupp hdisj).1 =
        QuditCircuit.eval (L.flatMap C)
  | [], _, _, _, _ => by simp [parallelCombineWithSupp]
  | a :: l, S, C, hsupp, hdisj => by
    simp only [parallelCombineWithSupp, eval_zipDisjointCircuits, List.flatMap_cons,
      QuditCircuit.eval_append, eval_parallelCombineWithSupp_eq_flatMap l S C]

/-! ### 2. Binary `SUM_d` fanout tree (depth `≤ Nat.clog 2 (k + 1)`, size `k`) -/

private theorem pairs_zip_disjoint {d N : ℕ} [NeZero d] (l₁ l₂ : List (Fin N))
    (hnd : (l₁ ++ l₂).Nodup) :
    ((l₁.zip l₂).attach.map fun ⟨p, hp⟩ ↦
      have hne : p.1 ≠ p.2 := by
        have hmem := List.of_mem_zip hp
        have hnd_app := List.nodup_append.mp hnd
        exact hnd_app.2.2 p.1 hmem.1 p.2 hmem.2
      QuditGate.sum (d := d) p.1 p.2 hne).Pairwise
      fun g₁ g₂ ↦ Disjoint g₁.support g₂.support := by
  have hnd_app := List.nodup_append.mp hnd
  have hpw : ∀ (xs : List (Fin N)) (ys : List (Fin N)),
      xs.Nodup → ys.Nodup → (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) →
      (xs.zip ys).Pairwise fun p q ↦ Disjoint ({p.1, p.2} : Finset (Fin N)) {q.1, q.2} := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _; simp
    | cons x xs ih =>
      intro ys hxs hys hxy
      cases ys with
      | nil => simp
      | cons y ys =>
        have hxs' := List.nodup_cons.mp hxs
        have hys' := List.nodup_cons.mp hys
        rw [List.zip_cons_cons, List.pairwise_cons]
        refine ⟨fun q hq ↦ ?_,
          ih ys hxs'.2 hys'.2 fun a ha b hb ↦ hxy a (List.mem_cons_of_mem _ ha) b
            (List.mem_cons_of_mem _ hb)⟩
        have hqm := List.of_mem_zip hq
        simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        intro w hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h2 | h2
        · exact hxs'.1 (h2 ▸ hqm.1)
        · exact hxy _ List.mem_cons_self _ (List.mem_cons_of_mem _ hqm.2) h2
        · exact hxy _ (List.mem_cons_of_mem _ hqm.1) _ List.mem_cons_self h2.symm
        · exact hys'.1 (h2 ▸ hqm.2)
  have hzip_pw := hpw l₁ l₂ hnd_app.1 hnd_app.2.1 hnd_app.2.2
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  rw [List.pairwise_iff_getElem] at hzip_pw
  intro i j hi hj hij
  have hdisj := hzip_pw i j (by simpa using hi) (by simpa using hj) hij
  simpa only [List.getElem_attach, QuditGate.support_sum] using hdisj

private theorem fanout_next_nodup {N : ℕ} (active fresh : List (Fin N))
    (hnd : (active ++ fresh).Nodup) :
    ((active ++ fresh.take active.length) ++ fresh.drop active.length).Nodup := by
  rw [List.append_assoc, List.take_append_drop]
  exact hnd

/-- Recursive binary-doubling `SUM_d` fanout circuit: given non-empty `active` wires holding a
shared linear value `v` and disjoint `fresh` wires holding `0`, copies `v` into every wire of
`fresh` in parallel rounds. -/
def fanoutLayers {d N : ℕ} [NeZero d] (active fresh : List (Fin N)) (ha : active ≠ [])
    (hnd : (active ++ fresh).Nodup) : QuditCircuit d N :=
  match fresh, hnd with
  | [], _ => []
  | f :: fs, hnd =>
    let t := min active.length (f :: fs).length
    have hnd_sub : (active.take t ++ (f :: fs).take t).Nodup := by
      have hsub1 : List.Sublist (active.take t) active := List.take_sublist t active
      have hsub2 : List.Sublist ((f :: fs).take t) (f :: fs) := List.take_sublist t (f :: fs)
      exact hnd.sublist (hsub1.append hsub2)
    let lay : QuditLayer d N :=
      ⟨((active.take t).zip ((f :: fs).take t)).attach.map fun ⟨p, hp⟩ ↦
        have hne : p.1 ≠ p.2 := by
          have hmem := List.of_mem_zip hp
          exact (List.nodup_append.mp hnd_sub).2.2 p.1 hmem.1 p.2 hmem.2
        QuditGate.sum p.1 p.2 hne,
      pairs_zip_disjoint (active.take t) ((f :: fs).take t) hnd_sub⟩
    have hactive' : active ++ (f :: fs).take active.length ≠ [] := by
      intro h; exact ha (List.append_eq_nil_iff.mp h).1
    lay :: fanoutLayers (active ++ (f :: fs).take active.length) ((f :: fs).drop active.length)
      hactive' (fanout_next_nodup active (f :: fs) hnd)
termination_by fresh.length
decreasing_by
  have hpos1 : 0 < active.length := List.length_pos_of_ne_nil ha
  rw [List.length_drop, List.length_cons]
  omega

/-- Binary fanout tree copying wire `src` onto `dsts` (`src ∉ dsts`, `dsts.Nodup`) in depth
`≤ Nat.clog 2 (dsts.length + 1)` and exact size `dsts.length`. -/
def fanoutTree {d N : ℕ} [NeZero d] (src : Fin N) (dsts : List (Fin N))
    (hsrc : src ∉ dsts) (hnd : dsts.Nodup) : QuditCircuit d N :=
  fanoutLayers [src] dsts (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨hsrc, hnd⟩)

private theorem depth_fanoutLayers_le {d N : ℕ} [NeZero d] :
    ∀ (k : ℕ) (active fresh : List (Fin N)) (ha : active ≠ []) (hnd : (active ++ fresh).Nodup),
      active.length + fresh.length ≤ active.length * 2 ^ k →
      QuditCircuit.depth (fanoutLayers (d := d) active fresh ha hnd) ≤ k
  | 0, active, fresh, ha, hnd, hle => by
    have hfr0 : fresh = [] := by simpa using hle
    subst hfr0
    rw [fanoutLayers]; simp
  | k + 1, active, fresh, ha, hnd, hle => by
    cases fresh with
    | nil => rw [fanoutLayers]; simp
    | cons f fs =>
      rw [fanoutLayers, QuditCircuit.depth_cons]
      have hsub : (active ++ (f :: fs).take active.length).length +
          ((f :: fs).drop active.length).length ≤
          (active ++ (f :: fs).take active.length).length * 2 ^ k := by
        simp only [List.length_append, List.length_take, List.length_drop] at hle ⊢
        by_cases hcmp : active.length ≤ (f :: fs).length
        · rw [min_eq_left hcmp]
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          rw [hpow] at hle
          have hsum : active.length + active.length + ((f :: fs).length - active.length) =
              active.length + (f :: fs).length := by omega
          rw [hsum]
          have hmul : (active.length + active.length) * 2 ^ k = active.length * (2 * 2 ^ k) := by
            ring
          rw [hmul]; exact hle
        · rw [min_eq_right (by omega)]
          have h0 : (f :: fs).length - active.length = 0 := by omega
          rw [h0, add_zero]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          exact Nat.le_mul_of_pos_right _ h1
      have ih := depth_fanoutLayers_le (d := d) k (active ++ (f :: fs).take active.length)
        ((f :: fs).drop active.length) (by intro h; exact ha (List.append_eq_nil_iff.mp h).1)
        (fanout_next_nodup active (f :: fs) hnd) hsub
      omega

theorem depth_fanoutTree_le {d N : ℕ} [NeZero d] (src : Fin N) (dsts : List (Fin N))
    (hsrc : src ∉ dsts) (hnd : dsts.Nodup) :
    QuditCircuit.depth (fanoutTree (d := d) src dsts hsrc hnd) ≤ Nat.clog 2 (dsts.length + 1) := by
  refine depth_fanoutLayers_le (Nat.clog 2 (dsts.length + 1)) [src] dsts _ _ ?_
  simpa [Nat.add_comm] using Nat.le_pow_clog (by omega : 1 < 2) (dsts.length + 1)

private theorem size_fanoutLayers {d N : ℕ} [NeZero d] :
    ∀ (active fresh : List (Fin N)) (ha : active ≠ []) (hnd : (active ++ fresh).Nodup),
      QuditCircuit.size (fanoutLayers (d := d) active fresh ha hnd) = fresh.length
  | active, [], ha, hnd => by rw [fanoutLayers]; simp
  | active, f :: fs, ha, hnd => by
    rw [fanoutLayers, QuditCircuit.size_cons]
    have ih := size_fanoutLayers (d := d) (active ++ (f :: fs).take active.length)
      ((f :: fs).drop active.length)
      (by intro h; exact ha (List.append_eq_nil_iff.mp h).1)
      (fanout_next_nodup active (f :: fs) hnd)
    rw [ih]
    simp only [List.length_map, List.length_attach, List.length_zip, List.length_take,
      List.length_drop, List.length_cons]
    omega
termination_by _ fresh _ _ => fresh.length
decreasing_by
  have hpos1 : 0 < active.length := List.length_pos_of_ne_nil ha
  rw [List.length_drop, List.length_cons]
  omega

theorem size_fanoutTree {d N : ℕ} [NeZero d] (src : Fin N) (dsts : List (Fin N))
    (hsrc : src ∉ dsts) (hnd : dsts.Nodup) :
    QuditCircuit.size (fanoutTree (d := d) src dsts hsrc hnd) = dsts.length :=
  size_fanoutLayers [src] dsts _ _

private theorem supportIn_fanoutLayers {d N : ℕ} [NeZero d] :
    ∀ (active fresh : List (Fin N)) (ha : active ≠ []) (hnd : (active ++ fresh).Nodup),
      SupportIn (active.toFinset ∪ fresh.toFinset)
        (fanoutLayers (d := d) active fresh ha hnd)
  | active, [], ha, hnd => by rw [fanoutLayers]; exact supportIn_nil _
  | active, f :: fs, ha, hnd => by
    rw [fanoutLayers]
    intro L hL g hg
    rcases List.mem_cons.mp hL with rfl | htail
    · rcases List.mem_map.mp hg with ⟨⟨p, hp⟩, _, rfl⟩
      have hpm := List.of_mem_zip hp
      have hp1 : p.1 ∈ active := List.mem_of_mem_take hpm.1
      have hp2 : p.2 ∈ f :: fs := List.mem_of_mem_take hpm.2
      intro w hw
      simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_union, List.mem_toFinset]
      rcases hw with rfl | rfl
      · exact Or.inl hp1
      · exact Or.inr hp2
    · have ih := supportIn_fanoutLayers (d := d) (active ++ (f :: fs).take active.length)
        ((f :: fs).drop active.length)
        (by intro h; exact ha (List.append_eq_nil_iff.mp h).1)
        (fanout_next_nodup active (f :: fs) hnd)
      have hsub : (active ++ (f :: fs).take active.length).toFinset ∪
          ((f :: fs).drop active.length).toFinset ⊆ active.toFinset ∪ (f :: fs).toFinset := by
        intro w hw
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_append] at hw ⊢
        rcases hw with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inr (List.mem_of_mem_drop h)
      exact Finset.Subset.trans (ih L htail g hg) hsub
termination_by _ fresh _ _ => fresh.length
decreasing_by
  have hpos1 : 0 < active.length := List.length_pos_of_ne_nil ha
  rw [List.length_drop, List.length_cons]
  omega

theorem supportIn_fanoutTree {d N : ℕ} [NeZero d] (src : Fin N) (dsts : List (Fin N))
    (hsrc : src ∉ dsts) (hnd : dsts.Nodup) :
    SupportIn (insert src dsts.toFinset) (fanoutTree (d := d) src dsts hsrc hnd) := by
  have h := supportIn_fanoutLayers (d := d) [src] dsts (List.cons_ne_nil _ _)
    (List.nodup_cons.mpr ⟨hsrc, hnd⟩)
  simpa [fanoutTree] using h

private theorem tracks_zip_sumLayer {d n m : ℕ} [NeZero d]
    (l₁ l₂ : List (Fin (n + m))) (hnd : (l₁ ++ l₂).Nodup)
    (st : Fin (n + m) → Fin n → ZMod d) (v : Fin n → ZMod d)
    (h1 : ∀ w ∈ l₁, st w = v) (h2 : ∀ w ∈ l₂, st w = 0)
    (hlen : l₁.length = l₂.length) :
    let lay : QuditLayer d (n + m) :=
      ⟨(l₁.zip l₂).attach.map fun ⟨p, hp⟩ ↦
        have hne : p.1 ≠ p.2 := (List.nodup_append.mp hnd).2.2 p.1 (List.of_mem_zip hp).1 p.2
          (List.of_mem_zip hp).2
        QuditGate.sum p.1 p.2 hne,
      pairs_zip_disjoint l₁ l₂ hnd⟩
    Tracks [lay] st (fun w ↦ if w ∈ l₂ then v else st w) 0 := by
  induction l₁ generalizing l₂ st with
  | nil =>
    cases l₂ with
    | nil =>
      intro lay
      refine tracks_of_forall fun x ↦ ?_
      simp [lay, QuditCircuit.eval_cons, Cslib.Quantum.unitaryEquiv_one]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      have hnd_app := List.nodup_append.mp hnd
      have ha_nd := List.nodup_cons.mp hnd_app.1
      have hb_nd := List.nodup_cons.mp hnd_app.2.1
      have hab : a ≠ b := hnd_app.2.2 a List.mem_cons_self b List.mem_cons_self
      intro lay
      refine tracks_of_forall fun x ↦ ?_
      have hnd_sub : (as ++ bs).Nodup := by
        rw [List.nodup_append]
        exact ⟨ha_nd.2, hb_nd.2, fun u hu w hw ↦
          hnd_app.2.2 u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw)⟩
      let restLay : QuditLayer d (n + m) :=
        ⟨(as.zip bs).attach.map fun ⟨p, hp⟩ ↦
          have hne : p.1 ≠ p.2 := (List.nodup_append.mp hnd_sub).2.2 p.1 (List.of_mem_zip hp).1
            p.2 (List.of_mem_zip hp).2
          QuditGate.sum p.1 p.2 hne,
        pairs_zip_disjoint as bs hnd_sub⟩
      have hlay : lay.eval = restLay.eval * (QuditGate.sum (d := d) a b hab).eval := by
        have hg : lay.gates = QuditGate.sum (d := d) a b hab :: restLay.gates := by
          simp only [lay, restLay, List.zip_cons_cons, List.attach_cons, List.map_cons,
            List.map_map]
          congr 1
        have hlay_eq : ∀ L₁ L₂ : QuditLayer d (n + m), L₁.gates = L₂.gates → L₁.eval = L₂.eval := by
          rintro ⟨g₁, _⟩ ⟨g₂, _⟩ h; cases h; rfl
        rw [hlay_eq lay ⟨QuditGate.sum a b hab :: restLay.gates, hg ▸ lay.disjoint⟩ hg,
          QuditLayer.eval_gates_cons]
      simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, hlay,
        Cslib.Quantum.unitaryEquiv_mul]
      have hs1 := (tracks_sum st a b hab).apply x
      simp only [QuditCircuit.eval_ofGate, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_smul] at hs1
      rw [hs1]
      have hst_a : ∀ w ∈ as, Function.update st b (st b + st a) w = v := fun w hw ↦ by
        have hwb : w ≠ b := hnd_app.2.2 w (List.mem_cons_of_mem _ hw) b List.mem_cons_self
        rw [Function.update_of_ne hwb]
        exact h1 w (List.mem_cons_of_mem _ hw)
      have hst_b : ∀ w ∈ bs, Function.update st b (st b + st a) w = 0 := fun w hw ↦ by
        have hwb : w ≠ b := fun h ↦ hb_nd.1 (h ▸ hw)
        rw [Function.update_of_ne hwb]
        exact h2 w (List.mem_cons_of_mem _ hw)
      have hs2 := (ih bs hnd_sub (Function.update st b (st b + st a)) hst_a hst_b
        (by simpa using hlen)).apply x
      simp only [QuditCircuit.eval_cons, QuditCircuit.eval_nil, one_mul, Pi.zero_apply,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hs2
      rw [hs2]
      simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
      congr 1; ext w; congr 1
      by_cases hw : w = b
      · subst hw
        simp only [List.mem_cons, true_or, ↓reduceIte, hb_nd.1, Function.update_self]
        rw [h1 a List.mem_cons_self, h2 w List.mem_cons_self, zero_add]
      · simp [hw]

private theorem tracks_fanoutLayers {d n m : ℕ} [NeZero d] :
    ∀ (active fresh : List (Fin (n + m))) (ha : active ≠ []) (hnd : (active ++ fresh).Nodup)
      (st : Fin (n + m) → Fin n → ZMod d) (v : Fin n → ZMod d),
      (∀ w ∈ active, st w = v) → (∀ w ∈ fresh, st w = 0) →
      Tracks (fanoutLayers active fresh ha hnd) st (fun w ↦ if w ∈ fresh then v else st w) 0
  | active, [], ha, hnd, st, v, _, _ => by
    rw [fanoutLayers]
    refine tracks_congr (tracks_nil st) ?_ rfl
    ext w j; simp
  | active, f :: fs, ha, hnd, st, v, hact, hfr => by
    rw [fanoutLayers]
    let t := min active.length (f :: fs).length
    have hnd_sub : (active.take t ++ (f :: fs).take t).Nodup :=
      hnd.sublist ((List.take_sublist t active).append (List.take_sublist t (f :: fs)))
    have hlen_t : (active.take t).length = ((f :: fs).take t).length := by
      simp [t]
    have hlay := tracks_zip_sumLayer (active.take t) ((f :: fs).take t) hnd_sub st v
      (fun w hw ↦ hact w (List.mem_of_mem_take hw))
      (fun w hw ↦ hfr w (List.mem_of_mem_take hw)) hlen_t
    have htake_eq : (f :: fs).take t = (f :: fs).take active.length := by
      simp only [t]
      by_cases hcmp : active.length ≤ (f :: fs).length
      · rw [min_eq_left hcmp]
      · rw [min_eq_right (by omega), List.take_of_length_le le_rfl,
          List.take_of_length_le (by omega)]
    let st1 : Fin (n + m) → Fin n → ZMod d := fun w ↦ if w ∈ (f :: fs).take t then v else st w
    have hact1 : ∀ w ∈ active ++ (f :: fs).take active.length, st1 w = v := fun w hw ↦ by
      rcases List.mem_append.mp hw with h | h
      · simp only [st1]
        split_ifs
        · rfl
        · exact hact w h
      · rw [← htake_eq] at h; simp [st1, h]
    have hfr1 : ∀ w ∈ (f :: fs).drop active.length, st1 w = 0 := fun w hw ↦ by
      have hnot : w ∉ (f :: fs).take t := by
        rw [htake_eq]
        intro hmem
        have hnd_fr : ((f :: fs).take active.length ++ (f :: fs).drop active.length).Nodup := by
          rw [List.take_append_drop]
          exact (List.nodup_append.mp hnd).2.1
        exact (List.nodup_append.mp hnd_fr).2.2 w hmem w hw rfl
      simp only [st1, hnot, ↓reduceIte]
      exact hfr w (List.mem_of_mem_drop hw)
    have hrec := tracks_fanoutLayers (active ++ (f :: fs).take active.length)
      ((f :: fs).drop active.length)
      (by intro h; exact ha (List.append_eq_nil_iff.mp h).1)
      (fanout_next_nodup active (f :: fs) hnd) st1 v hact1 hfr1
    have hcons : ∀ (L : QuditLayer d (n + m)) (C : QuditCircuit d (n + m)), L :: C = [L] ++ C :=
      fun _ _ ↦ rfl
    rw [hcons]
    refine tracks_congr (tracks_append hlay hrec) ?_ (by simp)
    ext w j
    simp only [st1]
    by_cases hw : w ∈ f :: fs
    · have hmem_split : w ∈ (f :: fs).take active.length ∨ w ∈ (f :: fs).drop active.length := by
        rw [← List.mem_append, List.take_append_drop]; exact hw
      rcases hmem_split with h1 | h2
      · rw [← htake_eq] at h1
        simp only [hw, h1, ↓reduceIte]
        split_ifs <;> rfl
      · simp [hw, h2]
    · have h1 : w ∉ (f :: fs).take t := fun h ↦ hw (List.mem_of_mem_take h)
      have h2 : w ∉ (f :: fs).drop active.length := fun h ↦ hw (List.mem_of_mem_drop h)
      simp [hw, h1, h2]
termination_by _ fresh _ _ _ _ _ _ => fresh.length
decreasing_by
  have hpos1 : 0 < active.length := List.length_pos_of_ne_nil ha
  rw [List.length_drop, List.length_cons]
  omega

/-- Exact tracking for `fanoutTree`: copies `st src` onto every wire in `dsts` (assuming `dsts`
initially hold `0`), leaving all other wires unchanged. -/
theorem tracks_fanoutTree {d n m : ℕ} [NeZero d] (src : Fin (n + m)) (dsts : List (Fin (n + m)))
    (hsrc : src ∉ dsts) (hnd : dsts.Nodup) (st : Fin (n + m) → Fin n → ZMod d)
    (hzero : ∀ w ∈ dsts, st w = 0) :
    Tracks (fanoutTree src dsts hsrc hnd) st (fun w ↦ if w ∈ dsts then st src else st w) 0 :=
  tracks_fanoutLayers [src] dsts (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨hsrc, hnd⟩)
    st (st src) (by simp) hzero

/-! ### 3. Elementary `GL_t(𝔽_d)` circuit synthesis (depth and size `≤ 7 * t^2`) -/

/-- Apply `t × t` matrix `M` to the wires `wires : Fin t ↪ Fin (n + m)` of wire-state `st`. -/
noncomputable def applyWireMatrix {d n m t : ℕ} (wires : Fin t ↪ Fin (n + m))
    (M : Matrix (Fin t) (Fin t) (ZMod d)) (st : Fin (n + m) → Fin n → ZMod d) :
    Fin (n + m) → Fin n → ZMod d :=
  fun w ↦ if h : ∃ i : Fin t, wires i = w then ∑ j : Fin t, M h.choose j • st (wires j) else st w

theorem applyWireMatrix_wire {d n m t : ℕ} (wires : Fin t ↪ Fin (n + m))
    (M : Matrix (Fin t) (Fin t) (ZMod d)) (st : Fin (n + m) → Fin n → ZMod d) (i : Fin t) :
    applyWireMatrix wires M st (wires i) = ∑ j : Fin t, M i j • st (wires j) := by
  have hex : ∃ i' : Fin t, wires i' = wires i := ⟨i, rfl⟩
  have hch : hex.choose = i := wires.injective hex.choose_spec
  simp only [applyWireMatrix, hex, ↓reduceDIte, hch]

theorem applyWireMatrix_of_not_mem {d n m t : ℕ} (wires : Fin t ↪ Fin (n + m))
    (M : Matrix (Fin t) (Fin t) (ZMod d)) (st : Fin (n + m) → Fin n → ZMod d) {w : Fin (n + m)}
    (hw : ∀ i : Fin t, wires i ≠ w) :
    applyWireMatrix wires M st w = st w := by
  have hnot : ¬ ∃ i : Fin t, wires i = w := fun ⟨i, hi⟩ ↦ hw i hi
  simp only [applyWireMatrix, hnot, ↓reduceDIte]

private theorem applyWireMatrix_one {d n m t : ℕ} (wires : Fin t ↪ Fin (n + m))
    (st : Fin (n + m) → Fin n → ZMod d) :
    applyWireMatrix wires 1 st = st := by
  ext w k
  simp only [applyWireMatrix]
  split_ifs with h
  · rw [Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro j _ hj; simp [hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rfl

private theorem applyWireMatrix_mul {d n m t : ℕ} (wires : Fin t ↪ Fin (n + m))
    (A B : Matrix (Fin t) (Fin t) (ZMod d)) (st : Fin (n + m) → Fin n → ZMod d) :
    applyWireMatrix wires A (applyWireMatrix wires B st) = applyWireMatrix wires (A * B) st := by
  ext w k
  simp only [applyWireMatrix]
  split_ifs with h
  · have hval : ∀ j : Fin t,
        (if h' : ∃ i : Fin t, wires i = wires j then
          ∑ l : Fin t, B h'.choose l • st (wires l) else st (wires j)) =
        ∑ l : Fin t, B j l • st (wires l) := fun j ↦ by
      have hex : ∃ i : Fin t, wires i = wires j := ⟨j, rfl⟩
      have hch : hex.choose = j := wires.injective hex.choose_spec
      simp only [hex, ↓reduceDIte, hch]
    simp_rw [hval, Finset.smul_sum, smul_smul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  · rfl

/-- Elementary scale circuit on wire `wires i` (`depth = 1, size = 1`). -/
private noncomputable def elemScaleCircuit {d n m t : ℕ} [NeZero d]
    (wires : Fin t ↪ Fin (n + m)) (i : Fin t) (c : (ZMod d)ˣ) : QuditCircuit d (n + m) :=
  QuditCircuit.ofGate (QuditGate.single (wires i) (quditMul c))

/-- Elementary row-addition circuit `row j += c • row i` (`i ≠ j`, `depth ≤ 3, size ≤ 3`). -/
private noncomputable def elemAddCircuit {d n m t : ℕ} [Fact (Nat.Prime d)]
    (wires : Fin t ↪ Fin (n + m)) (i j : Fin t) (hij : i ≠ j) (c : ZMod d) :
    QuditCircuit d (n + m) :=
  if hc : c = 0 then []
  else
    let u : (ZMod d)ˣ := Units.mk0 c hc
    QuditCircuit.ofGate (QuditGate.single (wires i) (quditMul u)) ++
      QuditCircuit.ofGate (QuditGate.sum (wires i) (wires j) (wires.injective.ne hij)) ++
      QuditCircuit.ofGate (QuditGate.single (wires i) (quditMul u⁻¹))

/-- Elementary wire-swap circuit `(wires i, wires j) ↦ (wires j, wires i)` (`depth = 6`). -/
private noncomputable def elemSwapCircuit {d n m t : ℕ} [NeZero d]
    (wires : Fin t ↪ Fin (n + m)) (i j : Fin t) (hij : i ≠ j) : QuditCircuit d (n + m) :=
  let hwi : wires i ≠ wires j := wires.injective.ne hij
  QuditCircuit.ofGate (QuditGate.sum (wires j) (wires i) hwi.symm) ++
    (QuditCircuit.ofGate (QuditGate.single (wires i) (quditNeg d)) ++
      QuditCircuit.ofGate (QuditGate.sum (wires i) (wires j) hwi) ++
      QuditCircuit.ofGate (QuditGate.single (wires i) (quditNeg d))) ++
    QuditCircuit.ofGate (QuditGate.sum (wires j) (wires i) hwi.symm) ++
    QuditCircuit.ofGate (QuditGate.single (wires j) (quditNeg d))

private theorem tracks_elemScaleCircuit {d n m t : ℕ} [NeZero d] (wires : Fin t ↪ Fin (n + m))
    (i : Fin t) (c : (ZMod d)ˣ) (st : Fin (n + m) → Fin n → ZMod d) :
    Tracks (elemScaleCircuit wires i c) st
      (applyWireMatrix wires
        (Matrix.diagonal fun k ↦ if k = i then (c : ZMod d) else 1) st) 0 := by
  refine tracks_congr (tracks_quditMul st (wires i) c) ?_ rfl
  ext w r
  simp only [applyWireMatrix]
  by_cases hw : ∃ k : Fin t, wires k = w
  · rcases hw with ⟨k, rfl⟩
    have hex : ∃ k' : Fin t, wires k' = wires k := ⟨k, rfl⟩
    have hch : hex.choose = k := wires.injective hex.choose_spec
    simp only [hex, ↓reduceDIte, hch]
    rw [Finset.sum_eq_single k]
    · by_cases hki : k = i
      · subst hki; simp
      · simp [hki, wires.injective.ne hki]
    · intro l _ hl; simp [hl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hne : w ≠ wires i := fun h ↦ hw ⟨i, h.symm⟩
    simp [hw, hne]

private theorem tracks_elemAddCircuit {d n m t : ℕ} [Fact (Nat.Prime d)]
    (wires : Fin t ↪ Fin (n + m)) (i j : Fin t) (hij : i ≠ j) (c : ZMod d)
    (st : Fin (n + m) → Fin n → ZMod d) :
    Tracks (elemAddCircuit wires i j hij c) st
      (applyWireMatrix wires (1 + Matrix.single j i c) st) 0 := by
  have hmat : applyWireMatrix wires (1 + Matrix.single j i c) st =
      Function.update st (wires j) (st (wires j) + c • st (wires i)) := by
    ext w r
    simp only [applyWireMatrix]
    by_cases hw : ∃ k : Fin t, wires k = w
    · rcases hw with ⟨k, rfl⟩
      have hex : ∃ k' : Fin t, wires k' = wires k := ⟨k, rfl⟩
      have hch : hex.choose = k := wires.injective hex.choose_spec
      simp only [hex, ↓reduceDIte, hch, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      have h1 : (∑ l : Fin t, (1 : Matrix (Fin t) (Fin t) (ZMod d)) k l • st (wires l)) =
          st (wires k) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [hl.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h2 : (∑ l : Fin t, Matrix.single j i c k l • st (wires l)) =
          if k = j then c • st (wires i) else 0 := by
        by_cases hkj : k = j
        · subst hkj
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hl; simp [hl.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hkj, ↓reduceIte]
          exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hkj]
      rw [h1, h2]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, wires.injective.ne hkj]
    · have hne : w ≠ wires j := fun h ↦ hw ⟨j, h.symm⟩
      simp [hw, hne]
  rw [hmat]
  unfold elemAddCircuit
  split_ifs with hc
  · subst hc
    refine tracks_congr (tracks_nil st) ?_ rfl
    ext w r; by_cases hw : w = wires j <;> simp [hw]
  · let u : (ZMod d)ˣ := Units.mk0 c hc
    let st1 := Function.update st (wires i) ((u : ZMod d) • st (wires i))
    let st2 := Function.update st1 (wires j) (st1 (wires j) + st1 (wires i))
    have h1 := tracks_quditMul st (wires i) u
    have h2 := tracks_sum st1 (wires i) (wires j) (wires.injective.ne hij)
    have h3 := tracks_quditMul st2 (wires i) u⁻¹
    refine tracks_congr (tracks_append (tracks_append h1 h2) h3) ?_ (by simp)
    ext w r
    have hwij : wires i ≠ wires j := wires.injective.ne hij
    by_cases hwi : w = wires i
    · subst hwi
      simp [st1, st2, hwij, smul_smul, u, inv_mul_cancel₀ hc]
    · by_cases hwj : w = wires j
      · subst hwj; simp [st1, st2, hwij, hwij.symm, u]
      · simp only [st1, st2, Function.update_of_ne hwi, Function.update_of_ne hwj]

private theorem tracks_elemSwapCircuit {d n m t : ℕ} [NeZero d]
    (wires : Fin t ↪ Fin (n + m)) (i j : Fin t) (hij : i ≠ j)
    (st : Fin (n + m) → Fin n → ZMod d) :
    Tracks (elemSwapCircuit wires i j hij) st
      (applyWireMatrix wires (Equiv.Perm.permMatrix (ZMod d) (Equiv.swap i j)) st) 0 := by
  have hwi : wires i ≠ wires j := wires.injective.ne hij
  let st1 := Function.update st (wires i) (st (wires i) + st (wires j))
  let st1a := Function.update st1 (wires i) (-st1 (wires i))
  let st1b := Function.update st1a (wires j) (st1a (wires j) + st1a (wires i))
  let st2 := Function.update st1 (wires j) (st1 (wires j) - st1 (wires i))
  let st3 := Function.update st2 (wires i) (st2 (wires i) + st2 (wires j))
  have h1 := tracks_sum st (wires j) (wires i) hwi.symm
  have h2a := tracks_quditNeg (d := d) st1 (wires i)
  have h2b := tracks_sum (d := d) st1a (wires i) (wires j) hwi
  have h2c := tracks_quditNeg (d := d) st1b (wires i)
  have h2 : Tracks (QuditCircuit.ofGate (QuditGate.single (wires i) (quditNeg d)) ++
      QuditCircuit.ofGate (QuditGate.sum (wires i) (wires j) hwi) ++
      QuditCircuit.ofGate (QuditGate.single (wires i) (quditNeg d))) st1 st2 0 := by
    refine tracks_congr (tracks_append (tracks_append h2a h2b) h2c) ?_ (by simp)
    ext w r
    by_cases hiw : w = wires i
    · subst hiw; simp [st1a, st1b, st2, hwi]
    · by_cases hjw : w = wires j
      · subst hjw; simp [st1a, st1b, st2, hwi.symm, sub_eq_add_neg]
      · simp [st1a, st1b, st2, hiw, hjw]
  have h3 := tracks_sum (d := d) st2 (wires j) (wires i) hwi.symm
  have h4 := tracks_quditNeg (d := d) st3 (wires j)
  refine tracks_congr (tracks_append (tracks_append (tracks_append h1 h2) h3) h4) ?_ (by simp)
  ext w r
  simp only [applyWireMatrix]
  by_cases hw : ∃ k : Fin t, wires k = w
  · rcases hw with ⟨k, rfl⟩
    have hex : ∃ k' : Fin t, wires k' = wires k := ⟨k, rfl⟩
    have hch : hex.choose = k := wires.injective hex.choose_spec
    simp only [hex, ↓reduceDIte, hch]
    have hperm : (∑ l : Fin t,
        Equiv.Perm.permMatrix (ZMod d) (Equiv.swap i j) k l • st (wires l)) =
        st (wires (Equiv.swap i j k)) := by
      rw [Finset.sum_eq_single (Equiv.swap i j k)]
      · simp [Equiv.Perm.permMatrix]
      · intro l _ hl
        have hne : Equiv.swap i j k ≠ l := hl.symm
        simp [Equiv.Perm.permMatrix, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hperm]
    by_cases hki : k = i
    · subst hki; simp [st1, st2, st3, hwi, hwi.symm, Equiv.swap_apply_left]
    · by_cases hkj : k = j
      · subst hkj; simp [st1, st2, st3, hwi, hwi.symm, Equiv.swap_apply_right]
      · simp [st1, st2, st3, wires.injective.ne hki, wires.injective.ne hkj,
          Equiv.swap_apply_of_ne_of_ne hki hkj]
  · have hne1 : w ≠ wires i := fun h ↦ hw ⟨i, h.symm⟩
    have hne2 : w ≠ wires j := fun h ↦ hw ⟨j, h.symm⟩
    simp [st1, st2, st3, hw, hne1, hne2]

/-- **Elementary `GL_t(𝔽_d)` circuit synthesis**: for prime `d`, any invertible `t × t` matrix
`M` over `ZMod d` is implemented on `t` wires `wires` with `SupportIn (Finset.univ.image wires)`,
`depth ≤ 7 * t^2`, and `size ≤ 7 * t^2` (completely independent of `d`). -/
theorem exists_gl_circuit {d n m t : ℕ} [Fact (Nat.Prime d)]
    (wires : Fin t ↪ Fin (n + m)) (M : Matrix (Fin t) (Fin t) (ZMod d)) (hM : IsUnit M.det) :
    ∃ C : QuditCircuit d (n + m),
      SupportIn (Finset.univ.image wires) C ∧
      QuditCircuit.depth C ≤ 7 * t ^ 2 ∧
      QuditCircuit.size C ≤ 7 * t ^ 2 ∧
      ∀ st : Fin (n + m) → Fin n → ZMod d, Tracks C st (applyWireMatrix wires M st) 0 := by
  let S : Finset (Fin (n + m)) := Finset.univ.image wires
  have hmemS : ∀ i : Fin t, wires i ∈ S := fun i ↦ Finset.mem_image_of_mem wires (Finset.mem_univ i)
  -- Helper: implement a list of row additions clearing column `r` (or inverting them).
  have helim_list : ∀ (r : Fin t) (L : List (Fin t)) (coeff : Fin t → ZMod d),
      (∀ j ∈ L, j ≠ r) →
      ∃ C : QuditCircuit d (n + m),
        SupportIn S C ∧ QuditCircuit.depth C ≤ 3 * L.length ∧ QuditCircuit.size C ≤ 3 * L.length ∧
        ∀ st : Fin (n + m) → Fin n → ZMod d,
          Tracks C st
            (applyWireMatrix wires
              (L.foldl (fun A j ↦ (1 + Matrix.single j r (coeff j)) * A) 1) st) 0 := by
    intro r L coeff hne
    induction L with
    | nil =>
      exact ⟨[], supportIn_nil S, by simp, by simp, fun st ↦ by
        rw [List.foldl_nil, applyWireMatrix_one]; exact tracks_nil st⟩
    | cons j js ih =>
      have hjr : j ≠ r := hne j List.mem_cons_self
      rcases ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) with ⟨Cjs, hSjs, hDjs, hZjs, hTjs⟩
      let C1 := elemAddCircuit wires r j hjr.symm (coeff j)
      have hS1 : SupportIn S C1 := by
        unfold C1 elemAddCircuit
        split_ifs
        · exact supportIn_nil S
        · refine supportIn_append (supportIn_append ?_ ?_) ?_
          · exact supportIn_ofGate (by simp [hmemS r])
          · exact supportIn_ofGate (by
              intro w hw
              simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> exact hmemS _)
          · exact supportIn_ofGate (by simp [hmemS r])
      have hD1 : QuditCircuit.depth C1 ≤ 3 := by unfold C1 elemAddCircuit; split_ifs <;> simp
      have hZ1 : QuditCircuit.size C1 ≤ 3 := by unfold C1 elemAddCircuit; split_ifs <;> simp
      refine ⟨C1 ++ Cjs, supportIn_append hS1 hSjs, by simp; omega, by simp; omega, fun st ↦ ?_⟩
      have hfold : ∀ (l : List (Fin t)) (B : Matrix (Fin t) (Fin t) (ZMod d)),
          l.foldl (fun A x ↦ (1 + Matrix.single x r (coeff x)) * A) B =
          l.foldl (fun A x ↦ (1 + Matrix.single x r (coeff x)) * A) 1 * B := by
        intro l; induction l with
        | nil => intro B; simp
        | cons x xs ihx =>
          intro B; simp only [List.foldl_cons, mul_one]
          rw [ihx, ihx (1 + Matrix.single x r (coeff x)), mul_assoc]
      rw [List.foldl_cons, mul_one, hfold, ← applyWireMatrix_mul]
      exact tracks_congr (tracks_append (tracks_elemAddCircuit wires r j hjr.symm (coeff j) st)
        (hTjs _)) rfl (by simp)
  -- Induction on `rem = t - k`: reduce matrices whose first `k` columns equal identity columns.
  suffices hrec : ∀ rem : ℕ, ∀ k : ℕ, k + rem = t →
      ∀ M : Matrix (Fin t) (Fin t) (ZMod d), IsUnit M.det →
        (∀ i j : Fin t, j.1 < k → M i j = if i = j then 1 else 0) →
        ∃ C : QuditCircuit d (n + m),
          SupportIn S C ∧
          QuditCircuit.depth C ≤ 7 * rem * t ∧
          QuditCircuit.size C ≤ 7 * rem * t ∧
          ∀ st : Fin (n + m) → Fin n → ZMod d, Tracks C st (applyWireMatrix wires M st) 0 by
    simpa [sq, mul_assoc] using hrec t 0 (zero_add t) M hM (fun _ _ hj ↦ by omega)
  intro rem
  induction rem with
  | zero =>
    intro k hk M _ hcols
    have hM1 : M = 1 := by
      ext i j; rw [hcols i j (by omega), Matrix.one_apply]
    subst hM1
    exact ⟨[], supportIn_nil S, by simp, by simp, fun st ↦ by
      rw [applyWireMatrix_one]; exact tracks_nil st⟩
  | succ rem ih =>
    intro k hk M hMdet hcols
    let r : Fin t := ⟨k, by omega⟩
    -- Find a pivot row `p ≥ r` with `M p r ≠ 0`.
    have hpivot : ∃ p : Fin t, r.1 ≤ p.1 ∧ M p r ≠ 0 := by
      by_contra hall
      push Not at hall
      let u : Fin t → ZMod d := fun j ↦
        if j = r then 1 else if j.1 < k then -M j r else 0
      have hu_ne : u ≠ 0 := by
        intro h0
        have hr := congr_fun h0 r
        simp [u] at hr
      have hMu : M *ᵥ u = 0 := by
        ext i
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        by_cases hi : i.1 < k
        · have hir : i ≠ r := fun h ↦ by have := congr_arg Fin.val h; dsimp [r] at this; omega
          have hsum : ∑ j : Fin t, M i j * u j =
              M i r * u r + M i i * u i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩)]
            have hrest : ∑ j ∈ (Finset.univ.erase r).erase i, M i j * u j = 0 := by
              apply Finset.sum_eq_zero
              intro j hj
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              by_cases hjk : j.1 < k
              · rw [hcols i j hjk, ite_eq_right_of_eq_false _ _ (eq_false hji.symm), zero_mul]
              · simp [u, hjr, hjk]
            rw [hrest, add_zero]
          rw [hsum, hcols i i hi]
          simp [u, hir, hi]
        · apply Finset.sum_eq_zero
          intro j _
          by_cases hjr : j = r
          · subst hjr; rw [hall i (by dsimp [r]; omega), zero_mul]
          · by_cases hjk : j.1 < k
            · have hij : i ≠ j := fun h ↦ by subst h; omega
              rw [hcols i j hjk, ite_eq_right_of_eq_false _ _ (eq_false hij), zero_mul]
            · simp [u, hjr, hjk]
      have hinv := (Matrix.isUnit_iff_isUnit_det M).mpr hMdet
      rcases hinv with ⟨U, hU⟩
      have h0 : u = 0 := by
        calc u = (1 : Matrix (Fin t) (Fin t) (ZMod d)) *ᵥ u := (Matrix.one_mulVec u).symm
          _ = ((↑(U⁻¹) : Matrix (Fin t) (Fin t) (ZMod d)) * M) *ᵥ u := by
                rw [← hU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = (↑(U⁻¹) : Matrix (Fin t) (Fin t) (ZMod d)) *ᵥ (M *ᵥ u) :=
                (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hMu, Matrix.mulVec_zero]
      exact hu_ne h0
    rcases hpivot with ⟨p, hpr, hMpr⟩
    -- Step 1: swap rows `r` and `p` via `P = permMatrix (swap r p)`.
    let P : Matrix (Fin t) (Fin t) (ZMod d) :=
      Equiv.Perm.permMatrix (ZMod d) (Equiv.swap r p)
    have hPinv : P * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Equiv.Perm.permMatrix, Matrix.one_apply]
      rw [Finset.sum_eq_single (Equiv.swap r p i)]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hPdet : IsUnit P.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have := congr_arg Matrix.det hPinv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    let M1 := P * M
    have hM1_rr : M1 r r ≠ 0 := by
      have h1 : M1 r r = M p r := by
        simp only [M1, Matrix.mul_apply, P]
        rw [Finset.sum_eq_single p]
        · simp [Equiv.Perm.permMatrix, Equiv.swap_apply_left]
        · intro j _ hj; simp [Equiv.Perm.permMatrix, Equiv.swap_apply_left, hj.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h1]; exact hMpr
    -- Step 2: scale row `r` by `c = (M1 r r)⁻¹` (inverse scales by `M1 r r`).
    let uScale : (ZMod d)ˣ := Units.mk0 (M1 r r) hM1_rr
    let Dmat : Matrix (Fin t) (Fin t) (ZMod d) :=
      Matrix.diagonal fun i ↦ if i = r then (uScale⁻¹ : ZMod d) else 1
    let Dinv : Matrix (Fin t) (Fin t) (ZMod d) :=
      Matrix.diagonal fun i ↦ if i = r then (uScale : ZMod d) else 1
    have hDinv_mul : Dinv * Dmat = 1 := by
      ext i j
      simp only [Dinv, Dmat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; by_cases hir : i = r <;> simp [hir, uScale, mul_inv_cancel₀ hM1_rr]
      · simp [hij]
    have hDdet : IsUnit Dmat.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have := congr_arg Matrix.det hDinv_mul
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    let M2 := Dmat * M1
    have hM2_rr : M2 r r = 1 := by
      simp only [M2, Dmat, Matrix.diagonal_mul, ↓reduceIte, uScale, Units.val_mk0,
        inv_mul_cancel₀ hM1_rr]
    -- Step 3: eliminate all `j ≠ r` in column `r` via `E = ∏_{j ≠ r} (1 + single j r (-M2 j r))`.
    let Lother : List (Fin t) := (List.finRange t).filter (· ≠ r)
    have hLother_ne : ∀ j ∈ Lother, j ≠ r := fun j hj ↦ by
      simpa [Lother] using (List.mem_filter.mp hj).2
    have hLnd : Lother.Nodup := (List.nodup_finRange t).filter _
    have hLother_len : Lother.length ≤ t - 1 := by
      have hcard : Lother.toFinset.card ≤ (Finset.univ.erase r).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [List.mem_toFinset] at hx
        exact Finset.mem_erase.mpr ⟨hLother_ne x hx, Finset.mem_univ x⟩
      rw [List.toFinset_card_of_nodup hLnd, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    let Emat : Matrix (Fin t) (Fin t) (ZMod d) :=
      Lother.foldl (fun A j ↦ (1 + Matrix.single j r (-M2 j r)) * A) 1
    let Einv : Matrix (Fin t) (Fin t) (ZMod d) :=
      Lother.foldl (fun A j ↦ (1 + Matrix.single j r (M2 j r)) * A) 1
    have hE_apply : ∀ (f : Fin t → ZMod d) (B : Matrix (Fin t) (Fin t) (ZMod d))
        (l : List (Fin t)), l.Nodup → (∀ j ∈ l, j ≠ r) →
        ∀ i col : Fin t,
          (l.foldl (fun A j ↦ (1 + Matrix.single j r (f j)) * A)
              (1 : Matrix (Fin t) (Fin t) (ZMod d)) * B) i col =
            B i col + if i ∈ l then f i * B r col else 0 := by
      intro f B l
      induction l generalizing B with
      | nil => intro _ _ i col; simp
      | cons a l' ihl =>
        intro hnd hlne i col
        have hnd' := List.nodup_cons.mp hnd
        have har : a ≠ r := hlne a List.mem_cons_self
        have hfold : (a :: l').foldl (fun A j ↦ (1 + Matrix.single j r (f j)) * A)
              (1 : Matrix (Fin t) (Fin t) (ZMod d)) =
            l'.foldl (fun A j ↦ (1 + Matrix.single j r (f j)) * A)
              (1 : Matrix (Fin t) (Fin t) (ZMod d)) *
              (1 + Matrix.single a r (f a)) := by
          have hgen : ∀ (xs : List (Fin t)) (X : Matrix (Fin t) (Fin t) (ZMod d)),
              xs.foldl (fun A j ↦ (1 + Matrix.single j r (f j)) * A) X =
              xs.foldl (fun A j ↦ (1 + Matrix.single j r (f j)) * A)
                (1 : Matrix (Fin t) (Fin t) (ZMod d)) * X := by
            intro xs; induction xs with
            | nil => intro X; simp
            | cons x xs ihx =>
              intro X; simp only [List.foldl_cons, mul_one]
              rw [ihx, ihx (1 + Matrix.single x r (f x)), mul_assoc]
          rw [List.foldl_cons, mul_one, hgen]
        rw [hfold, Matrix.mul_assoc,
          ihl ((1 + Matrix.single a r (f a)) * B) hnd'.2
            (fun x hx ↦ hlne x (List.mem_cons_of_mem _ hx))]
        have hstep1 : ∀ row : Fin t, ((1 + Matrix.single a r (f a)) * B) row col =
            B row col + if row = a then f a * B r col else 0 := fun row ↦ by
          rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
          congr 1
          by_cases hra : row = a
          · subst hra
            rw [Finset.sum_eq_single r]
            · simp
            · intro c _ hc; simp [hc.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hra, ↓reduceIte]
            exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hra]
        rw [hstep1 i, hstep1 r, ite_eq_right_of_eq_false _ _ (eq_false har.symm), add_zero]
        by_cases hia : i = a
        · subst hia; simp [hnd'.1]
        · simp [hia]
    have hEinv_mul : Einv * Emat = 1 := by
      ext i col
      rw [hE_apply (fun j ↦ M2 j r) Emat Lother hLnd hLother_ne i col]
      have hE1 : Emat i col = (1 : Matrix (Fin t) (Fin t) (ZMod d)) i col +
          if i ∈ Lother then -M2 i r * (1 : Matrix (Fin t) (Fin t) (ZMod d)) r col else 0 := by
        simpa using hE_apply (fun j ↦ -M2 j r) 1 Lother hLnd hLother_ne i col
      have hEr : Emat r col = (1 : Matrix (Fin t) (Fin t) (ZMod d)) r col := by
        have hrnot : r ∉ Lother := by simp [Lother]
        have := hE_apply (fun j ↦ -M2 j r) 1 Lother hLnd hLother_ne r col
        simpa [hrnot] using this
      rw [hE1, hEr]
      split_ifs <;> ring
    have hEdet : IsUnit Emat.det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have := congr_arg Matrix.det hEinv_mul
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    let Mnext := Emat * M2
    have hMnext_det : IsUnit Mnext.det := by
      simp only [Mnext, M2, M1, Matrix.det_mul]
      exact (hEdet.mul (hDdet.mul (hPdet.mul hMdet)))
    have hMnext_cols : ∀ i j : Fin t, j.1 < k + 1 → Mnext i j = if i = j then 1 else 0 := by
      intro i j hj
      have hM1_col : ∀ row : Fin t, j.1 < k → M1 row j = if row = j then 1 else 0 :=
        fun row hjk ↦ by
        simp only [M1, Matrix.mul_apply, P]
        rw [Finset.sum_eq_single (Equiv.swap r p row)]
        · have hpe :
              Equiv.Perm.permMatrix (ZMod d) (Equiv.swap r p) row (Equiv.swap r p row) = 1 := by
            simp [Equiv.Perm.permMatrix]
          rw [hpe, one_mul, hcols _ j hjk]
          have hswj : Equiv.swap r p j = j := by
            apply Equiv.swap_apply_of_ne_of_ne
            · intro h; subst h; dsimp [r] at hjk; omega
            · intro h; subst h; dsimp [r] at hpr; omega
          by_cases h : Equiv.swap r p row = j
          · have hrow : row = j := by
              calc row = Equiv.swap r p (Equiv.swap r p row) := (Equiv.swap_apply_self _ _ _).symm
                _ = Equiv.swap r p j := by rw [h]
                _ = j := hswj
            simp [hrow, hswj]
          · have hrow : row ≠ j := fun heq ↦ h (by rw [heq, hswj])
            simp [h, hrow]
        · intro c _ hc; simp [Equiv.Perm.permMatrix, hc.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM2_col : ∀ row : Fin t, j.1 < k → M2 row j = if row = j then 1 else 0 :=
        fun row hjk ↦ by
        simp only [M2, Dmat, Matrix.diagonal_mul, hM1_col row hjk]
        by_cases hrr : row = r
        · subst hrr
          have hrj : r ≠ j := fun h ↦ by subst h; dsimp [r] at hjk; omega
          simp only [↓reduceIte, hrj, mul_zero]
        · simp only [hrr, ↓reduceIte, one_mul]
      dsimp only [Mnext, Emat]
      rw [hE_apply (fun x ↦ -M2 x r) M2 Lother hLnd hLother_ne i j]
      by_cases hjk : j.1 < k
      · have hrj : r ≠ j := fun h ↦ by subst h; dsimp [r] at hjk; omega
        rw [hM2_col i hjk, hM2_col r hjk]
        simp [hrj]
      · have hjr : j = r := Fin.ext (by dsimp [r]; omega)
        subst hjr
        rw [hM2_rr, mul_one]
        by_cases hir : i = r
        · subst hir; simp [Lother, hM2_rr]
        · have him : i ∈ Lother := by simp [Lother, hir]
          simp [hir, him]
    -- Recurse on `Mnext` (`rem` steps left), then compose with `Einv`, `Dinv`, `P`!
    rcases ih (k + 1) (by omega) Mnext hMnext_det hMnext_cols with
      ⟨Cnext, hSnext, hDnext, hZnext, hTnext⟩
    rcases helim_list r Lother (fun j ↦ M2 j r) hLother_ne with ⟨CE, hSE, hDE, hZE, hTE⟩
    let CD := elemScaleCircuit wires r uScale
    have hSD : SupportIn S CD := supportIn_ofGate (by simp [hmemS r])
    let CP : QuditCircuit d (n + m) :=
      if hrp : r = p then [] else elemSwapCircuit wires r p hrp
    have hSP : SupportIn S CP := by
      unfold CP; split_ifs with hrp
      · exact supportIn_nil S
      · unfold elemSwapCircuit
        refine supportIn_append (supportIn_append (supportIn_append ?_ ?_) ?_) ?_
        · exact supportIn_ofGate (by
            intro w hw
            simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact hmemS _)
        · refine supportIn_append (supportIn_append ?_ ?_) ?_
          · exact supportIn_ofGate (by simp [hmemS r])
          · exact supportIn_ofGate (by
              intro w hw
              simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> exact hmemS _)
          · exact supportIn_ofGate (by simp [hmemS r])
        · exact supportIn_ofGate (by
            intro w hw
            simp only [QuditGate.support_sum, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact hmemS _)
        · exact supportIn_ofGate (by simp [hmemS p])
    have hDP : QuditCircuit.depth CP ≤ 6 := by
      unfold CP
      split_ifs
      · simp
      · simp [elemSwapCircuit]
    have hZP : QuditCircuit.size CP ≤ 6 := by
      unfold CP
      split_ifs
      · simp
      · simp [elemSwapCircuit]
    have hTP : ∀ st, Tracks CP st (applyWireMatrix wires P st) 0 := fun st ↦ by
      unfold CP; split_ifs with hrp
      · subst hrp
        have hP1 : P = 1 := by simp [P]
        rw [hP1, applyWireMatrix_one]; exact tracks_nil st
      · exact tracks_elemSwapCircuit wires r p hrp st
    have hprod_eq : P * (Dinv * (Einv * Mnext)) = M := by
      calc P * (Dinv * (Einv * (Emat * (Dmat * (P * M)))))
          = P * (Dinv * ((Einv * Emat) * (Dmat * (P * M)))) := by simp only [Matrix.mul_assoc]
        _ = P * ((Dinv * Dmat) * (P * M)) := by
              rw [hEinv_mul, one_mul]; simp only [Matrix.mul_assoc]
        _ = (P * P) * M := by rw [hDinv_mul, one_mul, Matrix.mul_assoc]
        _ = M := by rw [hPinv, one_mul]
    have ht1 : 1 ≤ t := by omega
    refine ⟨Cnext ++ CE ++ CD ++ CP,
      supportIn_append (supportIn_append (supportIn_append hSnext hSE) hSD) hSP,
      ?_, ?_, fun st ↦ ?_⟩
    · simp only [QuditCircuit.depth_append, CD, elemScaleCircuit, QuditCircuit.depth_ofGate]
      have h3t : 3 * Lother.length + 1 + 6 ≤ 7 * t := by omega
      have h7 : 7 * (rem + 1) * t = 7 * rem * t + 7 * t := by ring
      omega
    · simp only [QuditCircuit.size_append, CD, elemScaleCircuit, QuditCircuit.size_ofGate]
      have h3t : 3 * Lother.length + 1 + 6 ≤ 7 * t := by omega
      have h7 : 7 * (rem + 1) * t = 7 * rem * t + 7 * t := by ring
      omega
    · have hcomb := tracks_append (tracks_append (tracks_append (hTnext st) (hTE _))
        (tracks_elemScaleCircuit wires r uScale _)) (hTP _)
      refine tracks_congr hcomb ?_ (by simp)
      rw [applyWireMatrix_mul, applyWireMatrix_mul, applyWireMatrix_mul]
      change applyWireMatrix wires (((P * Dinv) * Einv) * Mnext) st = _
      simp only [Matrix.mul_assoc]
      rw [hprod_eq]

/-! ### 4. Singer-cycle partition of `projReps d t` via `GaloisField d t` -/

/-- **Singer-cycle partition of `projReps d t`**: for prime `d` and `1 ≤ s ≤ t`, the
`L = (projReps d t).card` projective representatives partition into `B = (L + s - 1) / s` blocks
of size `k b ≤ s`, each extended to an invertible matrix `M b ∈ GL_t(𝔽_d)` whose first `k b` rows
are nonzero scalar multiples of the block's projective representatives. -/
theorem exists_projReps_singer_partition {d s t : ℕ} [Fact (Nat.Prime d)]
    (hs : 1 ≤ s) (hst : s ≤ t) :
    let L := (projReps d t).card
    let B := (L + s - 1) / s
    ∃ (k : Fin B → ℕ) (hk : ∀ b, k b ≤ s)
      (M : Fin B → Matrix (Fin t) (Fin t) (ZMod d))
      (e : (Σ b : Fin B, Fin (k b)) ≃ {v // v ∈ projReps d t})
      (c : (Σ b : Fin B, Fin (k b)) → (ZMod d)ˣ),
      (∀ b, IsUnit (M b).det) ∧
      ∀ p : Σ b : Fin B, Fin (k b),
        M p.1 ⟨p.2.1, lt_of_lt_of_le p.2.2 (le_trans (hk p.1) hst)⟩ =
          (c p : ZMod d) • (e p).1 := by
  classical
  intro L B
  have hd : 1 < d := (Fact.out : Nat.Prime d).one_lt
  have ht0 : t ≠ 0 := by omega
  let K := GaloisField d t
  have hfinrank : Module.finrank (ZMod d) K = t := GaloisField.finrank d ht0
  let coordEquiv : K ≃ₗ[ZMod d] (Fin t → ZMod d) :=
    LinearEquiv.ofFinrankEq K (Fin t → ZMod d)
      (by rw [hfinrank, Module.finrank_pi, Fintype.card_fin])
  have : Finite K := Finite.of_equiv (Fin t → ZMod d) coordEquiv.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = d ^ t := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card d t ht0]
  have hcardUnits : Fintype.card Kˣ = d ^ t - 1 := by
    rw [Fintype.card_units, hcardK]
  -- Pick a cyclic generator `α` of `Kˣ`.
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf α = d ^ t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, hcardUnits]
  -- Any `t` consecutive powers `α^j, ..., α^(j+t-1)` are `ZMod d`-linearly independent.
  have hpowers_li : ∀ start : ℕ,
      LinearIndependent (ZMod d) (fun i : Fin t ↦ ((α ^ (start + i.1) : Kˣ) : K)) := by
    intro start
    have hli0 : LinearIndependent (ZMod d) (fun i : Fin t ↦ ((α : K) ^ i.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hnz
      push Not at hnz
      let p : Polynomial (ZMod d) := ∑ i : Fin t, Polynomial.C (g i) * Polynomial.X ^ i.1
      have hp_ne : p ≠ 0 := by
        rcases hnz with ⟨i0, hi0⟩
        intro hp0
        have hc : p.coeff i0.1 = 0 := by rw [hp0]; simp
        have hcoeff : p.coeff i0.1 = g i0 := by
          have hlin : p.coeff i0.1 =
              ∑ i : Fin t, (Polynomial.C (g i) * Polynomial.X ^ i.1).coeff i0.1 := by
            simpa only [p, Polynomial.lcoeff_apply] using
              map_sum (Polynomial.lcoeff (ZMod d) i0.1)
                (fun i : Fin t ↦ Polynomial.C (g i) * Polynomial.X ^ i.1) Finset.univ
          rw [hlin, Finset.sum_eq_single i0]
          · simp
          · intro j _ hj
            have hval : i0.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        exact hi0 (hcoeff.symm.trans hc)
      have hp_deg : p.natDegree < t := by
        have hle : p.natDegree ≤ t - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
          calc (Polynomial.C (g i) * Polynomial.X ^ i.1).natDegree
              ≤ (Polynomial.C (g i)).natDegree + (Polynomial.X ^ i.1).natDegree :=
                Polynomial.natDegree_mul_le
            _ = i.1 := by simp
            _ ≤ t - 1 := by omega
        omega
      have hp_eval : Polynomial.aeval (α : K) p = 0 := by
        simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        simpa [Algebra.smul_def] using hg
      -- Every element of `K` is `aeval α q` for some polynomial `q` of degree `< p.natDegree`.
      have hdeg_pos : 0 < p.natDegree := by
        by_contra h0
        have hp0 : p.natDegree = 0 := by omega
        have hpc := Polynomial.eq_C_of_natDegree_eq_zero hp0
        rw [hpc, Polynomial.aeval_C] at hp_eval
        have hc0 : p.coeff 0 = 0 := (algebraMap (ZMod d) K).injective (by simpa using hp_eval)
        exact hp_ne (by rw [hpc, hc0, map_zero])
      let m := p.natDegree
      let spanMap : (Fin m → ZMod d) →ₗ[ZMod d] K :=
        { toFun := fun c ↦ ∑ i : Fin m, c i • ((α : K) ^ i.1)
          map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
      have hsurj : Function.Surjective spanMap := by
        intro x
        have hex_poly : ∃ q : Polynomial (ZMod d), Polynomial.aeval (α : K) q = x := by
          by_cases hx0 : x = 0
          · subst hx0; exact ⟨0, by simp⟩
          · rcases hα (Units.mk0 x hx0) with ⟨k, hk⟩
            dsimp only at hk
            have hpow_one : α ^ (d ^ t - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
            have hdt_pos : (0 : ℤ) < (d ^ t - 1 : ℕ) := by
              have : 1 < d ^ t := one_lt_pow₀ hd ht0; omega
            let N : ℕ := k.natAbs
            have hnn : 0 ≤ k + (N : ℤ) * (d ^ t - 1 : ℕ) := by
              have h1 : -(N : ℤ) ≤ k := by dsimp [N]; omega
              nlinarith
            let e : ℕ := (k + (N : ℤ) * (d ^ t - 1 : ℕ)).toNat
            have he_eq : α ^ e = Units.mk0 x hx0 := by
              calc α ^ e = α ^ (e : ℤ) := (zpow_natCast α e).symm
                _ = α ^ (k + (N : ℤ) * (d ^ t - 1 : ℕ)) := by rw [Int.toNat_of_nonneg hnn]
                _ = α ^ k * (α ^ (d ^ t - 1)) ^ N := by
                      rw [_root_.zpow_add, mul_comm (N : ℤ), _root_.zpow_mul, zpow_natCast,
                        zpow_natCast]
                _ = α ^ k := by rw [hpow_one, one_pow, mul_one]
                _ = Units.mk0 x hx0 := hk
            refine ⟨Polynomial.X ^ e, ?_⟩
            simp only [map_pow, Polynomial.aeval_X]
            have := congr_arg Units.val he_eq
            simpa [Units.val_pow_eq_pow_val] using this
        rcases hex_poly with ⟨q, hq⟩
        have hr_deg : (q % p).natDegree < m := by
          by_cases hr0 : q % p = 0
          · rw [hr0, Polynomial.natDegree_zero]; exact hdeg_pos
          · have hlt_deg := Polynomial.degree_mod_lt q hp_ne
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp_ne] at hlt_deg
            exact WithBot.coe_lt_coe.mp hlt_deg
        refine ⟨fun i ↦ (q % p).coeff i.1, ?_⟩
        have hsum : Polynomial.aeval (α : K) (q % p) =
            ∑ i : Fin m, (q % p).coeff i.1 • ((α : K) ^ i.1) := by
          rw [Polynomial.aeval_eq_sum_range' hr_deg, ← Fin.sum_univ_eq_sum_range]
        change ∑ i : Fin m, (q % p).coeff i.1 • ((α : K) ^ i.1) = x
        rw [← hsum]
        have hdm := EuclideanDomain.div_add_mod q p
        have hev := congr_arg (Polynomial.aeval (α : K)) hdm
        simp only [map_add, map_mul, hp_eval, zero_mul, zero_add] at hev
        exact hev.trans hq
      have hle_fin : Module.finrank (ZMod d) K ≤ Module.finrank (ZMod d) (Fin m → ZMod d) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [hfinrank, Module.finrank_pi, Fintype.card_fin] at hle_fin
      omega
    -- Multiply by the unit `α^start`.
    let mulStart : K ≃ₗ[ZMod d] K :=
      LinearEquiv.ofBijective (Algebra.lmul (ZMod d) K ((α ^ start : Kˣ) : K))
        ⟨fun x y h ↦ mul_left_cancel₀ (Units.ne_zero _) h,
         fun y ↦ ⟨((α ^ start)⁻¹ : Kˣ) * y, by simp⟩⟩
    have hcomp := (hli0.map' mulStart.toLinearMap mulStart.ker)
    convert hcomp using 1
    ext i
    simp [mulStart, pow_add]
  -- `L = (d^t - 1) / (d - 1)` powers `α^0, ..., α^(L-1)` represent all `L` projective lines!
  have hL_eq : (d - 1) * L = d ^ t - 1 := mul_projReps_card d t hd
  have hL_pos : 0 < L := by
    have : 1 < d ^ t := one_lt_pow₀ hd ht0
    have : (d - 1) * L ≠ 0 := by omega
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul this)
  -- Helper: canonical projective representative and scalar of any nonzero `v : Fin t → ZMod d`.
  have hnorm_vec : ∀ j : Fin L,
      ∃ (v : {w // w ∈ projReps d t}) (u : (ZMod d)ˣ),
        coordEquiv ((α ^ j.1 : Kˣ) : K) = (u : ZMod d) • v.1 := fun j ↦ by
    have hnz : coordEquiv ((α ^ j.1 : Kˣ) : K) ≠ 0 := by
      intro h0
      exact Units.ne_zero (α ^ j.1) (coordEquiv.injective (h0.trans (map_zero coordEquiv).symm))
    have huniq := existsUnique_projRep_smul hnz
    exact ⟨⟨huniq.choose.1, huniq.choose_spec.1.1⟩,
      Units.mk0 huniq.choose.2 huniq.choose_spec.1.2.1, huniq.choose_spec.1.2.2.symm⟩
  choose projOf scalOf hproj_eq using hnorm_vec
  have hproj_inj : Function.Injective projOf := by
    intro j₁ j₂ h
    by_contra hne
    -- If `projOf j₁ = projOf j₂`, then `α^j₁` and `α^j₂` are `ZMod d`-multiples in `K`.
    have hsmul : ∃ c : (ZMod d)ˣ, ((α ^ j₁.1 : Kˣ) : K) = (c : ZMod d) • ((α ^ j₂.1 : Kˣ) : K) := by
      refine ⟨scalOf j₁ * (scalOf j₂)⁻¹, coordEquiv.injective ?_⟩
      rw [map_smul, hproj_eq j₁, hproj_eq j₂, h, smul_smul]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _),
        mul_one]
    rcases hsmul with ⟨c, hc⟩
    -- Then `(α^(j₁ - j₂))^(d - 1) = c^(d - 1) = 1`, contradicting `orderOf α = (d - 1) * L`!
    have hc_pow : (algebraMap (ZMod d) K (c : ZMod d)) ^ (d - 1) = 1 := by
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one (Units.ne_zero c), map_one]
    have hpow_eq : ((α ^ j₁.1 : Kˣ) : K) ^ (d - 1) = ((α ^ j₂.1 : Kˣ) : K) ^ (d - 1) := by
      rw [hc, Algebra.smul_def, mul_pow, hc_pow, one_mul]
    have hpow_u : (α ^ j₁.1) ^ (d - 1) = (α ^ j₂.1) ^ (d - 1) := Units.ext (by simpa using hpow_eq)
    rw [← pow_mul, ← pow_mul] at hpow_u
    have hlt_absurd : ∀ a b : Fin L, a.1 < b.1 →
        α ^ (a.1 * (d - 1)) = α ^ (b.1 * (d - 1)) → False := fun a b hlt hab ↦ by
      have hdiff_pow : α ^ ((b.1 - a.1) * (d - 1)) = 1 := by
        have hadd : b.1 * (d - 1) = a.1 * (d - 1) + (b.1 - a.1) * (d - 1) := by
          rw [← add_mul, Nat.add_sub_cancel' (le_of_lt hlt)]
        rw [hadd, pow_add] at hab
        exact mul_left_cancel (a := α ^ (a.1 * (d - 1))) (by simpa using hab.symm)
      have hdvd := orderOf_dvd_of_pow_eq_one hdiff_pow
      rw [hord, ← hL_eq] at hdvd
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
      have hlt_mul : (b.1 - a.1) * (d - 1) < (d - 1) * L := by
        rw [mul_comm (b.1 - a.1)]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_absurd j₁ j₂ hlt hpow_u
    · exact hlt_absurd j₂ j₁ hgt hpow_u.symm
  have hproj_bij : Function.Bijective projOf := by
    refine (Fintype.bijective_iff_injective_and_card projOf).mpr ⟨hproj_inj, ?_⟩
    simp [L]
  let projEquiv : Fin L ≃ {v // v ∈ projReps d t} := Equiv.ofBijective projOf hproj_bij
  -- Partition `Fin L` into `B = (L + s - 1) / s` contiguous blocks of size `k b ≤ s`.
  let k : Fin B → ℕ := fun b ↦ min s (L - b.1 * s)
  have hk : ∀ b : Fin B, k b ≤ s := fun b ↦ min_le_left _ _
  have hBL : L ≤ B * s := by
    have hdm := Nat.div_add_mod (L + s - 1) s
    have hmod := Nat.mod_lt (L + s - 1) (by omega : 0 < s)
    change L ≤ ((L + s - 1) / s) * s
    rw [mul_comm]
    omega
  have hflatIdx : ∀ p : Σ b : Fin B, Fin (k b), p.1.1 * s + p.2.1 < L := fun ⟨b, i⟩ ↦ by
    dsimp only
    have hi : i.1 < min s (L - b.1 * s) := i.2
    have hlt1 : i.1 < L - b.1 * s := lt_of_lt_of_le hi (min_le_right _ _)
    have hbl : b.1 * s < L := by
      by_contra hge; push Not at hge
      have : L - b.1 * s = 0 := by omega
      omega
    omega
  have hsigma_eq : ∀ (x y : Σ b : Fin B, Fin (k b)), x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h1 h2
    obtain rfl : b₁ = b₂ := Fin.ext h1
    exact congrArg (Sigma.mk b₁) (Fin.ext h2)
  let sigmaEquiv : (Σ b : Fin B, Fin (k b)) ≃ Fin L :=
    { toFun := fun p ↦ ⟨p.1.1 * s + p.2.1, hflatIdx p⟩
      invFun := fun j ↦
        have hqb : j.1 / s < B := by
          have : j.1 / s * s ≤ j.1 := Nat.div_mul_le_self j.1 s
          by_contra hge; push Not at hge
          have h1 : B * s ≤ (j.1 / s) * s := Nat.mul_le_mul_right s hge
          omega
        have hrm : j.1 % s < k ⟨j.1 / s, hqb⟩ := by
          simp only [k, lt_min_iff]
          have hdm := Nat.div_add_mod j.1 s
          have hlt := Nat.mod_lt j.1 (by omega : 0 < s)
          refine ⟨hlt, ?_⟩
          rw [mul_comm] at hdm
          omega
        ⟨⟨j.1 / s, hqb⟩, ⟨j.1 % s, hrm⟩⟩
      left_inv := fun ⟨b, i⟩ ↦ by
        have hi : i.1 < s := lt_of_lt_of_le i.2 (min_le_left _ _)
        have hq : (b.1 * s + i.1) / s = b.1 := by
          rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt hi, zero_add]
        have hr : (b.1 * s + i.1) % s = i.1 := by
          rw [Nat.add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
        exact hsigma_eq _ _ hq hr
      right_inv := fun j ↦ by
        ext; dsimp only
        rw [mul_comm, Nat.div_add_mod] }
  -- For each block `b`, extend its `k b ≤ s ≤ t` linearly independent vectors to a `GL_t` matrix.
  have hblockMat : ∀ b : Fin B,
      ∃ M : Matrix (Fin t) (Fin t) (ZMod d), IsUnit M.det ∧
        ∀ i : Fin (k b),
          M ⟨i.1, lt_of_lt_of_le i.2 (le_trans (hk b) hst)⟩ =
            coordEquiv ((α ^ (b.1 * s + i.1) : Kˣ) : K) := by
    intro b
    let v : Fin t → (Fin t → ZMod d) := fun i ↦ coordEquiv ((α ^ (b.1 * s + i.1) : Kˣ) : K)
    have hv_li : LinearIndependent (ZMod d) v :=
      (hpowers_li (b.1 * s)).map' coordEquiv.toLinearMap coordEquiv.ker
    let M : Matrix (Fin t) (Fin t) (ZMod d) := Matrix.of v
    have hMdet : IsUnit M.det := by
      have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
      have hcard : Fintype.card (Fin t) = Module.finrank (ZMod d) (Fin t → ZMod d) := by
        simp
      let basisV : Module.Basis (Fin t) (ZMod d) (Fin t → ZMod d) :=
        basisOfLinearIndependentOfCardEqFinrank hv_li hcard
      have hM_eq : M = ((Pi.basisFun (ZMod d) (Fin t)).toMatrix basisV).transpose := by
        ext i j; simp [M, basisV, Module.Basis.toMatrix_apply]
      rw [hM_eq, Matrix.det_transpose]
      exact (Pi.basisFun (ZMod d) (Fin t)).isUnit_det basisV
    exact ⟨M, hMdet, fun i ↦ rfl⟩
  choose M hM hMrow using hblockMat
  refine ⟨k, hk, M, sigmaEquiv.trans projEquiv, fun p ↦ scalOf (sigmaEquiv p), hM, fun p ↦ ?_⟩
  rw [hMrow p.1 p.2]
  exact hproj_eq (sigmaEquiv p)

end Papers.arxiv_2504_12710
