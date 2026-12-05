module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.TraceFormula

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Serre.Reduction

/-!
# Finite Serre Graph Spanning-Tree, Matrix-Squaring, and Bitmask Evaluation Helpers

Shared computational machinery used across the paper's concrete graph examples (`G₁`, `G₂`):
depth-certified spanning trees (`mkSpanningTreeOfDepth`, `mkFinSpanningTree`), fast row-major
integer list matrix squaring (`matTracePow8List`, `matTracePow9List`) with proofs matching
`Matrix.trace` of powers, finite Serre graph constructor `mkFinSerreGraph`, and pointwise
`ZMod 2` co-tree bitmask trace reductions (`zmodTwo_coTree_trace_pointwise`).

## Main declarations

* `mkSpanningTreeOfDepth`, `mkFinSpanningTree`: constructive depth-certificate spanning trees.
* `toListMat`, `dotList`, `transposeList`, `matMulRows`, `matMulList`, `matTraceMulList`,
  `matTracePow8List`, `matTracePow9List`, `trace_pow8_eq_matTracePow8List`,
  `trace_pow9_eq_matTracePow9List`, `trace_pow_map_intCast`: list matrix power traces.
* `maskBit`, `maskPopSign`, `mkFinSerreGraph`, `coTreeBitChain`, `finSerreDartSign`,
  `finSerreIntEdge`, `finSerreIntVert`, `zmodTwo_coTree_trace_pointwise`: finite Serre graphs
  and co-tree bitmask trace correspondence.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Computational infrastructure supporting Section 5
  and Section 6.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat Papers.arxiv_2502_02915

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-! ### Constructive Depth-Certificate Spanning Trees -/

private theorem isTree_of_depth (Γ' : SerreGraph) (v₀ : Γ'.V) (depth : Γ'.V → ℕ)
    (hroot : ∀ v, depth v = 0 ↔ v = v₀)
    (hparent : ∀ v, v ≠ v₀ → ∃ e : Γ'.E, Γ'.tgt e = v ∧ depth (Γ'.src e) + 1 = depth v)
    (hstep : ∀ e : Γ'.E,
      depth (Γ'.tgt e) = depth (Γ'.src e) + 1 ∨ depth (Γ'.src e) = depth (Γ'.tgt e) + 1)
    (hup_inj : ∀ e f : Γ'.E, Γ'.tgt e = Γ'.tgt f →
      depth (Γ'.src e) < depth (Γ'.tgt e) → depth (Γ'.src f) < depth (Γ'.tgt f) → e = f) :
    Γ'.IsTree := by
  have hreach : ∀ n v, depth v = n → Nonempty (Γ'.Path v₀ v) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv; by_cases hv₀ : v = v₀
      · subst hv₀; exact ⟨.nil⟩
      · obtain ⟨e, he_tgt, he_dep⟩ := hparent v hv₀
        obtain ⟨p⟩ := ih (depth (Γ'.src e)) (by omega) _ rfl; exact ⟨p.cons ⟨e, rfl, he_tgt⟩⟩
  have hmon : ∀ {v : Γ'.V} (p : Γ'.Path v₀ v), Path.IsReduced Γ' p →
      depth v = p.length ∧
        ∀ {w : Γ'.V} (q : Γ'.Path v₀ w) (e : w ⟶ v), p = q.cons e → depth w < depth v := by
    intro v p; induction p with
    | nil => refine fun _ => ⟨(hroot v₀).mpr rfl, fun q e h => by cases h⟩
    | @cons _ c q f ih =>
      intro hp; have hq := ih (Path.IsReduced.of_cons Γ' hp)
      have hlen : depth c = (q.cons f).length := by
        cases q with
        | nil =>
          have hb0 : depth v₀ = 0 := (hroot v₀).mpr rfl
          have hf := hstep f.1; rw [f.2.1, f.2.2, hb0] at hf
          simp only [Quiver.Path.length_cons, Quiver.Path.length_nil]; omega
        | @cons a b r e =>
          obtain ⟨_, hne⟩ := (Path.isReduced_cons_cons Γ' r e f).mp hp
          have hup_e : depth (Γ'.src e.1) < depth (Γ'.tgt e.1) := by
            rw [e.2.1, e.2.2]; exact hq.2 r e rfl
          rcases hstep f.1 with h | h
          · rw [f.2.1, f.2.2] at h; simp [h, hq.1]
          · exfalso; apply hne
            have hup_rf : depth (Γ'.src (Γ'.rev f.1)) < depth (Γ'.tgt (Γ'.rev f.1)) := by
              rw [f.2.1, f.2.2] at h; rw [Γ'.src_rev, Γ'.tgt_rev, f.2.1, f.2.2]; omega
            have heq := hup_inj e.1 (Γ'.rev f.1)
              (by rw [Γ'.tgt_rev]; exact e.2.2.trans f.2.1.symm) hup_e hup_rf
            rw [heq, Γ'.rev_rev]
      refine ⟨hlen, fun {w} q' e' heq => ?_⟩; cases heq; rw [hq.1, hlen]; simp
  have huniq : ∀ {v : Γ'.V} (p₁ p₂ : Γ'.Path v₀ v),
      Path.IsReduced Γ' p₁ → Path.IsReduced Γ' p₂ → p₁ = p₂ := by
    intro v p₁; induction p₁ with
    | nil =>
      intro p₂ _ hp₂
      exact (Quiver.Path.eq_nil_of_length_zero p₂
        ((hmon p₂ hp₂).1.symm.trans ((hroot v₀).mpr rfl))).symm
    | @cons b₁ c q₁ f₁ ih =>
      intro p₂ hp₁ hp₂; have hlen₁ := (hmon (q₁.cons f₁) hp₁).1
      cases p₂ with
      | nil => rw [(hroot v₀).mpr rfl] at hlen₁; simp at hlen₁
      | @cons b₂ c q₂ f₂ =>
        have hf_eq : f₁.1 = f₂.1 := hup_inj f₁.1 f₂.1 (f₁.2.2.trans f₂.2.2.symm)
          (by rw [f₁.2.1, f₁.2.2]; exact (hmon (q₁.cons f₁) hp₁).2 q₁ f₁ rfl)
          (by rw [f₂.2.1, f₂.2.2]; exact (hmon (q₂.cons f₂) hp₂).2 q₂ f₂ rfl)
        have hb_eq : b₁ = b₂ := f₁.2.1.symm.trans ((congrArg Γ'.src hf_eq).trans f₂.2.1)
        subst hb_eq
        rw [show f₁ = f₂ from Subtype.ext hf_eq,
          ih q₂ (Path.IsReduced.of_cons Γ' hp₁) (Path.IsReduced.of_cons Γ' hp₂)]
  refine (isTree_iff Γ').mpr ⟨(connected_iff Γ').mpr ⟨⟨v₀⟩, (preconnected_iff Γ').mpr fun a b =>
    let ⟨pa⟩ := hreach _ a rfl; let ⟨pb⟩ := hreach _ b rfl; ⟨pa.reverse.comp pb⟩⟩,
    (isAcyclic_iff Γ').mpr fun u c hc => ?_⟩
  obtain ⟨p₀⟩ := hreach _ u rfl
  have hr : Path.reduce Γ' (p₀.comp c) = Path.reduce Γ' p₀ :=
    huniq _ _ (Path.isReduced_reduce Γ' _) (Path.isReduced_reduce Γ' _)
  calc c = Path.reduce Γ' ((p₀.reverse.comp p₀).comp c) := by
        rw [← Path.reduce_comp_reduce_left, Path.reduce_reverse_comp, Quiver.Path.nil_comp,
          Path.reduce_eq_self_of_isReduced Γ' c hc]
    _ = Path.reduce Γ' (p₀.reverse.comp (Path.reduce Γ' (p₀.comp c))) := by
        rw [Quiver.Path.comp_assoc, Path.reduce_comp_reduce_right]
    _ = Path.reduce Γ' (p₀.reverse.comp p₀) := by rw [hr, Path.reduce_comp_reduce_right]
    _ = Quiver.Path.nil := Path.reduce_reverse_comp Γ' p₀

/-- Constructs a `SerreGraph.SpanningTree` from a root vertex, depth function, and unique-parent
certificates on a reverse-closed dart set `S`. -/
def mkSpanningTreeOfDepth (Γ : SerreGraph) (S : Set Γ.E) (hS : ∀ e ∈ S, Γ.rev e ∈ S)
    (v₀ : Γ.V) (depth : Γ.V → ℕ) (hroot : ∀ v, depth v = 0 ↔ v = v₀)
    (hparent : ∀ v, v ≠ v₀ → ∃ e : S, Γ.tgt e.1 = v ∧ depth (Γ.src e.1) + 1 = depth v)
    (hstep : ∀ e : S,
      depth (Γ.tgt e.1) = depth (Γ.src e.1) + 1 ∨ depth (Γ.src e.1) = depth (Γ.tgt e.1) + 1)
    (hup_inj : ∀ e f : S, Γ.tgt e.1 = Γ.tgt f.1 →
      depth (Γ.src e.1) < depth (Γ.tgt e.1) → depth (Γ.src f.1) < depth (Γ.tgt f.1) → e = f) :
    Γ.SpanningTree where
  darts := S
  rev_mem := hS
  isTree := isTree_of_depth (Γ.restrict S hS) v₀ depth hroot hparent hstep hup_inj

/-- Unfolding characterization of `(mkSpanningTreeOfDepth ...).darts`. -/
@[simp]
theorem mkSpanningTreeOfDepth_darts (Γ : SerreGraph) (S : Set Γ.E)
    (hS : ∀ e ∈ S, Γ.rev e ∈ S) (v₀ : Γ.V) (depth : Γ.V → ℕ)
    (hroot : ∀ v, depth v = 0 ↔ v = v₀)
    (hparent : ∀ v, v ≠ v₀ → ∃ e : S, Γ.tgt e.1 = v ∧ depth (Γ.src e.1) + 1 = depth v)
    (hstep : ∀ e : S,
      depth (Γ.tgt e.1) = depth (Γ.src e.1) + 1 ∨ depth (Γ.src e.1) = depth (Γ.tgt e.1) + 1)
    (hup_inj : ∀ e f : S, Γ.tgt e.1 = Γ.tgt f.1 →
      depth (Γ.src e.1) < depth (Γ.tgt e.1) → depth (Γ.src f.1) < depth (Γ.tgt f.1) → e = f) :
    (mkSpanningTreeOfDepth Γ S hS v₀ depth hroot hparent hstep hup_inj).darts = S := by
  unfold mkSpanningTreeOfDepth; rfl

/-- Constructs a `SerreGraph.SpanningTree` via a finite enumeration `subTo : Fin sE → Γ.E` of the
tree darts `S`, suitable for `decide` checks on finite graphs. -/
def mkFinSpanningTree (Γ : SerreGraph) {sE : ℕ} (S : Set Γ.E)
    (hrev : ∀ e ∈ S, Γ.rev e ∈ S) (v₀ : Γ.V) (depth : Γ.V → ℕ) (subTo : Fin sE → Γ.E)
    (hmem : ∀ i : Fin sE, subTo i ∈ S) (hsurj : ∀ e : S, ∃ i : Fin sE, subTo i = e.1)
    (hroot : ∀ v, depth v = 0 ↔ v = v₀)
    (hparent : ∀ v, v ≠ v₀ → ∃ i : Fin sE,
      Γ.src (Γ.rev (subTo i)) = v ∧ depth (Γ.src (subTo i)) + 1 = depth v)
    (hstep : ∀ i : Fin sE,
      depth (Γ.src (Γ.rev (subTo i))) = depth (Γ.src (subTo i)) + 1 ∨
        depth (Γ.src (subTo i)) = depth (Γ.src (Γ.rev (subTo i))) + 1)
    (hup : ∀ a b : Fin sE, Γ.src (Γ.rev (subTo a)) = Γ.src (Γ.rev (subTo b)) →
      depth (Γ.src (subTo a)) < depth (Γ.src (Γ.rev (subTo a))) →
      depth (Γ.src (subTo b)) < depth (Γ.src (Γ.rev (subTo b))) → subTo a = subTo b) :
    Γ.SpanningTree :=
  mkSpanningTreeOfDepth Γ S hrev v₀ depth hroot
    (fun v hv => let ⟨i, h1, h2⟩ := hparent v hv; ⟨⟨subTo i, hmem i⟩, by rwa [Γ.tgt_def], h2⟩)
    (fun e => let ⟨i, hi⟩ := hsurj e; by rw [Γ.tgt_def, ← hi]; exact hstep i)
    (fun e f h1 h2 h3 => by
      obtain ⟨i, hi⟩ := hsurj e; obtain ⟨j, hj⟩ := hsurj f
      simp only [Γ.tgt_def] at h1 h2 h3
      rw [← hi] at h1 h2
      rw [← hj] at h1 h3
      exact Subtype.ext (hi.symm.trans ((hup i j h1 h2 h3).trans hj)))

/-- Unfolding characterization of `(mkFinSpanningTree ...).darts`. -/
@[simp]
theorem mkFinSpanningTree_darts (Γ : SerreGraph) {sE : ℕ} (S : Set Γ.E)
    (hrev : ∀ e ∈ S, Γ.rev e ∈ S) (v₀ : Γ.V) (depth : Γ.V → ℕ) (subTo : Fin sE → Γ.E)
    (hmem : ∀ i : Fin sE, subTo i ∈ S) (hsurj : ∀ e : S, ∃ i : Fin sE, subTo i = e.1)
    (hroot : ∀ v, depth v = 0 ↔ v = v₀)
    (hparent : ∀ v, v ≠ v₀ → ∃ i : Fin sE,
      Γ.src (Γ.rev (subTo i)) = v ∧ depth (Γ.src (subTo i)) + 1 = depth v)
    (hstep : ∀ i : Fin sE,
      depth (Γ.src (Γ.rev (subTo i))) = depth (Γ.src (subTo i)) + 1 ∨
        depth (Γ.src (subTo i)) = depth (Γ.src (Γ.rev (subTo i))) + 1)
    (hup : ∀ a b : Fin sE, Γ.src (Γ.rev (subTo a)) = Γ.src (Γ.rev (subTo b)) →
      depth (Γ.src (subTo a)) < depth (Γ.src (Γ.rev (subTo a))) →
      depth (Γ.src (subTo b)) < depth (Γ.src (Γ.rev (subTo b))) → subTo a = subTo b) :
    (mkFinSpanningTree Γ S hrev v₀ depth subTo hmem hsurj hroot hparent hstep hup).darts = S := by
  unfold mkFinSpanningTree; exact mkSpanningTreeOfDepth_darts ..

/-! ### Fast Integer List Matrix Powers for `decide` -/

/-- Converts an `n × n` integer matrix into a row-major `List (List ℤ)`. -/
@[expose] def toListMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => M i j

/-- Dot product of two integer lists for row-major matrix multiplication. -/
@[expose] def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

/-- Transposes a `List (List ℤ)` matrix structurally without `List.ofFn` duplication. -/
@[expose] def transposeList : List (List ℤ) → List (List ℤ)
  | [] => []
  | [r] => r.map fun x => [x]
  | r :: rs => List.zipWith List.cons r (transposeList rs)

/-- Multiplies each row of `A` against pre-transposed columns `BT`. -/
@[expose] def matMulRows (BT : List (List ℤ)) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: rs => (BT.map (dotList r)) :: matMulRows BT rs

/-- Row-major integer list matrix multiplication for `decide`. -/
@[expose] def matMulList (A B : List (List ℤ)) : List (List ℤ) :=
  matMulRows (transposeList B) A

/-- Computes the trace of the product of two `List (List ℤ)` matrices. -/
@[expose] def matTraceMulList (A B : List (List ℤ)) : ℤ :=
  (List.zipWith dotList A (transposeList B)).foldl (· + ·) 0

/-- Computes the trace of `A ^ 8` for a `List (List ℤ)` matrix without building `A ^ 8`. -/
@[expose] def matTracePow8List (A : List (List ℤ)) : ℤ :=
  let M2 := matMulList A A
  let M4 := matMulList M2 M2
  matTraceMulList M4 M4

/-- Computes the trace of `A ^ 9` for a `List (List ℤ)` matrix via repeated squaring. -/
@[expose] def matTracePow9List (A : List (List ℤ)) : ℤ :=
  let M2 := matMulList A A
  let M4 := matMulList M2 M2
  let M8 := matMulList M4 M4
  matTraceMulList M8 A

private theorem finRange_foldl_eq_univ_sum {n : ℕ} (f : Fin n → ℤ) :
    (List.finRange n).foldl (fun s k => s + f k) 0 = ∑ k : Fin n, f k := by
  have hfold : ∀ (l : List (Fin n)) (init : ℤ),
      l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  have hfr : List.finRange n = List.ofFn id := List.ext_getElem (by simp) (by simp)
  rw [hfold, zero_add, hfr, List.map_ofFn, Function.comp_id, List.sum_ofFn]

private theorem dotList_ofFn : ∀ {n : ℕ} (f g : Fin n → ℤ),
    dotList (List.ofFn f) (List.ofFn g) = ∑ k : Fin n, f k * g k
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, dotList, Fin.sum_univ_succ,
      dotList_ofFn (fun i => f i.succ) (fun i => g i.succ)]

private theorem foldl_add_eq_sum : ∀ (l : List ℤ) (init : ℤ),
    l.foldl (· + ·) init = init + l.sum
  | [], _ => by simp
  | _ :: xs, init => by rw [List.foldl_cons, foldl_add_eq_sum xs, List.sum_cons]; ring

private theorem zipWith_ofFn {α β γ : Type*} (f : α → β → γ) :
    ∀ {n : ℕ} (a : Fin n → α) (b : Fin n → β),
      List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i)
  | 0, _, _ => rfl
  | _ + 1, a, b => by simp [List.ofFn_succ, zipWith_ofFn]

private theorem transposeList_ofFn_succ : ∀ (k n : ℕ) (f : Fin (k + 1) → Fin n → ℤ),
    transposeList (List.ofFn fun i => List.ofFn fun j => f i j) =
      List.ofFn fun j => List.ofFn fun i => f i j
  | 0, n, f => by
    simp only [List.ofFn_succ, List.ofFn_zero, transposeList, List.map_ofFn, Function.comp_def]
  | k + 1, n, f => by
    have hne : (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j => f i.succ j) ≠ [] := by
      intro h; have hl := congrArg List.length h; simp at hl
    have hcons : ∀ (r : List ℤ) (rs : List (List ℤ)), rs ≠ [] →
        transposeList (r :: rs) = List.zipWith List.cons r (transposeList rs) := by
      intro r rs hrs; cases rs with
      | nil => exact absurd rfl hrs
      | cons _ _ => rfl
    rw [List.ofFn_succ, hcons _ _ hne, transposeList_ofFn_succ k n (fun i j => f i.succ j),
      zipWith_ofFn]
    congr 1; funext j; exact (List.ofFn_succ (f := fun i => f i j)).symm

private theorem transposeList_toListMat : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ),
    transposeList (toListMat B) = toListMat Bᵀ
  | 0, _ => rfl
  | k + 1, B => transposeList_ofFn_succ k (k + 1) B

private theorem matMulRows_eq_map (BT : List (List ℤ)) :
    ∀ A : List (List ℤ), matMulRows BT A = A.map fun rowA => BT.map (dotList rowA)
  | [] => rfl
  | _ :: rs => by simp [matMulRows, matMulRows_eq_map BT rs]

private theorem matMulList_toListMat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matMulList (toListMat A) (toListMat B) = toListMat (A * B) := by
  rw [matMulList, matMulRows_eq_map, transposeList_toListMat]
  simp only [toListMat, List.map_ofFn, Function.comp_def, dotList_ofFn,
    Matrix.transpose_apply, Matrix.mul_apply]

private theorem matTraceMulList_toListMat : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ),
    matTraceMulList (toListMat A) (toListMat B) = (A * B).trace
  | 0, _, _ => rfl
  | k + 1, A, B => by
    dsimp only [matTraceMulList]; rw [transposeList_toListMat]
    simp only [toListMat, zipWith_ofFn, dotList_ofFn, foldl_add_eq_sum, zero_add, List.sum_ofFn,
      Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Expresses `(M ^ 8).trace` as `matTracePow8List (toListMat M)`. -/
theorem trace_pow8_eq_matTracePow8List {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M ^ 8).trace = matTracePow8List (toListMat M) := by
  rw [matTracePow8List, matMulList_toListMat, matMulList_toListMat, matTraceMulList_toListMat]
  congr 1; simp [pow_succ, pow_zero, Matrix.mul_assoc]

/-- Expresses `(M ^ 9).trace` as `matTracePow9List (toListMat M)`. -/
theorem trace_pow9_eq_matTracePow9List {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M ^ 9).trace = matTracePow9List (toListMat M) := by
  rw [matTracePow9List, matMulList_toListMat, matMulList_toListMat, matMulList_toListMat,
    matTraceMulList_toListMat]
  congr 1; rw [show (9 : ℕ) = (2 + 2) + (2 + 2) + 1 by decide, pow_add, pow_add, pow_add, pow_two,
    pow_one, Matrix.mul_assoc]

/-- Trace of a power of an integer matrix cast to `ℂ`. -/
theorem trace_pow_map_intCast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    ((M.map (Int.cast : ℤ → ℂ)) ^ k).trace = ((M ^ k).trace : ℂ) := by
  have hmap : M.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix M := by ext i j; simp
  rw [hmap, ← map_pow]; simp [Matrix.trace, Int.cast_sum]

/-! ### Finite Serre Graphs and Co-Tree Bitmask Trace Correspondence -/

/-- Bit `i` of bitmask `m : Fin k`. -/
@[expose] def maskBit (k g : ℕ) (m : Fin k) (i : Fin g) : Bool := (m.1 >>> i.1) % 2 == 1

/-- Parity sign `(-1)^{popcount(m)}` of a `g`-bit mask `m : Fin k`. -/
@[expose] def maskPopSign (k g : ℕ) (m : Fin k) : ℤ :=
  if ((List.finRange g).foldl (fun s (i : Fin g) => s + (m.1 >>> i.1) % 2) 0) % 2 == 1 then -1
  else 1

/-- Finite `SerreGraph` constructed from a source vertex table `srcTab : Fin dE → Fin nV`. -/
abbrev mkFinSerreGraph (nV m dE : ℕ) (hdE : dE = 2 * m)
    (srcTab : Fin dE → Fin nV) : SerreGraph where
  V := Fin nV
  E := Fin dE
  src := srcTab
  rev d := ⟨(d.1 + m) % dE, Nat.mod_lt _ (Nat.zero_lt_of_lt d.2)⟩
  rev_rev d := Fin.ext (by
    dsimp; rw [Nat.mod_add_mod, show d.1 + m + m = d.1 + dE by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt d.2])
  rev_ne d h := by
    have hv := congrArg Fin.val h; dsimp at hv
    by_cases hd : d.1 < m
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show d.1 + m = (d.1 - m) + dE by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Scoped finiteness of undirected edges of `mkFinSerreGraph`. -/
noncomputable scoped instance instFintypeMkFinSerreGraphEdge (nV m dE : ℕ) (hdE : dE = 2 * m)
    (srcTab : Fin dE → Fin nV) :
    Fintype (mkFinSerreGraph nV m dE hdE srcTab).Edge :=
  @instFintypeEdge (mkFinSerreGraph nV m dE hdE srcTab) (inferInstanceAs (Fintype (Fin dE)))

/-- Scoped decidable equality on undirected edges of `mkFinSerreGraph`. -/
noncomputable scoped instance instDecidableEqMkFinSerreGraphEdge (nV m dE : ℕ)
    (hdE : dE = 2 * m) (srcTab : Fin dE → Fin nV) :
    DecidableEq (mkFinSerreGraph nV m dE hdE srcTab).Edge :=
  instDecidableEqEdge _

/-- Equivalence between bitmasks `Fin k` and `edgeSubmodChain Γ (coTreeEdges Γ T)` via
`bitEquiv` and `coEquiv`. -/
noncomputable def coTreeBitChain {Γ : SerreGraph} {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] (T : Γ.SpanningTree)
    {g k : ℕ} (coEquiv : Fin g ≃ ↥(O \ T.darts)) (bitEquiv : Fin k ≃ (Fin g → ZMod 2)) :
    Fin k ≃ edgeSubmodChain Γ (coTreeEdges Γ T) :=
  ((bitEquiv.trans (Equiv.arrowCongr coEquiv (Equiv.refl (ZMod 2)))).trans
    (submodChainEquivFun Γ hO (ZMod 2) Set.sdiff_subset).symm.toEquiv).trans
    (LinearEquiv.ofEq _ _ (submodChain_coTree_zmodTwo_eq Γ hO T)).toEquiv

/-- Coordinate evaluation of `coTreeBitChain` on a co-tree dart `coEquiv j`. -/
@[simp]
theorem coTreeBitChain_coord {Γ : SerreGraph} {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (T : Γ.SpanningTree)
    {g k : ℕ} (coEquiv : Fin g ≃ ↥(O \ T.darts)) (bitEquiv : Fin k ≃ (Fin g → ZMod 2))
    (x : Fin k) (j : Fin g) :
    chain₁ZModTwoEquivEdge Γ (coTreeBitChain hO T coEquiv bitEquiv x).1
      (Γ.edge (coEquiv j).1) = bitEquiv x j := by
  let γs : submodChain Γ (ZMod 2) (O \ T.darts) :=
    (submodChainEquivFun Γ hO (ZMod 2) Set.sdiff_subset).symm
      (Equiv.arrowCongr coEquiv (Equiv.refl (ZMod 2)) (bitEquiv x))
  have heq : (coTreeBitChain hO T coEquiv bitEquiv x).1 = γs.1 := rfl
  have hev := congrFun ((submodChainEquivFun Γ hO (ZMod 2) Set.sdiff_subset).apply_symm_apply
    (Equiv.arrowCongr coEquiv (Equiv.refl (ZMod 2)) (bitEquiv x))) (coEquiv j)
  rw [heq, chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun Γ hO _ ⟨(coEquiv j).1, (coEquiv j).2.1⟩,
    ← submodChainEquivFun_apply Γ hO (ZMod 2) Set.sdiff_subset γs (coEquiv j)]
  simpa [γs] using hev

/-- Sign `(±1 : ℤ)` assigned to dart `d` by co-tree bitmask `x`. -/
@[expose] def finSerreDartSign (m dE : ℕ) {g k : ℕ} (hm : 0 < m)
    (coLookup : Fin m → Option (Fin g)) (x : Fin k) (d : Fin dE) : ℤ :=
  match coLookup ⟨d.1 % m, Nat.mod_lt _ hm⟩ with
  | some j => if maskBit k g x j then -1 else 1 | none => 1

/-- Integer twisted edge adjacency matrix of a `mkFinSerreGraph` for co-tree bitmask `x`. -/
@[expose] def finSerreIntEdge (nV m dE : ℕ) (hdE : dE = 2 * m) (hm : 0 < m)
    (srcTab : Fin dE → Fin nV) {g k : ℕ} (coLookup : Fin m → Option (Fin g)) (x : Fin k) :
    Matrix (Fin dE) (Fin dE) ℤ :=
  Matrix.of fun d₁ d₂ =>
    if (d₂.1 != (d₁.1 + m) % dE) &&
        ((srcTab ⟨(d₁.1 + m) % dE, Nat.mod_lt _ (by omega)⟩).1 == (srcTab d₂).1) then
      finSerreDartSign m dE hm coLookup x d₁ else 0

/-- Integer twisted vertex adjacency matrix of a `mkFinSerreGraph` for co-tree bitmask `x`. -/
@[expose] def finSerreIntVert (nV m dE : ℕ) (hdE : dE = 2 * m) (hm : 0 < m)
    (srcTab : Fin dE → Fin nV) {g k : ℕ} (coLookup : Fin m → Option (Fin g)) (x : Fin k) :
    Matrix (Fin nV) (Fin nV) ℤ :=
  Matrix.of fun u v =>
    (List.finRange dE).foldl (fun s (d : Fin dE) =>
      s + if ((srcTab d).1 == u.1) &&
          ((srcTab ⟨(d.1 + m) % dE, Nat.mod_lt _ (by omega)⟩).1 == v.1) then
        finSerreDartSign m dE hm coLookup x d else 0) 0

/-- Pointwise sign and twisted edge/vertex trace correspondence between `coTreeBitChain` and
integer matrices `finSerreIntEdge`/`finSerreIntVert` on `mkFinSerreGraph`. -/
theorem zmodTwo_coTree_trace_pointwise (nV m dE : ℕ) {g k : ℕ} (hdE : dE = 2 * m)
    (hm : 0 < m) (srcTab : Fin dE → Fin nV)
    (O : Set (mkFinSerreGraph nV m dE hdE srcTab).E)
    (hO : (mkFinSerreGraph nV m dE hdE srcTab).IsOrientation O)
    (hO_iff : ∀ d : Fin dE, (d : (mkFinSerreGraph nV m dE hdE srcTab).E) ∈ O ↔ d.1 < m)
    (T : (mkFinSerreGraph nV m dE hdE srcTab).SpanningTree)
    (coEquiv : Fin g ≃ ↥(O \ T.darts)) (coLookup : Fin m → Option (Fin g))
    (hco_some : ∀ (i : Fin m) (j : Fin g), coLookup i = some j ↔
      Fin.val (coEquiv j).1 = i.1)
    (bitEquiv : Fin k ≃ (Fin g → ZMod 2))
    (hbit : ∀ (x : Fin k) (j : Fin g), bitEquiv x j = if maskBit k g x j then 1 else 0)
    (hsigma : ∀ x : Fin k, ((-1 : ℤ) ^ (∑ j : Fin g, bitEquiv x j).val) = maskPopSign k g x)
    (l : ℕ) (x : Fin k) :
    (-1 : ℂ) ^ (sigmaZModTwo (mkFinSerreGraph nV m dE hdE srcTab)
        (coTreeBitChain hO T coEquiv bitEquiv x).1).val = (maskPopSign k g x : ℂ) ∧
      ((twistedEdgeAdjZModTwo (mkFinSerreGraph nV m dE hdE srcTab)
        (coTreeBitChain hO T coEquiv bitEquiv x).1) ^ l).trace =
        ((finSerreIntEdge nV m dE hdE hm srcTab coLookup x ^ l).trace : ℂ) ∧
      ((twistedVertexAdjZModTwo (mkFinSerreGraph nV m dE hdE srcTab)
        (coTreeBitChain hO T coEquiv bitEquiv x).1) ^ l).trace =
        ((finSerreIntVert nV m dE hdE hm srcTab coLookup x ^ l).trace : ℂ) := by
  classical
  let Γ := mkFinSerreGraph nV m dE hdE srcTab
  let γ := (coTreeBitChain hO T coEquiv bitEquiv x).1
  let dartSign := finSerreDartSign m dE hm coLookup x
  let intEdge := finSerreIntEdge nV m dE hdE hm srcTab coLookup x
  let intVert := finSerreIntVert nV m dE hdE hm srcTab coLookup x
  let chainEq := coTreeBitChain hO T coEquiv bitEquiv
  let domEquiv : (Fin g → ZMod 2) ≃ (↥(O \ T.darts) → ZMod 2) :=
    Equiv.arrowCongr coEquiv (Equiv.refl (ZMod 2))
  have hcoord : ∀ i : Fin m,
      chainEquivFun Γ hO (ZMod 2) γ ⟨⟨i.1, by omega⟩, (hO_iff _).mpr i.2⟩ =
        match coLookup i with | some j => bitEquiv x j | none => 0 := fun i => by
    let γs : submodChain Γ (ZMod 2) (O \ T.darts) :=
      ⟨γ, (submodChain_coTree_zmodTwo_eq Γ hO T).symm ▸ (chainEq x).2⟩
    have hγs_eq : γs = (submodChainEquivFun Γ hO (ZMod 2) Set.sdiff_subset).symm
        (domEquiv (bitEquiv x)) := Subtype.ext rfl
    cases hcl : coLookup i with
    | some j =>
      have heq_e : (coEquiv j).1 = (⟨i.1, by omega⟩ : Fin dE) := Fin.ext ((hco_some i j).mp hcl)
      have hmem : (⟨i.1, by omega⟩ : Fin dE) ∈ O \ T.darts := heq_e ▸ (coEquiv j).2
      have hev := congrFun ((submodChainEquivFun Γ hO (ZMod 2) Set.sdiff_subset).apply_symm_apply
        (domEquiv (bitEquiv x))) ⟨⟨i.1, by omega⟩, hmem⟩
      rw [← submodChainEquivFun_apply Γ hO (ZMod 2) Set.sdiff_subset γs ⟨⟨i.1, by omega⟩, hmem⟩,
        hγs_eq]
      exact hev.trans (congrArg (bitEquiv x) (coEquiv.injective
        (by rw [coEquiv.apply_symm_apply]; exact Subtype.ext heq_e.symm)))
    | none =>
      refine (mem_submodChain_iff Γ hO (ZMod 2) Set.sdiff_subset γs.1).mp γs.2 _ fun hmem => ?_
      have h2 := (hco_some i (coEquiv.symm ⟨⟨i.1, by omega⟩, hmem⟩)).mpr
        (congrArg (fun u => Fin.val u.1) (coEquiv.apply_symm_apply _))
      rw [hcl] at h2; cases h2
  have hchar : ∀ d : Fin dE,
      twistChar Γ hO 2 γ (dartChain Γ (ZMod 2) d) = (dartSign d : ℂ) := fun d => by
    by_cases hd : d.1 < m
    · rw [twistChar_two, chainPair_dartChain_right_of_mem Γ hO (ZMod 2) _ ((hO_iff d).mpr hd),
        hcoord ⟨d.1, hd⟩]
      dsimp only [dartSign, finSerreDartSign]; simp only [Nat.mod_eq_of_lt hd]
      cases coLookup ⟨d.1, hd⟩ with
      | none => simp
      | some j => dsimp only; rw [hbit]; cases maskBit k g x j <;> simp [ZMod.val_one]
    · have hlt_sub : d.1 - m < m := by omega
      have hmod_d : d.1 % m = d.1 - m := by
        conv_lhs => rw [show d.1 = (d.1 - m) + m by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
      have hrev_eq : Γ.rev d = (⟨d.1 - m, by omega⟩ : Fin dE) := Fin.ext (by
        dsimp [Γ, mkFinSerreGraph]
        rw [show d.1 + m = (d.1 - m) + dE by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      rw [← dartChain_rev_zmodTwo Γ d, hrev_eq, twistChar_two,
        chainPair_dartChain_right_of_mem Γ hO (ZMod 2) _ ((hO_iff _).mpr hlt_sub),
        hcoord ⟨d.1 - m, hlt_sub⟩]
      dsimp only [dartSign, finSerreDartSign]; simp only [hmod_d]
      cases coLookup ⟨d.1 - m, hlt_sub⟩ with
      | none => simp
      | some j => dsimp only; rw [hbit]; cases maskBit k g x j <;> simp [ZMod.val_one]
  have hsig : (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val = (maskPopSign k g x : ℂ) := by
    let oEq : Fin m ≃ O :=
      { toFun := fun i => ⟨⟨i.1, by omega⟩, (hO_iff _).mpr i.2⟩
        invFun := fun e => ⟨Fin.val e.1, (hO_iff e.1).mp e.2⟩
        left_inv := fun _ => Fin.ext rfl, right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    rw [sigmaZModTwo_eq_chainPair_allOnes Γ hO, chainPair_apply]
    simp only [chainEquivFun_allOnes, mul_one]; rw [← Equiv.sum_comp oEq]
    have hsum_eq : (∑ i : Fin m, chainEquivFun Γ hO (ZMod 2) γ (oEq i)) =
        ∑ j : Fin g, bitEquiv x j := by
      have hterm : ∀ i : Fin m, chainEquivFun Γ hO (ZMod 2) γ (oEq i) =
          ∑ j : Fin g, if coLookup i = some j then bitEquiv x j else 0 := fun i => by
        change chainEquivFun Γ hO (ZMod 2) γ ⟨⟨i.1, by omega⟩, _⟩ = _
        rw [hcoord i]; cases coLookup i with
        | none => simp | some j₀ => rw [Finset.sum_eq_single j₀] <;> simp +contextual [eq_comm]
      simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      let i₀ : Fin m := ⟨Fin.val (coEquiv j).1, (hO_iff _).mp (coEquiv j).2.1⟩
      have hi₀ : coLookup i₀ = some j := (hco_some i₀ j).mpr rfl
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne; rw [ite_eq_right_iff.mpr]; intro hci
        exact absurd (Fin.ext (((hco_some i j).mp hci).symm.trans ((hco_some i₀ j).mp hi₀))) hne
      · simp
    rw [hsum_eq]; exact_mod_cast hsigma x
  have htrE : ((twistedEdgeAdjZModTwo Γ γ) ^ l).trace = ((intEdge ^ l).trace : ℂ) := by
    rw [← twistedEdgeAdjMatrix_two_eq Γ hO]
    have hmat : twistedEdgeAdjMatrix Γ hO 2 γ = intEdge.map (Int.cast : ℤ → ℂ) := by
      ext d₁ d₂; rw [twistedEdgeAdjMatrix_apply]
      simp only [intEdge, finSerreIntEdge, Matrix.map_apply, Matrix.of_apply]
      have hfeeds : FeedsInto Γ d₁ d₂ ↔ d₂ ≠ Γ.rev d₁ ∧ Γ.src (Γ.rev d₁) = Γ.src d₂ := by
        rw [feedsInto_def, Γ.tgt_def]
      have hcond : (d₂ ≠ Γ.rev d₁ ∧ Γ.src (Γ.rev d₁) = Γ.src d₂) ↔
          ((d₂.1 != (d₁.1 + m) % dE) &&
            ((srcTab ⟨(d₁.1 + m) % dE, Nat.mod_lt _ (by omega)⟩).1 == (srcTab d₂).1)) = true := by
        dsimp [Γ]; simp [Fin.ext_iff, bne_iff_ne, beq_iff_eq]
      by_cases hc : d₂ ≠ Γ.rev d₁ ∧ Γ.src (Γ.rev d₁) = Γ.src d₂
      · rw [ite_eq_left_iff.mpr fun h => absurd (hfeeds.mpr hc) h,
          ite_eq_left_iff.mpr fun h => absurd (hcond.mp hc) h, hchar]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hfeeds.mp h) hc,
          ite_eq_right_iff.mpr fun h => absurd (hcond.mpr h) hc]; simp
    rw [hmat]; exact trace_pow_map_intCast intEdge l
  have htrV : ((twistedVertexAdjZModTwo Γ γ) ^ l).trace = ((intVert ^ l).trace : ℂ) := by
    rw [← twistedVertexAdjMatrix_two_eq Γ hO]
    have hmat : twistedVertexAdjMatrix Γ hO 2 γ = intVert.map (Int.cast : ℤ → ℂ) := by
      ext u v; rw [twistedVertexAdjMatrix_apply, Finset.sum_filter]
      simp only [intVert, finSerreIntVert, Matrix.map_apply, Matrix.of_apply,
        finRange_foldl_eq_univ_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun (d : Fin dE) _ => ?_
      have hcond : (Γ.src d = u ∧ Γ.tgt d = v) ↔
          (((srcTab d).1 == u.1) &&
            ((srcTab ⟨(d.1 + m) % dE, Nat.mod_lt _ (by omega)⟩).1 == v.1)) = true := by
        rw [Γ.tgt_def]; dsimp [Γ]; simp [Fin.ext_iff, beq_iff_eq]
      by_cases hc : Γ.src d = u ∧ Γ.tgt d = v
      · rw [ite_eq_left_iff.mpr fun h => absurd hc h,
          ite_eq_left_iff.mpr fun h => absurd (hcond.mp hc) h, hchar]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hc,
          ite_eq_right_iff.mpr fun h => absurd (hcond.mpr h) hc]; simp
    rw [hmat]; exact trace_pow_map_intCast intVert l
  exact ⟨hsig, htrE, htrV⟩

end Papers.arxiv_2502_02915
