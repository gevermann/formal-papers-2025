module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Hays Whitlatch, "Counting
   Cholesky factorizations of the zero matrix over $\mathbb{F}_2$", arXiv:2512.12496,
   https://arxiv.org/abs/2512.12496. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Bicolored Graph Pressing, Example 1, and LPN Cholesky Factorizations

Formalizes Section 1 (bicolored graphs, vertex pressing, pressing sequences, Example 1, and
pressable graphs), Section 2 (leading principal non-singular (LPN) form, full-rank Cholesky
uniqueness, instructional Cholesky existence, and the Cholesky factorization count for symmetric
LPN matrices), and the Section 4 non-LPN example from Cooper and Whitlatch, "Counting Cholesky
factorizations of the zero matrix over $\mathbb{F}_2$", under standard Lean axioms.

## Main declarations

- `BicoloredGraph`, `BicoloredGraph.closedNbrs`, `BicoloredGraph.pressVertex`,
  `BicoloredGraph.IsValidPressingSeq`, `BicoloredGraph.pressSeq`,
  `BicoloredGraph.IsSuccessfulPressingSeq`, `BicoloredGraph.IsPressableGraph`:
  bicolored simple graphs, vertex pressing, valid and successful pressing sequences, and
  pressable graphs on `Fin n`.
- `BicoloredGraph.bicoloredAdjMatrix`, `bicoloredGraphOfMatrix`,
  `bicoloredAdjMatrix_pressVertex`:
  bijection between bicolored graphs on `Fin n` and symmetric matrices over `ZMod 2`, and the
  rank-1 pressing update identity.
- `pressingExampleGraph`, `pressingExampleM`, `pressingExampleU`, `pressingExampleV`:
  the 5-vertex graph and matrices of Example 1, verifying all intermediate pressing states, the
  successful pressing sequence `[0, 1, 2]`, and two distinct Cholesky roots.
- `leadingPrincipalSubmatrix`, `IsLPNForm`:
  leading principal submatrices and LPN form over `ZMod 2`.
- `cholesky_unique_of_det_eq_one`, `exists_unique_cholesky_of_isLPNForm_fullRank`,
  `exists_instructional_cholesky_of_isLPNForm`:
  full-rank Cholesky uniqueness and instructional Cholesky existence over `ZMod 2`.
- `isPressableGraph_iff_isLPNForm`, `pressable_cholesky_card_eq`:
  equivalence between pressable graphs and LPN form, and the Cholesky root count for pressable
  graphs.
- `choleskyEquivZeroOfIsLPNForm`, `cholesky_card_eq_of_isLPNForm`:
  explicit bijection and cardinality equality between Cholesky roots of a symmetric `n × n`
  LPN matrix of rank `r` and Cholesky roots of the `(n - r) × (n - r)` zero matrix.
- `corollary_factorization_rank_slice_counterexample`,
  `corollary_factorization_nonsymmetric_counterexample`, `non_lpn_two_cholesky_roots_example`:
  explicit witnesses for the rank-slice typo `|\mathcal{C}_n(n - r)|` vs `|\mathcal{C}_{n - r}|`,
  the omitted symmetry assumption, and the Section 4 non-LPN `2 × 2` example.

## Source correspondence

- `main.tex`:
  - Section 1 (Definition 1, lines 69–79): `BicoloredGraph` through
    `BicoloredGraph.IsValidPressingSeq.length_le_card`.
  - Section 1 (Example 1 and pressability, lines 80–212): `pressingExampleGraph` through
    `pressingExampleV_cholesky`, and `BicoloredGraph.IsPressableGraph`.
  - Section 2 (LPN form and Corollary `\label{cor:factorization}`, lines 330–370):
    `leadingPrincipalSubmatrix`, `IsLPNForm`, `cholesky_unique_of_det_eq_one`,
    `exists_unique_cholesky_of_isLPNForm_fullRank`,
    `exists_instructional_cholesky_of_isLPNForm`, `choleskyEquivZeroOfIsLPNForm`,
    `cholesky_card_eq_of_isLPNForm`, and `pressable_cholesky_card_eq`.
  - Section 4 (non-LPN example, lines 467–469): `non_lpn_two_cholesky_roots_example`.

## Formalization Notes

- Corollary `\label{cor:factorization}` states the count of Cholesky factorizations of an
  `n × n` rank-`r` LPN matrix as `|\mathcal{C}_n(n - r)|` rather than `|\mathcal{C}_{n - r}|`,
  and omits the standing hypothesis that the matrix is symmetric. Both discrepancies are
  witnessed explicitly by `corollary_factorization_rank_slice_counterexample` and
  `corollary_factorization_nonsymmetric_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2512_12496

open Matrix

/-! ### Auxiliary `ZMod 2` and Matrix Lemmas -/

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma zmod_two_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma det_eq_one_iff_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.det = 1 ↔ A.det ≠ 0 := by
  rcases zmod_two_eq_zero_or_one A.det with h | h <;> simp [h]

private lemma rank_eq_zero_iff {m n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin m) (Fin n) F) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    ext i j
    have hij := congr_fun (congr_arg (fun f ↦ f (Pi.single j 1)) h) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hij
  · rintro rfl; exact Matrix.rank_zero

private lemma det_ne_zero_iff_rank_eq {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) : A.det ≠ 0 ↔ A.rank = n := by
  constructor
  · intro h; simpa using Matrix.rank_of_det_ne_zero h
  · intro h
    have hsurj : A.mulVec.Surjective :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h)
    choose v hv using fun j : Fin n ↦ hsurj (Pi.single j (1 : F))
    let B : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ v j i
    have hAB : A * B = 1 := by
      ext i j
      have := congr_fun (hv j) i
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        Pi.single_apply, eq_comm] using this
    intro hdet
    have h1 := congr_arg Matrix.det hAB
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1

private lemma det_eq_one_iff_rank_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.det = 1 ↔ A.rank = n := by
  rw [det_eq_one_iff_ne_zero, det_ne_zero_iff_rank_eq]

private lemma rank_fromBlocks_zero {a b : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin a) (Fin a) F) (D : Matrix (Fin b) (Fin b) F) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let S := LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin
  let SA := LinearMap.range A.mulVecLin
  let SD := LinearMap.range D.mulVecLin
  have hmem : ∀ y : Fin a ⊕ Fin b → F, y ∈ S → y ∘ Sum.inl ∈ SA ∧ y ∘ Sum.inr ∈ SD := by
    rintro y ⟨x, rfl⟩
    exact ⟨⟨x ∘ Sum.inl, by ext i; simp [Matrix.fromBlocks_mulVec]⟩,
      ⟨x ∘ Sum.inr, by ext i; simp [Matrix.fromBlocks_mulVec]⟩⟩
  let e : S ≃ₗ[F] SA × SD :=
    { toFun := fun y ↦ (⟨y.1 ∘ Sum.inl, (hmem y.1 y.2).1⟩, ⟨y.1 ∘ Sum.inr, (hmem y.1 y.2).2⟩)
      invFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, by
        obtain ⟨⟨_, x₁, rfl⟩, ⟨_, x₂, rfl⟩⟩ := p
        refine ⟨Sum.elim x₁ x₂, ?_⟩
        ext i; cases i <;> simp [Matrix.fromBlocks_mulVec]⟩
      left_inv := fun ⟨y, _⟩ ↦ by ext i; cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [Matrix.rank, Matrix.rank, Matrix.rank, e.finrank_eq, Module.finrank_prod]

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | i
    · fin_cases i; rfl
    · exact Fin.cases_succ i
  right_inv i := by refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma isUpperTriangular_finOneSum_iff {m : ℕ} {R : Type*} [Zero R]
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    U.IsUpperTriangular ↔
      (U.submatrix (finOneSumEquiv m) (finOneSumEquiv m)).toBlocks₂₁ = 0 ∧
        (U.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
  constructor
  · intro hU
    refine ⟨?_, fun i j hij ↦ hU (Fin.succ_lt_succ_iff.mpr hij)⟩
    ext i j; fin_cases j; exact hU (Fin.succ_pos i)
  · rintro ⟨h21, h22⟩ i j hij
    refine Fin.cases (fun j hij ↦ absurd hij (Fin.not_lt_zero j)) (fun i' j hij ↦ ?_) i j hij
    refine Fin.cases (fun _ ↦ ?_) (fun j' hij ↦ h22 (Fin.succ_lt_succ_iff.mp hij)) j hij
    exact congr_fun (congr_fun h21 i') 0

private def finSumSplitEquiv (r n : ℕ) (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  (finSumFinEquiv (m := r) (n := n - r)).trans (finCongr (Nat.add_sub_cancel' hr))

private lemma finSumSplitEquiv_inl {r n : ℕ} (hr : r ≤ n) (i : Fin r) :
    finSumSplitEquiv r n hr (Sum.inl i) = Fin.castLE hr i := by
  ext; simp [finSumSplitEquiv]

private lemma finSumSplitEquiv_inr {r n : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    (finSumSplitEquiv r n hr (Sum.inr j)).1 = r + j.1 := by
  simp [finSumSplitEquiv]

private lemma isUpperTriangular_finSumSplit_iff {r n : ℕ} (hr : r ≤ n) {R : Type*} [Zero R]
    (B : Matrix (Fin n) (Fin n) R) :
    B.IsUpperTriangular ↔
      (B.submatrix (finSumSplitEquiv r n hr) (finSumSplitEquiv r n hr)).toBlocks₁₁.IsUpperTriangular
        ∧ (B.submatrix (finSumSplitEquiv r n hr) (finSumSplitEquiv r n hr)).toBlocks₂₁ = 0
        ∧ (B.submatrix (finSumSplitEquiv r n hr)
            (finSumSplitEquiv r n hr)).toBlocks₂₂.IsUpperTriangular := by
  let e := finSumSplitEquiv r n hr
  constructor
  · intro hB
    refine ⟨fun i j hij ↦ hB ?_, ?_, fun i j hij ↦ hB ?_⟩
    · change (e (Sum.inl j) : Fin n) < e (Sum.inl i)
      rw [Fin.lt_def, finSumSplitEquiv_inl, finSumSplitEquiv_inl]
      exact hij
    · ext i j; apply hB
      change (e (Sum.inl j) : Fin n) < e (Sum.inr i)
      rw [Fin.lt_def, finSumSplitEquiv_inl, finSumSplitEquiv_inr]; simp; omega
    · change (e (Sum.inr j) : Fin n) < e (Sum.inr i)
      rw [Fin.lt_def, finSumSplitEquiv_inr, finSumSplitEquiv_inr]
      exact Nat.add_lt_add_left hij r
  · rintro ⟨h11, h21, h22⟩ i j hij
    have hsum : B i j = (B.submatrix e e) (e.symm i) (e.symm j) := by simp
    rw [hsum]
    cases hi : e.symm i with
    | inl i₁ => cases hj : e.symm j with
      | inl j₁ =>
        have hi' : e (Sum.inl i₁) = i := by rw [← hi, e.apply_symm_apply]
        have hj' : e (Sum.inl j₁) = j := by rw [← hj, e.apply_symm_apply]
        apply h11; change j₁ < i₁
        rw [Fin.lt_def]; change (Fin.castLE hr j₁).1 < (Fin.castLE hr i₁).1
        rw [← finSumSplitEquiv_inl hr j₁, ← finSumSplitEquiv_inl hr i₁, hj', hi']; exact hij
      | inr j₂ =>
        have hi' : e (Sum.inl i₁) = i := by rw [← hi, e.apply_symm_apply]
        have hj' : e (Sum.inr j₂) = j := by rw [← hj, e.apply_symm_apply]
        have hlt : (e (Sum.inr j₂)).1 < (e (Sum.inl i₁)).1 := by rw [hj', hi']; exact hij
        rw [finSumSplitEquiv_inr, finSumSplitEquiv_inl] at hlt
        simp only [Fin.val_castLE] at hlt; omega
    | inr i₂ => cases hj : e.symm j with
      | inl j₁ => exact congr_fun (congr_fun h21 i₂) j₁
      | inr j₂ =>
        have hi' : e (Sum.inr i₂) = i := by rw [← hi, e.apply_symm_apply]
        have hj' : e (Sum.inr j₂) = j := by rw [← hj, e.apply_symm_apply]
        apply h22; change j₂ < i₂; rw [Fin.lt_def]
        have hlt : (e (Sum.inr j₂)).1 < (e (Sum.inr i₂)).1 := by rw [hj', hi']; exact hij
        rw [finSumSplitEquiv_inr, finSumSplitEquiv_inr] at hlt; omega

/-! ### Section 1: Bicolored Graphs, Pressing, and Pressing Sequences -/

/-- A bicolored graph `(G, c)` consists of a simple graph `G` on `V` together with a coloring
`isBlue : V → Bool` (`true` for blue, `false` for white). -/
@[ext]
structure BicoloredGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Vertex color assignment (`true` = blue, `false` = white). -/
  isBlue : V → Bool

namespace BicoloredGraph

/-- The closed neighborhood `N_G(v) ∪ {v}` of a vertex `v` in a bicolored graph `B`. -/
def closedNbrs {V : Type*} (B : BicoloredGraph V) (v : V) : Set V :=
  {w | w = v ∨ B.graph.Adj v w}

@[simp, grind =] theorem mem_closedNbrs_iff {V : Type*} (B : BicoloredGraph V) (v w : V) :
    w ∈ B.closedNbrs v ↔ w = v ∨ B.graph.Adj v w := Iff.rfl

/-- Pull back a bicolored graph along an embedding `f : W ↪ V` on vertices. -/
def comap {V W : Type*} (B : BicoloredGraph V) (f : W ↪ V) : BicoloredGraph W where
  graph := B.graph.comap f
  isBlue w := B.isBlue (f w)

@[simp] theorem comap_adj {V W : Type*} (B : BicoloredGraph V) (f : W ↪ V) (x y : W) :
    (B.comap f).graph.Adj x y ↔ B.graph.Adj (f x) (f y) := Iff.rfl

@[simp] theorem comap_isBlue {V W : Type*} (B : BicoloredGraph V) (f : W ↪ V) (w : W) :
    (B.comap f).isBlue w = B.isBlue (f w) := rfl

/-- Pressing vertex `v` in a bicolored graph `B` complements the induced subgraph on
`N_G(v) ∪ {v}` and flips the colors of all vertices in `N_G(v) ∪ {v}`. -/
noncomputable def pressVertex {V : Type*} (B : BicoloredGraph V) (v : V) :
    BicoloredGraph V where
  graph :=
    { Adj x y := x ≠ y ∧ Xor (B.graph.Adj x y) (x ∈ B.closedNbrs v ∧ y ∈ B.closedNbrs v)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [B.graph.adj_comm, and_comm] using h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  isBlue w := by
    classical
    exact if w ∈ B.closedNbrs v then !(B.isBlue w) else B.isBlue w

@[simp, grind =]
theorem pressVertex_adj_iff {V : Type*} (B : BicoloredGraph V) (v x y : V) :
    (B.pressVertex v).graph.Adj x y ↔
      x ≠ y ∧ Xor (B.graph.Adj x y) (x ∈ B.closedNbrs v ∧ y ∈ B.closedNbrs v) := Iff.rfl

/-- Pressing `v` toggles precisely the non-diagonal pairs contained in `B.closedNbrs v`. -/
theorem pressVertex_edgeSet {V : Type*} (B : BicoloredGraph V) (v : V) (e : Sym2 V) :
    e ∈ (B.pressVertex v).graph.edgeSet ↔
      Xor (e ∈ B.graph.edgeSet) (¬e.IsDiag ∧ ∀ z ∈ e, z ∈ B.closedNbrs v) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, pressVertex_adj_iff, Sym2.mk_isDiag_iff,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    by_cases hxy : x = y
    · subst hxy; simp [Xor]
    · simp [hxy]

/-- Pressing `v` flips the color of every vertex in `B.closedNbrs v`. -/
theorem pressVertex_isBlue_of_mem {V : Type*} (B : BicoloredGraph V) {v w : V}
    (hw : w ∈ B.closedNbrs v) : (B.pressVertex v).isBlue w = !(B.isBlue w) := by
  classical
  change (if w ∈ B.closedNbrs v then !(B.isBlue w) else B.isBlue w) = !(B.isBlue w); simp [hw]

/-- Pressing `v` preserves the color of every vertex outside `B.closedNbrs v`. -/
theorem pressVertex_isBlue_of_not_mem {V : Type*} (B : BicoloredGraph V) {v w : V}
    (hw : w ∉ B.closedNbrs v) : (B.pressVertex v).isBlue w = B.isBlue w := by
  classical
  change (if w ∈ B.closedNbrs v then !(B.isBlue w) else B.isBlue w) = B.isBlue w; simp [hw]

/-- A vertex is blue after pressing `v` iff its blue state XORs with `w ∈ B.closedNbrs v`. -/
theorem pressVertex_isBlue_iff {V : Type*} (B : BicoloredGraph V) (v w : V) :
    (B.pressVertex v).isBlue w = true ↔ Xor (B.isBlue w = true) (w ∈ B.closedNbrs v) := by
  by_cases hw : w ∈ B.closedNbrs v
  · rw [pressVertex_isBlue_of_mem B hw]; cases B.isBlue w <;> simp [Xor, hw]
  · rw [pressVertex_isBlue_of_not_mem B hw]; cases B.isBlue w <;> simp [Xor, hw]

/-- Pressing a blue vertex `v` turns `v` white. -/
theorem pressVertex_isBlue_self {V : Type*} (B : BicoloredGraph V) {v : V}
    (hv : B.isBlue v = true) : (B.pressVertex v).isBlue v = false := by
  rw [pressVertex_isBlue_of_mem B (Or.inl rfl), hv]; rfl

/-- Pressing `v` flips the color of every neighbor of `v`. -/
theorem pressVertex_isBlue_of_adj {V : Type*} (B : BicoloredGraph V) {v w : V}
    (hvw : B.graph.Adj v w) : (B.pressVertex v).isBlue w = !(B.isBlue w) :=
  pressVertex_isBlue_of_mem B (Or.inr hvw)

/-- Pressing `v` preserves the color of every non-neighbor `w ≠ v`. -/
theorem pressVertex_isBlue_of_ne_of_not_adj {V : Type*} (B : BicoloredGraph V) {v w : V}
    (hne : w ≠ v) (hnadj : ¬B.graph.Adj v w) : (B.pressVertex v).isBlue w = B.isBlue w :=
  pressVertex_isBlue_of_not_mem B (by simp [hne, hnadj])

/-- Pressing vertex `v` always isolates `v`. -/
theorem pressVertex_isolated {V : Type*} (B : BicoloredGraph V) (v w : V) :
    ¬(B.pressVertex v).graph.Adj v w := by
  rw [pressVertex_adj_iff]
  rintro ⟨hne, hxor⟩
  have hv : v ∈ B.closedNbrs v := Or.inl rfl
  rcases hxor with ⟨hadj, hnot⟩ | ⟨⟨_, hw⟩, hnadj⟩
  · exact hnot ⟨hv, Or.inr hadj⟩
  · rcases hw with rfl | hw <;> [exact hne rfl; exact hnadj hw]

/-- Pressing `v` complements edges induced on `N_G(v)`. -/
theorem pressVertex_adj_of_nbrs {V : Type*} (B : BicoloredGraph V) {v x y : V}
    (hxy : x ≠ y) (hx : B.graph.Adj v x) (hy : B.graph.Adj v y) :
    (B.pressVertex v).graph.Adj x y ↔ ¬B.graph.Adj x y := by
  have hx' : x ∈ B.closedNbrs v := Or.inr hx
  have hy' : y ∈ B.closedNbrs v := Or.inr hy
  simp [pressVertex_adj_iff, Xor, hx', hy', hxy]

/-- Pressing `v` leaves edges with at least one endpoint outside `N_G(v) ∪ {v}` unchanged. -/
theorem pressVertex_adj_of_not_mem {V : Type*} (B : BicoloredGraph V) {v x y : V}
    (hxy : x ∉ B.closedNbrs v ∨ y ∉ B.closedNbrs v) :
    (B.pressVertex v).graph.Adj x y ↔ B.graph.Adj x y := by
  have hnot : ¬(x ∈ B.closedNbrs v ∧ y ∈ B.closedNbrs v) := by rcases hxy with h | h <;> tauto
  simp only [pressVertex_adj_iff, Xor, hnot, not_false_eq_true, and_true, false_and, or_false]
  exact ⟨And.right, fun hadj ↦ ⟨hadj.ne, hadj⟩⟩

/-- A pressing sequence is valid if each pressed vertex is blue at the time it is pressed. -/
def IsValidPressingSeq {V : Type*} : BicoloredGraph V → List V → Prop
  | _, [] => True
  | B, v :: vs => B.isBlue v = true ∧ IsValidPressingSeq (B.pressVertex v) vs

/-- Apply a pressing sequence from left to right. -/
noncomputable def pressSeq {V : Type*} (B : BicoloredGraph V) (seq : List V) : BicoloredGraph V :=
  seq.foldl pressVertex B

@[simp] theorem pressSeq_nil {V : Type*} (B : BicoloredGraph V) : B.pressSeq [] = B := rfl

@[simp] theorem pressSeq_cons {V : Type*} (B : BicoloredGraph V) (v : V) (vs : List V) :
    B.pressSeq (v :: vs) = (B.pressVertex v).pressSeq vs := rfl

/-- A pressing sequence is successful if it is valid and produces the edgeless, all-white graph. -/
def IsSuccessfulPressingSeq {V : Type*} (B : BicoloredGraph V) (seq : List V) : Prop :=
  IsValidPressingSeq B seq ∧ (B.pressSeq seq).graph = ⊥ ∧ ∀ w, (B.pressSeq seq).isBlue w = false

/-- A white isolated vertex remains white and isolated under any valid pressing sequence. -/
theorem white_isolated_invariant_of_valid {V : Type*} {B : BicoloredGraph V} {seq : List V}
    (hval : IsValidPressingSeq B seq) {v : V} (hv_col : B.isBlue v = false)
    (hv_iso : ∀ w, ¬B.graph.Adj v w) :
    v ∉ seq ∧ (B.pressSeq seq).isBlue v = false ∧ ∀ w, ¬(B.pressSeq seq).graph.Adj v w := by
  induction seq generalizing B with
  | nil => simp [hv_col, hv_iso]
  | cons u us ih =>
    rcases hval with ⟨hu_blue, hus⟩
    have huv : u ≠ v := by rintro rfl; rw [hu_blue] at hv_col; exact Bool.noConfusion hv_col
    have hv_not : v ∉ B.closedNbrs u := by
      rintro (rfl | hadj) <;> [exact huv rfl; exact hv_iso u hadj.symm]
    have hcol' : (B.pressVertex u).isBlue v = false := by
      rw [pressVertex_isBlue_of_not_mem B hv_not, hv_col]
    have hiso' : ∀ w, ¬(B.pressVertex u).graph.Adj v w := fun w hadj ↦
      hv_iso w ((pressVertex_adj_of_not_mem B (Or.inl hv_not)).mp hadj)
    obtain ⟨hnotin, hcol_end, hiso_end⟩ := ih hus hcol' hiso'
    exact ⟨by simp [huv.symm, hnotin], hcol_end, hiso_end⟩

/-- Once pressed, a vertex is never pressed again in any valid pressing sequence. -/
theorem IsValidPressingSeq.nodup {V : Type*} {B : BicoloredGraph V} {seq : List V}
    (hval : IsValidPressingSeq B seq) : seq.Nodup := by
  induction seq generalizing B with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    rcases hval with ⟨hv_blue, hvs⟩
    obtain ⟨hv_notin, _, _⟩ := white_isolated_invariant_of_valid hvs
      (pressVertex_isBlue_self B hv_blue) (pressVertex_isolated B v)
    exact List.nodup_cons.mpr ⟨hv_notin, ih hvs⟩

/-- Every valid pressing sequence on a finite vertex set has length at most `|V|`. -/
theorem IsValidPressingSeq.length_le_card {V : Type*} [Fintype V] {B : BicoloredGraph V}
    {seq : List V} (hval : IsValidPressingSeq B seq) : seq.length ≤ Fintype.card V :=
  hval.nodup.length_le_card

/-- The augmented binary adjacency matrix of a bicolored graph: `1` on the diagonal at blue
vertices and `1` off-diagonal at edges. -/
noncomputable def bicoloredAdjMatrix {V : Type*} [DecidableEq V] (B : BicoloredGraph V) :
    Matrix V V (ZMod 2) :=
  Matrix.of fun i j ↦ by
    classical
    exact if i = j then (if B.isBlue i then 1 else 0) else (if B.graph.Adj i j then 1 else 0)

/-- The augmented binary adjacency matrix of any bicolored graph is symmetric. -/
theorem bicoloredAdjMatrix_isSymm {V : Type*} [DecidableEq V] (B : BicoloredGraph V) :
    (bicoloredAdjMatrix B).IsSymm := by
  ext i j; classical
  simp only [Matrix.transpose_apply, bicoloredAdjMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, B.graph.adj_comm]

/-- Diagonal entries of `bicoloredAdjMatrix B` are `1` at blue vertices and `0` at white ones. -/
theorem bicoloredAdjMatrix_diag {V : Type*} [DecidableEq V] (B : BicoloredGraph V) (i : V) :
    bicoloredAdjMatrix B i i = if B.isBlue i then 1 else 0 := by simp [bicoloredAdjMatrix]

/-- Off-diagonal entries of `bicoloredAdjMatrix B` are `1` on edges and `0` on non-edges. -/
theorem bicoloredAdjMatrix_offDiag {V : Type*} [DecidableEq V] (B : BicoloredGraph V)
    {i j : V} (hij : i ≠ j) :
    bicoloredAdjMatrix B i j = by classical exact if B.graph.Adj i j then 1 else 0 := by
  simp [bicoloredAdjMatrix, hij]

/-- Row `v` of `bicoloredAdjMatrix B` is the indicator of `B.closedNbrs v` whenever `v` is blue. -/
theorem bicoloredAdjMatrix_row_of_isBlue {V : Type*} [DecidableEq V] (B : BicoloredGraph V)
    {v : V} (hv : B.isBlue v = true) (x : V) :
    bicoloredAdjMatrix B v x = by classical exact if x ∈ B.closedNbrs v then 1 else 0 := by
  classical
  by_cases hxv : x = v
  · subst hxv; simp [bicoloredAdjMatrix_diag, hv]
  · simp [bicoloredAdjMatrix_offDiag B (Ne.symm hxv), hxv]

/-- Pressing a blue vertex `v` updates the augmented adjacency matrix by adding the rank-1 matrix
`(M v) ⊗ (M v)` over `ZMod 2`. -/
theorem bicoloredAdjMatrix_pressVertex {V : Type*} [DecidableEq V] (B : BicoloredGraph V)
    {v : V} (hv : B.isBlue v = true) (i j : V) :
    bicoloredAdjMatrix (B.pressVertex v) i j =
      bicoloredAdjMatrix B i j + bicoloredAdjMatrix B v i * bicoloredAdjMatrix B v j := by
  classical
  rw [bicoloredAdjMatrix_row_of_isBlue B hv i, bicoloredAdjMatrix_row_of_isBlue B hv j]
  by_cases hij : i = j
  · subst hij; rw [bicoloredAdjMatrix_diag, bicoloredAdjMatrix_diag]
    by_cases hi : i ∈ B.closedNbrs v
    · rw [pressVertex_isBlue_of_mem B hi]
      cases hbi : B.isBlue i <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hi, mul_one] <;>
        decide
    · rw [pressVertex_isBlue_of_not_mem B hi]
      simp only [hi, ↓reduceIte, mul_zero, add_zero]
  · rw [bicoloredAdjMatrix_offDiag (B.pressVertex v) hij, bicoloredAdjMatrix_offDiag B hij,
      pressVertex_adj_iff]
    by_cases hadj : B.graph.Adj i j <;> by_cases hi : i ∈ B.closedNbrs v <;>
      by_cases hj : j ∈ B.closedNbrs v <;>
      simp only [ne_eq, hij, not_false_eq_true, hadj, hi, hj, Xor, and_true, and_false,
        or_false, false_or, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        mul_one, mul_zero] <;>
      decide

/-- Matrix-level rank-1 update identity for pressing a blue vertex `v` over `ZMod 2`. -/
theorem bicoloredAdjMatrix_pressVertex_eq_add_vecMulVec {V : Type*} [DecidableEq V]
    (B : BicoloredGraph V) {v : V} (hv : B.isBlue v = true) :
    bicoloredAdjMatrix (B.pressVertex v) =
      bicoloredAdjMatrix B +
        Matrix.vecMulVec (bicoloredAdjMatrix B v) (bicoloredAdjMatrix B v) := by
  ext i j; simpa [Matrix.vecMulVec_apply] using bicoloredAdjMatrix_pressVertex B hv i j

/-- Recover a bicolored graph from a symmetric binary matrix over `ZMod 2`. -/
def bicoloredGraphOfMatrix {V : Type*} (A : Matrix V V (ZMod 2)) : BicoloredGraph V where
  graph :=
    { Adj i j := i ≠ j ∧ (A i j = 1 ∨ A j i = 1)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  isBlue i := decide (A i i = 1)

/-- Taking `bicoloredAdjMatrix` after `bicoloredGraphOfMatrix` recovers any symmetric matrix `A`. -/
theorem bicoloredAdjMatrix_bicoloredGraphOfMatrix {V : Type*} [DecidableEq V]
    {A : Matrix V V (ZMod 2)} (hA : A.IsSymm) :
    bicoloredAdjMatrix (bicoloredGraphOfMatrix A) = A := by
  ext i j; classical
  simp only [bicoloredAdjMatrix, bicoloredGraphOfMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rcases zmod_two_eq_zero_or_one (A i i) with h | h <;> simp [h]
  · have hji : A j i = A i j := hA.apply i j
    rcases zmod_two_eq_zero_or_one (A i j) with h | h <;> simp [hij, hji, h]

/-- Taking `bicoloredGraphOfMatrix` after `bicoloredAdjMatrix` recovers any bicolored graph `B`. -/
theorem bicoloredGraphOfMatrix_bicoloredAdjMatrix {V : Type*} [DecidableEq V]
    (B : BicoloredGraph V) : bicoloredGraphOfMatrix (bicoloredAdjMatrix B) = B := by
  ext i j
  · classical
    simp only [bicoloredGraphOfMatrix, bicoloredAdjMatrix, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : B.graph.Adj i j
      · simp [hij, hadj]
      · simp [hij, Ne.symm hij, hadj, B.graph.adj_comm]
  · cases hbi : B.isBlue i <;> simp [bicoloredGraphOfMatrix, bicoloredAdjMatrix_diag, hbi]

/-- The augmented adjacency matrix vanishes iff the bicolored graph is edgeless and all-white. -/
theorem bicoloredAdjMatrix_eq_zero_iff {V : Type*} [DecidableEq V] (B : BicoloredGraph V) :
    bicoloredAdjMatrix B = 0 ↔ B.graph = ⊥ ∧ ∀ w, B.isBlue w = false := by
  classical
  constructor
  · intro h; refine ⟨?_, ?_⟩
    · ext x y; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
      have hxy := congr_fun (congr_fun h x) y
      simp [bicoloredAdjMatrix_offDiag B hadj.ne, hadj] at hxy
    · intro w; have hww := congr_fun (congr_fun h w) w
      rw [bicoloredAdjMatrix_diag, Matrix.zero_apply] at hww
      cases hbw : B.isBlue w <;> simp_all
  · rintro ⟨hbot, hwhite⟩; ext i j
    by_cases hij : i = j
    · subst hij; simp [bicoloredAdjMatrix_diag, hwhite]
    · have hnadj : ¬B.graph.Adj i j := by rw [hbot]; exact id
      simp [bicoloredAdjMatrix_offDiag B hij, hnadj]

/-- A bicolored graph on `Fin n` is pressable if `(0, 1, ..., k - 1)` is a successful pressing
sequence for some `k ≤ n`. -/
def IsPressableGraph (n : ℕ) (B : BicoloredGraph (Fin n)) : Prop :=
  ∃ (k : ℕ) (hk : k ≤ n), IsSuccessfulPressingSeq B ((List.finRange k).map (Fin.castLE hk))

end BicoloredGraph

/-! ### Section 1, Example 1: Five-Vertex Pressing Trace and Two Cholesky Roots -/

/-- The five-vertex bicolored graph with vertices `0, 2, 4` colored blue and edges
`{0,1}, {0,2}, {1,3}, {2,4}, {3,4}`. -/
def pressingExampleGraph : BicoloredGraph (Fin 5) where
  graph := SimpleGraph.fromRel fun i j : Fin 5 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)
  isBlue i := decide (i = 0 ∨ i = 2 ∨ i = 4)

/-- The five-vertex bicolored graph obtained after pressing vertex `0`. -/
def pressingExampleGraph2 : BicoloredGraph (Fin 5) where
  graph := SimpleGraph.fromRel fun i j : Fin 5 ↦
    (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)
  isBlue i := decide (i = 1 ∨ i = 4)

/-- The five-vertex bicolored graph obtained after pressing vertices `0` and `1`. -/
def pressingExampleGraph3 : BicoloredGraph (Fin 5) where
  graph := SimpleGraph.fromRel fun i j : Fin 5 ↦
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4)
  isBlue i := decide (i = 2 ∨ i = 3 ∨ i = 4)

/-- The edgeless, all-white five-vertex graph obtained after pressing `0`, `1`, and `2`. -/
def pressingExampleGraph4 : BicoloredGraph (Fin 5) where
  graph := ⊥
  isBlue _ := false

private lemma mem_closedNbrs_ex1 (x : Fin 5) :
    x ∈ pressingExampleGraph.closedNbrs 0 ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  simp only [BicoloredGraph.mem_closedNbrs_iff, pressingExampleGraph, SimpleGraph.fromRel_adj]
  fin_cases x <;> decide

private lemma mem_closedNbrs_ex2 (x : Fin 5) :
    x ∈ pressingExampleGraph2.closedNbrs 1 ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  simp only [BicoloredGraph.mem_closedNbrs_iff, pressingExampleGraph2, SimpleGraph.fromRel_adj]
  fin_cases x <;> decide

private lemma mem_closedNbrs_ex3 (x : Fin 5) :
    x ∈ pressingExampleGraph3.closedNbrs 2 ↔ x = 2 ∨ x = 3 ∨ x = 4 := by
  simp only [BicoloredGraph.mem_closedNbrs_iff, pressingExampleGraph3, SimpleGraph.fromRel_adj]
  fin_cases x <;> decide

private lemma adj_ex1 (i j : Fin 5) :
    pressingExampleGraph.graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨
      (i = 3 ∧ j = 4) ∨ (j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 2) ∨ (j = 1 ∧ i = 3) ∨
      (j = 2 ∧ i = 4) ∨ (j = 3 ∧ i = 4) := by
  simp only [pressingExampleGraph, SimpleGraph.fromRel_adj]; fin_cases i <;> fin_cases j <;> decide

private lemma adj_ex2 (i j : Fin 5) :
    pressingExampleGraph2.graph.Adj i j ↔
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨
      (j = 1 ∧ i = 2) ∨ (j = 1 ∧ i = 3) ∨ (j = 2 ∧ i = 4) ∨ (j = 3 ∧ i = 4) := by
  simp only [pressingExampleGraph2, SimpleGraph.fromRel_adj]; fin_cases i <;> fin_cases j <;> decide

private lemma adj_ex3 (i j : Fin 5) :
    pressingExampleGraph3.graph.Adj i j ↔
      (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨
      (j = 2 ∧ i = 3) ∨ (j = 2 ∧ i = 4) ∨ (j = 3 ∧ i = 4) := by
  simp only [pressingExampleGraph3, SimpleGraph.fromRel_adj]; fin_cases i <;> fin_cases j <;> decide

/-- Pressing vertex `0` in `pressingExampleGraph` yields `pressingExampleGraph2`. -/
theorem pressingExample_step1 : pressingExampleGraph.pressVertex 0 = pressingExampleGraph2 := by
  ext i j
  · rw [BicoloredGraph.pressVertex_adj_iff, mem_closedNbrs_ex1, mem_closedNbrs_ex1,
      adj_ex1, adj_ex2]
    simp only [Xor]; fin_cases i <;> fin_cases j <;> simp
  · rw [Bool.eq_iff_iff, BicoloredGraph.pressVertex_isBlue_iff, mem_closedNbrs_ex1]
    simp only [Xor, pressingExampleGraph, pressingExampleGraph2]; fin_cases i <;> decide

/-- Pressing vertex `1` in `pressingExampleGraph2` yields `pressingExampleGraph3`. -/
theorem pressingExample_step2 : pressingExampleGraph2.pressVertex 1 = pressingExampleGraph3 := by
  ext i j
  · rw [BicoloredGraph.pressVertex_adj_iff, mem_closedNbrs_ex2, mem_closedNbrs_ex2,
      adj_ex2, adj_ex3]
    simp only [Xor]; fin_cases i <;> fin_cases j <;> simp
  · rw [Bool.eq_iff_iff, BicoloredGraph.pressVertex_isBlue_iff, mem_closedNbrs_ex2]
    simp only [Xor, pressingExampleGraph2, pressingExampleGraph3]; fin_cases i <;> decide

/-- Pressing vertex `2` in `pressingExampleGraph3` yields `pressingExampleGraph4`. -/
theorem pressingExample_step3 : pressingExampleGraph3.pressVertex 2 = pressingExampleGraph4 := by
  ext i j
  · rw [BicoloredGraph.pressVertex_adj_iff, mem_closedNbrs_ex3, mem_closedNbrs_ex3, adj_ex3]
    simp only [Xor, pressingExampleGraph4, SimpleGraph.bot_adj]
    fin_cases i <;> fin_cases j <;> simp
  · rw [Bool.eq_iff_iff, BicoloredGraph.pressVertex_isBlue_iff, mem_closedNbrs_ex3]
    simp only [Xor, pressingExampleGraph3, pressingExampleGraph4]; fin_cases i <;> decide

/-- The sequence `[0, 1, 2]` is a successful pressing sequence for `pressingExampleGraph`. -/
theorem pressingExample_isSuccessful :
    BicoloredGraph.IsSuccessfulPressingSeq pressingExampleGraph [0, 1, 2] := by
  have hval : BicoloredGraph.IsValidPressingSeq pressingExampleGraph [0, 1, 2] := by
    refine ⟨by decide, ?_⟩; rw [pressingExample_step1]
    refine ⟨by decide, ?_⟩; rw [pressingExample_step2]; exact ⟨by decide, trivial⟩
  have hseq : pressingExampleGraph.pressSeq [0, 1, 2] = pressingExampleGraph4 := by
    simp [BicoloredGraph.pressSeq_cons, pressingExample_step1, pressingExample_step2,
      pressingExample_step3]
  refine ⟨hval, by rw [hseq]; rfl, fun w ↦ by rw [hseq]; rfl⟩

/-- The 5-vertex bicolored graph `pressingExampleGraph` is pressable. -/
theorem pressingExample_isPressable : BicoloredGraph.IsPressableGraph 5 pressingExampleGraph := by
  refine ⟨3, by omega, ?_⟩
  have hlist : (List.finRange 3).map (Fin.castLE (by omega : 3 ≤ 5)) = [0, 1, 2] := by decide
  rw [hlist]; exact pressingExample_isSuccessful

/-- The augmented adjacency matrix `M` of the 5-vertex bicolored graph benchmark. -/
def pressingExampleM : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 1, 0, 1], ![0, 1, 0, 0, 1],
    ![0, 0, 1, 1, 1]]

/-- The instructional Cholesky root `U` of `pressingExampleM`. -/
def pressingExampleU : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0], ![0, 1, 1, 1, 0], ![0, 0, 1, 1, 1], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]]

/-- The second Cholesky root `V` of `pressingExampleM`, obtained by modifying the trailing
`2 × 2` block. -/
def pressingExampleV : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0], ![0, 1, 1, 1, 0], ![0, 0, 1, 1, 1], ![0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1]]

/-- The augmented binary adjacency matrix of `pressingExampleGraph` equals `pressingExampleM`. -/
theorem bicoloredAdjMatrix_pressingExampleGraph :
    BicoloredGraph.bicoloredAdjMatrix pressingExampleGraph = pressingExampleM := by
  ext i j; classical
  simp only [BicoloredGraph.bicoloredAdjMatrix, pressingExampleGraph, pressingExampleM,
    SimpleGraph.fromRel_adj, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Verify that `pressingExampleU` is an upper-triangular Cholesky root of `pressingExampleM`. -/
theorem pressingExampleU_cholesky :
    pressingExampleU.IsUpperTriangular ∧
      pressingExampleUᵀ * pressingExampleU = pressingExampleM := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [pressingExampleU], ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pressingExampleU, pressingExampleM,
    Matrix.of_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> decide

/-- `pressingExampleV` is a Cholesky root of `pressingExampleM` distinct from `pressingExampleU`. -/
theorem pressingExampleV_cholesky :
    pressingExampleV.IsUpperTriangular ∧
      pressingExampleVᵀ * pressingExampleV = pressingExampleM ∧
      pressingExampleU ≠ pressingExampleV := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [pressingExampleV], ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pressingExampleV, pressingExampleM,
      Matrix.of_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have h34 := congr_fun (congr_fun h 3) 4; simp [pressingExampleU, pressingExampleV] at h34

/-! ### Section 2: LPN Form, Full-Rank Uniqueness, and Instructional Cholesky Roots -/

/-- The `k × k` leading principal submatrix of an `n × n` matrix `M` (`k ≤ n`). -/
def leadingPrincipalSubmatrix {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    (k : ℕ) (hk : k ≤ n) : Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

@[simp, grind =]
theorem leadingPrincipalSubmatrix_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R)
    {k : ℕ} (hk : k ≤ n) (i j : Fin k) :
    leadingPrincipalSubmatrix M k hk i j = M (Fin.castLE hk i) (Fin.castLE hk j) := rfl

/-- A matrix `M : Matrix (Fin n) (Fin n) (ZMod 2)` is in leading principal non-singular (LPN)
form if for every `1 ≤ k ≤ n`, the `k × k` leading principal submatrix has determinant `1` when
`k ≤ M.rank` and `0` when `M.rank < k`. -/
def IsLPNForm {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
    (leadingPrincipalSubmatrix M k hkn).det = if k ≤ M.rank then 1 else 0

/-- For `k ≤ n`, an LPN matrix `M` has `k × k` leading determinant `1` iff `k ≤ M.rank`. -/
theorem IsLPNForm.det_leadingPrincipalSubmatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hM : IsLPNForm M) {k : ℕ} (hk : k ≤ n) :
    (leadingPrincipalSubmatrix M k hk).det = if k ≤ M.rank then 1 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [leadingPrincipalSubmatrix]
  · exact hM k hkpos hk

/-- Over `ZMod 2`, any full-rank matrix admits at most one upper-triangular Cholesky root. -/
theorem cholesky_unique_of_det_eq_one {r : ℕ} {A U V : Matrix (Fin r) (Fin r) (ZMod 2)}
    (hdet : A.det = 1) (hU : U.IsUpperTriangular) (hUA : Uᵀ * U = A)
    (hV : V.IsUpperTriangular) (hVA : Vᵀ * V = A) : U = V := by
  have hdet_factor : ∀ {X : Matrix (Fin r) (Fin r) (ZMod 2)}, Xᵀ * X = A → X.det = 1 := by
    intro X hX
    have h := congr_arg Matrix.det hX
    rw [Matrix.det_mul, Matrix.det_transpose, hdet] at h
    rcases zmod_two_eq_zero_or_one X.det with h0 | h1 <;> [simp [h0] at h; exact h1]
  have hUdet : U.det = 1 := hdet_factor hUA
  have hVdet : V.det = 1 := hdet_factor hVA
  have hUunit : IsUnit U.det := by rw [hUdet]; exact isUnit_one
  have hVunit : IsUnit V.det := by rw [hVdet]; exact isUnit_one
  let _instU : Invertible U := Matrix.invertibleOfIsUnitDet U hUunit
  let _instV : Invertible V := Matrix.invertibleOfIsUnitDet V hVunit
  let Q : Matrix (Fin r) (Fin r) (ZMod 2) := V * U⁻¹
  have hQ_upper : Q.IsUpperTriangular := hV.mul (Matrix.blockTriangular_inv_of_blockTriangular hU)
  have hQ_eq : Q = (U * V⁻¹)ᵀ := by
    have h1 : (V⁻¹)ᵀ * (Uᵀ * U) * U⁻¹ = (V⁻¹)ᵀ * (Vᵀ * V) * U⁻¹ := by rw [hUA, hVA]
    have hL : (V⁻¹)ᵀ * (Uᵀ * U) * U⁻¹ = (U * V⁻¹)ᵀ := by
      calc (V⁻¹)ᵀ * (Uᵀ * U) * U⁻¹
          = ((V⁻¹)ᵀ * Uᵀ) * (U * U⁻¹) := by simp [Matrix.mul_assoc]
        _ = (U * V⁻¹)ᵀ * 1 := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv U hUunit]
        _ = (U * V⁻¹)ᵀ := Matrix.mul_one _
    have hR : (V⁻¹)ᵀ * (Vᵀ * V) * U⁻¹ = Q := by
      calc (V⁻¹)ᵀ * (Vᵀ * V) * U⁻¹
          = ((V⁻¹)ᵀ * Vᵀ) * (V * U⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (V * V⁻¹)ᵀ * Q := by rw [← Matrix.transpose_mul]
        _ = 1ᵀ * Q := by rw [Matrix.mul_nonsing_inv V hVunit]
        _ = Q := by simp
    exact hR.symm.trans (h1.symm.trans hL)
  have hQ_lower : Q.IsLowerTriangular := by
    rw [hQ_eq]; exact (hU.mul (Matrix.blockTriangular_inv_of_blockTriangular hV)).transpose
  have hQdet : Q.det = 1 := by simp [Q, Matrix.det_mul, Matrix.det_nonsing_inv, hVdet, hUdet]
  have hQdiag : ∀ i : Fin r, Q i i = 1 := by
    have hprod : ∏ i : Fin r, Q i i = 1 := by rw [← Matrix.det_of_isUpperTriangular hQ_upper, hQdet]
    intro i; rcases zmod_two_eq_zero_or_one (Q i i) with h0 | h1
    · have hprod0 : ∏ j : Fin r, Q j j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hprod0] at hprod; exact False.elim (zero_ne_one hprod)
    · exact h1
  have hQone : Q = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Matrix.one_apply_ne hij.ne]; exact hQ_lower hij
    · rw [Matrix.one_apply_eq, hQdiag i]
    · rw [Matrix.one_apply_ne hji.ne']; exact hQ_upper hji
  calc U = 1 * U := (Matrix.one_mul U).symm
    _ = (V * U⁻¹) * U := by rw [← hQone]
    _ = V * (U⁻¹ * U) := Matrix.mul_assoc V U⁻¹ U
    _ = V * 1 := by rw [Matrix.nonsing_inv_mul U hUunit]
    _ = V := Matrix.mul_one V

/-- One Schur-complement (or pressing) elimination step on a matrix `A` of size `m + 1`. -/
private def schurStep {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)) :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ A i.succ j.succ + A 0 i.succ * A 0 j.succ

private lemma schurStep_isSymm {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)}
    (hA : A.IsSymm) : (schurStep A).IsSymm := by
  ext i j; simp [schurStep, hA.apply i.succ j.succ, mul_comm]

private lemma submatrix_finOneSum_eq_L_mul_D_mul_LT {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)} (hSymm : A.IsSymm) (h00 : A 0 0 = 1) :
    let e := finOneSumEquiv m
    let u : Fin m → ZMod 2 := fun j ↦ A 0 j.succ
    let L₁ : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (ZMod 2) :=
      Matrix.fromBlocks 1 0 (Matrix.replicateCol (Fin 1) u) 1
    A.submatrix e e = L₁ * Matrix.fromBlocks 1 0 0 (schurStep A) * L₁ᵀ := by
  intro e u L₁
  have hLT : L₁ᵀ = Matrix.fromBlocks 1 (Matrix.replicateRow (Fin 1) u) 0 1 := by
    rw [Matrix.fromBlocks_transpose]; simp
  rw [hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i; fin_cases j; simp [e, finOneSumEquiv, h00]
  · fin_cases i; simp [e, finOneSumEquiv, u]
  · fin_cases j; simp [e, finOneSumEquiv, u, hSymm.apply 0 i.succ]
  · simp only [Matrix.submatrix_apply, e, finOneSumEquiv, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Fin.sum_univ_one, schurStep, Matrix.of_apply, u, Equiv.coe_fn_mk, Sum.elim_inr]
    have hadd : A 0 i.succ * A 0 j.succ + A 0 i.succ * A 0 j.succ = 0 := zmod_two_add_self _
    rw [← add_assoc, add_comm (A 0 i.succ * A 0 j.succ) (A i.succ j.succ), add_assoc, hadd,
      add_zero]

private lemma rank_eq_one_add_schurStep {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)} (hSymm : A.IsSymm) (h00 : A 0 0 = 1) :
    A.rank = 1 + (schurStep A).rank := by
  let e := finOneSumEquiv m
  let u : Fin m → ZMod 2 := fun j ↦ A 0 j.succ
  let L₁ : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (ZMod 2) :=
    Matrix.fromBlocks 1 0 (Matrix.replicateCol (Fin 1) u) 1
  have hL1 : IsUnit L₁.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hL1T : IsUnit L₁ᵀ.det := by rw [Matrix.det_transpose]; exact hL1
  calc A.rank
      = (A.submatrix e e).rank := (Matrix.rank_submatrix A e e).symm
    _ = (L₁ * Matrix.fromBlocks 1 0 0 (schurStep A) * L₁ᵀ).rank := by
      rw [submatrix_finOneSum_eq_L_mul_D_mul_LT hSymm h00]
    _ = (L₁ * Matrix.fromBlocks 1 0 0 (schurStep A)).rank :=
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hL1T
    _ = (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 (schurStep A)).rank :=
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL1
    _ = (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).rank + (schurStep A).rank :=
      rank_fromBlocks_zero _ _
    _ = 1 + (schurStep A).rank := by rw [Matrix.rank_one, Fintype.card_fin]

private lemma det_leadingPrincipalSubmatrix_succ_eq_schurStep {m k : ℕ} (hk : k ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)} (hSymm : A.IsSymm) (h00 : A 0 0 = 1) :
    (leadingPrincipalSubmatrix A (k + 1) (Nat.succ_le_succ hk)).det =
      (leadingPrincipalSubmatrix (schurStep A) k hk).det := by
  let e := finOneSumEquiv k
  let A' := leadingPrincipalSubmatrix A (k + 1) (Nat.succ_le_succ hk)
  let u : Fin k → ZMod 2 := fun j ↦ A' 0 j.succ
  let L₁ : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) (ZMod 2) :=
    Matrix.fromBlocks 1 0 (Matrix.replicateCol (Fin 1) u) 1
  have hSymm' : A'.IsSymm := hSymm.submatrix _
  have h00' : A' 0 0 = 1 := h00
  have hsub : schurStep A' = leadingPrincipalSubmatrix (schurStep A) k hk := by ext i j; rfl
  have hL1 : L₁.det = 1 := by simp only [L₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  calc A'.det
      = (A'.submatrix e e).det := (Matrix.det_submatrix_equiv_self e A').symm
    _ = (L₁ * Matrix.fromBlocks 1 0 0 (schurStep A') * L₁ᵀ).det := by
      rw [submatrix_finOneSum_eq_L_mul_D_mul_LT hSymm' h00']
    _ = (schurStep A').det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL1, one_mul, mul_one,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    _ = (leadingPrincipalSubmatrix (schurStep A) k hk).det := by rw [hsub]

private lemma isLPNForm_iff_schurStep {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2)} (hSymm : A.IsSymm) (h00 : A 0 0 = 1) :
    IsLPNForm A ↔ IsLPNForm (schurStep A) := by
  have hrank : A.rank = 1 + (schurStep A).rank := rank_eq_one_add_schurStep hSymm h00
  constructor
  · intro hA k hk1 hkm
    have hdet := hA (k + 1) (by omega) (Nat.succ_le_succ hkm)
    rw [det_leadingPrincipalSubmatrix_succ_eq_schurStep hkm hSymm h00, hrank] at hdet
    by_cases hk : k ≤ (schurStep A).rank
    · simpa only [hk, show k + 1 ≤ 1 + (schurStep A).rank by omega, ↓reduceIte] using hdet
    · simpa only [hk, show ¬(k + 1 ≤ 1 + (schurStep A).rank) by omega, ↓reduceIte] using hdet
  · intro hS k hk1 hkm
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · have h1 : leadingPrincipalSubmatrix A 1 hkm = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [h00]
      rw [h1, Matrix.det_one, hrank]; simp
    · have hk'm : k' ≤ m := Nat.le_of_succ_le_succ hkm
      rw [det_leadingPrincipalSubmatrix_succ_eq_schurStep hk'm hSymm h00, hrank, hS k' hk' hk'm]
      by_cases hk : k' ≤ (schurStep A).rank
      · simp only [hk, show k'.succ ≤ 1 + (schurStep A).rank by omega, ↓reduceIte]
      · simp only [hk, show ¬(k'.succ ≤ 1 + (schurStep A).rank) by omega, ↓reduceIte]

/-- Every symmetric matrix over `ZMod 2` in LPN form admits an instructional Cholesky
factorization `Vᵀ * V = A` whose rows from index `A.rank` onward are zero. -/
theorem exists_instructional_cholesky_of_isLPNForm :
    ∀ (r n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)),
      A.IsSymm → IsLPNForm A → A.rank = r →
      ∃ V : Matrix (Fin n) (Fin n) (ZMod 2),
        V.IsUpperTriangular ∧ (∀ i j, r ≤ i.1 → V i j = 0) ∧ Vᵀ * V = A
  | 0, n, A, _, _, hr => by
    have hA0 : A = 0 := (rank_eq_zero_iff A).mp hr
    subst hA0
    exact ⟨0, Matrix.blockTriangular_zero, fun _ _ _ ↦ rfl, by simp⟩
  | r + 1, 0, A, _, _, hr => by have hle : A.rank ≤ 0 := A.rank_le_width; omega
  | r + 1, m + 1, A, hSymm, hLPN, hr => by
    have h00 : A 0 0 = 1 := by
      have h1 := hLPN 1 le_rfl (Nat.succ_le_succ (Nat.zero_le m))
      have hsub : leadingPrincipalSubmatrix A 1 (Nat.succ_le_succ (Nat.zero_le m)) =
          Matrix.of fun _ _ : Fin 1 ↦ A 0 0 := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [hsub, Matrix.det_unique, Matrix.of_apply, hr] at h1
      simpa using h1
    have hS_rank : (schurStep A).rank = r := by
      have hrank := rank_eq_one_add_schurStep hSymm h00
      omega
    obtain ⟨V', hV'_tri, hV'_zero, hV'_eq⟩ :=
      exists_instructional_cholesky_of_isLPNForm r m (schurStep A) (schurStep_isSymm hSymm)
        ((isLPNForm_iff_schurStep hSymm h00).mp hLPN) hS_rank
    let e := finOneSumEquiv m
    let u : Fin m → ZMod 2 := fun j ↦ A 0 j.succ
    let Vblock : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (ZMod 2) :=
      Matrix.fromBlocks 1 (Matrix.replicateRow (Fin 1) u) 0 V'
    let V : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) := Vblock.reindex e e
    have hVsub : V.submatrix e e = Vblock := by ext x y; simp [V, Matrix.reindex_apply]
    refine ⟨V, ?_, ?_, ?_⟩
    · rw [isUpperTriangular_finOneSum_iff]
      refine ⟨by rw [hVsub]; rfl, ?_⟩
      have hsub : V.submatrix Fin.succ Fin.succ = V' := by
        ext i j; change (V.submatrix e e) (Sum.inr i) (Sum.inr j) = V' i j; rw [hVsub]; rfl
      rw [hsub]; exact hV'_tri
    · intro i j hij
      refine Fin.cases (fun hij ↦ by simp at hij) (fun i' hij ↦ ?_) i hij
      have hi' : r ≤ i'.1 := Nat.le_of_succ_le_succ hij
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have h0 : V i'.succ 0 = (V.submatrix e e) (Sum.inr i') (Sum.inl 0) := by
          simp [e, finOneSumEquiv]
        rw [h0, hVsub]; rfl
      · have hij' : V i'.succ j'.succ = (V.submatrix e e) (Sum.inr i') (Sum.inr j') := by
          simp [e, finOneSumEquiv]
        rw [hij', hVsub]; exact hV'_zero i' j' hi'
    · apply Matrix.submatrix_injective e.surjective e.surjective
      change (Vᵀ * V).submatrix e e = A.submatrix e e
      rw [← Matrix.submatrix_mul_equiv (M := Vᵀ) (N := V) e e e,
        ← Matrix.transpose_submatrix, hVsub]
      let L₁ : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (ZMod 2) :=
        Matrix.fromBlocks 1 0 (Matrix.replicateCol (Fin 1) u) 1
      have hVprod : Vblockᵀ * Vblock = L₁ * Matrix.fromBlocks 1 0 0 (schurStep A) * L₁ᵀ := by
        have hVT : Vblockᵀ = Matrix.fromBlocks 1 0 (Matrix.replicateCol (Fin 1) u) V'ᵀ := by
          rw [Matrix.fromBlocks_transpose]; simp
        have hLT : L₁ᵀ = Matrix.fromBlocks 1 (Matrix.replicateRow (Fin 1) u) 0 1 := by
          rw [Matrix.fromBlocks_transpose]; simp
        rw [hVT, hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_multiply]
        simp [hV'_eq, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_comm]
      rw [hVprod, ← submatrix_finOneSum_eq_L_mul_D_mul_LT hSymm h00]

/-- Cooper–Davis (2016) full-rank Cholesky theorem over `ZMod 2`: a full-rank symmetric binary
matrix admits a Cholesky factorization if and only if it is in LPN form, and in that case the
Cholesky root is unique. -/
theorem exists_unique_cholesky_of_isLPNForm_fullRank {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hSymm : A.IsSymm) (hFull : A.rank = n) :
    (IsLPNForm A ↔ ∃ U : Matrix (Fin n) (Fin n) (ZMod 2), U.IsUpperTriangular ∧ Uᵀ * U = A) ∧
      (IsLPNForm A →
        ∃! U : Matrix (Fin n) (Fin n) (ZMod 2), U.IsUpperTriangular ∧ Uᵀ * U = A) := by
  have hiff : IsLPNForm A ↔
      ∃ U : Matrix (Fin n) (Fin n) (ZMod 2), U.IsUpperTriangular ∧ Uᵀ * U = A := by
    constructor
    · intro hLPN
      obtain ⟨V, hV_tri, _, hV_eq⟩ :=
        exists_instructional_cholesky_of_isLPNForm n n A hSymm hLPN hFull
      exact ⟨V, hV_tri, hV_eq⟩
    · rintro ⟨U, hU_tri, hU_eq⟩ k hk1 hkn
      have hdetA : A.det = 1 := (det_eq_one_iff_rank_eq A).mpr hFull
      have hdetU : U.det = 1 := by
        have h := congr_arg Matrix.det hU_eq
        rw [Matrix.det_mul, Matrix.det_transpose, hdetA] at h
        rcases zmod_two_eq_zero_or_one U.det with h0 | h1 <;> [simp [h0] at h; exact h1]
      have hUdiag : ∀ i : Fin n, U i i = 1 := by
        have hprod : ∏ i : Fin n, U i i = 1 := by
          rw [← Matrix.det_of_isUpperTriangular hU_tri, hdetU]
        intro i; rcases zmod_two_eq_zero_or_one (U i i) with h0 | h1
        · have hprod0 : ∏ j : Fin n, U j j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          rw [hprod0] at hprod; exact False.elim (zero_ne_one hprod)
        · exact h1
      let e := finSumSplitEquiv k n hkn
      let Usub := U.submatrix e e
      have hUsub_tri := (isUpperTriangular_finSumSplit_iff hkn U).mp hU_tri
      have hU_blocks :
          Usub = Matrix.fromBlocks Usub.toBlocks₁₁ Usub.toBlocks₁₂ 0 Usub.toBlocks₂₂ := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks Usub]
        rw [hUsub_tri.2.1]
      have hAk : leadingPrincipalSubmatrix A k hkn = Usub.toBlocks₁₁ᵀ * Usub.toBlocks₁₁ := by
        have hmul : (Usubᵀ * Usub).toBlocks₁₁ = (A.submatrix e e).toBlocks₁₁ := by
          rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hU_eq]
        have hprod11 : (Usubᵀ * Usub).toBlocks₁₁ = Usub.toBlocks₁₁ᵀ * Usub.toBlocks₁₁ := by
          conv_lhs => rw [hU_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
          simp
        have hA11 : (A.submatrix e e).toBlocks₁₁ = leadingPrincipalSubmatrix A k hkn := by
          ext i j
          change A (e (Sum.inl i)) (e (Sum.inl j)) = A (Fin.castLE hkn i) (Fin.castLE hkn j)
          rw [finSumSplitEquiv_inl, finSumSplitEquiv_inl]
        rw [← hA11, ← hmul, hprod11]
      have hU11_det : Usub.toBlocks₁₁.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hUsub_tri.1]
        apply Finset.prod_eq_one; intro i _
        simpa [Usub, Matrix.toBlocks₁₁] using hUdiag (e (Sum.inl i))
      have hkle : k ≤ A.rank := by rw [hFull]; exact hkn
      simp only [hkle, ↓reduceIte, hAk, Matrix.det_mul, Matrix.det_transpose, hU11_det, one_mul]
  refine ⟨hiff, fun hLPN ↦ ?_⟩
  obtain ⟨U, hU_tri, hU_eq⟩ := hiff.mp hLPN
  exact ⟨U, ⟨hU_tri, hU_eq⟩, fun V ⟨hV_tri, hV_eq⟩ ↦
    (cholesky_unique_of_det_eq_one ((det_eq_one_iff_rank_eq A).mpr hFull)
      hU_tri hU_eq hV_tri hV_eq).symm⟩

/-! ### Section 1 & Section 2: Equivalence Between Pressability and LPN Form -/

private lemma pressing_succ_comm_comap {m : ℕ} (B : BicoloredGraph (Fin (m + 1))) (v : Fin m) :
    (B.pressVertex v.succ).comap ⟨Fin.succ, Fin.succ_injective _⟩ =
      (B.comap ⟨Fin.succ, Fin.succ_injective _⟩).pressVertex v := by
  let f : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  ext x y
  · simp [BicoloredGraph.pressVertex_adj_iff, BicoloredGraph.mem_closedNbrs_iff]
  · by_cases hx : x ∈ (B.comap f).closedNbrs v
    · have hx' : x.succ ∈ B.closedNbrs v.succ := hx.elim (fun h ↦ h ▸ Or.inl rfl) Or.inr
      simp [f, BicoloredGraph.pressVertex_isBlue_of_mem _ hx,
        BicoloredGraph.pressVertex_isBlue_of_mem _ hx']
    · have hx' : x.succ ∉ B.closedNbrs v.succ :=
        fun h ↦ hx (h.elim (fun e ↦ Or.inl (Fin.succ_injective _ e)) Or.inr)
      simp [f, BicoloredGraph.pressVertex_isBlue_of_not_mem _ hx,
        BicoloredGraph.pressVertex_isBlue_of_not_mem _ hx']

private lemma pressSeq_map_succ_of_white_isolated {m : ℕ} :
    ∀ (seq : List (Fin m)) (B : BicoloredGraph (Fin (m + 1))),
      B.isBlue 0 = false → (∀ w, ¬B.graph.Adj 0 w) →
      (BicoloredGraph.IsValidPressingSeq B (seq.map Fin.succ) ↔
        BicoloredGraph.IsValidPressingSeq (B.comap ⟨Fin.succ, Fin.succ_injective _⟩) seq) ∧
      (B.pressSeq (seq.map Fin.succ)).comap ⟨Fin.succ, Fin.succ_injective _⟩ =
        (B.comap ⟨Fin.succ, Fin.succ_injective _⟩).pressSeq seq ∧
      (B.pressSeq (seq.map Fin.succ)).isBlue 0 = false ∧
      (∀ w, ¬(B.pressSeq (seq.map Fin.succ)).graph.Adj 0 w)
  | [], B, hcol, hiso => by simp [BicoloredGraph.IsValidPressingSeq, hcol, hiso]
  | v :: vs, B, hcol, hiso => by
    have hv_not : (0 : Fin (m + 1)) ∉ B.closedNbrs v.succ :=
      fun h ↦ h.elim (fun h0 ↦ Fin.succ_ne_zero v h0.symm) (fun hadj ↦ hiso v.succ hadj.symm)
    have hcol' : (B.pressVertex v.succ).isBlue 0 = false := by
      rw [BicoloredGraph.pressVertex_isBlue_of_not_mem B hv_not, hcol]
    have hiso' : ∀ w, ¬(B.pressVertex v.succ).graph.Adj 0 w := fun w hadj ↦
      hiso w ((BicoloredGraph.pressVertex_adj_of_not_mem B (Or.inl hv_not)).mp hadj)
    obtain ⟨hval, hcom, hcol_end, hiso_end⟩ :=
      pressSeq_map_succ_of_white_isolated vs (B.pressVertex v.succ) hcol' hiso'
    have hcomm := pressing_succ_comm_comap B v
    refine ⟨?_, ?_, hcol_end, hiso_end⟩
    · simp only [List.map_cons, BicoloredGraph.IsValidPressingSeq, BicoloredGraph.comap_isBlue]
      rw [hcomm] at hval; exact and_congr Iff.rfl hval
    · simp only [List.map_cons, BicoloredGraph.pressSeq_cons]; rw [hcom, hcomm]

private lemma successful_map_succ_iff {m : ℕ} {B : BicoloredGraph (Fin (m + 1))}
    (hcol : B.isBlue 0 = false) (hiso : ∀ w, ¬B.graph.Adj 0 w) (seq : List (Fin m)) :
    BicoloredGraph.IsSuccessfulPressingSeq B (seq.map Fin.succ) ↔
      BicoloredGraph.IsSuccessfulPressingSeq (B.comap ⟨Fin.succ, Fin.succ_injective _⟩) seq := by
  let f : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
  obtain ⟨hval, hcom, hcol_end, hiso_end⟩ := pressSeq_map_succ_of_white_isolated seq B hcol hiso
  constructor
  · rintro ⟨hv, hbot, hwhite⟩
    refine ⟨hval.mp hv, ?_, fun w ↦ by simpa [← hcom, f] using hwhite w.succ⟩
    ext x y
    have hxy := congr_fun (congr_fun (congr_arg SimpleGraph.Adj hbot) x.succ) y.succ
    simpa [← hcom, f] using hxy
  · rintro ⟨hv, hbot, hwhite⟩
    refine ⟨hval.mpr hv, ?_, ?_⟩
    · ext x y; simp only [SimpleGraph.bot_adj, iff_false]
      refine Fin.cases (fun y hadj ↦ hiso_end y hadj) (fun x' y hadj ↦ ?_) x y
      refine Fin.cases (fun hadj ↦ hiso_end x'.succ hadj.symm) (fun y' hadj ↦ ?_) y hadj
      change ((B.pressSeq (seq.map Fin.succ)).comap f).graph.Adj x' y' at hadj
      rw [hcom, hbot] at hadj; exact hadj
    · intro w; refine Fin.cases hcol_end (fun w' ↦ by simpa [f, ← hcom] using hwhite w') w

private lemma bicoloredAdjMatrix_pressVertex_zero_comap {m : ℕ}
    (B : BicoloredGraph (Fin (m + 1))) (hv : B.isBlue 0 = true) :
    BicoloredGraph.bicoloredAdjMatrix
        ((B.pressVertex 0).comap ⟨Fin.succ, Fin.succ_injective _⟩) =
      schurStep (BicoloredGraph.bicoloredAdjMatrix B) := by
  ext i j
  have hcomm :
      BicoloredGraph.bicoloredAdjMatrix
          ((B.pressVertex 0).comap ⟨Fin.succ, Fin.succ_injective _⟩) i j =
        BicoloredGraph.bicoloredAdjMatrix (B.pressVertex 0) i.succ j.succ := by
    by_cases hij : i = j
    · subst hij
      rw [BicoloredGraph.bicoloredAdjMatrix_diag, BicoloredGraph.bicoloredAdjMatrix_diag,
        BicoloredGraph.comap_isBlue]; rfl
    · rw [BicoloredGraph.bicoloredAdjMatrix_offDiag _ hij,
        BicoloredGraph.bicoloredAdjMatrix_offDiag _ ((Fin.succ_injective _).ne hij)]
      rfl
  rw [hcomm, BicoloredGraph.bicoloredAdjMatrix_pressVertex B hv i.succ j.succ]; rfl

private lemma finRange_castLE_succ {k m : ℕ} (hk : k + 1 ≤ m + 1) :
    (List.finRange (k + 1)).map (Fin.castLE hk) =
      0 :: ((List.finRange k).map (Fin.castLE (Nat.le_of_succ_le_succ hk))).map Fin.succ := by
  rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]; rfl

private lemma isSuccessful_prefix_iff_isLPNForm :
    ∀ (k n : ℕ) (hk : k ≤ n) (B : BicoloredGraph (Fin n)),
      BicoloredGraph.IsSuccessfulPressingSeq B ((List.finRange k).map (Fin.castLE hk)) ↔
        IsLPNForm (BicoloredGraph.bicoloredAdjMatrix B) ∧
          (BicoloredGraph.bicoloredAdjMatrix B).rank = k
  | 0, n, hk, B => by
    have hnil : (List.finRange 0).map (Fin.castLE hk) = [] := rfl
    rw [hnil]
    constructor
    · rintro ⟨_, hbot, hwhite⟩
      have hM0 : BicoloredGraph.bicoloredAdjMatrix B = 0 :=
        (BicoloredGraph.bicoloredAdjMatrix_eq_zero_iff B).mpr ⟨hbot, hwhite⟩
      rw [hM0, Matrix.rank_zero]
      refine ⟨fun k hk1 hkn ↦ ?_, rfl⟩
      have hnot : ¬k ≤ 0 := by omega
      have hne : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
      have hsub0 : leadingPrincipalSubmatrix (0 : Matrix (Fin n) (Fin n) (ZMod 2)) k hkn = 0 := rfl
      rw [hsub0, Matrix.det_zero]; simp [hnot]
    · rintro ⟨_, hr0⟩
      obtain ⟨hbot, hwhite⟩ :=
        (BicoloredGraph.bicoloredAdjMatrix_eq_zero_iff B).mp ((rank_eq_zero_iff _).mp hr0)
      exact ⟨trivial, hbot, hwhite⟩
  | k + 1, 0, hk, _ => by omega
  | k + 1, m + 1, hk, B => by
    have hk' : k ≤ m := Nat.le_of_succ_le_succ hk
    rw [finRange_castLE_succ hk]
    have hb0_iff : B.isBlue 0 = true ↔ BicoloredGraph.bicoloredAdjMatrix B 0 0 = 1 := by
      rw [BicoloredGraph.bicoloredAdjMatrix_diag]; cases B.isBlue 0 <;> simp
    have hSymm := BicoloredGraph.bicoloredAdjMatrix_isSymm B
    constructor
    · rintro ⟨⟨hb0, hval'⟩, hbot', hwhite'⟩
      have h00 : BicoloredGraph.bicoloredAdjMatrix B 0 0 = 1 := hb0_iff.mp hb0
      have hsucc : BicoloredGraph.IsSuccessfulPressingSeq
          ((B.pressVertex 0).comap ⟨Fin.succ, Fin.succ_injective _⟩)
          ((List.finRange k).map (Fin.castLE hk')) :=
        (successful_map_succ_iff (BicoloredGraph.pressVertex_isBlue_self B hb0)
          (BicoloredGraph.pressVertex_isolated B 0) _).mp ⟨hval', hbot', hwhite'⟩
      obtain ⟨hLPN', hrank'⟩ := (isSuccessful_prefix_iff_isLPNForm k m hk' _).mp hsucc
      rw [bicoloredAdjMatrix_pressVertex_zero_comap B hb0] at hLPN' hrank'
      refine ⟨(isLPNForm_iff_schurStep hSymm h00).mpr hLPN', ?_⟩
      rw [rank_eq_one_add_schurStep hSymm h00, hrank', Nat.add_comm]
    · rintro ⟨hLPN, hrank⟩
      have h00 : BicoloredGraph.bicoloredAdjMatrix B 0 0 = 1 := by
        have h1 := hLPN 1 le_rfl (Nat.succ_le_succ (Nat.zero_le m))
        have hsub : leadingPrincipalSubmatrix (BicoloredGraph.bicoloredAdjMatrix B) 1
              (Nat.succ_le_succ (Nat.zero_le m)) =
            Matrix.of fun _ _ : Fin 1 ↦ BicoloredGraph.bicoloredAdjMatrix B 0 0 := by
          ext i j; fin_cases i; fin_cases j; rfl
        rw [hsub, Matrix.det_unique, Matrix.of_apply, hrank] at h1; simpa using h1
      have hb0 : B.isBlue 0 = true := hb0_iff.mpr h00
      have hLPN' : IsLPNForm (BicoloredGraph.bicoloredAdjMatrix
          ((B.pressVertex 0).comap ⟨Fin.succ, Fin.succ_injective _⟩)) := by
        rw [bicoloredAdjMatrix_pressVertex_zero_comap B hb0]
        exact (isLPNForm_iff_schurStep hSymm h00).mp hLPN
      have hrank' : (BicoloredGraph.bicoloredAdjMatrix
          ((B.pressVertex 0).comap ⟨Fin.succ, Fin.succ_injective _⟩)).rank = k := by
        rw [bicoloredAdjMatrix_pressVertex_zero_comap B hb0]
        have := rank_eq_one_add_schurStep hSymm h00; omega
      have hsucc' := (isSuccessful_prefix_iff_isLPNForm k m hk'
        ((B.pressVertex 0).comap ⟨Fin.succ, Fin.succ_injective _⟩)).mpr ⟨hLPN', hrank'⟩
      obtain ⟨hval', hbot', hwhite'⟩ := (successful_map_succ_iff
        (BicoloredGraph.pressVertex_isBlue_self B hb0)
        (BicoloredGraph.pressVertex_isolated B 0) _).mpr hsucc'
      exact ⟨⟨hb0, hval'⟩, hbot', hwhite'⟩

/-- A bicolored graph on `Fin n` is pressable if and only if its augmented binary adjacency
matrix is in LPN form; moreover, the successful prefix length equals the matrix rank. -/
theorem isPressableGraph_iff_isLPNForm {n : ℕ} (B : BicoloredGraph (Fin n)) :
    BicoloredGraph.IsPressableGraph n B ↔ IsLPNForm (BicoloredGraph.bicoloredAdjMatrix B) := by
  refine ⟨fun ⟨k, hk, hsucc⟩ ↦ ((isSuccessful_prefix_iff_isLPNForm k n hk B).mp hsucc).1, ?_⟩
  intro hLPN
  exact ⟨_, (BicoloredGraph.bicoloredAdjMatrix B).rank_le_width,
    (isSuccessful_prefix_iff_isLPNForm _ n _ B).mpr ⟨hLPN, rfl⟩⟩

/-! ### Section 2, Corollary: Bijection and Exact Root Count -/

/-- Existence of an explicit bijection between the Cholesky roots of a symmetric `n × n` matrix `A`
in LPN form of rank `r` and the Cholesky roots of the `(n - r) × (n - r)` zero matrix. -/
theorem exists_choleskyEquivZeroOfIsLPNForm {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hSymm : A.IsSymm) (hLPN : IsLPNForm A)
    (hr : A.rank = r) :
    Nonempty ({B : Matrix (Fin n) (Fin n) (ZMod 2) // B.IsUpperTriangular ∧ Bᵀ * B = A} ≃
      {W : Matrix (Fin (n - r)) (Fin (n - r)) (ZMod 2) //
        W.IsUpperTriangular ∧ Wᵀ * W = 0}) := by
  classical
  have hrn : r ≤ n := hr ▸ A.rank_le_width
  obtain ⟨V, hV_tri, hV_zero, hV_eq⟩ :=
    exists_instructional_cholesky_of_isLPNForm r n A hSymm hLPN hr
  let e := finSumSplitEquiv r n hrn
  let Vsub := V.submatrix e e
  let V₁₁ := Vsub.toBlocks₁₁
  let V₁₂ := Vsub.toBlocks₁₂
  have hVsub_tri := (isUpperTriangular_finSumSplit_iff hrn V).mp hV_tri
  have hV22 : Vsub.toBlocks₂₂ = 0 := by ext i j; apply hV_zero; simp [e, finSumSplitEquiv_inr]
  have hV_blocks : Vsub = Matrix.fromBlocks V₁₁ V₁₂ 0 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Vsub]; rw [hVsub_tri.2.1, hV22]
  have hA11_det : (leadingPrincipalSubmatrix A r hrn).det = 1 := by
    rw [hLPN.det_leadingPrincipalSubmatrix hrn, hr]; simp
  have hAsub_eq : A.submatrix e e = Vsubᵀ * Vsub := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hV_eq]
  have hA11_eq : (A.submatrix e e).toBlocks₁₁ = V₁₁ᵀ * V₁₁ := by
    rw [hAsub_eq, hV_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
  have hA11_match : (A.submatrix e e).toBlocks₁₁ = leadingPrincipalSubmatrix A r hrn := by
    ext i j
    change A (e (Sum.inl i)) (e (Sum.inl j)) = A (Fin.castLE hrn i) (Fin.castLE hrn j)
    rw [finSumSplitEquiv_inl, finSumSplitEquiv_inl]
  have hV11_det : V₁₁.det = 1 := by
    have h := congr_arg Matrix.det hA11_eq
    rw [hA11_match, hA11_det, Matrix.det_mul, Matrix.det_transpose] at h
    rcases zmod_two_eq_zero_or_one V₁₁.det with h0 | h1 <;> [simp [h0] at h; exact h1]
  have hV11T_unit : IsUnit V₁₁ᵀ.det := by rw [Matrix.det_transpose, hV11_det]; exact isUnit_one
  have hA12_eq : (A.submatrix e e).toBlocks₁₂ = V₁₁ᵀ * V₁₂ := by
    rw [hAsub_eq, hV_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
  have hA22_eq : (A.submatrix e e).toBlocks₂₂ = V₁₂ᵀ * V₁₂ := by
    rw [hAsub_eq, hV_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
  have hB_blocks_eq : ∀ (B : Matrix (Fin n) (Fin n) (ZMod 2)),
      B.IsUpperTriangular → Bᵀ * B = A →
      (B.submatrix e e).toBlocks₁₁ = V₁₁ ∧ (B.submatrix e e).toBlocks₁₂ = V₁₂ := by
    intro B hB_tri hB_eq
    let Bsub := B.submatrix e e
    have hBsub_tri := (isUpperTriangular_finSumSplit_iff hrn B).mp hB_tri
    have hB_blocks :
        Bsub = Matrix.fromBlocks Bsub.toBlocks₁₁ Bsub.toBlocks₁₂ 0 Bsub.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks Bsub]; rw [hBsub_tri.2.1]
    have hBsub_eq : Bsubᵀ * Bsub = A.submatrix e e := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hB_eq]
    have hB11_eq : Bsub.toBlocks₁₁ᵀ * Bsub.toBlocks₁₁ = V₁₁ᵀ * V₁₁ := by
      have h1 := congr_arg Matrix.toBlocks₁₁ hBsub_eq
      rw [hB_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at h1
      simpa [hA11_eq] using h1
    have hB11 : Bsub.toBlocks₁₁ = V₁₁ :=
      cholesky_unique_of_det_eq_one (by rw [← hA11_eq, hA11_match, hA11_det])
        hBsub_tri.1 hB11_eq hVsub_tri.1 rfl
    have hB12_eq : V₁₁ᵀ * Bsub.toBlocks₁₂ = V₁₁ᵀ * V₁₂ := by
      have h1 := congr_arg Matrix.toBlocks₁₂ hBsub_eq
      rw [hB_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hB11] at h1
      simpa [hA12_eq] using h1
    have hB12 : Bsub.toBlocks₁₂ = V₁₂ := by
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV11T_unit] using
        congr_arg (fun X ↦ V₁₁ᵀ⁻¹ * X) hB12_eq
    exact ⟨hB11, hB12⟩
  refine ⟨⟨fun ⟨B, hB_tri, hB_eq⟩ ↦ ?_, fun ⟨W, hW_tri, hW_eq⟩ ↦ ?_, ?_, ?_⟩⟩
  · let Bsub := B.submatrix e e
    have hBsub_tri := (isUpperTriangular_finSumSplit_iff hrn B).mp hB_tri
    obtain ⟨hB11, hB12⟩ := hB_blocks_eq B hB_tri hB_eq
    have hB_blocks : Bsub = Matrix.fromBlocks V₁₁ V₁₂ 0 Bsub.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks Bsub]; rw [hB11, hB12, hBsub_tri.2.1]
    have hBsub_eq : Bsubᵀ * Bsub = A.submatrix e e := by
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hB_eq]
    have hB22_eq : Bsub.toBlocks₂₂ᵀ * Bsub.toBlocks₂₂ = 0 := by
      have h1 := congr_arg Matrix.toBlocks₂₂ hBsub_eq
      rw [hB_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at h1
      simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.transpose_zero, Matrix.zero_mul,
        Matrix.mul_zero, hA22_eq] at h1
      exact add_left_cancel (show V₁₂ᵀ * V₁₂ + Bsub.toBlocks₂₂ᵀ * Bsub.toBlocks₂₂ =
        V₁₂ᵀ * V₁₂ + 0 by simpa using h1)
    exact ⟨Bsub.toBlocks₂₂, hBsub_tri.2.2, hB22_eq⟩
  · let B := (Matrix.fromBlocks V₁₁ V₁₂ 0 W).reindex e e
    have hBsub : B.submatrix e e = Matrix.fromBlocks V₁₁ V₁₂ 0 W := by
      ext x y; simp [B, Matrix.reindex_apply]
    have hB_tri : B.IsUpperTriangular := by
      rw [isUpperTriangular_finSumSplit_iff hrn B, hBsub]; exact ⟨hVsub_tri.1, rfl, hW_tri⟩
    have hB_eq : Bᵀ * B = A := by
      apply Matrix.submatrix_injective e.surjective e.surjective
      change (Bᵀ * B).submatrix e e = A.submatrix e e
      rw [← Matrix.submatrix_mul_equiv (M := Bᵀ) (N := B) e e e, ← Matrix.transpose_submatrix,
        hBsub, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      ext x y
      rcases x with i | i <;> rcases y with j | j
      · simpa [Matrix.toBlocks₁₁] using (congr_fun (congr_fun hA11_eq i) j).symm
      · simpa [Matrix.toBlocks₁₂] using (congr_fun (congr_fun hA12_eq i) j).symm
      · have h21 : (A.submatrix e e).toBlocks₂₁ = V₁₂ᵀ * V₁₁ := by
          rw [hAsub_eq, hV_blocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]; simp
        simpa [Matrix.toBlocks₂₁] using (congr_fun (congr_fun h21 i) j).symm
      · simpa [Matrix.toBlocks₂₂, hW_eq] using (congr_fun (congr_fun hA22_eq i) j).symm
    exact ⟨B, hB_tri, hB_eq⟩
  · rintro ⟨B, hB_tri, hB_eq⟩; ext i j
    let Bsub := B.submatrix e e
    have hBsub_tri := (isUpperTriangular_finSumSplit_iff hrn B).mp hB_tri
    obtain ⟨hB11, hB12⟩ := hB_blocks_eq B hB_tri hB_eq
    have hrec : Matrix.fromBlocks V₁₁ V₁₂ 0 Bsub.toBlocks₂₂ = Bsub := by
      conv_rhs => rw [← Matrix.fromBlocks_toBlocks Bsub]; rw [hB11, hB12, hBsub_tri.2.1]
    change ((Matrix.fromBlocks V₁₁ V₁₂ 0 Bsub.toBlocks₂₂).reindex e e) i j = B i j
    rw [hrec]; simp [Bsub, Matrix.reindex_apply]
  · rintro ⟨W, _, _⟩; ext i j; simp [Matrix.toBlocks₂₂, Matrix.reindex_apply]

/-- Explicit bijection between the Cholesky roots of a symmetric `n × n` matrix `A` in LPN form
of rank `r` and the Cholesky roots of the `(n - r) × (n - r)` zero matrix over `ZMod 2`. -/
noncomputable def choleskyEquivZeroOfIsLPNForm {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hSymm : A.IsSymm) (hLPN : IsLPNForm A)
    (hr : A.rank = r) :
    {B : Matrix (Fin n) (Fin n) (ZMod 2) // B.IsUpperTriangular ∧ Bᵀ * B = A} ≃
      {W : Matrix (Fin (n - r)) (Fin (n - r)) (ZMod 2) // W.IsUpperTriangular ∧ Wᵀ * W = 0} :=
  Classical.choice (exists_choleskyEquivZeroOfIsLPNForm hSymm hLPN hr)

/-- For any symmetric `n × n` matrix `A` over `ZMod 2` in LPN form of rank `r`, the number of
Cholesky roots of `A` equals the number of Cholesky roots of the `(n - r) × (n - r)` zero matrix
(`|\mathcal{C}_{n - r}|`). -/
theorem cholesky_card_eq_of_isLPNForm {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hSymm : A.IsSymm) (hLPN : IsLPNForm A)
    (hr : A.rank = r) :
    (Finset.univ.filter (fun B : Matrix (Fin n) (Fin n) (ZMod 2) ↦
      B.IsUpperTriangular ∧ Bᵀ * B = A)).card =
    (Finset.univ.filter (fun W : Matrix (Fin (n - r)) (Fin (n - r)) (ZMod 2) ↦
      W.IsUpperTriangular ∧ Wᵀ * W = 0)).card := by
  classical
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (choleskyEquivZeroOfIsLPNForm hSymm hLPN hr)

/-- If a bicolored graph on `Fin n` is pressable and its augmented adjacency matrix `M` has rank
`r`, then the number of Cholesky roots of `M` equals the number of Cholesky roots of the
`(n - r) × (n - r)` zero matrix. -/
theorem pressable_cholesky_card_eq {n r : ℕ} {B : BicoloredGraph (Fin n)}
    (hpress : BicoloredGraph.IsPressableGraph n B)
    (hr : (BicoloredGraph.bicoloredAdjMatrix B).rank = r) :
    (Finset.univ.filter (fun U : Matrix (Fin n) (Fin n) (ZMod 2) ↦
      U.IsUpperTriangular ∧ Uᵀ * U = BicoloredGraph.bicoloredAdjMatrix B)).card =
    (Finset.univ.filter (fun W : Matrix (Fin (n - r)) (Fin (n - r)) (ZMod 2) ↦
      W.IsUpperTriangular ∧ Wᵀ * W = 0)).card :=
  cholesky_card_eq_of_isLPNForm (BicoloredGraph.bicoloredAdjMatrix_isSymm B)
    ((isPressableGraph_iff_isLPNForm B).mp hpress) hr

/-! ### Discrepancy Witnesses and Section 4 Non-LPN Example -/

/-- Rank-slice discrepancy witness (`|\mathcal{C}_n(n - r)|` vs `|\mathcal{C}_{n - r}|`): for
`n = 3, r = 2`, the symmetric LPN matrix `diag(1, 1, 0)` has `1` Cholesky root (equal to
`|\mathcal{C}_1|`), whereas `|\mathcal{C}_3(1)| ≠ 1`. -/
theorem corollary_factorization_rank_slice_counterexample :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.diagonal ![1, 1, 0]
    A.IsSymm ∧ IsLPNForm A ∧ A.rank = 2 ∧
      (Finset.univ.filter (fun B : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦
        B.IsUpperTriangular ∧ Bᵀ * B = A)).card = 1 ∧
      (Finset.univ.filter (fun U : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦
        U.IsUpperTriangular ∧ U.rank = 3 - 2 ∧ Uᵀ * U = 0)).card ≠ 1 := by
  classical
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.diagonal ![1, 1, 0]
  have hSymm : A.IsSymm := Matrix.isSymm_diagonal _
  have hrank : A.rank = 2 := by dsimp [A]; rw [Matrix.rank_diagonal]; decide
  have hLPN : IsLPNForm A := by
    intro k hk1 hk3; rw [hrank]; interval_cases k
    · have hsub : leadingPrincipalSubmatrix A 1 hk3 = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [A]
      rw [hsub, Matrix.det_one]; simp
    · have hsub : leadingPrincipalSubmatrix A 2 hk3 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      rw [hsub, Matrix.det_one]; simp
    · have hsub : leadingPrincipalSubmatrix A 3 hk3 = A := by ext i j; rfl
      rw [hsub]; dsimp [A]; rw [Matrix.det_diagonal]; decide
  have hcard1 :
      (Finset.univ.filter (fun B : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦
        B.IsUpperTriangular ∧ Bᵀ * B = A)).card = 1 := by
    rw [cholesky_card_eq_of_isLPNForm hSymm hLPN hrank]
    have huniq : Finset.univ.filter (fun W : Matrix (Fin (3 - 2)) (Fin (3 - 2)) (ZMod 2) ↦
          W.IsUpperTriangular ∧ Wᵀ * W = 0) = {0} := by
      ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨_, hW⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Matrix.blockTriangular_zero, by simp⟩⟩
      have h00 := congr_fun (congr_fun hW 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h00
      ext i j; fin_cases i; fin_cases j
      rcases zmod_two_eq_zero_or_one (W 0 0) with h | h <;> simp_all
    rw [huniq, Finset.card_singleton]
  let U₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 0, 1], ![0, 0, 1], ![0, 0, 0]]
  let U₂ : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 1, 1], ![0, 1, 1], ![0, 0, 0]]
  have hU₁_tri : U₁.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [U₁]
  have hU₂_tri : U₂.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [U₂]
  have hU₁_sq : U₁ᵀ * U₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.zero_apply, Fin.isValue] <;> decide
  have hU₂_sq : U₂ᵀ * U₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [U₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.zero_apply, Fin.isValue] <;> decide
  have rank_col2 : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (∀ i j, j ≠ 2 → M i j = 0) → M ≠ 0 → M.rank = 1 := by
    intro M hzero hne
    have hpos : 0 < M.rank := Nat.pos_of_ne_zero (mt (rank_eq_zero_iff M).mp hne)
    have hle : M.rank ≤ 1 := by
      rw [← Matrix.rank_transpose]
      refine (Matrix.rank_le_card_of_support_subset Mᵀ ({2} : Finset (Fin 3)) ?_).trans_eq
        (Finset.card_singleton 2)
      intro i hi; simp only [Function.mem_support, ne_eq] at hi
      by_contra hni; apply hi; ext j; exact hzero j i (by simpa using hni)
    omega
  have hU₁_rank : U₁.rank = 1 := rank_col2 U₁
    (fun i j hj ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | decide)
    (fun h ↦ by have := congr_fun (congr_fun h 1) 2; simp [U₁] at this)
  have hU₂_rank : U₂.rank = 1 := by
    have hpos : 0 < U₂.rank := Nat.pos_of_ne_zero (mt (rank_eq_zero_iff U₂).mp
      (fun h ↦ by have := congr_fun (congr_fun h 0) 1; simp [U₂] at this))
    have hU₂_eq : U₂ = Matrix.vecMulVec ![1, 1, 0] ![0, 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hle : U₂.rank ≤ 1 := by rw [hU₂_eq]; exact Matrix.rank_vecMulVec_le _ _
    omega
  have hne12 : U₁ ≠ U₂ := fun h ↦ by have := congr_fun (congr_fun h 0) 1; simp [U₁, U₂] at this
  have hge2 : 2 ≤ (Finset.univ.filter (fun U : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦
      U.IsUpperTriangular ∧ U.rank = 3 - 2 ∧ Uᵀ * U = 0)).card := by
    have hsub : {U₁, U₂} ⊆ Finset.univ.filter (fun U : Matrix (Fin 3) (Fin 3) (ZMod 2) ↦
        U.IsUpperTriangular ∧ U.rank = 3 - 2 ∧ Uᵀ * U = 0) := by
      intro U hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · simp [hU₁_tri, hU₁_rank, hU₁_sq]
      · simp [hU₂_tri, hU₂_rank, hU₂_sq]
    calc 2 = ({U₁, U₂} : Finset (Matrix (Fin 3) (Fin 3) (ZMod 2))).card :=
          (Finset.card_pair hne12).symm
      _ ≤ _ := Finset.card_le_card hsub
  exact ⟨hSymm, hLPN, hrank, hcard1, by omega⟩

/-- Counterexample showing symmetry is necessary in the LPN Cholesky count identity: the
upper-triangular `2 × 2` matrix `[[1, 1], [0, 1]]` over `ZMod 2` is in LPN form of rank `2`,
yet is not symmetric and admits `0` Cholesky factorizations (whereas `|\mathcal{C}_0| = 1`). -/
theorem corollary_factorization_nonsymmetric_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if j < i then 0 else 1
    IsLPNForm A ∧ A.rank = 2 ∧ ¬A.IsSymm ∧
      (Finset.univ.filter (fun B : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
        B.IsUpperTriangular ∧ Bᵀ * B = A)).card = 0 := by
  classical
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if j < i then 0 else 1
  have hAtri : A.IsUpperTriangular := fun i j hij ↦ by change j < i at hij; simp [A, hij]
  have hAdet : A.det = 1 := by rw [Matrix.det_of_isUpperTriangular hAtri]; decide
  have hrank : A.rank = 2 := (det_eq_one_iff_rank_eq A).mp hAdet
  have hLPN : IsLPNForm A := by
    intro k hk1 hk2; rw [hrank]; interval_cases k
    · have h1 : leadingPrincipalSubmatrix A 1 hk2 = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [A]
      rw [h1, Matrix.det_one]; simp
    · have h2 : leadingPrincipalSubmatrix A 2 hk2 = A := by ext i j; rfl
      rw [h2, hAdet]; simp
  have hnsymm : ¬A.IsSymm := fun h ↦ by have h01 := h.apply 0 1; simp [A] at h01
  have hcard0 : (Finset.univ.filter (fun B : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
      B.IsUpperTriangular ∧ Bᵀ * B = A)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun B _ ⟨_, hB⟩ ↦ hnsymm (hB ▸ Matrix.isSymm_transpose_mul_self B)
  exact ⟨hLPN, hrank, hnsymm, hcard0⟩

/-- Non-LPN counterexample: the symmetric `2 × 2` matrix `diag(0, 1)` of rank `1` is not in LPN
form and has `2` distinct Cholesky roots, whereas the `1 × 1` zero matrix has only `1` Cholesky
root. -/
theorem non_lpn_two_cholesky_roots_example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.diagonal ![0, 1]
    M.IsSymm ∧ M.rank = 1 ∧ ¬IsLPNForm M ∧
      (Finset.univ.filter (fun U : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
        U.IsUpperTriangular ∧ Uᵀ * U = M)).card = 2 := by
  classical
  let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.diagonal ![0, 1]
  have hSymm : M.IsSymm := Matrix.isSymm_diagonal _
  have hrank : M.rank = 1 := by dsimp [M]; rw [Matrix.rank_diagonal]; decide
  have hnotLPN : ¬IsLPNForm M := fun h ↦ by
    have h1 := h 1 le_rfl (by omega)
    have hsub : leadingPrincipalSubmatrix M 1 (by omega) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [M]
    rw [hsub, Matrix.det_zero, hrank] at h1; simp at h1
  let U₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 0], ![0, 1]]
  let U₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![0, 0]]
  have hset : Finset.univ.filter (fun U : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦
      U.IsUpperTriangular ∧ Uᵀ * U = M) = {U₁, U₂} := by
    ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hUtri, hUeq⟩
      have h10 : U 1 0 = 0 := hUtri (by decide : (0 : Fin 2) < 1)
      have h00 : U 0 0 = 0 := by
        have e00 := congr_fun (congr_fun hUeq 0) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, h10, mul_zero,
          add_zero, M, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at e00
        simpa [zmod_two_mul_self] using e00
      have h2 : U 0 1 * U 0 1 + U 1 1 * U 1 1 = 1 := by
        have e11 := congr_fun (congr_fun hUeq 1) 1
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, M] using e11
      rcases zmod_two_eq_zero_or_one (U 0 1) with h01 | h01 <;>
        rcases zmod_two_eq_zero_or_one (U 1 1) with h11 | h11
      · simp [h01, h11] at h2
      · left; ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, h00, h10, h01, h11]
      · right; ext i j; fin_cases i <;> fin_cases j <;> simp [U₂, h00, h10, h01, h11]
      · simp [h01, h11] at h2
    · rintro (rfl | rfl) <;> refine ⟨fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [U₁, U₂], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, U₂, M, Matrix.mul_apply]⟩
  have hne : U₁ ≠ U₂ := fun h ↦ by have := congr_fun (congr_fun h 1) 1; simp [U₁, U₂] at this
  exact ⟨hSymm, hrank, hnotLPN, by rw [hset, Finset.card_pair hne]⟩

end Papers.arxiv_2512_12496
