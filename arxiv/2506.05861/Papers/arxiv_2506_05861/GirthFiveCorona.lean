module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFourSubmatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Girth-Five `5`-Cycle Corona Model Matrix and `D₅` Reparametrization (`arXiv:2506.05861v1`)

This module formalizes the `5`-cycle corona vertices, consecutive and star `2`-path profiles, the
`10 × 10` principal submatrix formula `mMatrix_submatrix_girth5Corona_eq`, and dihedral `D₅`
reparametrization for Krystal Guo and Gordon F. Royle, *"Cubic graphs with no eigenvalues in the
interval (-2,0)"* (`arXiv:2506.05861v1`, `girth5X.tex:55-90`, `\label{fig:corona5}`).

## Main declarations

- `Papers.«arxiv-2506.05861».girth5Pendant`,
  `Papers.«arxiv-2506.05861».girth5CoronaVerts`,
  `Papers.«arxiv-2506.05861».girth5ConsecProfile`,
  `Papers.«arxiv-2506.05861».girth5StarProfile`: `5`-cycle pendant vertices, `10`-vertex corona
  set, and `(c, s)` profile indicators.
- `Papers.«arxiv-2506.05861».girth5CoronaModelMatrix`,
  `Papers.«arxiv-2506.05861».girth5CoronaIndex`,
  `Papers.«arxiv-2506.05861».mMatrix_submatrix_girth5Corona_eq`: `10 × 10` model matrix `M_{SS}`
  and equality with `(mMatrix G).submatrix ι ι`.
- `Papers.«arxiv-2506.05861».d5Consec`, `Papers.«arxiv-2506.05861».d5Star`,
  `Papers.«arxiv-2506.05861».girth5_d5_reparam`: dihedral `D₅` symmetry on `5`-cycles.
- `Papers.«arxiv-2506.05861».encGirth5Profile`,
  `Papers.«arxiv-2506.05861».allowedGirth5ProfileCodes`,
  `Papers.«arxiv-2506.05861».exists_d5_allowedGirth5ProfileCode`: certified `10 × 10` PSD pruning
  of `(c, s)` profiles up to `D₅`.

## Source correspondence

- `girth5X.tex` (`55-99`, `\label{fig:corona5}`): `girth5CoronaVerts`, `girth5ConsecProfile`,
  `girth5StarProfile`, `girth5CoronaModelMatrix`, `mMatrix_submatrix_girth5Corona_eq`,
  `exists_d5_allowedGirth5ProfileCode`.

-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

/-- Decidable adjacency instance for `thickeningSubgraph G S`. -/
instance instDecidableRelThickeningSubgraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (thickeningSubgraph G S).Adj := fun u v ↦ by
  rw [thickeningSubgraph_adj]; infer_instance

section CoronaModel

/-- Pendant third-neighbor map `v : ZMod 5 → V` of a `5`-cycle `u` in a cubic graph `G`. -/
noncomputable abbrev girth5Pendant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    ZMod 5 → V :=
  thirdNeighbor G hreg (by decide) u hu_inj hu_adj

/-- Definitional expansion of `girth5Pendant`. -/
theorem girth5Pendant_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V) (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) :
    girth5Pendant G hreg u hu_inj hu_adj i =
      thirdNeighbor G hreg (by decide) u hu_inj hu_adj i := rfl

/-- The `10`-vertex corona set `S = V(Cor(C))` of a `5`-cycle `u` in a cubic graph `G`. -/
noncomputable def girth5CoronaVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) : Finset V :=
  Finset.univ.image u ∪ Finset.univ.image (girth5Pendant G hreg u hu_inj hu_adj)

/-- Definitional expansion of `girth5CoronaVerts`. -/
theorem girth5CoronaVerts_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    girth5CoronaVerts G hreg u hu_inj hu_adj =
      Finset.univ.image u ∪ Finset.univ.image (girth5Pendant G hreg u hu_inj hu_adj) := rfl

/-- Membership characterization for `girth5CoronaVerts`. -/
@[simp, grind =]
theorem mem_girth5CoronaVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (x : V) :
    x ∈ girth5CoronaVerts G hreg u hu_inj hu_adj ↔
      (∃ i : ZMod 5, u i = x) ∨ (∃ i : ZMod 5, girth5Pendant G hreg u hu_inj hu_adj i = x) := by
  simp [girth5CoronaVerts_def]

/-- Consecutive `2`-path indicator `c : ZMod 5 → Fin 2` of a `5`-cycle corona (`c i = 1` iff `v i`
and `v (i + 1)` share a common neighbor). -/
noncomputable def girth5ConsecProfile {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) : Fin 2 :=
  if (G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj i) ∩
        G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj (i + 1))).card = 1
  then 1 else 0

/-- Definitional expansion of `girth5ConsecProfile`. -/
theorem girth5ConsecProfile_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) :
    girth5ConsecProfile G hreg u hu_inj hu_adj i =
      if (G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj i) ∩
            G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj (i + 1))).card = 1
      then 1 else 0 := rfl

/-- Star indicator `s : ZMod 5 → Fin 3` of a `5`-cycle corona (`s i = 2` if `v i ~ v (i + 2)`,
`1` if `v i` and `v (i + 2)` share a common neighbor, else `0`). -/
noncomputable def girth5StarProfile {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) : Fin 3 :=
  if G.Adj (girth5Pendant G hreg u hu_inj hu_adj i)
      (girth5Pendant G hreg u hu_inj hu_adj (i + 2)) then 2
  else if (G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj i) ∩
        G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj (i + 2))).card = 1
  then 1 else 0

/-- Definitional expansion of `girth5StarProfile`. -/
theorem girth5StarProfile_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (i : ZMod 5) :
    girth5StarProfile G hreg u hu_inj hu_adj i =
      if G.Adj (girth5Pendant G hreg u hu_inj hu_adj i)
          (girth5Pendant G hreg u hu_inj hu_adj (i + 2)) then 2
      else if (G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj i) ∩
            G.neighborFinset (girth5Pendant G hreg u hu_inj hu_adj (i + 2))).card = 1
      then 1 else 0 := rfl

/-- Integer `10 × 10` corona model matrix indexed by `Fin 10` (`0..4` cycle vertices `u_i`, `5..9`
pendant vertices `v_i`). -/
def girth5CoronaModelMatrixInt (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) :
    Matrix (Fin 10) (Fin 10) ℤ := fun a b ↦
  if a.val < 5 then
    let i : ZMod 5 := a.val
    if b.val < 5 then
      let j : ZMod 5 := b.val
      if i = j then 3 else if j = i + 1 ∨ i = j + 1 then 2 else 1
    else
      let j : ZMod 5 := (b.val - 5 : ℕ)
      if i = j then 2 else if j = i + 1 ∨ i = j + 1 then 1
      else if j = i + 2 then (if s i = 2 then 1 else 0) else (if s j = 2 then 1 else 0)
  else
    let i : ZMod 5 := (a.val - 5 : ℕ)
    if b.val < 5 then
      let j : ZMod 5 := b.val
      if j = i then 2 else if i = j + 1 ∨ j = i + 1 then 1
      else if i = j + 2 then (if s j = 2 then 1 else 0) else (if s i = 2 then 1 else 0)
    else
      let j : ZMod 5 := (b.val - 5 : ℕ)
      if i = j then 3 else if j = i + 1 then ((c i).val : ℤ)
      else if i = j + 1 then ((c j).val : ℤ)
      else if j = i + 2 then ((s i).val : ℤ) else ((s j).val : ℤ)

/-- Entrywise expansion of `girth5CoronaModelMatrixInt`. -/
theorem girth5CoronaModelMatrixInt_apply (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3)
    (a b : Fin 10) :
    girth5CoronaModelMatrixInt c s a b =
      if a.val < 5 then
        let i : ZMod 5 := a.val
        if b.val < 5 then
          let j : ZMod 5 := b.val
          if i = j then 3 else if j = i + 1 ∨ i = j + 1 then 2 else 1
        else
          let j : ZMod 5 := (b.val - 5 : ℕ)
          if i = j then 2 else if j = i + 1 ∨ i = j + 1 then 1
          else if j = i + 2 then (if s i = 2 then 1 else 0) else (if s j = 2 then 1 else 0)
      else
        let i : ZMod 5 := (a.val - 5 : ℕ)
        if b.val < 5 then
          let j : ZMod 5 := b.val
          if j = i then 2 else if i = j + 1 ∨ j = i + 1 then 1
          else if i = j + 2 then (if s j = 2 then 1 else 0) else (if s i = 2 then 1 else 0)
        else
          let j : ZMod 5 := (b.val - 5 : ℕ)
          if i = j then 3 else if j = i + 1 then ((c i).val : ℤ)
          else if i = j + 1 then ((c j).val : ℤ)
          else if j = i + 2 then ((s i).val : ℤ) else ((s j).val : ℤ) := rfl

/-- Real `10 × 10` corona model matrix `M_{SS}` parameterized by `(c, s)`. -/
def girth5CoronaModelMatrix (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  (girth5CoronaModelMatrixInt c s).map Int.cast

/-- Definitional expansion of `girth5CoronaModelMatrix`. -/
theorem girth5CoronaModelMatrix_def (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) :
    girth5CoronaModelMatrix c s = (girth5CoronaModelMatrixInt c s).map Int.cast := rfl

/-- Entrywise evaluation of `girth5CoronaModelMatrix`. -/
@[simp, grind =]
theorem girth5CoronaModelMatrix_apply (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) (a b : Fin 10) :
    girth5CoronaModelMatrix c s a b = (girth5CoronaModelMatrixInt c s a b : ℝ) := rfl

/-- Standard `10`-vertex indexing `ι : Fin 10 → V` of a `5`-cycle corona (`0..4 ↦ u i`,
`5..9 ↦ v (i - 5)`). -/
noncomputable def girth5CoronaIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (a : Fin 10) : V :=
  if a.val < 5 then u a.val else girth5Pendant G hreg u hu_inj hu_adj (a.val - 5 : ℕ)

/-- Definitional expansion of `girth5CoronaIndex`. -/
theorem girth5CoronaIndex_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (a : Fin 10) :
    girth5CoronaIndex G hreg u hu_inj hu_adj a =
      if a.val < 5 then u a.val else girth5Pendant G hreg u hu_inj hu_adj (a.val - 5 : ℕ) := rfl

/-- When `(5 : ℕ∞) ≤ G.egirth`, `v i ~ v j` implies `j = i + 2` or `i = j + 2`. -/
theorem adj_thirdNeighbor_five_imp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) {i j : ZMod 5}
    (hadj : G.Adj (girth5Pendant G hreg u hu_inj hu_adj i)
      (girth5Pendant G hreg u hu_inj hu_adj j)) :
    j = i + 2 ∨ i = j + 2 := by
  obtain ⟨k, _, hk2, hge, hdir⟩ :=
    adj_thirdNeighbor_imp_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj hadj
  obtain rfl : k = 2 := by omega
  simpa using hdir

/-- Consecutive third neighbors `v i` and `v (i + 1)` are non-adjacent when `(5 : ℕ∞) ≤ G.egirth`.
-/
theorem not_adj_thirdNeighbor_add_one_of_five_le_egirth {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) :
    ¬ G.Adj (girth5Pendant G hreg u hu_inj hu_adj i)
      (girth5Pendant G hreg u hu_inj hu_adj (i + 1)) := fun hadj ↦
  ((by decide : ∀ a : ZMod 5, ¬ (a + 1 = a + 2 ∨ a = a + 1 + 2)) i)
    (adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hadj)

/-- Cycle neighborhood formula `G.neighborFinset (u i) = {u (i - 1), u (i + 1), v i}` on a
`5`-cycle in a cubic graph. -/
theorem cycle5_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) :
    G.neighborFinset (u i) =
      {u (i - 1), u (i + 1), girth5Pendant G hreg u hu_inj hu_adj i} :=
  neighborFinset_eq_of_three_adj hreg (by simpa [sub_add_cancel] using (hu_adj (i - 1)).symm)
    (hu_adj i) (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj i)
    (hu_inj.ne ((by decide : ∀ a : ZMod 5, a - 1 ≠ a + 1) i))
    (thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj i).symm
    (thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj i).symm

/-- `s k = 2` iff `v k` and `v (k + 2)` are adjacent in `G`. -/
theorem girth5StarProfile_eq_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (k : ZMod 5) :
    girth5StarProfile G hreg u hu_inj hu_adj k = 2 ↔
      G.Adj (girth5Pendant G hreg u hu_inj hu_adj k)
        (girth5Pendant G hreg u hu_inj hu_adj (k + 2)) := by
  rw [girth5StarProfile_def]; split_ifs with h1 <;> simp [h1]

private lemma zmod5_trichotomy (i j : ZMod 5) :
    i = j ∨ (j = i + 1 ∨ i = j + 1) ∨ (j = i + 2 ∨ i = j + 2) := by decide +revert

/-- The `10 × 10` principal submatrix of `mMatrix G` on `girth5CoronaIndex` equals
`girth5CoronaModelMatrix c s`. -/
theorem mMatrix_submatrix_girth5Corona_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    (mMatrix G).submatrix (girth5CoronaIndex G hreg u hu_inj hu_adj)
        (girth5CoronaIndex G hreg u hu_inj hu_adj) =
      girth5CoronaModelMatrix (girth5ConsecProfile G hreg u hu_inj hu_adj)
        (girth5StarProfile G hreg u hu_inj hu_adj) := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  have hv_inj := thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj
    hu_adj
  have hv_out := thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj
  have hu_v_ne : ∀ i j : ZMod 5, u i ≠ girth5Pendant G hreg u hu_inj hu_adj j :=
    fun i j h ↦ hv_out j ⟨i, h⟩
  have hm_uu2 : ∀ k : ZMod 5, mMatrix G (u k) (u (k + 2)) = 1 := fun k ↦ by
    have hne : u k ≠ u (k + 2) := hu_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 2) k)
    have hnot : ¬ G.Adj (u k) (u (k + 2)) := fun hadj ↦
      ((by decide : ∀ a : ZMod 5, ¬ (a + 2 = a + 1 ∨ a + 2 = a - 1)) k)
        ((cycle_adj_iff_of_egirth hg5 u hu_inj hu_adj _ _).mp hadj)
    rw [mMatrix_apply_of_ne_of_not_adj G hne hnot]
    have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne
    have h2 : G.Adj (u (k + 2)) (u (k + 1)) := by convert (hu_adj (k + 1)).symm using 2; ring
    have hge : 1 ≤ (G.neighborFinset (u k) ∩ G.neighborFinset (u (k + 2))).card :=
      Finset.card_pos.mpr ⟨u (k + 1), Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (hu_adj k), (G.mem_neighborFinset _ _).mpr h2⟩⟩
    exact_mod_cast (show _ = 1 by omega)
  have hm_uu : ∀ i j : ZMod 5, mMatrix G (u i) (u j) =
      (((if i = j then (3 : ℤ) else if j = i + 1 ∨ i = j + 1 then 2 else 1) : ℤ) : ℝ) := by
    intro i j
    rcases zmod5_trichotomy i j with rfl | (rfl | rfl) | (rfl | rfl)
    · simp [hreg]
    · have hz := (by decide : ∀ a : ZMod 5, a ≠ a + 1) i
      simpa [hz] using mMatrix_adj_of_egirth G hg4 (hu_adj i)
    · have hz := (by decide : ∀ a : ZMod 5, a + 1 ≠ a) j
      simpa [hz] using mMatrix_adj_of_egirth G hg4 (hu_adj j).symm
    · have h0 := (by decide : ∀ a : ZMod 5, a ≠ a + 2 ∧ ¬ (a + 2 = a + 1 ∨ a = a + 2 + 1)) i
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0.1),
        ite_eq_right_of_eq_false _ _ (eq_false h0.2)]
      simpa using hm_uu2 i
    · have h0 := (by decide : ∀ a : ZMod 5, a + 2 ≠ a ∧ ¬ (a = a + 2 + 1 ∨ a + 2 = a + 1)) j
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0.1),
        ite_eq_right_of_eq_false _ _ (eq_false h0.2), mMatrix_symm G]
      simpa using hm_uu2 j
  have hm_uv : ∀ i j : ZMod 5,
      mMatrix G (u i) (girth5Pendant G hreg u hu_inj hu_adj j) =
        (((if i = j then (2 : ℤ)
          else if j = i + 1 ∨ i = j + 1 then 1
          else if j = i + 2 then
            (if girth5StarProfile G hreg u hu_inj hu_adj i = 2 then 1 else 0)
          else (if girth5StarProfile G hreg u hu_inj hu_adj j = 2 then 1 else 0)) : ℤ) : ℝ) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa using mMatrix_adj_of_egirth G hg4 (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj i)
    · simp only [hij, ↓reduceIte]
      have hnot : ¬ G.Adj (u i) (girth5Pendant G hreg u hu_inj hu_adj j) := fun h ↦
        hij ((cycle_adj_thirdNeighbor_iff_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj
          hu_adj j i).mp h)
      have hnb := cycle5_neighborFinset_eq hreg hu_inj hu_adj i
      have hne_12 : u (i - 1) ≠ u (i + 1) := hu_inj.ne ((by decide : ∀ a : ZMod 5, a - 1 ≠ a + 1) i)
      have hadj_u : ∀ k : ZMod 5,
          G.Adj (girth5Pendant G hreg u hu_inj hu_adj j) (u k) ↔ k = j := fun k ↦ by
        rw [SimpleGraph.adj_comm,
          cycle_adj_thirdNeighbor_iff_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj]
      rw [mMatrix_apply_of_ne_of_not_adj G (hu_v_ne i j) hnot,
        card_inter_neighborFinset_of_eq_triple hnb hne_12 (hu_v_ne _ _) (hu_v_ne _ _)]
      simp only [hadj_u]
      rcases zmod5_trichotomy i j with rfl | (rfl | rfl) | (rfl | rfl)
      · exact absurd rfl hij
      · have hn1 : i - 1 ≠ i + 1 := (by decide : ∀ a : ZMod 5, a - 1 ≠ a + 1) i
        have hnv : ¬ G.Adj (girth5Pendant G hreg u hu_inj hu_adj (i + 1))
            (girth5Pendant G hreg u hu_inj hu_adj i) := fun h ↦
          not_adj_thirdNeighbor_add_one_of_five_le_egirth hreg hg5 hu_inj hu_adj i h.symm
        simp [hn1, hnv]
      · have hp : j + 1 - 1 = j := by ring
        have hn2 : j + 1 + 1 ≠ j := (by decide : ∀ a : ZMod 5, a + 1 + 1 ≠ a) j
        simp [hp, hn2, not_adj_thirdNeighbor_add_one_of_five_le_egirth hreg hg5 hu_inj hu_adj j]
      · have hz := (by decide : ∀ a : ZMod 5,
            ¬ (a + 2 = a + 1 ∨ a = a + 2 + 1) ∧ a - 1 ≠ a + 2 ∧ a + 1 ≠ a + 2) i
        simp only [hz.1, hz.2.1, hz.2.2, ↓reduceIte, zero_add, G.adj_comm,
          ← girth5StarProfile_eq_two_iff hreg hu_inj hu_adj i]
        split_ifs <;> simp
      · have hz := (by decide : ∀ a : ZMod 5,
            ¬ (a = a + 2 + 1 ∨ a + 2 = a + 1) ∧ a ≠ a + 2 + 2 ∧ a + 2 - 1 ≠ a ∧ a + 2 + 1 ≠ a) j
        simp only [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ↓reduceIte, zero_add,
          ← girth5StarProfile_eq_two_iff hreg hu_inj hu_adj j]
        split_ifs <;> simp
  have hm_consec : ∀ k : ZMod 5,
      mMatrix G (girth5Pendant G hreg u hu_inj hu_adj k)
        (girth5Pendant G hreg u hu_inj hu_adj (k + 1)) =
        ((girth5ConsecProfile G hreg u hu_inj hu_adj k).val : ℝ) := fun k ↦ by
    have hne := hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 1) k)
    rw [mMatrix_apply_of_ne_of_not_adj G hne
      (not_adj_thirdNeighbor_add_one_of_five_le_egirth hreg hg5 hu_inj hu_adj k),
      girth5ConsecProfile_def]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne) with h | h <;> simp [h]
  have hm_star : ∀ k : ZMod 5,
      mMatrix G (girth5Pendant G hreg u hu_inj hu_adj k)
        (girth5Pendant G hreg u hu_inj hu_adj (k + 2)) =
        ((girth5StarProfile G hreg u hu_inj hu_adj k).val : ℝ) := fun k ↦ by
    have hne := hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 2) k)
    rw [girth5StarProfile_def]
    by_cases hadj : G.Adj (girth5Pendant G hreg u hu_inj hu_adj k)
        (girth5Pendant G hreg u hu_inj hu_adj (k + 2))
    · simp only [hadj, ↓reduceIte, Fin.val_two, Nat.cast_ofNat]
      exact mMatrix_adj_of_egirth G hg4 hadj
    · simp only [hadj, ↓reduceIte]
      rw [mMatrix_apply_of_ne_of_not_adj G hne hadj]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne) with h | h <;> simp [h]
  ext a b
  rw [Matrix.submatrix_apply, girth5CoronaIndex_def, girth5CoronaIndex_def,
    girth5CoronaModelMatrix_apply, girth5CoronaModelMatrixInt_apply]
  by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5 <;> simp only [ha, hb, ↓reduceIte]
  · exact hm_uu a.val b.val
  · exact hm_uv a.val (b.val - 5 : ℕ)
  · rw [mMatrix_symm G]; exact hm_uv b.val (a.val - 5 : ℕ)
  · generalize ((a.val - 5 : ℕ) : ZMod 5) = i
    generalize ((b.val - 5 : ℕ) : ZMod 5) = j
    rcases zmod5_trichotomy i j with rfl | (rfl | rfl) | (rfl | rfl)
    · simp [hreg]
    · have hz := (by decide : ∀ x : ZMod 5, x ≠ x + 1) i
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
        ite_eq_left_of_eq_true _ _ (eq_true rfl), Int.cast_natCast]
      exact hm_consec i
    · have hz := (by decide : ∀ x : ZMod 5, x + 1 ≠ x ∧ x ≠ x + 1 + 1) j
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz.1),
        ite_eq_right_of_eq_false _ _ (eq_false hz.2),
        ite_eq_left_of_eq_true _ _ (eq_true rfl), Int.cast_natCast, mMatrix_symm G]
      exact hm_consec j
    · have hz := (by decide : ∀ x : ZMod 5, x ≠ x + 2 ∧ x + 2 ≠ x + 1 ∧ x ≠ x + 2 + 1) i
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz.1),
        ite_eq_right_of_eq_false _ _ (eq_false hz.2.1),
        ite_eq_right_of_eq_false _ _ (eq_false hz.2.2),
        ite_eq_left_of_eq_true _ _ (eq_true rfl), Int.cast_natCast]
      exact hm_star i
    · have hz := (by decide : ∀ x : ZMod 5,
          x + 2 ≠ x ∧ x ≠ x + 2 + 1 ∧ x + 2 ≠ x + 1 ∧ x ≠ x + 2 + 2) j
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz.1),
        ite_eq_right_of_eq_false _ _ (eq_false hz.2.1),
        ite_eq_right_of_eq_false _ _ (eq_false hz.2.2.1),
        ite_eq_right_of_eq_false _ _ (eq_false hz.2.2.2),
        Int.cast_natCast, mMatrix_symm G]
      exact hm_star j

/-- Dihedral `D₅` action on `girth5ConsecProfile`. -/
def d5Consec (c : ZMod 5 → Fin 2) (a b : ZMod 5) (i : ZMod 5) : Fin 2 :=
  if a = 1 then c (i + b) else c (-i - 1 + b)

/-- Definitional expansion of `d5Consec`. -/
theorem d5Consec_def (c : ZMod 5 → Fin 2) (a b i : ZMod 5) :
    d5Consec c a b i = if a = 1 then c (i + b) else c (-i - 1 + b) := rfl

/-- Dihedral `D₅` action on `girth5StarProfile`. -/
def d5Star (s : ZMod 5 → Fin 3) (a b : ZMod 5) (i : ZMod 5) : Fin 3 :=
  if a = 1 then s (i + b) else s (-i - 2 + b)

/-- Definitional expansion of `d5Star`. -/
theorem d5Star_def (s : ZMod 5 → Fin 3) (a b i : ZMod 5) :
    d5Star s a b i = if a = 1 then s (i + b) else s (-i - 2 + b) := rfl

/-- Reparametrizing a `5`-cycle `u` by `i ↦ a * i + b` (`a ∈ {1, -1}`) yields an injective
`5`-cycle with identical `girth5CoronaVerts` and `D₅`-transformed `(c, s)` profiles. -/
theorem girth5_d5_reparam {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    {a : ZMod 5} (ha : a = 1 ∨ a = -1) (b : ZMod 5) :
    let u' : ZMod 5 → V := fun i ↦ u (a * i + b)
    ∃ (hu'_inj : Function.Injective u') (hu'_adj : ∀ t : ZMod 5, G.Adj (u' t) (u' (t + 1))),
      (∀ i : ZMod 5, girth5Pendant G hreg u' hu'_inj hu'_adj i =
        girth5Pendant G hreg u hu_inj hu_adj (a * i + b)) ∧
      girth5CoronaVerts G hreg u' hu'_inj hu'_adj = girth5CoronaVerts G hreg u hu_inj hu_adj ∧
      girth5ConsecProfile G hreg u' hu'_inj hu'_adj =
        d5Consec (girth5ConsecProfile G hreg u hu_inj hu_adj) a b ∧
      girth5StarProfile G hreg u' hu'_inj hu'_adj =
        d5Star (girth5StarProfile G hreg u hu_inj hu_adj) a b := by
  intro u'
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> decide
  have hσ_bij : Function.Bijective (fun i : ZMod 5 ↦ a * i + b) := by
    refine ⟨fun i j hij ↦ ?_, fun y ↦ ⟨a * (y - b), by linear_combination (y - b) * ha2⟩⟩
    have hmul : a * i = a * j := add_right_cancel hij
    calc i = a * a * i := by rw [ha2, one_mul]
      _ = a * (a * j) := by rw [mul_assoc, hmul]
      _ = j := by rw [← mul_assoc, ha2, one_mul]
  have hu'_inj : Function.Injective u' := hu_inj.comp hσ_bij.1
  have hu'_adj : ∀ t : ZMod 5, G.Adj (u' t) (u' (t + 1)) := fun t ↦ by
    rcases ha with rfl | rfl
    · convert hu_adj (t + b) using 2 <;> ring
    · convert (hu_adj (-(t + 1) + b)).symm using 2 <;> ring
  have hv_eq : ∀ i : ZMod 5, girth5Pendant G hreg u' hu'_inj hu'_adj i =
      girth5Pendant G hreg u hu_inj hu_adj (a * i + b) := fun i ↦ by
    symm
    refine (existsUnique_thirdNeighbor hreg (by decide) u' hu'_inj hu'_adj i).unique ?_
      (existsUnique_thirdNeighbor hreg (by decide) u' hu'_inj hu'_adj i).choose_spec.1
    refine ⟨thirdNeighbor_adj hreg (by decide) hu_inj hu_adj (a * i + b), ?_, ?_⟩
    · rcases ha with rfl | rfl <;> dsimp only [u']
      · rw [show (1 : ZMod 5) * i + b = i + b by ring,
          show (1 : ZMod 5) * (i - 1) + b = i + b - 1 by ring]
        exact thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj (i + b)
      · rw [show (-1 : ZMod 5) * i + b = -i + b by ring,
          show (-1 : ZMod 5) * (i - 1) + b = -i + b + 1 by ring]
        exact thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj (-i + b)
    · rcases ha with rfl | rfl <;> dsimp only [u']
      · rw [show (1 : ZMod 5) * i + b = i + b by ring,
          show (1 : ZMod 5) * (i + 1) + b = i + b + 1 by ring]
        exact thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj (i + b)
      · rw [show (-1 : ZMod 5) * i + b = -i + b by ring,
          show (-1 : ZMod 5) * (i + 1) + b = -i + b - 1 by ring]
        exact thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj (-i + b)
  refine ⟨hu'_inj, hu'_adj, hv_eq, ?_, ?_, ?_⟩
  · ext x; simp only [mem_girth5CoronaVerts, hv_eq, u']
    exact ⟨fun h ↦ h.imp (fun ⟨i, hi⟩ ↦ ⟨a * i + b, hi⟩) (fun ⟨i, hi⟩ ↦ ⟨a * i + b, hi⟩),
      fun h ↦ h.imp (fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := hσ_bij.2 j; ⟨i, by dsimp at hi; rw [hi, hj]⟩)
        (fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := hσ_bij.2 j; ⟨i, by dsimp at hi; rw [hi, hj]⟩)⟩
  · funext i; rw [girth5ConsecProfile_def, hv_eq i, hv_eq (i + 1), d5Consec_def]
    rcases ha with rfl | rfl
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), girth5ConsecProfile_def,
        show (1 : ZMod 5) * i + b = i + b by ring,
        show (1 : ZMod 5) * (i + 1) + b = i + b + 1 by ring]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (-1 : ZMod 5) ≠ 1)),
        girth5ConsecProfile_def, show (-1 : ZMod 5) * i + b = -i - 1 + b + 1 by ring,
        show (-1 : ZMod 5) * (i + 1) + b = -i - 1 + b by ring, Finset.inter_comm]
  · funext i; rw [girth5StarProfile_def, hv_eq i, hv_eq (i + 2), d5Star_def]
    rcases ha with rfl | rfl
    · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), girth5StarProfile_def,
        show (1 : ZMod 5) * i + b = i + b by ring,
        show (1 : ZMod 5) * (i + 2) + b = i + b + 2 by ring]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : (-1 : ZMod 5) ≠ 1)),
        girth5StarProfile_def, show (-1 : ZMod 5) * i + b = -i - 2 + b + 2 by ring,
        show (-1 : ZMod 5) * (i + 2) + b = -i - 2 + b by ring, Finset.inter_comm]
      simp only [G.adj_comm]

/-- Mixed-radix encoding `0..7775` of a `5`-cycle `(c, s)` profile tuple. -/
def encGirth5Profile (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ) : ℕ :=
  x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * (y0 + 3 * y1 + 9 * y2 + 27 * y3 + 81 * y4)

/-- Definitional expansion of `encGirth5Profile`. -/
theorem encGirth5Profile_def (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ) :
    encGirth5Profile x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 =
      x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 +
        32 * (y0 + 3 * y1 + 9 * y2 + 27 * y3 + 81 * y4) := rfl

/-- The `17` canonical `D₅` orbit-representative profile codes whose `10 × 10` corona model matrix
`M_{SS}` is positive semidefinite (`13` realizable configurations `X₀..X₁₂` plus `4` combinatorially
excluded profiles). -/
def allowedGirth5ProfileCodes : List ℕ :=
  [0, 7775, 1, 17, 19, 21, 23, 31, 869, 893, 871, 319, 1991, 5215, 3487, 6079, 7135]

/-- Definitional expansion of `allowedGirth5ProfileCodes`. -/
theorem allowedGirth5ProfileCodes_def :
    allowedGirth5ProfileCodes =
      [0, 7775, 1, 17, 19, 21, 23, 31, 869, 893, 871, 319, 1991, 5215, 3487, 6079, 7135] := rfl

private def qfBase (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ) : ℤ :=
  3 * (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 +
       v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4) +
  4 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u0 +
       u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4) +
  2 * (u0 * u2 + u1 * u3 + u2 * u4 + u3 * u0 + u4 * u1 +
       u0 * (v1 + v4) + u1 * (v2 + v0) + u2 * (v3 + v1) + u3 * (v4 + v2) + u4 * (v0 + v3))

private def qfFast (c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ) : ℤ :=
  qfBase u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 +
  2 * ((if s0 == 2 then 1 else 0) * (u0 * v2 + u2 * v0) +
       (if s1 == 2 then 1 else 0) * (u1 * v3 + u3 * v1) +
       (if s2 == 2 then 1 else 0) * (u2 * v4 + u4 * v2) +
       (if s3 == 2 then 1 else 0) * (u3 * v0 + u0 * v3) +
       (if s4 == 2 then 1 else 0) * (u4 * v1 + u1 * v4) +
       c0 * v0 * v1 + c1 * v1 * v2 + c2 * v2 * v3 + c3 * v3 * v4 + c4 * v4 * v0 +
       s0 * v0 * v2 + s1 * v1 * v3 + s2 * v2 * v4 + s3 * v3 * v0 + s4 * v4 * v1)

private def qfLinearNeg (c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 : ℤ)
    (k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 : ℤ) : Bool :=
  decide (k + a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 + a4 * c4 +
    m0 * s0 + m1 * s1 + m2 * s2 + m3 * s3 + m4 * s4 +
    (if s0 == 2 then d0 else 0) + (if s1 == 2 then d1 else 0) +
    (if s2 == 2 then d2 else 0) + (if s3 == 2 then d3 else 0) +
    (if s4 == 2 then d4 else 0) < 0)

private lemma qfLinearNeg_eq (c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ) :
    qfLinearNeg c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 (qfBase u0 u1 u2 u3 u4 v0 v1 v2 v3 v4)
      (2 * v0 * v1) (2 * v1 * v2) (2 * v2 * v3) (2 * v3 * v4) (2 * v4 * v0)
      (2 * v0 * v2) (2 * v1 * v3) (2 * v2 * v4) (2 * v3 * v0) (2 * v4 * v1)
      (2 * (u0 * v2 + u2 * v0)) (2 * (u1 * v3 + u3 * v1)) (2 * (u2 * v4 + u4 * v2))
      (2 * (u3 * v0 + u0 * v3)) (2 * (u4 * v1 + u1 * v4)) =
    decide (qfFast c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 < 0) := by
  unfold qfLinearNeg qfFast; rw [decide_eq_decide]
  have hif : ∀ (p : Bool) (z : ℤ), (if p then 2 * z else 0) = 2 * ((if p then 1 else 0) * z) :=
    fun p z ↦ by cases p <;> simp
  simp only [hif]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private def evalOrbVec (c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ) : Bool :=
  let k := qfBase u0 u1 u2 u3 u4 v0 v1 v2 v3 v4
  let a0 := 2 * v0 * v1; let a1 := 2 * v1 * v2; let a2 := 2 * v2 * v3
  let a3 := 2 * v3 * v4; let a4 := 2 * v4 * v0
  let m0 := 2 * v0 * v2; let m1 := 2 * v1 * v3; let m2 := 2 * v2 * v4
  let m3 := 2 * v3 * v0; let m4 := 2 * v4 * v1
  let d0 := 2 * (u0 * v2 + u2 * v0); let d1 := 2 * (u1 * v3 + u3 * v1)
  let d2 := 2 * (u2 * v4 + u4 * v2); let d3 := 2 * (u3 * v0 + u0 * v3)
  let d4 := 2 * (u4 * v1 + u1 * v4)
  qfLinearNeg c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c4 c3 c2 c1 c0 s3 s2 s1 s0 s4 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c1 c2 c3 c4 c0 s1 s2 s3 s4 s0 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c0 c4 c3 c2 c1 s4 s3 s2 s1 s0 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c2 c3 c4 c0 c1 s2 s3 s4 s0 s1 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c1 c0 c4 c3 c2 s0 s4 s3 s2 s1 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c3 c4 c0 c1 c2 s3 s4 s0 s1 s2 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c2 c1 c0 c4 c3 s1 s0 s4 s3 s2 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c4 c0 c1 c2 c3 s4 s0 s1 s2 s3 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4 ||
  qfLinearNeg c3 c2 c1 c0 c4 s2 s1 s0 s4 s3 k a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 d0 d1 d2 d3 d4

private def checkTuple (c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 : ℕ) : Bool :=
  let ci0 : ℤ := c0; let ci1 : ℤ := c1; let ci2 : ℤ := c2; let ci3 : ℤ := c3; let ci4 : ℤ := c4
  let si0 : ℤ := s0; let si1 : ℤ := s1; let si2 : ℤ := s2; let si3 : ℤ := s3; let si4 : ℤ := s4
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 6 4 (-4) (-6) 0 (-7) (-5) 5 7 0 ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 0 0 4 (-1) (-2) 0 (-3) (-3) 0 4 ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 6 (-4) (-4) 6 (-5) (-2) 3 3 (-2) (-1) ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 (-1) (-2) 0 1 2 1 2 0 0 (-2) ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 (-1) (-1) (-1) 2 0 2 3 (-1) 0 (-2) ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 (-3) (-4) (-3) 4 4 3 4 3 (-4) (-4) ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 (-2) 2 (-2) (-2) 2 (-1) 0 2 2 0 ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 3 (-1) 3 (-2) (-2) (-2) (-3) (-2) 3 3 ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 (-3) (-3) 4 (-2) 4 2 2 (-2) 0 (-2) ||
  evalOrbVec ci0 ci1 ci2 ci3 ci4 si0 si1 si2 si3 si4 (-4) 1 (-4) 3 3 2 2 2 (-2) (-2) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c0 c1 c2 c3 c4 s0 s1 s2 s3 s4) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c4 c3 c2 c1 c0 s3 s2 s1 s0 s4) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c1 c2 c3 c4 c0 s1 s2 s3 s4 s0) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c0 c4 c3 c2 c1 s4 s3 s2 s1 s0) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c2 c3 c4 c0 c1 s2 s3 s4 s0 s1) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c1 c0 c4 c3 c2 s0 s4 s3 s2 s1) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c3 c4 c0 c1 c2 s3 s4 s0 s1 s2) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c2 c1 c0 c4 c3 s1 s0 s4 s3 s2) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c4 c0 c1 c2 c3 s4 s0 s1 s2 s3) ||
  allowedGirth5ProfileCodes.contains (encGirth5Profile c3 c2 c1 c0 c4 s2 s1 s0 s4 s3)

private lemma checkTuple_all :
    ([0, 1].all fun c0 ↦ [0, 1].all fun c1 ↦ [0, 1].all fun c2 ↦ [0, 1].all fun c3 ↦
     [0, 1].all fun c4 ↦ [0, 1, 2].all fun s0 ↦ [0, 1, 2].all fun s1 ↦
     [0, 1, 2].all fun s2 ↦ [0, 1, 2].all fun s3 ↦ [0, 1, 2].all fun s4 ↦
      checkTuple c0 c1 c2 c3 c4 s0 s1 s2 s3 s4) = true := by decide

private lemma dotProduct_coronaModel_eq_qfFast (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3)
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ) :
    let x : Fin 10 → ℝ := ![u0, u1, u2, u3, u4, v0, v1, v2, v3, v4]
    star x ⬝ᵥ (girth5CoronaModelMatrix c s *ᵥ x) =
      (qfFast (c 0).val (c 1).val (c 2).val (c 3).val (c 4).val
        (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val
        u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℝ) := by
  intro x
  let xz : Fin 10 → ℤ := ![u0, u1, u2, u3, u4, v0, v1, v2, v3, v4]
  have hx : ∀ a, x a = (xz a : ℝ) := fun a ↦ by fin_cases a <;> rfl
  have hb : ∀ i : ZMod 5, (if s i = 2 then (1 : ℤ) else 0) =
      (if ((s i).val : ℤ) == 2 then (1 : ℤ) else 0) := fun i ↦ by
    have hi := (s i).isLt
    by_cases h2 : s i = 2
    · rw [h2]; rfl
    · have hv : ((s i).val : ℤ) ≠ 2 := fun h ↦ h2 (Fin.ext (by omega))
      simp [h2, hv]
  suffices hz : (∑ a : Fin 10, xz a * ∑ b : Fin 10, girth5CoronaModelMatrixInt c s a b * xz b) =
      qfFast (c 0).val (c 1).val (c 2).val (c 3).val (c 4).val
        (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 by
    rw [← hz]; simp [dotProduct, Matrix.mulVec, hx]
  have hsum10 : ∀ f : Fin 10 → ℤ,
      ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 :=
    fun f ↦ by simp [Fin.sum_univ_succ]; ring
  simp only [hsum10, girth5CoronaModelMatrixInt_apply, qfFast, qfBase]; dsimp [xz]
  simp +decide only [show ((0 : ℕ) : ZMod 5) = 0 from rfl, show ((1 : ℕ) : ZMod 5) = 1 from rfl,
    hb, ↓reduceIte]
  ring

private lemma d5_ten_or_imp (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3)
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) :
    let x := fun i ↦ (c i).val; let y := fun i ↦ (s i).val
    (P (x 0) (x 1) (x 2) (x 3) (x 4) (y 0) (y 1) (y 2) (y 3) (y 4) ∨
     P (x 4) (x 3) (x 2) (x 1) (x 0) (y 3) (y 2) (y 1) (y 0) (y 4) ∨
     P (x 1) (x 2) (x 3) (x 4) (x 0) (y 1) (y 2) (y 3) (y 4) (y 0) ∨
     P (x 0) (x 4) (x 3) (x 2) (x 1) (y 4) (y 3) (y 2) (y 1) (y 0) ∨
     P (x 2) (x 3) (x 4) (x 0) (x 1) (y 2) (y 3) (y 4) (y 0) (y 1) ∨
     P (x 1) (x 0) (x 4) (x 3) (x 2) (y 0) (y 4) (y 3) (y 2) (y 1) ∨
     P (x 3) (x 4) (x 0) (x 1) (x 2) (y 3) (y 4) (y 0) (y 1) (y 2) ∨
     P (x 2) (x 1) (x 0) (x 4) (x 3) (y 1) (y 0) (y 4) (y 3) (y 2) ∨
     P (x 4) (x 0) (x 1) (x 2) (x 3) (y 4) (y 0) (y 1) (y 2) (y 3) ∨
     P (x 3) (x 2) (x 1) (x 0) (x 4) (y 2) (y 1) (y 0) (y 4) (y 3)) →
    ∃ (a b : ZMod 5), (a = 1 ∨ a = -1) ∧
      P (d5Consec c a b 0).val (d5Consec c a b 1).val (d5Consec c a b 2).val
        (d5Consec c a b 3).val (d5Consec c a b 4).val
        (d5Star s a b 0).val (d5Star s a b 1).val (d5Star s a b 2).val
        (d5Star s a b 3).val (d5Star s a b 4).val := by
  intro _ _ h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨1, 0, Or.inl rfl, h⟩
  · exact ⟨-1, 0, Or.inr rfl, h⟩
  · exact ⟨1, 1, Or.inl rfl, h⟩
  · exact ⟨-1, 1, Or.inr rfl, h⟩
  · exact ⟨1, 2, Or.inl rfl, h⟩
  · exact ⟨-1, 2, Or.inr rfl, h⟩
  · exact ⟨1, 3, Or.inl rfl, h⟩
  · exact ⟨-1, 3, Or.inr rfl, h⟩
  · exact ⟨1, 4, Or.inl rfl, h⟩
  · exact ⟨-1, 4, Or.inr rfl, h⟩

private lemma evalOrbVec_true_imp (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3)
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ)
    (h : evalOrbVec (c 0).val (c 1).val (c 2).val (c 3).val (c 4).val
      (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val
      u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 = true) :
    ∃ (a b : ZMod 5), (a = 1 ∨ a = -1) ∧
      let x : Fin 10 → ℝ := ![u0, u1, u2, u3, u4, v0, v1, v2, v3, v4]
      star x ⬝ᵥ (girth5CoronaModelMatrix (d5Consec c a b) (d5Star s a b) *ᵥ x) < 0 := by
  simp only [evalOrbVec, qfLinearNeg_eq, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  obtain ⟨a, b, ha, hlt⟩ := d5_ten_or_imp c s (fun x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 ↦
    qfFast x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 < 0) h
  exact ⟨a, b, ha, by intro x; rw [dotProduct_coronaModel_eq_qfFast]; exact_mod_cast hlt⟩

/-- Certified `10 × 10` PSD pruning (`girth5X.tex:56-99`): for any `5`-cycle `u` in a finite cubic
graph `G` with `(5 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G`, some `D₅`-transformed
profile `(d5Consec c a b, d5Star s a b)` has code in `allowedGirth5ProfileCodes`. -/
theorem exists_d5_allowedGirth5ProfileCode {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    ∃ (a b : ZMod 5), (a = 1 ∨ a = -1) ∧
      let c' := d5Consec (girth5ConsecProfile G hreg u hu_inj hu_adj) a b
      let s' := d5Star (girth5StarProfile G hreg u hu_inj hu_adj) a b
      allowedGirth5ProfileCodes.contains
        (encGirth5Profile (c' 0).val (c' 1).val (c' 2).val (c' 3).val (c' 4).val
          (s' 0).val (s' 1).val (s' 2).val (s' 3).val (s' 4).val) = true := by
  let c := girth5ConsecProfile G hreg u hu_inj hu_adj
  let s := girth5StarProfile G hreg u hu_inj hu_adj
  have hb2 : ∀ x : Fin 2, x.val ∈ ([0, 1] : List ℕ) := by decide
  have hb3 : ∀ x : Fin 3, x.val ∈ ([0, 1, 2] : List ℕ) := by decide
  have h5 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checkTuple_all _ (hb2 (c 0))) _ (hb2 (c 1))) _ (hb2 (c 2)))
    _ (hb2 (c 3))) _ (hb2 (c 4))
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h5 _ (hb3 (s 0))) _ (hb3 (s 1))) _ (hb3 (s 2)))
    _ (hb3 (s 3))) _ (hb3 (s 4))
  simp only [checkTuple, Bool.or_eq_true, or_assoc] at hok
  have hnot_neg : ∀ u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℤ,
      evalOrbVec (c 0).val (c 1).val (c 2).val (c 3).val (c 4).val
        (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val
        u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 = true → False := by
    intro u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hev
    obtain ⟨a, b, ha, hlt⟩ := evalOrbVec_true_imp c s u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hev
    obtain ⟨hu'_inj, hu'_adj, _, _, hc', hs'⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
    have hpsd := ((mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero G).mpr hno).submatrix
      (girth5CoronaIndex G hreg (fun i ↦ u (a * i + b)) hu'_inj hu'_adj)
    rw [mMatrix_submatrix_girth5Corona_eq hreg hg5 hu'_inj hu'_adj, hc', hs'] at hpsd
    linarith [hpsd.dotProduct_mulVec_nonneg ![u0, u1, u2, u3, u4, v0, v1, v2, v3, v4]]
  rcases hok with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hcodes <;>
    try exact (hnot_neg _ _ _ _ _ _ _ _ _ _ hv).elim
  exact d5_ten_or_imp c s (fun x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 ↦
    allowedGirth5ProfileCodes.contains
      (encGirth5Profile x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) = true) hcodes

end CoronaModel

end Papers.arxiv_2506_05861
