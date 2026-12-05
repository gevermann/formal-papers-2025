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

public import Papers.arxiv_2511_10839.RotatedSurfaceCodeEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Toric Code Hamiltonian, Commutation, and Spanning Trees (Section 4)

This module formalizes the 2D Toric Code on an `L × L` periodic torus (`L ≥ 2`, `2 L²` qubits),
its stabilizer commutativity and parity relations, its 3-coloring for parallel scheduling, and the
primal and dual BFS spanning trees (`main.tex:66-68, 238-291`):
1. `ToricQubit L := Bool × Fin L × Fin L` (`false`: horizontal edge `h(i, j)` at `(2i+1, 2j)`;
   `true`: vertical edge `v(i, j)` at `(2i, 2j+1)` on the `2L × 2L` torus), with `toricDist`
   showing all pairs inside every star `A(i, j)` and plaquette `B(i, j)` have `toricDist ≤ 2`.
2. `toricHamiltonian L = - ∑ u, A_u - ∑ p, B_p`, pairwise commutativity
   (`toric_stabilizers_commute`), and global parity relations `∏ u, A_u = 1`, `∏ p, B_p = 1`.
3. Primal BFS spanning tree `T` (`toricSX L`, `L² - 1` edges, root `(0, 0)`, height `≤ L`) and
   dual BFS spanning tree `T*` (`toricTStar L`, `L² - 1` edges inside `S_Z = S_Xᶜ`, root `(0, L/2)`,
   height `≤ L`), leaving two free logical ancillas `e₁* = h(L/2, 0)` and `e₂* = v((L/2+1)%L, L/2)`.

## Main definitions

* `Papers.arxiv_2511_10839.ToricQubit`, `toricDist`, `toricHamiltonian`: 2D Toric Code.
* `Papers.arxiv_2511_10839.toricSX`, `toricTStar`, `toricAncilla1`, `toricAncilla2`: spanning
  tree edge partitions of the `2 L²` torus qubits.
* `Papers.arxiv_2511_10839.toricColor3`, `primalDepth`, `primalEdge`, `dualDepth`, `dualEdge`:
  3-coloring and BFS spanning tree parent maps.

## Main results

* `Papers.arxiv_2511_10839.toric_stabilizers_commute`: all stars and plaquettes commute.
* `Papers.arxiv_2511_10839.sum_toricAMask_eq_zero`, `sum_toricBMask_eq_zero`: global parity
  identities `∏ u, A_u = 1` and `∏ p, B_p = 1`.
* `Papers.arxiv_2511_10839.toricEdge_partition`: disjoint partition of `ToricQubit L` into
  `toricSX L`, `toricTStar L`, `toricAncilla1 L hL`, and `toricAncilla2 L hL`.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

section ToricGeometry

/-- Qubit index set of the `L × L` 2D Toric Code (`2 L²` edge qubits: `false` = horizontal edge
`h(i, j)`, `true` = vertical edge `v(i, j)`, `main.tex:240-250`). -/
abbrev ToricQubit (L : ℕ) := Bool × Fin L × Fin L

/-- Modular `+1` on `Fin L`. -/
def finAdd1 {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩

/-- Modular `-1` on `Fin L`. -/
def finSub1 {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (Fin.pos i)⟩

theorem finAdd1_val {L : ℕ} (i : Fin L) : (finAdd1 i).1 = (i.1 + 1) % L := by rfl

theorem finSub1_val {L : ℕ} (i : Fin L) : (finSub1 i).1 = (i.1 + L - 1) % L := by rfl

theorem finAdd1_finSub1 {L : ℕ} (i : Fin L) : finAdd1 (finSub1 i) = i := by
  ext; simp only [finAdd1, finSub1]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0]; simp only [zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]; have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.1 + L - 1) % L = i.1 - 1 := by
      have : i.1 + L - 1 = (i.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]; have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem finSub1_finAdd1 {L : ℕ} (i : Fin L) : finSub1 (finAdd1 i) = i := by
  ext; simp only [finAdd1, finSub1]
  have hi := i.2
  by_cases hL : i.1 + 1 = L
  · simp only [hL, Nat.mod_self, zero_add]
    rw [Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < L)]
    have : i.1 + 1 + L - 1 = i.1 + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem finAdd1_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : finAdd1 i ≠ i := by
  intro h; have hv := congr_arg Fin.val h; simp only [finAdd1] at hv
  have hi := i.2
  by_cases h1 : i.1 + 1 = L
  · rw [h1, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem finSub1_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : finSub1 i ≠ i := by
  intro h; apply finAdd1_ne_self hL i
  calc finAdd1 i = finAdd1 (finSub1 i) := by rw [h]
    _ = i := finAdd1_finSub1 i

/-- 1D cyclic distance on `Fin M`. -/
def cycDist {M : ℕ} (a b : Fin M) : ℕ :=
  min ((a.1 + M - b.1) % M) ((b.1 + M - a.1) % M)

theorem cycDist_self {M : ℕ} (a : Fin M) : cycDist a a = 0 := by
  simp only [cycDist]
  have : a.1 + M - a.1 = M := by omega
  rw [this, Nat.mod_self]; simp

theorem cycDist_symm {M : ℕ} (a b : Fin M) : cycDist a b = cycDist b a :=
  min_comm _ _

/-- Midpoint coordinates on the `2L × 2L` torus: `h(i, j) ↦ (2i + 1, 2j)`,
`v(i, j) ↦ (2i, 2j + 1)`. -/
def toricCoord {L : ℕ} (q : ToricQubit L) : Fin (2 * L) × Fin (2 * L) :=
  if q.1 then (⟨2 * q.2.1.1, by have := q.2.1.2; omega⟩,
    ⟨2 * q.2.2.1 + 1, by have := q.2.2.2; omega⟩)
  else (⟨2 * q.2.1.1 + 1, by have := q.2.1.2; omega⟩,
    ⟨2 * q.2.2.1, by have := q.2.2.2; omega⟩)

/-- Torus Manhattan distance between edge qubits on the `2L × 2L` medial lattice. -/
def toricDist {L : ℕ} (q₁ q₂ : ToricQubit L) : ℕ :=
  cycDist (toricCoord q₁).1 (toricCoord q₂).1 + cycDist (toricCoord q₁).2 (toricCoord q₂).2

theorem toricDist_symm {L : ℕ} (q₁ q₂ : ToricQubit L) : toricDist q₁ q₂ = toricDist q₂ q₁ := by
  simp only [toricDist, cycDist_symm]

theorem toricDist_eq {L : ℕ} (q₁ q₂ : ToricQubit L) :
    toricDist q₁ q₂ =
      cycDist (toricCoord q₁).1 (toricCoord q₂).1 +
        cycDist (toricCoord q₁).2 (toricCoord q₂).2 := by
  rfl

theorem toricCoord_false {L : ℕ} (x y : Fin L) :
    toricCoord (false, x, y) = (⟨2 * x.1 + 1, by have := x.2; omega⟩,
      ⟨2 * y.1, by have := y.2; omega⟩) := by
  rfl

theorem toricCoord_true {L : ℕ} (x y : Fin L) :
    toricCoord (true, x, y) = (⟨2 * x.1, by have := x.2; omega⟩,
      ⟨2 * y.1 + 1, by have := y.2; omega⟩) := by
  rfl

theorem cycDist_two_mul_step {L : ℕ} (hL : 2 ≤ L) (a b : Fin L)
    (h : a = b ∨ b = finAdd1 a ∨ a = finAdd1 b) :
    cycDist (⟨2 * a.1, by omega⟩ : Fin (2 * L)) ⟨2 * b.1, by omega⟩ ≤ 2 ∧
    cycDist (⟨2 * a.1 + 1, by omega⟩ : Fin (2 * L)) ⟨2 * b.1 + 1, by omega⟩ ≤ 2 := by
  have h1 : ∀ (x y : ℕ) (hx : x < 2 * L) (hy : y < 2 * L),
      ((x + 2 * L - y) % (2 * L) ≤ 2 ∨ (y + 2 * L - x) % (2 * L) ≤ 2) →
      cycDist (⟨x, hx⟩ : Fin (2 * L)) ⟨y, hy⟩ ≤ 2 := fun x y hx hy hxy ↦ by
    simp only [cycDist]
    rcases hxy with h' | h'
    · exact le_trans (min_le_left _ _) h'
    · exact le_trans (min_le_right _ _) h'
  have ha := a.2; have hb := b.2
  rcases h with rfl | rfl | rfl
  · simp [cycDist_self]
  · simp only [finAdd1]
    by_cases h1L : a.1 + 1 = L
    · have hmod : (a.1 + 1) % L = 0 := by rw [h1L, Nat.mod_self]
      constructor <;> apply h1 <;> rw [hmod]
      · right; have h20 : 2 * 0 + 2 * L - 2 * a.1 = 2 := by omega
        rw [h20, Nat.mod_eq_of_lt (by omega)]
      · right; have : 2 * 0 + 1 + 2 * L - (2 * a.1 + 1) = 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (a.1 + 1) % L = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
      constructor <;> apply h1 <;> rw [hmod]
      · right; have : 2 * (a.1 + 1) + 2 * L - 2 * a.1 = 2 + 2 * L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · right; have : 2 * (a.1 + 1) + 1 + 2 * L - (2 * a.1 + 1) = 2 + 2 * L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [finAdd1]
    by_cases h1L : b.1 + 1 = L
    · have hmod : (b.1 + 1) % L = 0 := by rw [h1L, Nat.mod_self]
      constructor <;> apply h1 <;> rw [hmod]
      · left; have : 2 * 0 + 2 * L - 2 * b.1 = 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · left; have : 2 * 0 + 1 + 2 * L - (2 * b.1 + 1) = 2 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (b.1 + 1) % L = b.1 + 1 := Nat.mod_eq_of_lt (by omega)
      constructor <;> apply h1 <;> rw [hmod]
      · left; have : 2 * (b.1 + 1) + 2 * L - 2 * b.1 = 2 + 2 * L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · left; have : 2 * (b.1 + 1) + 1 + 2 * L - (2 * b.1 + 1) = 2 + 2 * L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cycDist_two_mul_off1 {L : ℕ} (hL : 2 ≤ L) (a b : Fin L)
    (h : a = b ∨ b = finSub1 a) :
    cycDist (⟨2 * a.1, by omega⟩ : Fin (2 * L)) ⟨2 * b.1 + 1, by omega⟩ ≤ 1 := by
  have ha := a.2; have hb := b.2
  simp only [cycDist]
  rcases h with rfl | rfl
  · refine le_trans (min_le_right _ _) ?_
    have : 2 * a.1 + 1 + 2 * L - 2 * a.1 = 1 + 2 * L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [finSub1]
    by_cases ha0 : a.1 = 0
    · rw [ha0]; simp only [zero_add]
      have hmod : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      refine le_trans (min_le_left _ _) ?_
      have : 2 * 0 + 2 * L - (2 * (L - 1) + 1) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (a.1 + L - 1) % L = a.1 - 1 := by
        have : a.1 + L - 1 = (a.1 - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      refine le_trans (min_le_left _ _) ?_
      have : 2 * a.1 + 2 * L - (2 * (a.1 - 1) + 1) = 1 + 2 * L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Star `A(i, j)` edge set at vertex `(i, j)`: `{h(i, j), h(i-1, j), v(i, j), v(i, j-1)}`. -/
def toricAList {L : ℕ} (u : Fin L × Fin L) : List (ToricQubit L) :=
  [(false, u.1, u.2), (false, finSub1 u.1, u.2), (true, u.1, u.2), (true, u.1, finSub1 u.2)]

/-- Plaquette `B(i, j)` edge set: `{h(i, j), h(i, j+1), v(i, j), v(i+1, j)}`. -/
def toricBList {L : ℕ} (p : Fin L × Fin L) : List (ToricQubit L) :=
  [(false, p.1, p.2), (false, p.1, finAdd1 p.2), (true, p.1, p.2), (true, finAdd1 p.1, p.2)]

/-- Boolean mask of star `A(u)` (`main.tex:246`). -/
def toricAMask {L : ℕ} (u : Fin L × Fin L) : ToricQubit L → Bool :=
  fun q ↦ decide (q ∈ toricAList u)

/-- Boolean mask of plaquette `B(p)` (`main.tex:246`). -/
def toricBMask {L : ℕ} (p : Fin L × Fin L) : ToricQubit L → Bool :=
  fun q ↦ decide (q ∈ toricBList p)

theorem toricAMask_apply {L : ℕ} (u : Fin L × Fin L) (q : ToricQubit L) :
    toricAMask u q = decide (q ∈ toricAList u) := by rfl

theorem toricBMask_apply {L : ℕ} (p : Fin L × Fin L) (q : ToricQubit L) :
    toricBMask p q = decide (q ∈ toricBList p) := by rfl

theorem toricAList_length {L : ℕ} (u : Fin L × Fin L) : (toricAList u).length = 4 := by rfl

theorem toricBList_length {L : ℕ} (p : Fin L × Fin L) : (toricBList p).length = 4 := by rfl

theorem toricAList_nodup {L : ℕ} (hL : 2 ≤ L) (u : Fin L × Fin L) : (toricAList u).Nodup := by
  simp [toricAList, Prod.ext_iff, (finSub1_ne_self hL _).symm]

theorem toricBList_nodup {L : ℕ} (hL : 2 ≤ L) (p : Fin L × Fin L) : (toricBList p).Nodup := by
  simp [toricBList, Prod.ext_iff, (finAdd1_ne_self hL _).symm]

/-- Every pair of edges in the same star `A(u)` has `toricDist ≤ 2`. -/
theorem toricDist_of_mem_toricAList {L : ℕ} (hL : 2 ≤ L) {u : Fin L × Fin L}
    {q₁ q₂ : ToricQubit L} (h1 : q₁ ∈ toricAList u) (h2 : q₂ ∈ toricAList u) :
    toricDist q₁ q₂ ≤ 2 := by
  simp only [toricAList, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  have hstepX := (cycDist_two_mul_step hL (finSub1 u.1) u.1
    (Or.inr (Or.inl (finAdd1_finSub1 u.1).symm))).2
  have hstepX' := cycDist_symm _ _ ▸ hstepX
  have hstepY := (cycDist_two_mul_step hL (finSub1 u.2) u.2
    (Or.inr (Or.inl (finAdd1_finSub1 u.2).symm))).2
  have hstepY' := cycDist_symm _ _ ▸ hstepY
  have hox0 := cycDist_two_mul_off1 hL u.1 u.1 (Or.inl rfl)
  have hox0' := cycDist_symm _ _ ▸ hox0
  have hox1 := cycDist_two_mul_off1 hL u.1 (finSub1 u.1) (Or.inr rfl)
  have hox1' := cycDist_symm _ _ ▸ hox1
  have hoy0 := cycDist_two_mul_off1 hL u.2 u.2 (Or.inl rfl)
  have hoy0' := cycDist_symm _ _ ▸ hoy0
  have hoy1 := cycDist_two_mul_off1 hL u.2 (finSub1 u.2) (Or.inr rfl)
  have hoy1' := cycDist_symm _ _ ▸ hoy1
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp only [toricDist, toricCoord, Bool.false_eq_true, ↓reduceIte, cycDist_self] <;> omega

/-- Every pair of edges in the same plaquette `B(p)` has `toricDist ≤ 2`. -/
theorem toricDist_of_mem_toricBList {L : ℕ} (hL : 2 ≤ L) {p : Fin L × Fin L}
    {q₁ q₂ : ToricQubit L} (h1 : q₁ ∈ toricBList p) (h2 : q₂ ∈ toricBList p) :
    toricDist q₁ q₂ ≤ 2 := by
  simp only [toricBList, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  have hstepX := (cycDist_two_mul_step hL p.1 (finAdd1 p.1) (Or.inr (Or.inl rfl))).1
  have hstepX' := cycDist_symm _ _ ▸ hstepX
  have hstepY := (cycDist_two_mul_step hL p.2 (finAdd1 p.2) (Or.inr (Or.inl rfl))).1
  have hstepY' := cycDist_symm _ _ ▸ hstepY
  have hox0 := cycDist_two_mul_off1 hL p.1 p.1 (Or.inl rfl)
  have hox0' := cycDist_symm _ _ ▸ hox0
  have hox1 := cycDist_two_mul_off1 hL (finAdd1 p.1) p.1 (Or.inr (finSub1_finAdd1 p.1).symm)
  have hox1' := cycDist_symm _ _ ▸ hox1
  have hoy0 := cycDist_two_mul_off1 hL p.2 p.2 (Or.inl rfl)
  have hoy0' := cycDist_symm _ _ ▸ hoy0
  have hoy1 := cycDist_two_mul_off1 hL (finAdd1 p.2) p.2 (Or.inr (finSub1_finAdd1 p.2).symm)
  have hoy1' := cycDist_symm _ _ ▸ hoy1
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp only [toricDist, toricCoord, Bool.false_eq_true, ↓reduceIte, cycDist_self] <;> omega

/-- 2D Toric Code `X`-stabilizer Hamiltonian `H_A = - ∑ u, A_u` (`main.tex:246`). -/
noncomputable def toricXHam (L : ℕ) : Matrix (ToricQubit L → Bool) (ToricQubit L → Bool) ℂ :=
  - ∑ u : Fin L × Fin L, pauliXPow (toricAMask u)

/-- 2D Toric Code `Z`-stabilizer Hamiltonian `H_B = - ∑ p, B_p` (`main.tex:246`). -/
noncomputable def toricZHam (L : ℕ) : Matrix (ToricQubit L → Bool) (ToricQubit L → Bool) ℂ :=
  - ∑ p : Fin L × Fin L, pauliZPow (toricBMask p)

/-- Full 2D Toric Code Hamiltonian `H_TC(L) = - ∑ u, A_u - ∑ p, B_p` (`main.tex:246`). -/
noncomputable def toricHamiltonian (L : ℕ) : Matrix (ToricQubit L → Bool) (ToricQubit L → Bool) ℂ :=
  toricXHam L + toricZHam L

theorem toricXHam_eq (L : ℕ) :
    toricXHam L = - ∑ u : Fin L × Fin L, pauliXPow (toricAMask u) := by rfl

theorem toricZHam_eq (L : ℕ) :
    toricZHam L = - ∑ p : Fin L × Fin L, pauliZPow (toricBMask p) := by rfl

theorem toricHamiltonian_eq (L : ℕ) : toricHamiltonian L = toricXHam L + toricZHam L := by rfl

/-- All star (`A_u`) and plaquette (`B_p`) stabilizers pairwise commute for every `L`. -/
theorem toric_stabilizers_commute {L : ℕ} (u p : Fin L × Fin L) :
    Commute (pauliXPow (toricAMask u)) (pauliZPow (toricBMask p)) := by
  rw [Commute, SemiconjBy, pauliZPow_mul_pauliXPow]
  suffices hdot : toricAMask u ⬝ᵥ toricBMask p = false by
    rw [hdot, signVal_false, Complex.ofReal_one, one_smul]
  refine bool_sum_eq_false_of_even_card _ ?_
  have hmul : ∀ q : ToricQubit L, (toricAMask u q * toricBMask p q = true) ↔
      (q ∈ toricAList u ∧ q ∈ toricBList p) := fun q ↦ by
    simp only [toricAMask_apply, toricBMask_apply]
    by_cases h1 : q ∈ toricAList u <;> by_cases h2 : q ∈ toricBList p <;>
      simp only [h1, h2, decide_true, decide_false, and_self, and_false, false_and,
        iff_true, iff_false] <;> decide
  let sh : Finset (ToricQubit L) :=
    (Finset.univ.filter fun q : ToricQubit L ↦ q.1 = false ∧ q ∈ toricAList u ∧ q ∈ toricBList p)
  let sv : Finset (ToricQubit L) :=
    (Finset.univ.filter fun q : ToricQubit L ↦ q.1 = true ∧ q ∈ toricAList u ∧ q ∈ toricBList p)
  have hsplit : (Finset.univ.filter fun q : ToricQubit L ↦
      toricAMask u q * toricBMask p q = true) = sh ∪ sv := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sh, sv, hmul]
    cases q.1 <;> simp
  have hdisj : Disjoint sh sv := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2.1
    rw [a1] at a2; cases a2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  -- Bijection `sh ≃ sv`: horizontal match `(false, x, y)` ↔ vertical match `(true, x', y')`.
  -- Both counts equal `#{x ∈ {u.1, u.1-1} | x = p.1} * #{y ∈ {p.2, p.2+1} | y = u.2}`.
  have hcx : ∀ q : ToricQubit L, q ∈ sh ↔
      (q = (false, p.1, u.2) ∧
        (p.1 = u.1 ∨ p.1 = finSub1 u.1) ∧ (u.2 = p.2 ∨ u.2 = finAdd1 p.2)) := by
    intro ⟨b, x, y⟩
    cases b
    · simp only [sh, Finset.mem_filter, Finset.mem_univ, true_and, toricAList, toricBList,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Bool.false_eq_true, false_and,
        true_and]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> simp_all
      · rintro ⟨⟨rfl, rfl⟩, (h1 | h1), (h2 | h2)⟩ <;> simp_all
    · simp [sh]
  have hcv : ∀ q : ToricQubit L, q ∈ sv ↔
      (q = (true, u.1, p.2) ∧
        (u.1 = p.1 ∨ u.1 = finAdd1 p.1) ∧ (p.2 = u.2 ∨ p.2 = finSub1 u.2)) := by
    intro ⟨b, x, y⟩
    cases b
    · simp [sv]
    · simp only [sv, Finset.mem_filter, Finset.mem_univ, true_and, toricAList, toricBList,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Bool.true_eq_false, false_and,
        false_or, true_and]
      constructor
      · rintro ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> simp_all
      · rintro ⟨⟨rfl, rfl⟩, (h1 | h1), (h2 | h2)⟩ <;> simp_all
  have hcond_iff :
      ((p.1 = u.1 ∨ p.1 = finSub1 u.1) ∧ (u.2 = p.2 ∨ u.2 = finAdd1 p.2)) ↔
      ((u.1 = p.1 ∨ u.1 = finAdd1 p.1) ∧ (p.2 = u.2 ∨ p.2 = finSub1 u.2)) := by
    have h1 : (p.1 = finSub1 u.1) ↔ (u.1 = finAdd1 p.1) :=
      ⟨fun h ↦ by rw [h, finAdd1_finSub1], fun h ↦ by rw [h, finSub1_finAdd1]⟩
    have h2 : (u.2 = finAdd1 p.2) ↔ (p.2 = finSub1 u.2) :=
      ⟨fun h ↦ by rw [h, finSub1_finAdd1], fun h ↦ by rw [h, finAdd1_finSub1]⟩
    rw [h1, h2]; tauto
  by_cases hhit : (p.1 = u.1 ∨ p.1 = finSub1 u.1) ∧ (u.2 = p.2 ∨ u.2 = finAdd1 p.2)
  · have hsh : sh = {(false, p.1, u.2)} := by ext q; simp [hcx, hhit]
    have hsv : sv = {(true, u.1, p.2)} := by ext q; simp [hcv, hcond_iff.mp hhit]
    rw [hsh, hsv, Finset.card_singleton, Finset.card_singleton]; exact ⟨1, rfl⟩
  · have hsh : sh = ∅ := by ext q; simp [hcx, hhit]
    have hsv : sv = ∅ := by ext q; simp [hcv, mt hcond_iff.mpr hhit]
    rw [hsh, hsv]; exact ⟨0, rfl⟩

/-- Global parity relation `∑ u, toricAMask u = 0` (`∏ u, A_u = 1`) for `L ≥ 2`. -/
theorem sum_toricAMask_eq_zero {L : ℕ} (hL : 2 ≤ L) :
    (∑ u : Fin L × Fin L, toricAMask u) = 0 := by
  funext ⟨b, x, y⟩
  rw [Finset.sum_apply, Pi.zero_apply]
  change (∑ u : Fin L × Fin L, toricAMask u (b, x, y)) = false
  refine bool_sum_eq_false_of_even_card _ ?_
  cases b
  · have hpair : (Finset.univ.filter fun u : Fin L × Fin L ↦ toricAMask u (false, x, y) = true) =
        {(x, y), (finAdd1 x, y)} := by
      ext ⟨ux, uy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, toricAMask_apply, decide_eq_true_eq, toricAList, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, Bool.false_eq_true, false_and, true_and]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hx, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨by rw [hx, finAdd1_finSub1], rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨(finSub1_finAdd1 x).symm, rfl⟩
    rw [hpair, Finset.card_pair fun h ↦ finAdd1_ne_self hL x (congr_arg Prod.fst h).symm]
    exact ⟨1, rfl⟩
  · have hpair : (Finset.univ.filter fun u : Fin L × Fin L ↦ toricAMask u (true, x, y) = true) =
        {(x, y), (x, finAdd1 y)} := by
      ext ⟨ux, uy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, toricAMask_apply, decide_eq_true_eq, toricAList, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or,
        true_and]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, hy⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, by rw [hy, finAdd1_finSub1]⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, (finSub1_finAdd1 y).symm⟩
    rw [hpair, Finset.card_pair fun h ↦ finAdd1_ne_self hL y (congr_arg Prod.snd h).symm]
    exact ⟨1, rfl⟩

/-- Global parity relation `∑ p, toricBMask p = 0` (`∏ p, B_p = 1`) for `L ≥ 2`. -/
theorem sum_toricBMask_eq_zero {L : ℕ} (hL : 2 ≤ L) :
    (∑ p : Fin L × Fin L, toricBMask p) = 0 := by
  funext ⟨b, x, y⟩
  rw [Finset.sum_apply, Pi.zero_apply]
  change (∑ p : Fin L × Fin L, toricBMask p (b, x, y)) = false
  refine bool_sum_eq_false_of_even_card _ ?_
  cases b
  · have hpair : (Finset.univ.filter fun p : Fin L × Fin L ↦ toricBMask p (false, x, y) = true) =
        {(x, y), (x, finSub1 y)} := by
      ext ⟨px, py⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, toricBMask_apply, decide_eq_true_eq, toricBList, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, Bool.false_eq_true, false_and, true_and]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, hy⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, by rw [hy, finSub1_finAdd1]⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, (finAdd1_finSub1 y).symm⟩
    rw [hpair, Finset.card_pair fun h ↦ finSub1_ne_self hL y (congr_arg Prod.snd h).symm]
    exact ⟨1, rfl⟩
  · have hpair : (Finset.univ.filter fun p : Fin L × Fin L ↦ toricBMask p (true, x, y) = true) =
        {(x, y), (finSub1 x, y)} := by
      ext ⟨px, py⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, toricBMask_apply, decide_eq_true_eq, toricBList, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or,
        true_and]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hx, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨by rw [hx, finSub1_finAdd1], rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨(finAdd1_finSub1 x).symm, rfl⟩
    rw [hpair, Finset.card_pair fun h ↦ finSub1_ne_self hL x (congr_arg Prod.fst h).symm]
    exact ⟨1, rfl⟩

end ToricGeometry

section SpanningTreesAndColoring

/-- 1D shortest distance to `0` on `Fin L`. -/
def dist1D {L : ℕ} (x : Fin L) : ℕ := min x.1 (L - x.1)

/-- 3-coloring of `Fin L` (`L ≥ 2`) separating all cyclic neighbors (`add1 x` and `x` never share
a color). -/
def toricColor3 {L : ℕ} (x : Fin L) : Fin 3 :=
  if x.1 + 1 = L ∧ L % 2 = 1 then 2 else ⟨x.1 % 2, by omega⟩

theorem toricColor3_ne_finAdd1 {L : ℕ} (hL : 2 ≤ L) (x : Fin L) :
    toricColor3 (finAdd1 x) ≠ toricColor3 x := by
  intro h; have hv := congr_arg Fin.val h
  have hx := x.2
  have hfa : (finAdd1 x).1 = if x.1 + 1 = L then 0 else x.1 + 1 := by
    simp only [finAdd1]; split_ifs with h1
    · rw [h1, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  simp only [toricColor3, hfa, apply_ite Fin.val] at hv
  split_ifs at hv <;> omega

/-- Two distinct vertices with the same 2D `toricColor3` have disjoint stars `toricAList`. -/
theorem disjoint_toricAList_of_same_color {L : ℕ} (hL : 2 ≤ L) {u₁ u₂ : Fin L × Fin L}
    (hne : u₁ ≠ u₂) (hc1 : toricColor3 u₁.1 = toricColor3 u₂.1)
    (hc2 : toricColor3 u₁.2 = toricColor3 u₂.2) :
    ∀ q, q ∈ toricAList u₁ → q ∉ toricAList u₂ := by
  intro q h1 h2
  simp only [toricAList, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h
  · exact hne (Prod.ext h.1 h.2)
  · exact toricColor3_ne_finAdd1 hL (finSub1 u₂.1) (by rw [finAdd1_finSub1, ← hc1, h.1])
  · exact toricColor3_ne_finAdd1 hL (finSub1 u₁.1) (by rw [finAdd1_finSub1, hc1, h.1])
  · exact hne (Prod.ext (by
      calc u₁.1 = finAdd1 (finSub1 u₁.1) := (finAdd1_finSub1 _).symm
        _ = finAdd1 (finSub1 u₂.1) := by rw [h.1]
        _ = u₂.1 := finAdd1_finSub1 _) h.2)
  · exact hne (Prod.ext h.1 h.2)
  · exact toricColor3_ne_finAdd1 hL (finSub1 u₂.2) (by rw [finAdd1_finSub1, ← hc2, h.2])
  · exact toricColor3_ne_finAdd1 hL (finSub1 u₁.2) (by rw [finAdd1_finSub1, hc2, h.2])
  · exact hne (Prod.ext h.1 (by
      calc u₁.2 = finAdd1 (finSub1 u₁.2) := (finAdd1_finSub1 _).symm
        _ = finAdd1 (finSub1 u₂.2) := by rw [h.2]
        _ = u₂.2 := finAdd1_finSub1 _))

/-- Two distinct plaquettes with the same 2D `toricColor3` have disjoint boundaries `toricBList`. -/
theorem disjoint_toricBList_of_same_color {L : ℕ} (hL : 2 ≤ L) {p₁ p₂ : Fin L × Fin L}
    (hne : p₁ ≠ p₂) (hc1 : toricColor3 p₁.1 = toricColor3 p₂.1)
    (hc2 : toricColor3 p₁.2 = toricColor3 p₂.2) :
    ∀ q, q ∈ toricBList p₁ → q ∉ toricBList p₂ := by
  intro q h1 h2
  simp only [toricBList, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h
  · exact hne (Prod.ext h.1 h.2)
  · exact toricColor3_ne_finAdd1 hL p₂.2 (by rw [← h.2, hc2])
  · exact toricColor3_ne_finAdd1 hL p₁.2 (by rw [h.2, hc2])
  · exact hne (Prod.ext h.1 (by
      calc p₁.2 = finSub1 (finAdd1 p₁.2) := (finSub1_finAdd1 _).symm
        _ = finSub1 (finAdd1 p₂.2) := by rw [h.2]
        _ = p₂.2 := finSub1_finAdd1 _))
  · exact hne (Prod.ext h.1 h.2)
  · exact toricColor3_ne_finAdd1 hL p₂.1 (by rw [← h.1, hc1])
  · exact toricColor3_ne_finAdd1 hL p₁.1 (by rw [h.1, hc1])
  · exact hne (Prod.ext (by
      calc p₁.1 = finSub1 (finAdd1 p₁.1) := (finSub1_finAdd1 _).symm
        _ = finSub1 (finAdd1 p₂.1) := by rw [h.1]
        _ = p₂.1 := finSub1_finAdd1 _) h.2)

/-- Primal BFS spanning tree depth `d(i, j) = dist1D i + dist1D j ≤ L` (`d = 0 ↔ (0, 0)`). -/
def primalDepth {L : ℕ} (u : Fin L × Fin L) : ℕ :=
  dist1D u.1 + dist1D u.2

theorem primalDepth_le {L : ℕ} (u : Fin L × Fin L) : primalDepth u ≤ L := by
  simp only [primalDepth, dist1D]; omega

theorem primalDepth_eq_zero_iff {L : ℕ} (hL : 2 ≤ L) (u : Fin L × Fin L) :
    primalDepth u = 0 ↔ u = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  simp only [primalDepth, dist1D, Prod.ext_iff, Fin.ext_iff]
  have h1 := u.1.2; have h2 := u.2.2; omega

/-- Primal spanning tree parent edge `e(u) ∈ toricAList u` for `u ≠ (0, 0)`. -/
def primalEdge {L : ℕ} (u : Fin L × Fin L) : ToricQubit L :=
  if u.2.1 = 0 then
    if u.1.1 ≤ L / 2 then (false, finSub1 u.1, u.2) else (false, u.1, u.2)
  else
    if u.2.1 ≤ L / 2 then (true, u.1, finSub1 u.2) else (true, u.1, u.2)

/-- Primal spanning tree parent vertex of `u ≠ (0, 0)`. -/
def primalParent {L : ℕ} (u : Fin L × Fin L) : Fin L × Fin L :=
  if u.2.1 = 0 then
    if u.1.1 ≤ L / 2 then (finSub1 u.1, u.2) else (finAdd1 u.1, u.2)
  else
    if u.2.1 ≤ L / 2 then (u.1, finSub1 u.2) else (u.1, finAdd1 u.2)

/-- Primal spanning tree edge set `S_X = {h(i, 0) : i ≠ L/2} ∪ {v(i, j) : j ≠ L/2}` (`L² - 1`
edges). -/
def toricSX (L : ℕ) : Finset (ToricQubit L) :=
  Finset.univ.filter fun q ↦
    (q.1 = false ∧ q.2.2.1 = 0 ∧ q.2.1.1 ≠ L / 2) ∨
    (q.1 = true ∧ q.2.2.1 ≠ L / 2)

/-- Dual spanning tree edge set `T* = {h(i, j) : j ≠ 0} ∪ {v(i, L/2) : i ≠ (L/2 + 1) % L}`
(`L² - 1` edges strictly inside `S_Xᶜ`). -/
def toricTStar (L : ℕ) : Finset (ToricQubit L) :=
  Finset.univ.filter fun q ↦
    (q.1 = false ∧ q.2.2.1 ≠ 0) ∨
    (q.1 = true ∧ q.2.2.1 = L / 2 ∧ q.2.1.1 ≠ (L / 2 + 1) % L)

/-- Free logical ancilla 1 (`e₁* = h(L/2, 0)`), paired with `toricSX L`. -/
def toricAncilla1 (L : ℕ) (hL : 2 ≤ L) : ToricQubit L :=
  (false, ⟨L / 2, by omega⟩, ⟨0, by omega⟩)

/-- Free logical ancilla 2 (`e₂* = v((L/2 + 1) % L, L/2)`), paired with `toricTStar L`. -/
def toricAncilla2 (L : ℕ) (hL : 2 ≤ L) : ToricQubit L :=
  (true, ⟨(L / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩, ⟨L / 2, by omega⟩)

theorem toricAncilla1_eq (L : ℕ) (hL : 2 ≤ L) :
    toricAncilla1 L hL = (false, ⟨L / 2, by omega⟩, ⟨0, by omega⟩) := by rfl

theorem toricAncilla2_eq (L : ℕ) (hL : 2 ≤ L) :
    toricAncilla2 L hL = (true, ⟨(L / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩, ⟨L / 2, by omega⟩) := by
  rfl

theorem mem_toricSX {L : ℕ} {q : ToricQubit L} :
    q ∈ toricSX L ↔
      (q.1 = false ∧ q.2.2.1 = 0 ∧ q.2.1.1 ≠ L / 2) ∨ (q.1 = true ∧ q.2.2.1 ≠ L / 2) := by
  simp [toricSX]

theorem mem_toricTStar {L : ℕ} {q : ToricQubit L} :
    q ∈ toricTStar L ↔
      (q.1 = false ∧ q.2.2.1 ≠ 0) ∨
      (q.1 = true ∧ q.2.2.1 = L / 2 ∧ q.2.1.1 ≠ (L / 2 + 1) % L) := by
  simp [toricTStar]

theorem toricEdge_partition {L : ℕ} (hL : 2 ≤ L) :
    Disjoint (toricSX L) (toricTStar L) ∧
    toricAncilla1 L hL ∉ toricSX L ∧ toricAncilla1 L hL ∉ toricTStar L ∧
    toricAncilla2 L hL ∉ toricSX L ∧ toricAncilla2 L hL ∉ toricTStar L ∧
    toricAncilla1 L hL ≠ toricAncilla2 L hL ∧
    (∀ q : ToricQubit L, q ∈ toricSX L ∨ q ∈ toricTStar L ∨
      q = toricAncilla1 L hL ∨ q = toricAncilla2 L hL) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro q h1 h2
    rw [mem_toricSX] at h1; rw [mem_toricTStar] at h2
    rcases h1 with ⟨hb1, hy1, _⟩ | ⟨hb1, hy1⟩ <;> rcases h2 with ⟨hb2, hy2⟩ | ⟨hb2, hy2, _⟩ <;>
      simp_all
  · simp [mem_toricSX, toricAncilla1]
  · simp [mem_toricTStar, toricAncilla1]
  · simp [mem_toricSX, toricAncilla2]
  · simp [mem_toricTStar, toricAncilla2]
  · simp [toricAncilla1, toricAncilla2]
  · intro ⟨b, x, y⟩
    cases b
    · by_cases hy0 : y.1 = 0
      · by_cases hxm : x.1 = L / 2
        · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl (Prod.ext (Fin.ext hxm) (Fin.ext hy0)))))
        · exact Or.inl (mem_toricSX.mpr (Or.inl ⟨rfl, hy0, hxm⟩))
      · exact Or.inr (Or.inl (mem_toricTStar.mpr (Or.inl ⟨rfl, hy0⟩)))
    · by_cases hym : y.1 = L / 2
      · by_cases hxm : x.1 = (L / 2 + 1) % L
        · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl (Prod.ext (Fin.ext hxm) (Fin.ext hym)))))
        · exact Or.inr (Or.inl (mem_toricTStar.mpr (Or.inr ⟨rfl, hym, hxm⟩)))
      · exact Or.inl (mem_toricSX.mpr (Or.inr ⟨rfl, hym⟩))

theorem primalEdge_mem_toricAList {L : ℕ} (u : Fin L × Fin L) :
    primalEdge u ∈ toricAList u := by
  simp only [primalEdge, toricAList, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> tauto

theorem primalEdge_mem_toricAList_parent {L : ℕ} (u : Fin L × Fin L) :
    primalEdge u ∈ toricAList (primalParent u) := by
  simp only [primalEdge, primalParent, toricAList, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by rw [finSub1_finAdd1]))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (by rw [finSub1_finAdd1])))

theorem primalEdge_mem_toricAList_iff {L : ℕ} (u v : Fin L × Fin L) :
    primalEdge u ∈ toricAList v ↔ v = u ∨ v = primalParent u := by
  constructor
  · intro hv
    simp only [primalEdge, primalParent] at hv ⊢
    simp only [toricAList, List.mem_cons, List.not_mem_nil, or_false] at hv
    split_ifs at hv ⊢
    · rcases hv with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, true_and] at h
      · exact Or.inr (Prod.ext h.1.symm h.2.symm)
      · exact Or.inl (Prod.ext (by
          calc v.1 = finAdd1 (finSub1 v.1) := (finAdd1_finSub1 _).symm
            _ = finAdd1 (finSub1 u.1) := by rw [← h.1]
            _ = u.1 := finAdd1_finSub1 _) h.2.symm)
    · rcases hv with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, true_and] at h
      · exact Or.inl (Prod.ext h.1.symm h.2.symm)
      · exact Or.inr (Prod.ext (by rw [← finAdd1_finSub1 v.1, ← h.1]) h.2.symm)
    · rcases hv with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, true_and] at h
      · exact Or.inr (Prod.ext h.1.symm h.2.symm)
      · exact Or.inl (Prod.ext h.1.symm (by
          calc v.2 = finAdd1 (finSub1 v.2) := (finAdd1_finSub1 _).symm
            _ = finAdd1 (finSub1 u.2) := by rw [← h.2]
            _ = u.2 := finAdd1_finSub1 _))
    · rcases hv with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, true_and] at h
      · exact Or.inl (Prod.ext h.1.symm h.2.symm)
      · exact Or.inr (Prod.ext h.1.symm (by rw [← finAdd1_finSub1 v.2, ← h.2]))
  · rintro (h | h)
    · rw [h]; exact primalEdge_mem_toricAList u
    · rw [h]; exact primalEdge_mem_toricAList_parent u

theorem primalDepth_parent {L : ℕ} (hL : 2 ≤ L) {u : Fin L × Fin L}
    (hu : primalDepth u ≠ 0) : primalDepth (primalParent u) + 1 = primalDepth u := by
  have hu1 := u.1.2; have hu2 := u.2.2
  simp only [primalDepth, dist1D, primalParent] at hu ⊢
  split_ifs with hy0 hle hle <;> dsimp only
  · have hpos : 0 < u.1.1 := by omega
    have hsub : (finSub1 u.1).1 = u.1.1 - 1 := by
      simp only [finSub1]; have : u.1.1 + L - 1 = (u.1.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · by_cases htop : u.1.1 + 1 = L
    · have hadd : (finAdd1 u.1).1 = 0 := by simp [finAdd1, htop]
      rw [hadd]; omega
    · have hadd : (finAdd1 u.1).1 = u.1.1 + 1 := by
        simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hadd]; omega
  · have hpos : 0 < u.2.1 := by omega
    have hsub : (finSub1 u.2).1 = u.2.1 - 1 := by
      simp only [finSub1]; have : u.2.1 + L - 1 = (u.2.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · by_cases htop : u.2.1 + 1 = L
    · have hadd : (finAdd1 u.2).1 = 0 := by simp [finAdd1, htop]
      rw [hadd]; omega
    · have hadd : (finAdd1 u.2).1 = u.2.1 + 1 := by
        simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hadd]; omega

theorem primalEdge_mem_toricSX {L : ℕ} (hL : 2 ≤ L) {u : Fin L × Fin L}
    (hu : primalDepth u ≠ 0) : primalEdge u ∈ toricSX L := by
  have hu1 := u.1.2; have hu2 := u.2.2
  rw [ne_eq, primalDepth_eq_zero_iff hL] at hu
  rw [mem_toricSX]; simp only [primalEdge]
  split_ifs with hy0 hle hle <;> dsimp only
  · left; refine ⟨rfl, hy0, ?_⟩
    have hpos : 0 < u.1.1 := by
      by_contra h0; apply hu; ext <;> dsimp <;> omega
    have hsub : (finSub1 u.1).1 = u.1.1 - 1 := by
      simp only [finSub1]; have : u.1.1 + L - 1 = (u.1.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · left; exact ⟨rfl, hy0, by omega⟩
  · right; refine ⟨rfl, ?_⟩
    have hsub : (finSub1 u.2).1 = u.2.1 - 1 := by
      simp only [finSub1]; have : u.2.1 + L - 1 = (u.2.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · right; exact ⟨rfl, by omega⟩

theorem primalEdge_injOn {L : ℕ} (hL : 2 ≤ L) {u₁ u₂ : Fin L × Fin L}
    (h1 : primalDepth u₁ ≠ 0) (h2 : primalDepth u₂ ≠ 0) (heq : primalEdge u₁ = primalEdge u₂) :
    u₁ = u₂ := by
  have hm1 : primalEdge u₁ ∈ toricAList u₂ := heq ▸ primalEdge_mem_toricAList u₂
  have hm2 : primalEdge u₂ ∈ toricAList u₁ := heq.symm ▸ primalEdge_mem_toricAList u₁
  rcases (primalEdge_mem_toricAList_iff u₁ u₂).mp hm1 with rfl | hpar1
  · rfl
  · rcases (primalEdge_mem_toricAList_iff u₂ u₁).mp hm2 with rfl | hpar2
    · rfl
    · have d1 := primalDepth_parent hL h1; have d2 := primalDepth_parent hL h2
      rw [← hpar1] at d1; rw [← hpar2] at d2; omega

theorem exists_primalEdge_eq {L : ℕ} (hL : 2 ≤ L) {q : ToricQubit L} (hq : q ∈ toricSX L) :
    ∃ u : Fin L × Fin L, primalDepth u ≠ 0 ∧ primalEdge u = q := by
  rcases q with ⟨b, x, y⟩
  rw [mem_toricSX] at hq; rcases hq with ⟨rfl, hy0, hxm⟩ | ⟨rfl, hym⟩
  · dsimp only at hy0 hxm
    by_cases hlt : x.1 < L / 2
    · have hadd : (finAdd1 x).1 = x.1 + 1 := by
        simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨(finAdd1 x, y), ?_, ?_⟩
      · rw [ne_eq, primalDepth_eq_zero_iff hL]; intro h
        have hx := congr_arg (fun z : Fin L × Fin L ↦ z.1.1) h; dsimp at hx; omega
      · simp only [primalEdge, hy0, ↓reduceIte]
        have hle : (finAdd1 x).1 ≤ L / 2 := by omega
        simp [hle, finSub1_finAdd1]
    · refine ⟨(x, y), ?_, ?_⟩
      · rw [ne_eq, primalDepth_eq_zero_iff hL]; intro h
        have hx := congr_arg (fun z : Fin L × Fin L ↦ z.1.1) h; dsimp at hx; omega
      · simp only [primalEdge, hy0, ↓reduceIte]
        have hgt : ¬ (x.1 ≤ L / 2) := by omega
        simp [hgt]
  · dsimp only at hym
    by_cases hlt : y.1 < L / 2
    · have hadd : (finAdd1 y).1 = y.1 + 1 := by
        simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨(x, finAdd1 y), ?_, ?_⟩
      · rw [ne_eq, primalDepth_eq_zero_iff hL]; intro h
        have hy := congr_arg (fun z : Fin L × Fin L ↦ z.2.1) h; dsimp at hy; omega
      · have hne0 : (finAdd1 y).1 ≠ 0 := by omega
        have hle : (finAdd1 y).1 ≤ L / 2 := by omega
        simp [primalEdge, hne0, hle, finSub1_finAdd1]
    · refine ⟨(x, y), ?_, ?_⟩
      · rw [ne_eq, primalDepth_eq_zero_iff hL]; intro h
        have hy := congr_arg (fun z : Fin L × Fin L ↦ z.2.1) h; dsimp at hy; omega
      · have hne0 : y.1 ≠ 0 := by omega
        have hgt : ¬ (y.1 ≤ L / 2) := by omega
        simp [primalEdge, hne0, hgt]

/-- Dual BFS spanning tree depth `d*(i, j) = dist1D i + |j - L/2| ≤ L` (`d* = 0 ↔ (0, L/2)`). -/
def dualDepth {L : ℕ} (p : Fin L × Fin L) : ℕ :=
  dist1D p.1 + Int.natAbs ((p.2.1 : ℤ) - (L / 2 : ℤ))

theorem dualDepth_le {L : ℕ} (p : Fin L × Fin L) : dualDepth p ≤ L := by
  have hp1 := p.1.2; have hp2 := p.2.2; simp only [dualDepth, dist1D]; omega

theorem dualDepth_eq_zero_iff {L : ℕ} (hL : 2 ≤ L) (p : Fin L × Fin L) :
    dualDepth p = 0 ↔ p = (⟨0, by omega⟩, ⟨L / 2, by omega⟩) := by
  simp only [dualDepth, dist1D, Prod.ext_iff, Fin.ext_iff]
  have h1 := p.1.2; have h2 := p.2.2; omega

/-- Dual spanning tree parent edge `e*(p) ∈ toricBList p ∩ toricTStar L` for `p ≠ (0, L/2)`. -/
def dualEdge {L : ℕ} (p : Fin L × Fin L) : ToricQubit L :=
  if p.2.1 = L / 2 then
    if p.1.1 ≤ L / 2 then (true, p.1, p.2) else (true, finAdd1 p.1, p.2)
  else
    if p.2.1 < L / 2 then (false, p.1, finAdd1 p.2) else (false, p.1, p.2)

/-- Dual spanning tree parent plaquette of `p ≠ (0, L/2)`. -/
def dualParent {L : ℕ} (p : Fin L × Fin L) : Fin L × Fin L :=
  if p.2.1 = L / 2 then
    if p.1.1 ≤ L / 2 then (finSub1 p.1, p.2) else (finAdd1 p.1, p.2)
  else
    if p.2.1 < L / 2 then (p.1, finAdd1 p.2) else (p.1, finSub1 p.2)

theorem dualEdge_mem_toricBList {L : ℕ} (p : Fin L × Fin L) :
    dualEdge p ∈ toricBList p := by
  simp only [dualEdge, toricBList, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> tauto

theorem dualEdge_mem_toricBList_parent {L : ℕ} (p : Fin L × Fin L) :
    dualEdge p ∈ toricBList (dualParent p) := by
  simp only [dualEdge, dualParent, toricBList, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs
  · exact Or.inr (Or.inr (Or.inr (by rw [finAdd1_finSub1])))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by rw [finAdd1_finSub1]))

theorem dualEdge_mem_toricBList_iff {L : ℕ} (p q : Fin L × Fin L) :
    dualEdge p ∈ toricBList q ↔ q = p ∨ q = dualParent p := by
  constructor
  · intro hq
    simp only [dualEdge, dualParent] at hq ⊢
    simp only [toricBList, List.mem_cons, List.not_mem_nil, or_false] at hq
    split_ifs at hq ⊢
    · rcases hq with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, true_and] at h
      · exact Or.inl (Prod.ext h.1.symm h.2.symm)
      · exact Or.inr (Prod.ext (by rw [← finSub1_finAdd1 q.1, ← h.1]) h.2.symm)
    · rcases hq with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.true_eq_false, false_and, true_and] at h
      · exact Or.inr (Prod.ext h.1.symm h.2.symm)
      · exact Or.inl (Prod.ext (by
          calc q.1 = finSub1 (finAdd1 q.1) := (finSub1_finAdd1 _).symm
            _ = finSub1 (finAdd1 p.1) := by rw [← h.1]
            _ = p.1 := finSub1_finAdd1 _) h.2.symm)
    · rcases hq with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, true_and] at h
      · exact Or.inr (Prod.ext h.1.symm h.2.symm)
      · exact Or.inl (Prod.ext h.1.symm (by
          calc q.2 = finSub1 (finAdd1 q.2) := (finSub1_finAdd1 _).symm
            _ = finSub1 (finAdd1 p.2) := by rw [← h.2]
            _ = p.2 := finSub1_finAdd1 _))
    · rcases hq with h | h | h | h <;>
        simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, true_and] at h
      · exact Or.inl (Prod.ext h.1.symm h.2.symm)
      · exact Or.inr (Prod.ext h.1.symm (by rw [← finSub1_finAdd1 q.2, ← h.2]))
  · rintro (h | h)
    · rw [h]; exact dualEdge_mem_toricBList p
    · rw [h]; exact dualEdge_mem_toricBList_parent p

theorem dualDepth_parent {L : ℕ} (hL : 2 ≤ L) {p : Fin L × Fin L}
    (hp : dualDepth p ≠ 0) : dualDepth (dualParent p) + 1 = dualDepth p := by
  have hp1 := p.1.2; have hp2 := p.2.2
  simp only [dualDepth, dist1D, dualParent] at hp ⊢
  split_ifs with hym hle hlt <;> dsimp only
  · have hpos : 0 < p.1.1 := by omega
    have hsub : (finSub1 p.1).1 = p.1.1 - 1 := by
      simp only [finSub1]; have : p.1.1 + L - 1 = (p.1.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · by_cases htop : p.1.1 + 1 = L
    · have hadd : (finAdd1 p.1).1 = 0 := by simp [finAdd1, htop]
      rw [hadd]; omega
    · have hadd : (finAdd1 p.1).1 = p.1.1 + 1 := by
        simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hadd]; omega
  · have hadd : (finAdd1 p.2).1 = p.2.1 + 1 := by
      simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
    rw [hadd]; omega
  · have hsub : (finSub1 p.2).1 = p.2.1 - 1 := by
      simp only [finSub1]; have : p.2.1 + L - 1 = (p.2.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega

theorem dualEdge_mem_toricTStar {L : ℕ} (hL : 2 ≤ L) {p : Fin L × Fin L}
    (hp : dualDepth p ≠ 0) : dualEdge p ∈ toricTStar L := by
  have hp1 := p.1.2; have hp2 := p.2.2
  rw [ne_eq, dualDepth_eq_zero_iff hL] at hp
  rw [mem_toricTStar]; simp only [dualEdge]
  split_ifs with hym hle hlt <;> dsimp only
  · right; refine ⟨rfl, hym, ?_⟩
    have hpos : 0 < p.1.1 := by
      by_contra h0; apply hp; ext <;> dsimp <;> omega
    by_cases hL2 : L = 2
    · subst hL2; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · right; refine ⟨rfl, hym, ?_⟩
    by_cases htop : p.1.1 + 1 = L
    · have hadd : (finAdd1 p.1).1 = 0 := by simp [finAdd1, htop]
      rw [hadd]
      by_cases hL2 : L = 2
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hadd : (finAdd1 p.1).1 = p.1.1 + 1 := by
        simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hadd]
      by_cases hL2 : L = 2
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · left; refine ⟨rfl, ?_⟩
    have hadd : (finAdd1 p.2).1 = p.2.1 + 1 := by
      simp only [finAdd1]; exact Nat.mod_eq_of_lt (by omega)
    rw [hadd]; omega
  · left; exact ⟨rfl, by omega⟩

theorem dualEdge_injOn {L : ℕ} (hL : 2 ≤ L) {p₁ p₂ : Fin L × Fin L}
    (h1 : dualDepth p₁ ≠ 0) (h2 : dualDepth p₂ ≠ 0) (heq : dualEdge p₁ = dualEdge p₂) :
    p₁ = p₂ := by
  have hm1 : dualEdge p₁ ∈ toricBList p₂ := heq ▸ dualEdge_mem_toricBList p₂
  have hm2 : dualEdge p₂ ∈ toricBList p₁ := heq.symm ▸ dualEdge_mem_toricBList p₁
  rcases (dualEdge_mem_toricBList_iff p₁ p₂).mp hm1 with rfl | hpar1
  · rfl
  · rcases (dualEdge_mem_toricBList_iff p₂ p₁).mp hm2 with rfl | hpar2
    · rfl
    · have d1 := dualDepth_parent hL h1; have d2 := dualDepth_parent hL h2
      rw [← hpar1] at d1; rw [← hpar2] at d2; omega

theorem exists_dualEdge_eq {L : ℕ} (hL : 2 ≤ L) {q : ToricQubit L} (hq : q ∈ toricTStar L) :
    ∃ p : Fin L × Fin L, dualDepth p ≠ 0 ∧ dualEdge p = q := by
  rcases q with ⟨b, x, y⟩
  rw [mem_toricTStar] at hq; rcases hq with ⟨rfl, hy0⟩ | ⟨rfl, hym, hxm⟩
  · dsimp only at hy0
    by_cases hle : y.1 ≤ L / 2
    · have hsub : (finSub1 y).1 = y.1 - 1 := by
        simp only [finSub1]; have : y.1 + L - 1 = (y.1 - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨(x, finSub1 y), ?_, ?_⟩
      · rw [ne_eq, dualDepth_eq_zero_iff hL]; intro h
        have hy := congr_arg (fun z : Fin L × Fin L ↦ z.2.1) h; dsimp at hy; omega
      · have hne : (finSub1 y).1 ≠ L / 2 := by omega
        have hlt : (finSub1 y).1 < L / 2 := by omega
        simp [dualEdge, hne, hlt, finAdd1_finSub1]
    · refine ⟨(x, y), ?_, ?_⟩
      · rw [ne_eq, dualDepth_eq_zero_iff hL]; intro h
        have hy := congr_arg (fun z : Fin L × Fin L ↦ z.2.1) h; dsimp at hy; omega
      · have hne : y.1 ≠ L / 2 := by omega
        have hnlt : ¬ (y.1 < L / 2) := by omega
        simp [dualEdge, hne, hnlt]
  · dsimp only at hym hxm
    by_cases hle : 1 ≤ x.1 ∧ x.1 ≤ L / 2
    · refine ⟨(x, y), ?_, ?_⟩
      · rw [ne_eq, dualDepth_eq_zero_iff hL]; intro h
        have hx := congr_arg (fun z : Fin L × Fin L ↦ z.1.1) h; dsimp at hx; omega
      · simp [dualEdge, hym, hle.2]
    · have hgt : L / 2 < (finSub1 x).1 := by
        have hx := x.2
        by_cases hx0 : x.1 = 0
        · have : (finSub1 x).1 = L - 1 := by
            simp only [finSub1, hx0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          by_cases hL2 : L = 2
          · subst hL2; omega
          · omega
        · have hsub : (finSub1 x).1 = x.1 - 1 := by
            simp only [finSub1]; have : x.1 + L - 1 = (x.1 - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hL2 : L = 2
          · subst hL2; omega
          · have hmod : (L / 2 + 1) % L = L / 2 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hxm; omega
      refine ⟨(finSub1 x, y), ?_, ?_⟩
      · rw [ne_eq, dualDepth_eq_zero_iff hL]; intro h
        have hx := congr_arg (fun z : Fin L × Fin L ↦ z.1.1) h; dsimp at hx; omega
      · have hngt : ¬ ((finSub1 x).1 ≤ L / 2) := by omega
        simp [dualEdge, hym, hngt, finAdd1_finSub1]

end SpanningTreesAndColoring

end Papers.arxiv_2511_10839
