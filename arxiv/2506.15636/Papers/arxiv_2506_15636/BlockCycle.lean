module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.PermutationMatrix

/-!
# Block Cycles, Composite Permutations, and Fossorier's Girth-12 Bound

Block-cycle theory for permutation-matrix-based LDPC parity-check matrices in `arXiv:2506.15636`:
alternating horizontal-vertical block cycles (`BlockCycle`), step and composite permutations
(`BlockCycle.stepPerm`, `BlockCycle.compositePerm`), closed/open/totally closed block cycles
(`BlockCycle.IsClosed`, `BlockCycle.IsOpen`, `BlockCycle.IsTotallyClosed`), the exact equivalence
between Tanner graph cycles/girth and closed block cycles
(`exists_blockCycle_isClosed_of_isCycle_tannerGraph`, `isAcyclic_tannerGraph_expandPermArray_iff`,
`egirth_tannerGraph_expandPermArray`), two-row (`J = 2`) compact block cycles
(`BlockCycle.ofTwoRowCols`), the concrete $2 \times 6$ TCBC over `ZMod 8` (`example2PermArray`,
`example2BlockCycle`), and Fossorier's length-12 TCBC and girth-12 upper bound for commuting and
circulant $2 \times 3$ subarrays (`fossorierBlockCycle`,
`egirth_tannerGraph_expandPermArray_le_twelve_of_commute`,
`egirth_tannerGraph_expandPermArray_le_twelve_of_mem_circulantPermSubgroup`).

## Main declarations

- `BlockCycle`, `BlockCycle.nextIdx`, `BlockCycle.cycleLength`, `BlockCycle.stepPerm`,
  `BlockCycle.compositePerm`, `BlockCycle.inv_compositePerm`, `BlockCycle.IsClosed`,
  `BlockCycle.IsOpen`, `BlockCycle.IsTotallyClosed`, `BlockCycle.toTannerWalk`
- `exists_blockCycle_isClosed_of_isCycle_tannerGraph`, `isAcyclic_tannerGraph_expandPermArray_iff`,
  `egirth_tannerGraph_expandPermArray`
- `BlockCycle.even_of_fin_two`, `BlockCycle.four_dvd_cycleLength_of_fin_two`,
  `BlockCycle.ofTwoRowCols`, `BlockCycle.compositePerm_ofTwoRowCols`,
  `BlockCycle.inv_compositePerm_ofTwoRowCols`
- `example2PermArray`, `example2BlockCycle`, `isTotallyClosed_example2BlockCycle`,
  `fossorierBlockCycle`, `isTotallyClosed_fossorierBlockCycle`,
  `egirth_tannerGraph_expandPermArray_le_twelve_of_commute`,
  `egirth_tannerGraph_expandPermArray_le_twelve_of_mem_circulantPermSubgroup`

## Source correspondence

- `arXiv:2506.15636`, Section II.D (`main.tex:380–486`):
  - `\eqref{143950_31May25}` (`main.tex:380–426`): `BlockCycle`, `BlockCycle.compositePerm`,
    `BlockCycle.inv_compositePerm`, `BlockCycle.IsClosed`, `BlockCycle.IsOpen`,
    `BlockCycle.IsTotallyClosed`, `BlockCycle.toTannerWalk`,
    `exists_blockCycle_isClosed_of_isCycle_tannerGraph`,
    `isAcyclic_tannerGraph_expandPermArray_iff`, `egirth_tannerGraph_expandPermArray`.
  - `main.tex:429–433` & `\label{ex:215134_16May25}` (`main.tex:434–458`):
    `BlockCycle.even_of_fin_two`, `BlockCycle.four_dvd_cycleLength_of_fin_two`,
    `BlockCycle.ofTwoRowCols`, `BlockCycle.compositePerm_ofTwoRowCols`, `example2PermArray`,
    `example2BlockCycle`, `isTotallyClosed_example2BlockCycle`.
  - `\label{144806_5Apr25}` (`main.tex:460–486`): `fossorierBlockCycle`,
    `isTotallyClosed_fossorierBlockCycle`, `isClosed_fossorierBlockCycle`,
    `egirth_tannerGraph_expandPermArray_le_twelve_of_commute`,
    `isTotallyClosed_fossorierBlockCycle_of_mem_circulantPermSubgroup`,
    `egirth_tannerGraph_expandPermArray_le_twelve_of_mem_circulantPermSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_15636

open Matrix

/-! ### 1. Block Cycles, Composite Permutations, and Tanner Cycle / Girth Equivalence -/

/-- An alternating horizontal-vertical **block cycle** of `n` row-column pairs (`2 * n` block
transitions) in a `ρ × κ` block array. -/
@[ext] structure BlockCycle (ρ κ : Type*) (n : ℕ) where
  /-- A block cycle traverses at least `2` row-column pairs (length at least `4`). -/
  two_le : 2 ≤ n
  /-- Sequence of `n` row block indices visited by the cycle. -/
  rowIdx : Fin n → ρ
  /-- Sequence of `n` column block indices visited by the cycle. -/
  colIdx : Fin n → κ
  /-- Each horizontal move changes the column block index. -/
  col_step_ne : ∀ t : Fin n, colIdx ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ≠ colIdx t
  /-- Each vertical move changes the row block index. -/
  row_step_ne : ∀ t : Fin n, rowIdx ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ≠ rowIdx t

namespace BlockCycle
section Basic
variable {ρ κ ι : Type*} {n : ℕ}
/-- Cyclic successor index `(t + 1) mod n` in `Fin n` along a `BlockCycle`. -/
def nextIdx (B : BlockCycle ρ κ n) (t : Fin n) : Fin n :=
  ⟨(t.val + 1) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩
theorem nextIdx_def (B : BlockCycle ρ κ n) (t : Fin n) :
    B.nextIdx t = ⟨(t.val + 1) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ := by rfl
@[simp, grind =] theorem val_nextIdx (B : BlockCycle ρ κ n) (t : Fin n) :
    (B.nextIdx t).val = (t.val + 1) % n := by rfl
/-- Total number `2 * n` of block transitions of a block cycle. -/
def cycleLength (B : BlockCycle ρ κ n) : ℕ :=
  2 * (List.ofFn fun t ↦ (B.rowIdx t, B.colIdx t)).length
@[simp, grind =] theorem cycleLength_eq (B : BlockCycle ρ κ n) : B.cycleLength = 2 * n := by
  simp [cycleLength]

section WithArray
variable (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n)
/-- Single row-column-row transition permutation applied at step `t` of a block cycle. -/
def stepPerm (t : Fin n) : Equiv.Perm ι :=
  (H (B.rowIdx t) (B.colIdx (B.nextIdx t)))⁻¹ * H (B.rowIdx t) (B.colIdx t)
theorem stepPerm_def (t : Fin n) : B.stepPerm H t =
    (H (B.rowIdx t) (B.colIdx (B.nextIdx t)))⁻¹ * H (B.rowIdx t) (B.colIdx t) := by rfl
@[simp, grind =] theorem stepPerm_apply (t : Fin n) (x : ι) : B.stepPerm H t x =
    (H (B.rowIdx t) (B.colIdx (B.nextIdx t)))⁻¹ (H (B.rowIdx t) (B.colIdx t) x) := by rfl
/-- The **composite permutation** $f_{\underline{c}} = f_{n,2}^{-1} f_{n,1} \cdots f_{1,2}^{-1}
f_{1,1}$ sending an initial within-block index in column `B.colIdx 0` around the block cycle. -/
def compositePerm : Equiv.Perm ι := ((List.ofFn fun t : Fin n ↦ B.stepPerm H t).reverse).prod
theorem compositePerm_def :
    B.compositePerm H = ((List.ofFn fun t : Fin n ↦ B.stepPerm H t).reverse).prod := by rfl
/-- Formula for $f_{\underline{c}}^{-1} = f_{1,1}^{-1} f_{1,2} \cdots f_{n,1}^{-1} f_{n,2}$. -/
theorem inv_compositePerm : (B.compositePerm H)⁻¹ = (List.ofFn fun t : Fin n ↦
    (H (B.rowIdx t) (B.colIdx t))⁻¹ * H (B.rowIdx t) (B.colIdx (B.nextIdx t))).prod := by
  rw [compositePerm_def, List.prod_inv_reverse, ← List.map_reverse, List.reverse_reverse,
    List.map_ofFn]
  simp [Function.comp_def, stepPerm]
/-- A block cycle is **closed** in `H` if its composite permutation has a fixed point in `ι`. -/
def IsClosed : Prop := ∃ x : ι, B.compositePerm H x = x
@[simp, grind =] theorem isClosed_iff : B.IsClosed H ↔ ∃ x : ι, B.compositePerm H x = x := by rfl
/-- A block cycle is **open** in `H` if its composite permutation has no fixed point in `ι`. -/
def IsOpen : Prop := ∀ x : ι, B.compositePerm H x ≠ x
@[simp, grind =] theorem isOpen_iff : B.IsOpen H ↔ ∀ x : ι, B.compositePerm H x ≠ x := by rfl
/-- A block cycle is open if and only if it is not closed. -/
theorem isOpen_iff_not_isClosed : B.IsOpen H ↔ ¬ B.IsClosed H := by simp [IsOpen, IsClosed]
/-- Negating `BlockCycle.IsOpen` yields `BlockCycle.IsClosed`. -/
theorem not_isOpen_iff_isClosed : ¬ B.IsOpen H ↔ B.IsClosed H := by
  classical simp [IsOpen, IsClosed]
/-- A block cycle is **totally closed** (TCBC) in `H` if `B.compositePerm H = 1`. -/
def IsTotallyClosed : Prop := B.compositePerm H = 1
@[simp, grind =] theorem isTotallyClosed_iff : B.IsTotallyClosed H ↔ B.compositePerm H = 1 := by rfl
/-- Pointwise characterization of `BlockCycle.IsTotallyClosed`. -/
theorem isTotallyClosed_iff_forall : B.IsTotallyClosed H ↔ ∀ x : ι, B.compositePerm H x = x :=
  ⟨fun h x ↦ by rw [isTotallyClosed_iff] at h; simp [h], fun h ↦ Equiv.ext h⟩

private def withinColIdx (x : ι) : ℕ → ι
  | 0 => x
  | k + 1 => B.stepPerm H ⟨k % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ (withinColIdx x k)
private lemma withinColIdx_eq_take_reverse_prod (x : ι) : ∀ {k : ℕ}, k ≤ n → B.withinColIdx H x k =
      (((List.ofFn fun t : Fin n ↦ B.stepPerm H t).take k).reverse).prod x := by
  intro k hk; induction k with
  | zero => simp [withinColIdx]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hfin : (⟨k % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ : Fin n) = ⟨k, hk_lt⟩ := by
      ext; exact Nat.mod_eq_of_lt hk_lt
    have htake : (List.ofFn fun t : Fin n ↦ B.stepPerm H t).take (k + 1) =
        (List.ofFn fun t : Fin n ↦ B.stepPerm H t).take k ++ [B.stepPerm H ⟨k, hk_lt⟩] := by
      rw [List.take_add_one]; simp [hk_lt]
    rw [withinColIdx, hfin, ih (Nat.le_of_lt hk_lt), htake, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.prod_cons, Equiv.Perm.mul_apply]
private lemma withinColIdx_self (x : ι) : B.withinColIdx H x n = B.compositePerm H x := by
  rw [withinColIdx_eq_take_reverse_prod H B x le_rfl, compositePerm_def,
    List.take_of_length_le (by simp)]
private def tannerSeq (x : ι) (m : ℕ) : (ρ × ι) ⊕ (κ × ι) :=
  let t : Fin n := ⟨(m / 2) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩
  let y := B.withinColIdx H x (m / 2)
  if m % 2 = 0 then Sum.inr (B.colIdx t, y) else Sum.inl (B.rowIdx t, H (B.rowIdx t) (B.colIdx t) y)
private lemma tannerSeq_nonbacktracking (x : ι) (m : ℕ) :
    tannerSeq H B x (m + 2) ≠ tannerSeq H B x m := by
  have hn : 0 < n := by have := B.two_le; omega
  let t : Fin n := ⟨(m / 2) % n, Nat.mod_lt _ hn⟩
  have hnext : (⟨(m / 2 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = B.nextIdx t := by
    ext; simp [t, nextIdx, Nat.add_mod]
  simp only [tannerSeq, show (m + 2) % 2 = m % 2 by omega, show (m + 2) / 2 = m / 2 + 1 by omega]
  split_ifs <;> (intro heq; injection heq with hp)
  · exact B.col_step_ne t (by simpa [t, hnext] using (Prod.mk.inj hp).1)
  · exact B.row_step_ne t (by simpa [t, hnext] using (Prod.mk.inj hp).1)
end WithArray

/-- Over `[Nonempty ι]`, every totally closed block cycle is closed. -/
theorem IsTotallyClosed.isClosed [Nonempty ι] {H : ρ → κ → Equiv.Perm ι} {B : BlockCycle ρ κ n}
    (h : B.IsTotallyClosed H) : B.IsClosed H := by
  let ⟨x⟩ := ‹Nonempty ι›; rw [isTotallyClosed_iff] at h; exact ⟨x, by simp [h]⟩
private lemma withinColIdx_periodic {H : ρ → κ → Equiv.Perm ι} {B : BlockCycle ρ κ n} {x : ι}
    (hx : B.compositePerm H x = x) (k : ℕ) : B.withinColIdx H x (k + n) = B.withinColIdx H x k := by
  induction k with
  | zero => simpa [withinColIdx, withinColIdx_self] using hx
  | succ k ih =>
    have hfin : (⟨(k + n) % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ : Fin n) =
        ⟨k % n, Nat.mod_lt _ (by have := B.two_le; omega)⟩ := by ext; exact Nat.add_mod_right k n
    rw [show k + 1 + n = (k + n) + 1 by omega, withinColIdx, withinColIdx, hfin, ih]
private lemma tannerSeq_periodic {H : ρ → κ → Equiv.Perm ι} {B : BlockCycle ρ κ n} {x : ι}
    (hx : B.compositePerm H x = x) (m : ℕ) :
    tannerSeq H B x (m + 2 * n) = tannerSeq H B x m := by
  simp only [tannerSeq, show (m + 2 * n) % 2 = m % 2 by omega,
    show (m + 2 * n) / 2 = m / 2 + n by omega, Nat.add_mod_right, withinColIdx_periodic hx]
end Basic

section WalkHelpers
private def walkOfSeq {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ k, G.Adj (v k) (v (k + 1))) (i : ℕ) : ∀ d : ℕ, G.Walk (v i) (v (i + d))
  | 0 => .nil | d + 1 => (walkOfSeq v hadj i d).concat (hadj (i + d))
private lemma walkOfSeq_length {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ k, G.Adj (v k) (v (k + 1))) (i d : ℕ) : (walkOfSeq v hadj i d).length = d := by
  induction d with | zero => rfl | succ d ih => simp [walkOfSeq, ih]
private lemma walkOfSeq_support {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ k, G.Adj (v k) (v (k + 1))) (i d : ℕ) :
    (walkOfSeq v hadj i d).support = (List.range (d + 1)).map (fun k ↦ v (i + k)) := by
  induction d with | zero => simp [walkOfSeq] | succ d ih =>
    simp [walkOfSeq, ih, List.range_succ, Nat.add_assoc]
private lemma walkOfSeq_edges {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ k, G.Adj (v k) (v (k + 1))) (i d : ℕ) :
    (walkOfSeq v hadj i d).edges = (List.range d).map (fun k ↦ s(v (i + k), v (i + k + 1))) := by
  induction d with | zero => simp [walkOfSeq] | succ d ih =>
    simp [walkOfSeq, ih, List.range_succ, Nat.add_assoc]
private lemma exists_isCycle_le_of_periodic_nonbacktracking {V : Type*} {G : SimpleGraph V}
    (v : ℕ → V) {L : ℕ} (hL : 1 ≤ L) (hper : ∀ k, v (k + L) = v k)
    (hadj : ∀ k, G.Adj (v k) (v (k + 1))) (hnb : ∀ k, v (k + 2) ≠ v k) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length ≤ L := by
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, v (i + d) = v i := ⟨L, hL, 0, hper 0⟩
  let d : ℕ := Nat.find hex; have hd_spec : 1 ≤ d ∧ ∃ i : ℕ, v (i + d) = v i := Nat.find_spec hex
  obtain ⟨hd1, i₀, hi₀⟩ := hd_spec; have hd_le : d ≤ L := Nat.find_min' hex ⟨hL, 0, hper 0⟩
  have h1 : d ≠ 1 := fun h ↦ by rw [h] at hi₀; exact (hadj i₀).ne hi₀.symm
  have h2 : d ≠ 2 := fun h ↦ by rw [h] at hi₀; exact hnb i₀ hi₀
  have hd3 : 3 ≤ d := by omega
  have hinj : ∀ ⦃a b : ℕ⦄, a < d → b < d → v (i₀ + a) = v (i₀ + b) → a = b := by
    intro a b ha hb hab; rcases lt_trichotomy a b with hlt | rfl | hgt
    · refine False.elim (Nat.find_min hex (m := b - a) (by omega) ⟨by omega, i₀ + a, ?_⟩)
      rw [show i₀ + a + (b - a) = i₀ + b by omega, hab.symm]
    · rfl
    · refine False.elim (Nat.find_min hex (m := a - b) (by omega) ⟨by omega, i₀ + b, ?_⟩)
      rw [show i₀ + b + (a - b) = i₀ + a by omega, hab]
  have hend : v (i₀ + 1 + (d - 1)) = v i₀ := by rw [show i₀ + 1 + (d - 1) = i₀ + d by omega, hi₀]
  let p : G.Walk (v (i₀ + 1)) (v i₀) := (walkOfSeq v hadj (i₀ + 1) (d - 1)).copy rfl hend
  have hp_path : p.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_copy, walkOfSeq_support, show d - 1 + 1 = d by omega,
      List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with rfl | ha' <;>
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hb) with rfl | hb'
    · rfl
    · rw [hend] at hab; have h0 : 0 = 1 + b :=
        hinj (by omega) (by omega) (by rw [Nat.add_zero, ← Nat.add_assoc]; exact hab); omega
    · rw [hend] at hab; have h0 : 0 = 1 + a :=
        hinj (by omega) (by omega) (by rw [Nat.add_zero, ← Nat.add_assoc]; exact hab.symm); omega
    · have h1 : 1 + a = 1 + b :=
        hinj (by omega) (by omega) (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact hab); omega
  have hp_not_mem : s(v i₀, v (i₀ + 1)) ∉ p.edges := by
    simp only [p, SimpleGraph.Walk.edges_copy, walkOfSeq_edges, List.mem_map, List.mem_range,
      not_exists, not_and]
    intro k hk hedge; rw [Sym2.eq_iff] at hedge; rcases hedge with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hk0 : 0 = 1 + k :=
        hinj (by omega) (by omega) (by rw [Nat.add_zero, ← Nat.add_assoc]; exact h1.symm); omega
    · have hk0 : 1 = 1 + k := hinj (by omega) (by omega) (by rw [← Nat.add_assoc]; exact h1.symm)
      obtain rfl : k = 0 := by omega
      have h02 : 0 = 2 :=
        hinj (by omega) (by omega) (by rw [Nat.add_zero]; simpa [Nat.add_assoc] using h2.symm)
      omega
  refine ⟨v i₀, .cons (hadj i₀) p,
    (SimpleGraph.Walk.cons_isCycle_iff p (hadj i₀)).mpr ⟨hp_path, hp_not_mem⟩, ?_⟩
  simp only [SimpleGraph.Walk.length_cons, p, SimpleGraph.Walk.length_copy, walkOfSeq_length]; omega
end WalkHelpers

section TannerCorrespondence
variable {ρ κ ι : Type*} [DecidableEq ι] {n : ℕ}
private lemma tannerSeq_adj (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n) (x : ι) (m : ℕ) :
    (tannerGraph (expandPermArray H)).Adj (tannerSeq H B x m) (tannerSeq H B x (m + 1)) := by
  have hn : 0 < n := by have := B.two_le; omega
  rcases Nat.even_or_odd' m with ⟨s, rfl | rfl⟩
  · simp only [tannerSeq, show (2 * s) % 2 = 0 by omega, show (2 * s + 1) % 2 = 1 by omega,
      show (2 * s) / 2 = s by omega, show (2 * s + 1) / 2 = s by omega, ↓reduceIte, one_ne_zero]
    rw [tannerGraph_expandPermArray_adj_inr_inl]
  · simp only [tannerSeq, show (2 * s + 1) % 2 = 1 by omega, show (2 * s + 1 + 1) % 2 = 0 by omega,
      show (2 * s + 1) / 2 = s by omega, show (2 * s + 1 + 1) / 2 = s + 1 by omega,
      one_ne_zero, ↓reduceIte]
    rw [tannerGraph_expandPermArray_adj_inl_inr]
    have hnext : (⟨(s + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = B.nextIdx ⟨s % n, Nat.mod_lt _ hn⟩ := by
      ext; simp [nextIdx, Nat.add_mod]
    rw [hnext, withinColIdx, stepPerm_apply]; simp
/-- Closed non-backtracking walk of length `2 * n` in `tannerGraph (expandPermArray H)` starting at
`Sum.inr (B.colIdx ⟨0, ...⟩, x)` induced by `B.compositePerm H x = x`. -/
def toTannerWalk (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n) {x : ι}
    (hx : B.compositePerm H x = x) : (tannerGraph (expandPermArray H)).Walk
      (Sum.inr (B.colIdx ⟨0, by have := B.two_le; omega⟩, x))
      (Sum.inr (B.colIdx ⟨0, by have := B.two_le; omega⟩, x)) :=
  (walkOfSeq (tannerSeq H B x) (tannerSeq_adj H B x) 0 (2 * n)).copy
    (by simp [tannerSeq, withinColIdx])
    (by simpa [tannerSeq, withinColIdx] using tannerSeq_periodic hx 0)
@[simp] theorem toTannerWalk_length (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n) {x : ι}
    (hx : B.compositePerm H x = x) : (B.toTannerWalk H hx).length = 2 * n := by
  rw [toTannerWalk, SimpleGraph.Walk.length_copy, walkOfSeq_length]
/-- The induced Tanner walk of a closed block cycle is nonempty (`≠ .nil`). -/
theorem toTannerWalk_ne_nil (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n) {x : ι}
    (hx : B.compositePerm H x = x) : B.toTannerWalk H hx ≠ .nil := by
  intro hnil; have hlen := congr_arg SimpleGraph.Walk.length hnil
  rw [toTannerWalk_length, SimpleGraph.Walk.length_nil] at hlen; have := B.two_le; omega
/-- Consecutive edges along `BlockCycle.toTannerWalk` never backtrack. -/
theorem toTannerWalk_edges_isChain (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n) {x : ι}
    (hx : B.compositePerm H x = x) : (B.toTannerWalk H hx).edges.IsChain (· ≠ ·) := by
  rw [toTannerWalk, SimpleGraph.Walk.edges_copy, walkOfSeq_edges, List.isChain_iff_getElem]
  intro i hi; simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, zero_add, ne_eq, Sym2.eq_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · exact (tannerSeq_adj H B x i).ne h1
  · exact tannerSeq_nonbacktracking H B x i h1.symm
/-- Any fixed point `B.compositePerm H x = x` produces a genuine Tanner cycle of length at most
`2 * n` in `tannerGraph (expandPermArray H)`. -/
theorem exists_isCycle_le_of_compositePerm_eq (H : ρ → κ → Equiv.Perm ι) (B : BlockCycle ρ κ n)
    {x : ι} (hx : B.compositePerm H x = x) :
    ∃ (u : (ρ × ι) ⊕ (κ × ι)) (w : (tannerGraph (expandPermArray H)).Walk u u),
      w.IsCycle ∧ w.length ≤ 2 * n :=
  exists_isCycle_le_of_periodic_nonbacktracking (tannerSeq H B x) (by have := B.two_le; omega)
    (tannerSeq_periodic hx) (tannerSeq_adj H B x) (tannerSeq_nonbacktracking H B x)
/-- Every closed block cycle `B` of order `n` bounds `(tannerGraph (expandPermArray H)).egirth`
above by `2 * n`. -/
theorem IsClosed.egirth_le {H : ρ → κ → Equiv.Perm ι} {B : BlockCycle ρ κ n} (hB : B.IsClosed H) :
    (tannerGraph (expandPermArray H)).egirth ≤ (2 * n : ℕ∞) := by
  rcases hB with ⟨x, hx⟩; obtain ⟨u, w, hw, hlen⟩ := B.exists_isCycle_le_of_compositePerm_eq H hx
  exact hw.egirth_le_length.trans (by exact_mod_cast hlen)
end TannerCorrespondence
end BlockCycle

section CycleToBlockCycle
private lemma isTrail_getVert_add_two_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.IsTrail) {m : ℕ} (hm : m + 1 < w.length) :
    w.getVert (m + 2) ≠ w.getVert m := fun heq ↦ by
  have he : w.edges[m]'(by simp; omega) = w.edges[m + 1]'(by simp; omega) := by
    rw [w.getElem_edges, w.getElem_edges, heq, Sym2.eq_swap]
  have := hw.edges_nodup.getElem_inj_iff.mp he; omega
private lemma isTrail_closed_getVert_one_ne_pred {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsTrail) (hlen : 2 ≤ w.length) :
    w.getVert 1 ≠ w.getVert (w.length - 1) := fun heq ↦ by
  have he : w.edges[0]'(by simp; omega) = w.edges[w.length - 1]'(by simp; omega) := by
    rw [w.getElem_edges, w.getElem_edges, show w.length - 1 + 1 = w.length by omega,
      SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero, heq, Sym2.eq_swap]
  have := hw.edges_nodup.getElem_inj_iff.mp he; omega
private lemma exists_inr_cycle_of_isCycle_tannerGraph {R C α : Type*} [Zero α] {M : Matrix R C α}
    {u : R ⊕ C} {w : (tannerGraph M).Walk u u} (hw : w.IsCycle) :
    ∃ (q₀ : C) (w' : (tannerGraph M).Walk (Sum.inr q₀) (Sum.inr q₀)),
      w'.IsCycle ∧ w'.length = w.length := by
  classical
  rcases u with i₀ | q₀
  · cases w with
    | nil => exact False.elim (hw.ne_nil rfl)
    | @cons _ v₁ _ hadj rest =>
      rcases v₁ with i₁ | q₀
      · exact False.elim (not_tannerGraph_adj_inl_inl M i₀ i₁ hadj)
      · have hmem : (Sum.inr q₀ : R ⊕ C) ∈ (SimpleGraph.Walk.cons hadj rest).support := by simp
        exact ⟨q₀, (SimpleGraph.Walk.cons hadj rest).rotate (Sum.inr q₀) hmem, hw.rotate hmem,
          by simp⟩
  · exact ⟨q₀, w, hw, rfl⟩
/-- Every Tanner cycle `w` in `tannerGraph (expandPermArray H)` has even length `w.length = 2 * n`
(`2 ≤ n`) and induces a closed block cycle `B : BlockCycle ρ κ n`. -/
theorem exists_blockCycle_isClosed_of_isCycle_tannerGraph {ρ κ ι : Type*} [DecidableEq ι]
    (H : ρ → κ → Equiv.Perm ι) {u : (ρ × ι) ⊕ (κ × ι)}
    {w : (tannerGraph (expandPermArray H)).Walk u u} (hw : w.IsCycle) :
    ∃ n : ℕ, 2 ≤ n ∧ w.length = 2 * n ∧ ∃ B : BlockCycle ρ κ n, B.IsClosed H := by
  obtain ⟨q₀, w', hw', hlen_eq⟩ := exists_inr_cycle_of_isCycle_tannerGraph hw
  obtain ⟨heven, h4⟩ := even_and_four_le_length_of_isCycle_tannerGraph hw'
  rcases even_iff_exists_two_mul.mp heven with ⟨n, hn_len⟩; have hn2 : 2 ≤ n := by omega
  have h_even : ∀ k ≤ n, ∃ q : κ × ι, w'.getVert (2 * k) = Sum.inr q := fun k hk ↦ by
    have hpar :=
      (isLeft_getVert_walk_tannerGraph_eq_iff_even w' (k := 2 * k) (by omega)).mpr (even_two_mul k)
    rcases h : w'.getVert (2 * k) with p | q
    · rw [h] at hpar; simp at hpar
    · exact ⟨q, rfl⟩
  have h_odd : ∀ k < n, ∃ p : ρ × ι, w'.getVert (2 * k + 1) = Sum.inl p := fun k hk ↦ by
    have hpar : Sum.isLeft (w'.getVert (2 * k + 1)) ≠
        Sum.isLeft (Sum.inr q₀ : (ρ × ι) ⊕ (κ × ι)) := fun heq ↦ by
      rcases even_iff_exists_two_mul.mp ((isLeft_getVert_walk_tannerGraph_eq_iff_even w'
        (k := 2 * k + 1) (by omega)).mp heq) with ⟨m, hm⟩
      omega
    rcases h : w'.getVert (2 * k + 1) with p | q
    · exact ⟨p, rfl⟩
    · rw [h] at hpar; simp at hpar
  choose colPair hcolPair using fun k : Fin (n + 1) ↦ h_even k.val (Nat.le_of_lt_succ k.isLt)
  choose rowPair hrowPair using fun t : Fin n ↦ h_odd t.val t.isLt
  have hcol_end : colPair ⟨n, by omega⟩ = colPair ⟨0, by omega⟩ := by
    have hn_eq := hcolPair ⟨n, by omega⟩
    rw [← hn_len, SimpleGraph.Walk.getVert_length, Sum.inr.injEq] at hn_eq
    exact hn_eq.symm.trans (by simpa using hcolPair ⟨0, by omega⟩)
  have hadj_A : ∀ t : Fin n, H (rowPair t).1 (colPair ⟨t.val, by omega⟩).1
      (colPair ⟨t.val, by omega⟩).2 = (rowPair t).2 := fun t ↦ by
    have hadj := w'.adj_getVert_succ (i := 2 * t.val) (by omega)
    rwa [hcolPair ⟨t.val, by omega⟩, hrowPair t, tannerGraph_expandPermArray_adj_inr_inl] at hadj
  have hadj_B : ∀ t : Fin n, H (rowPair t).1 (colPair ⟨t.val + 1, by omega⟩).1
      (colPair ⟨t.val + 1, by omega⟩).2 = (rowPair t).2 := fun t ↦ by
    have hadj := w'.adj_getVert_succ (i := 2 * t.val + 1) (by omega)
    rwa [hrowPair t, show 2 * t.val + 1 + 1 = 2 * (t.val + 1) by omega,
      hcolPair ⟨t.val + 1, by omega⟩, tannerGraph_expandPermArray_adj_inl_inr] at hadj
  have hmod_lt : ∀ k : ℕ, k % n < n + 1 := fun k ↦ Nat.lt_succ_of_lt (Nat.mod_lt k (by omega))
  have hcol_mod_eq : ∀ t : Fin n,
      colPair ⟨(t.val + 1) % n, hmod_lt _⟩ = colPair ⟨t.val + 1, by omega⟩ := fun t ↦ by
    rcases eq_or_lt_of_le (show t.val + 1 ≤ n by omega) with htn | htn
    · simp only [htn, Nat.mod_self]; exact hcol_end.symm
    · simp [Nat.mod_eq_of_lt htn]
  have hcol_step : ∀ t : Fin n,
      (colPair ⟨(t.val + 1) % n, hmod_lt _⟩).1 ≠ (colPair ⟨t.val, by omega⟩).1 := fun t hsame ↦ by
    rw [hcol_mod_eq t] at hsame; have hB := hadj_B t; rw [hsame, ← hadj_A t] at hB
    have hpair_eq : colPair ⟨t.val + 1, by omega⟩ = colPair ⟨t.val, by omega⟩ :=
      Prod.ext hsame ((H (rowPair t).1 (colPair ⟨t.val, by omega⟩).1).injective hB)
    refine isTrail_getVert_add_two_ne hw'.isTrail (m := 2 * t.val) (by omega) ?_
    rw [show 2 * t.val + 2 = 2 * (t.val + 1) by omega,
      hcolPair ⟨t.val + 1, by omega⟩, hcolPair ⟨t.val, by omega⟩, hpair_eq]
  have hrow_step : ∀ t : Fin n,
      (rowPair ⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1 ≠ (rowPair t).1 := fun t hsame ↦ by
    rcases eq_or_lt_of_le (show t.val + 1 ≤ n by omega) with htn | htn
    · simp only [htn, Nat.mod_self] at hsame; let t₀ : Fin n := ⟨0, by omega⟩; have hB := hadj_B t
      have hsub : (⟨t.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by ext; exact htn
      rw [hsub, hcol_end, ← hsame] at hB
      have hpair_eq : rowPair t₀ = rowPair t := Prod.ext hsame ((hadj_A t₀).symm.trans hB)
      refine isTrail_closed_getVert_one_ne_pred hw'.isTrail (by omega) ((hrowPair t₀).trans ?_)
      rw [hpair_eq, show w'.length - 1 = 2 * t.val + 1 by omega, hrowPair t]
    · let t' : Fin n := ⟨t.val + 1, htn⟩
      have hmod : (⟨(t.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = t' := by
        ext; exact Nat.mod_eq_of_lt htn
      rw [hmod] at hsame; have hpair_eq : rowPair t' = rowPair t :=
        Prod.ext hsame (by rw [← hadj_A t', hsame]; exact hadj_B t)
      refine isTrail_getVert_add_two_ne hw'.isTrail (m := 2 * t.val + 1) (by omega) ?_
      rw [show 2 * t.val + 1 + 2 = 2 * t'.val + 1 by simp [t']; omega,
        hrowPair t', hrowPair t, hpair_eq]
  let B : BlockCycle ρ κ n :=
    ⟨hn2, fun t ↦ (rowPair t).1, fun t ↦ (colPair ⟨t.val, by omega⟩).1, hcol_step, hrow_step⟩
  have htraj : ∀ k : ℕ, (hk : k ≤ n) →
      (colPair ⟨k, by omega⟩).2 = B.withinColIdx H (colPair ⟨0, by omega⟩).2 k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk; let tk : Fin n := ⟨k, hk_lt⟩
      have htk_eq : (⟨k % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = tk := by
        ext; exact Nat.mod_eq_of_lt hk_lt
      rw [BlockCycle.withinColIdx, htk_eq, ← ih (Nat.le_of_lt hk_lt), BlockCycle.stepPerm_apply]
      have hnext_col : B.colIdx (B.nextIdx tk) = (colPair ⟨k + 1, by omega⟩).1 := by
        change (colPair ⟨(tk.val + 1) % n, hmod_lt _⟩).1 = _; rw [hcol_mod_eq tk]
      rw [hnext_col]; exact Equiv.eq_symm_apply _ |>.mpr ((hadj_B tk).trans (hadj_A tk).symm)
  refine ⟨n, hn2, hlen_eq.symm.trans hn_len, B, (colPair ⟨0, by omega⟩).2, ?_⟩
  rw [← B.withinColIdx_self H, ← htraj n le_rfl, hcol_end]
/-- **Block-Cycle Acyclicity Theorem**: the Tanner graph of `expandPermArray H` is acyclic if and
only if every block cycle in `H` is open. -/
theorem isAcyclic_tannerGraph_expandPermArray_iff {ρ κ ι : Type*} [DecidableEq ι]
    (H : ρ → κ → Equiv.Perm ι) : (tannerGraph (expandPermArray H)).IsAcyclic ↔
      ∀ (n : ℕ) (B : BlockCycle ρ κ n), B.IsOpen H := by
  refine ⟨fun hacyc n B x hx ↦ ?_, fun hopen u w hw ↦ ?_⟩
  · obtain ⟨_, w, hw, _⟩ := B.exists_isCycle_le_of_compositePerm_eq H hx; exact hacyc w hw
  · obtain ⟨n, _, _, B, hx⟩ := exists_blockCycle_isClosed_of_isCycle_tannerGraph H hw
    exact (B.isOpen_iff_not_isClosed H).mp (hopen n B) hx
/-- **Block-Cycle Girth Theorem**: `(tannerGraph (expandPermArray H)).egirth` equals the infimum of
`2 * n` over all closed block cycles `B` of order `n`. -/
theorem egirth_tannerGraph_expandPermArray {ρ κ ι : Type*} [DecidableEq ι]
    (H : ρ → κ → Equiv.Perm ι) : (tannerGraph (expandPermArray H)).egirth =
      ⨅ (n : ℕ) (B : BlockCycle ρ κ n) (_ : B.IsClosed H), (2 * n : ℕ∞) := by
  refine le_antisymm (le_iInf fun n ↦ le_iInf fun B ↦ le_iInf fun hB ↦ hB.egirth_le) ?_
  rw [SimpleGraph.egirth]; refine le_iInf fun u ↦ le_iInf fun w ↦ le_iInf fun hw ↦ ?_
  obtain ⟨n, _, hlen, B, hB⟩ := exists_blockCycle_isClosed_of_isCycle_tannerGraph H hw
  exact iInf_le_of_le n <| iInf_le_of_le B <| iInf_le_of_le hB (by exact_mod_cast hlen.symm.le)
end CycleToBlockCycle

/-! ### 2. Two-Row (`J = 2`) Block Cycles, $2 \times 6$ TCBC, and Fossorier's Girth-12 Bound -/

namespace BlockCycle
section TwoRow
/-- Every block cycle in a 2-row (`Fin 2`) array visits an even number `n` of row-column pairs. -/
theorem even_of_fin_two {κ : Type*} {n : ℕ} (B : BlockCycle (Fin 2) κ n) : Even n := by
  have hn : 0 < n := by have := B.two_le; omega
  have hpar : ∀ k : ℕ, (hk : k < n) →
      (B.rowIdx ⟨k, hk⟩).val = ((B.rowIdx ⟨0, hn⟩).val + k) % 2 := by
    intro k hk; induction k with
    | zero => have := (B.rowIdx ⟨0, hn⟩).isLt; omega
    | succ k ih =>
      let tk : Fin n := ⟨k, by omega⟩
      have hne : (B.rowIdx (B.nextIdx tk)).val ≠ (B.rowIdx tk).val :=
        fun heq ↦ B.row_step_ne tk (Fin.ext heq)
      have hnext : B.nextIdx tk = ⟨k + 1, hk⟩ := by ext; exact Nat.mod_eq_of_lt hk
      rw [hnext] at hne; have h1 := (B.rowIdx ⟨k + 1, hk⟩).isLt
      have hih : (B.rowIdx tk).val = ((B.rowIdx ⟨0, hn⟩).val + k) % 2 := ih (by omega); omega
  let tlast : Fin n := ⟨n - 1, by omega⟩
  have hne : (B.rowIdx (B.nextIdx tlast)).val ≠ (B.rowIdx tlast).val :=
    fun heq ↦ B.row_step_ne tlast (Fin.ext heq)
  have hnext : B.nextIdx tlast = ⟨0, hn⟩ :=
    Fin.ext (by simp [tlast, nextIdx, show n - 1 + 1 = n by omega])
  rw [hnext, hpar (n - 1) (by omega)] at hne; have := (B.rowIdx ⟨0, hn⟩).isLt; rw [Nat.even_iff]
  omega
/-- Every block cycle in a 2-row (`Fin 2`) array has `B.cycleLength` divisible by `4`. -/
theorem four_dvd_cycleLength_of_fin_two {κ : Type*} {n : ℕ} (B : BlockCycle (Fin 2) κ n) :
    4 ∣ B.cycleLength := by
  rcases even_iff_exists_two_mul.mp B.even_of_fin_two with ⟨m, rfl⟩
  exact ⟨m, by simp; ring⟩
private lemma prod_ofFn_two_mul {M : Type*} [Monoid M] : ∀ (m : ℕ) (g : Fin (2 * m) → M),
    (List.ofFn g).prod =
      (List.ofFn fun s : Fin m ↦ g ⟨2 * s.val, by omega⟩ * g ⟨2 * s.val + 1, by omega⟩).prod
  | 0, _ => rfl
  | m + 1, g => by
    let g' : Fin (2 * m + 1 + 1) → M := fun i ↦ g ⟨i.val, by omega⟩
    have hg : List.ofFn g = List.ofFn g' := List.ext_getElem (by simp [Nat.mul_add]) fun _ _ _ ↦ rfl
    have htail : (List.ofFn fun i : Fin (2 * m) ↦ g' i.succ.succ) =
        List.ofFn fun i : Fin (2 * m) ↦ g ⟨i.val + 2, by omega⟩ :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [g', show i + 1 + 1 = i + 2 by omega]
    rw [hg, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, htail,
      prod_ofFn_two_mul m (fun i ↦ g ⟨i.val + 2, by omega⟩), List.ofFn_succ, List.prod_cons]
    refine congrArg₂ (· * ·) ?_ (congrArg List.prod (congrArg List.ofFn (funext fun s ↦ ?_)))
    · congr 1
    · congr 1

section OfTwoRowCols
variable {κ : Type*} {m : ℕ} (hm : 1 ≤ m) (cols : Fin (2 * m) → κ)
  (hcols : ∀ t : Fin (2 * m), cols ⟨(t.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ ≠ cols t)
/-- Compact constructor for a block cycle of length `4 * m` in a 2-row (`Fin 2`) array. -/
def ofTwoRowCols : BlockCycle (Fin 2) κ (2 * m) :=
  ⟨by omega, fun t ↦ ⟨t.val % 2, Nat.mod_lt _ (by omega)⟩, cols, hcols, fun t heq ↦ by
    have hval := congr_arg Fin.val heq; dsimp only at hval
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)] at hval; omega⟩
@[simp, grind =] theorem ofTwoRowCols_rowIdx (t : Fin (2 * m)) :
    (ofTwoRowCols hm cols hcols).rowIdx t = ⟨t.val % 2, Nat.mod_lt _ (by omega)⟩ := by rfl
@[simp, grind =] theorem ofTwoRowCols_colIdx : (ofTwoRowCols hm cols hcols).colIdx = cols := by rfl
/-- The cycle length of `ofTwoRowCols` equals `4 * m`. -/
@[grind =] theorem ofTwoRowCols_cycleLength :
    (ofTwoRowCols hm cols hcols).cycleLength = 4 * m := by simp; ring
/-- Compact paired (`⇒`) formula for the inverse composite permutation of `ofTwoRowCols`. -/
theorem inv_compositePerm_ofTwoRowCols {ι : Type*} (H : Fin 2 → κ → Equiv.Perm ι) :
    ((ofTwoRowCols hm cols hcols).compositePerm H)⁻¹ = (List.ofFn fun s : Fin m ↦
      (H 0 (cols ⟨2 * s.val, by omega⟩))⁻¹ * H 0 (cols ⟨2 * s.val + 1, by omega⟩) *
        ((H 1 (cols ⟨2 * s.val + 1, by omega⟩))⁻¹ *
          H 1 (cols ⟨(2 * s.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))).prod := by
  rw [inv_compositePerm, prod_ofFn_two_mul]; congr 1; refine congrArg List.ofFn (funext fun s ↦ ?_)
  have hr0 : (ofTwoRowCols hm cols hcols).rowIdx ⟨2 * s.val, by omega⟩ = 0 :=
    Fin.ext (by simp [ofTwoRowCols])
  have hr1 : (ofTwoRowCols hm cols hcols).rowIdx ⟨2 * s.val + 1, by omega⟩ = 1 :=
    Fin.ext (by simp [ofTwoRowCols, Nat.add_mod])
  have hn0 : (ofTwoRowCols hm cols hcols).nextIdx ⟨2 * s.val, by omega⟩ = ⟨2 * s.val + 1, by omega⟩
    := Fin.ext (by simp [nextIdx, Nat.mod_eq_of_lt (by omega : 2 * s.val + 1 < 2 * m)])
  have hn1 : (ofTwoRowCols hm cols hcols).nextIdx ⟨2 * s.val + 1, by omega⟩ =
      ⟨(2 * s.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext (by simp [nextIdx, Nat.add_assoc])
  rw [hr0, hr1, hn0, hn1]; rfl
/-- Compact paired (`⇒`) formula for the composite permutation of `ofTwoRowCols`. -/
theorem compositePerm_ofTwoRowCols {ι : Type*} (H : Fin 2 → κ → Equiv.Perm ι) :
    (ofTwoRowCols hm cols hcols).compositePerm H = ((List.ofFn fun s : Fin m ↦
      (H 1 (cols ⟨(2 * s.val + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))⁻¹ *
        H 1 (cols ⟨2 * s.val + 1, by omega⟩) *
        ((H 0 (cols ⟨2 * s.val + 1, by omega⟩))⁻¹ *
          H 0 (cols ⟨2 * s.val, by omega⟩))).reverse).prod := by
  apply inv_injective; rw [inv_compositePerm_ofTwoRowCols, List.prod_inv_reverse,
    ← List.map_reverse, List.reverse_reverse, List.map_ofFn]; simp [Function.comp_def, mul_assoc]
end OfTwoRowCols
end TwoRow
end BlockCycle

section Example2
/-- Concrete $2 \times 6$ affine permutation array over `ZMod 8` from the $J = 2, L = 6$ TCBC
construction. -/
def example2PermArray : Fin 2 → Fin 6 → Equiv.Perm (ZMod 8) :=
  let u₅ : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
  let f₀ := affinePerm u₅ 7; let f₁ := affinePerm u₅ 3
  let f₂ := circulantPerm 6; let g₀ := affinePerm u₅ 7
  let g₁ := affinePerm u₅ 5; let g₂ := affinePerm u₅ 7
  fun r ↦ if r.val = 0 then ![f₀, f₁, f₂, g₀, g₁, g₂] else ![f₂, f₀, f₁, g₂, g₀, g₁]
/-- Length-12 block cycle on columns `(0, 3, 1, 5, 2, 4)` of `Fin 6`. -/
def example2BlockCycle : BlockCycle (Fin 2) (Fin 6) 6 :=
  BlockCycle.ofTwoRowCols (m := 3) (by decide) ![0, 3, 1, 5, 2, 4] (by decide)
/-- `example2BlockCycle` has cycle length `12`. -/
theorem example2BlockCycle_cycleLength : example2BlockCycle.cycleLength = 12 := by simp
/-- `example2BlockCycle` is a totally closed block cycle in `example2PermArray`. -/
theorem isTotallyClosed_example2BlockCycle :
    example2BlockCycle.IsTotallyClosed example2PermArray := by
  rw [BlockCycle.isTotallyClosed_iff]
  simp only [example2PermArray, Fin.val_eq_zero_iff, Fin.isValue, circulantPerm_def,
    example2BlockCycle, BlockCycle.compositePerm_def, BlockCycle.stepPerm,
    BlockCycle.ofTwoRowCols_rowIdx, Nat.reduceMul, Fin.mk_eq_zero, BlockCycle.nextIdx,
    BlockCycle.ofTwoRowCols_colIdx, List.ofFn_succ, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte,
    zero_add, Nat.one_mod, Fin.mk_one, cons_val_one, cons_val_zero, cons_val, affinePerm_inv,
    Units.inv_mk, neg_mul, affinePerm_mul, add_neg_cancel, Fin.val_succ, cons_val_succ,
    Nat.mod_succ, one_ne_zero, Nat.reduceAdd, Nat.reduceMod, Fin.reduceFinMk, Nat.mod_self,
    mul_one, Fin.val_eq_zero, Fin.zero_eta, inv_one, Units.val_one, one_mul, cons_val_fin_one,
    List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, Units.val_mul, mul_zero, add_zero]
  rw [← affinePerm_one_zero (P := 8), affinePerm_eq_iff]; decide
/-- `example2BlockCycle` is closed in `example2PermArray`. -/
theorem isClosed_example2BlockCycle : example2BlockCycle.IsClosed example2PermArray :=
  isTotallyClosed_example2BlockCycle.isClosed
/-- `(tannerGraph (expandPermArray example2PermArray)).egirth ≤ 12`. -/
theorem egirth_tannerGraph_example2PermArray_le_twelve :
    (tannerGraph (expandPermArray example2PermArray)).egirth ≤ 12 :=
  isClosed_example2BlockCycle.egirth_le
end Example2

section Fossorier
/-- Fossorier's length-12 (`n = 6`) block cycle on `r₀ ≠ r₁` and pairwise distinct `c₀, c₁, c₂`. -/
def fossorierBlockCycle {ρ κ : Type*} {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀) : BlockCycle ρ κ 6 :=
  ⟨by decide, ![r₀, r₁, r₀, r₁, r₀, r₁], ![c₀, c₁, c₂, c₀, c₁, c₂],
    fun t ↦ by fin_cases t <;> simp [hc₀₁.symm, hc₁₂.symm, hc₂₀.symm],
    fun t ↦ by fin_cases t <;> simp [hr, hr.symm]⟩
@[simp, grind =] theorem fossorierBlockCycle_rowIdx {ρ κ : Type*} {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀) :
    (fossorierBlockCycle hr hc₀₁ hc₁₂ hc₂₀).rowIdx = ![r₀, r₁, r₀, r₁, r₀, r₁] := by rfl
@[simp, grind =] theorem fossorierBlockCycle_colIdx {ρ κ : Type*} {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀) :
    (fossorierBlockCycle hr hc₀₁ hc₁₂ hc₂₀).colIdx = ![c₀, c₁, c₂, c₀, c₁, c₂] := by rfl
/-- Fossorier's block cycle has cycle length `12`. -/
@[grind =] theorem fossorierBlockCycle_cycleLength {ρ κ : Type*} {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀) :
    (fossorierBlockCycle hr hc₀₁ hc₁₂ hc₂₀).cycleLength = 12 := by simp
private lemma group_fossorier_word_eq_one {G : Type*} [Group G] {a b c d e f : G}
    (hab : Commute a b) (hac : Commute a c) (hae : Commute a e) (haf : Commute a f)
    (hbc : Commute b c) (hbd : Commute b d) (hbf : Commute b f) (hcd : Commute c d)
    (hce : Commute c e) (hde : Commute d e) (hdf : Commute d f) (hef : Commute e f) :
    (a⁻¹ * b) * (e⁻¹ * f) * (c⁻¹ * a) * (d⁻¹ * e) * (b⁻¹ * c) * (f⁻¹ * d) = 1 := by
  have habef := hab.symm.mul_left (hae.inv_right.symm.mul_left haf.symm)
  have h1 : (a⁻¹ * b) * (e⁻¹ * f) * (c⁻¹ * a) = b * e⁻¹ * f * c⁻¹ := by
    calc (a⁻¹ * b) * (e⁻¹ * f) * (c⁻¹ * a)
        = a⁻¹ * ((b * (e⁻¹ * f)) * a) * c⁻¹ := by rw [hac.inv_right.symm.eq]; group
      _ = b * e⁻¹ * f * c⁻¹ := by rw [habef.eq]; group
  have hce' := hef.symm.mul_left (hce.inv_left.mul_left hde.inv_left)
  have h2 : (b * e⁻¹ * f * c⁻¹) * (d⁻¹ * e) = b * f * c⁻¹ * d⁻¹ := by
    calc (b * e⁻¹ * f * c⁻¹) * (d⁻¹ * e) = b * e⁻¹ * ((f * (c⁻¹ * d⁻¹)) * e) := by group
      _ = b * f * c⁻¹ * d⁻¹ := by rw [hce'.eq]; group
  have hcb := (hbf.symm.mul_left (hbc.inv_right.symm.mul_left hbd.inv_right.symm)).inv_right
  have h3 : (b * f * c⁻¹ * d⁻¹) * (b⁻¹ * c) = f * d⁻¹ := by
    calc (b * f * c⁻¹ * d⁻¹) * (b⁻¹ * c) = b * ((f * (c⁻¹ * d⁻¹)) * b⁻¹) * c := by group
      _ = f * c⁻¹ * (d⁻¹ * c) := by rw [hcb.eq]; group
      _ = f * d⁻¹ := by rw [hcd.inv_right.symm.eq]; group
  calc (a⁻¹ * b) * (e⁻¹ * f) * (c⁻¹ * a) * (d⁻¹ * e) * (b⁻¹ * c) * (f⁻¹ * d)
      = f * (d⁻¹ * f⁻¹) * d := by rw [h1, h2, h3]; group
    _ = 1 := by rw [hdf.inv_inv.eq]; group
/-- **Fossorier's Theorem (TCBC form)**: if the six permutations on a $2 \times 3$ subarray
pairwise commute, then `fossorierBlockCycle` is totally closed (`compositePerm = 1`). -/
theorem isTotallyClosed_fossorierBlockCycle {ρ κ ι : Type*} (H : ρ → κ → Equiv.Perm ι)
    {r₀ r₁ : ρ} (hr : r₀ ≠ r₁) {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀)
    (hcomm : ({H r₀ c₀, H r₀ c₁, H r₀ c₂, H r₁ c₀, H r₁ c₁, H r₁ c₂} : Set (Equiv.Perm ι)).Pairwise
      Commute) : (fossorierBlockCycle hr hc₀₁ hc₁₂ hc₂₀).IsTotallyClosed H := by
  let S : Set (Equiv.Perm ι) := {H r₀ c₀, H r₀ c₁, H r₀ c₂, H r₁ c₀, H r₁ c₁, H r₁ c₂}
  have hcP : ∀ {x y : Equiv.Perm ι}, x ∈ S → y ∈ S → Commute x y := fun {x y} hx hy ↦ by
    rcases eq_or_ne x y with rfl | hne
    · exact Commute.refl x
    · exact hcomm hx hy hne
  obtain ⟨m₀, m₁, m₂, m₃, m₄, m₅⟩ :
      H r₀ c₀ ∈ S ∧ H r₀ c₁ ∈ S ∧ H r₀ c₂ ∈ S ∧ H r₁ c₀ ∈ S ∧ H r₁ c₁ ∈ S ∧ H r₁ c₂ ∈ S := by
    simp [S]
  rw [BlockCycle.isTotallyClosed_iff, ← inv_eq_one, BlockCycle.inv_compositePerm]
  simp only [fossorierBlockCycle, BlockCycle.nextIdx, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one]
  change (H r₀ c₀)⁻¹ * H r₀ c₁ * ((H r₁ c₁)⁻¹ * H r₁ c₂ * ((H r₀ c₂)⁻¹ * H r₀ c₀ *
      ((H r₁ c₀)⁻¹ * H r₁ c₁ * ((H r₀ c₁)⁻¹ * H r₀ c₂ * ((H r₁ c₂)⁻¹ * H r₁ c₀))))) = 1
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact group_fossorier_word_eq_one (hcP m₀ m₁) (hcP m₀ m₂) (hcP m₀ m₄) (hcP m₀ m₅)
    (hcP m₁ m₂) (hcP m₁ m₃) (hcP m₁ m₅) (hcP m₂ m₃) (hcP m₂ m₄) (hcP m₃ m₄) (hcP m₃ m₅) (hcP m₄ m₅)
/-- Over `[Nonempty ι]`, Fossorier's length-12 block cycle is closed on any commuting $2 \times 3$
subarray. -/
theorem isClosed_fossorierBlockCycle {ρ κ ι : Type*} [Nonempty ι] (H : ρ → κ → Equiv.Perm ι)
    {r₀ r₁ : ρ} (hr : r₀ ≠ r₁) {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀)
    (hcomm : ({H r₀ c₀, H r₀ c₁, H r₀ c₂, H r₁ c₀, H r₁ c₁, H r₁ c₂} : Set (Equiv.Perm ι)).Pairwise
      Commute) : (fossorierBlockCycle hr hc₀₁ hc₁₂ hc₂₀).IsClosed H :=
  (isTotallyClosed_fossorierBlockCycle H hr hc₀₁ hc₁₂ hc₂₀ hcomm).isClosed
/-- **Fossorier's Girth Bound**: any permutation array over `[Nonempty ι]` containing a commuting
$2 \times 3$ subarray has Tanner extended girth at most `12`. -/
theorem egirth_tannerGraph_expandPermArray_le_twelve_of_commute {ρ κ ι : Type*} [DecidableEq ι]
    [Nonempty ι] (H : ρ → κ → Equiv.Perm ι) {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀)
    (hcomm : ({H r₀ c₀, H r₀ c₁, H r₀ c₂, H r₁ c₀, H r₁ c₁, H r₁ c₂} : Set (Equiv.Perm ι)).Pairwise
      Commute) : (tannerGraph (expandPermArray H)).egirth ≤ 12 :=
  (isClosed_fossorierBlockCycle H hr hc₀₁ hc₁₂ hc₂₀ hcomm).egirth_le
/-- Specialization of Fossorier's TCBC theorem to `circulantPermSubgroup P`. -/
theorem isTotallyClosed_fossorierBlockCycle_of_mem_circulantPermSubgroup {ρ κ : Type*} {P : ℕ}
    (H : ρ → κ → Equiv.Perm (ZMod P)) {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀)
    (hcirc : {H r₀ c₀, H r₀ c₁, H r₀ c₂, H r₁ c₀, H r₁ c₁, H r₁ c₂} ⊆
      (circulantPermSubgroup P : Set (Equiv.Perm (ZMod P)))) :
    (fossorierBlockCycle hr hc₀₁ hc₁₂ hc₂₀).IsTotallyClosed H :=
  isTotallyClosed_fossorierBlockCycle H hr hc₀₁ hc₁₂ hc₂₀ fun _ hx _ hy _ ↦
    commute_of_mem_circulantPermSubgroup (hcirc hx) (hcirc hy)
/-- **QC-LDPC Girth-12 Upper Bound**: any permutation array over `ZMod P` with a $2 \times 3$
subarray in `circulantPermSubgroup P` has Tanner extended girth at most `12`. -/
theorem egirth_tannerGraph_expandPermArray_le_twelve_of_mem_circulantPermSubgroup
    {ρ κ : Type*} {P : ℕ} (H : ρ → κ → Equiv.Perm (ZMod P)) {r₀ r₁ : ρ} (hr : r₀ ≠ r₁)
    {c₀ c₁ c₂ : κ} (hc₀₁ : c₀ ≠ c₁) (hc₁₂ : c₁ ≠ c₂) (hc₂₀ : c₂ ≠ c₀)
    (hcirc : {H r₀ c₀, H r₀ c₁, H r₀ c₂, H r₁ c₀, H r₁ c₁, H r₁ c₂} ⊆
      (circulantPermSubgroup P : Set (Equiv.Perm (ZMod P)))) :
    (tannerGraph (expandPermArray H)).egirth ≤ 12 :=
  (isTotallyClosed_fossorierBlockCycle_of_mem_circulantPermSubgroup
    H hr hc₀₁ hc₁₂ hc₂₀ hcirc).isClosed.egirth_le
end Fossorier

end Papers.arxiv_2506_15636

end
