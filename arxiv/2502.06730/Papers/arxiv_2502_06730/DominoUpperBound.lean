module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angikar Ghosal, Andreas Karrenbauer,
   "Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices",
   arXiv:2502.06730, https://arxiv.org/abs/2502.06730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06730.DominoSymmetry

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Verified Upper Bounds on `bp_f(D^{\otimes 3})`, `bp_f(D^{\otimes 5})`, and Theorem `thm:main`

Certifies exact rational symmetry-reduced fractional biclique partitions for the `3`-rd and `5`-th
Kronecker powers of the Domino matrix `D` via kernel-checked packed orbit histograms and the
symmetrization theorem of `DominoSymmetry.lean`, establishing:

- `bp_f(D^{\otimes 3}) ≤ 2059 / 149` (`main.tex:788, 800`), confirming the paper's continued-
  fraction conjecture `2059 / 149 = 13.8187919463...`;
- `bp_f(D^{\otimes 5}) ≤ 6142179470264484847 / 81676504073707584` (`main.tex:790`);
- `bp_f^\infty(D) ≤ 2.372713` (`main.tex:605`);
- **Theorem `thm:main`** (`main.tex:602-608`): `2 ≤ bp_f^\infty(D) ≤ 2.372713` together with the
  general rank chain `i(A) ≤ bc_f(A) ≤ bp_f^\infty(A) ≤ bp_f(A) ≤ bp(A)` and strictness witnesses
  on `\overline{I}_5` and `D`.

## Main results

- `Papers.arxiv_2502_06730.domino_kroneckerPow_three_le`: `bp_f(D^{\otimes 3}) ≤ 2059 / 149`.
- `Papers.arxiv_2502_06730.domino_kroneckerPow_five_le`: exact rational `k = 5` upper bound.
- `Papers.arxiv_2502_06730.domino_asympFracBicliquePartitionNum_le`: `bp_f^\infty(D) ≤ 2.372713`.
- `Papers.arxiv_2502_06730.main_theorem`: Theorem `thm:main` (`main.tex:602-608`).
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2502_06730

/-! ### 1. Computable Digit Helpers for `D^{\otimes k}` -/

section DigitHelpers

private def domEdgeDigit (a b : ℕ) : Bool :=
  !((a == 0 && b == 2) || (a == 2 && b == 0))

private def domTypeDigit (a b : ℕ) : ℕ :=
  if a == 1 && b == 1 then 0
  else if (a == 0 && b == 0) || (a == 2 && b == 2) then 1
  else if b == 1 then 2
  else 3

private def nodupNat : List ℕ → Bool
  | [] => true
  | a :: t => !(a ∈ t) && nodupNat t

private theorem nodupNat_eq_true_iff (l : List ℕ) : nodupNat l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupNat]
  | cons a t ih =>
    simp only [nodupNat, List.nodup_cons, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ih]

private theorem domEdgeDigit_iff (x y : ℕ) :
    domEdgeDigit (x % 3) (y % 3) = true ↔
      dominoMatrix ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩ = 1 := by
  have h : ∀ a b : Fin 3, domEdgeDigit a.1 b.1 = true ↔ dominoMatrix a b = 1 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [domEdgeDigit, dominoMatrix_apply]
  exact h ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩

private theorem domTypeDigit_eq (x y : ℕ) :
    domTypeDigit (x % 3) (y % 3) =
      (dominoCoordType ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩).1 := by
  have h : ∀ a b : Fin 3, domTypeDigit a.1 b.1 = (dominoCoordType a b).1 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [domTypeDigit, dominoCoordType_eq]
  exact h ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩

private def stepCounts (x y : ℕ) (c : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match domTypeDigit (x % 3) (y % 3) with
  | 0 => (c.1 + 1, c.2.1, c.2.2.1, c.2.2.2)
  | 1 => (c.1, c.2.1 + 1, c.2.2.1, c.2.2.2)
  | 2 => (c.1, c.2.1, c.2.2.1 + 1, c.2.2.2)
  | _ => (c.1, c.2.1, c.2.2.1, c.2.2.2 + 1)

private theorem stepCounts_spec (x y : ℕ) (c : ℕ × ℕ × ℕ × ℕ) :
    let d := domTypeDigit (x % 3) (y % 3)
    stepCounts x y c =
      (c.1 + (if d = 0 then 1 else 0),
       c.2.1 + (if d = 1 then 1 else 0),
       c.2.2.1 + (if d = 2 then 1 else 0),
       c.2.2.2 + (if d = 3 then 1 else 0)) := by
  have hd : domTypeDigit (x % 3) (y % 3) < 4 := by
    unfold domTypeDigit; split_ifs <;> decide
  dsimp only [stepCounts]
  generalize domTypeDigit (x % 3) (y % 3) = d at hd ⊢
  interval_cases d <;> simp

private def mkBicliqueFromCodes (k : ℕ) (rs cs : List ℕ)
    (hrs : rs ≠ []) (hcs : cs ≠ [])
    (hedges : ∀ x ∈ rs, ∀ y ∈ cs,
      kroneckerPow dominoMatrix k (vecOfNat k x) (vecOfNat k y) = 1) :
    Biclique (kroneckerPow dominoMatrix k) where
  rows := (rs.map (vecOfNat k)).toFinset
  cols := (cs.map (vecOfNat k)).toFinset
  rows_nonempty := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hrs
    exact ⟨vecOfNat k a, List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩
  cols_nonempty := by
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hcs
    exact ⟨vecOfNat k b, List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩
  all_ones := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact hedges x hx y hy

end DigitHelpers

/-! ### 2. Exact Certificate for `bp_f(D^{\otimes 3}) ≤ 2059 / 149` -/

section DominoCube

private def isEdge3 (x y : ℕ) : Bool :=
  domEdgeDigit (x % 3) (y % 3) &&
  domEdgeDigit ((x / 3) % 3) ((y / 3) % 3) &&
  domEdgeDigit ((x / 9) % 3) ((y / 9) % 3)

private theorem isEdge3_iff (x y : ℕ) :
    isEdge3 x y = true ↔ kroneckerPow dominoMatrix 3 (vecOfNat 3 x) (vecOfNat 3 y) = 1 := by
  rw [kroneckerPow_eq_one_iff dominoMatrix_isZeroOne 3]
  simp only [isEdge3, Bool.and_eq_true, domEdgeDigit_iff, Fin.forall_fin_succ,
    vecOfNat_apply, Fin.val_zero, Fin.val_succ, pow_zero, Nat.div_one]
  norm_num
  tauto

private def orbitTuple3 (x y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c := stepCounts (x / 9) (y / 9) (stepCounts (x / 3) (y / 3) (stepCounts x y (0, 0, 0, 0)))
  (c.1, c.2.1, min c.2.2.1 c.2.2.2, max c.2.2.1 c.2.2.2)

private theorem orbitTuple3_eq (x y : ℕ) :
    orbitTuple3 x y = dominoEdgeOrbit 3 (vecOfNat 3 x) (vecOfNat 3 y) := by
  rw [dominoEdgeOrbit_eq]
  have hcnt : ∀ (j : Fin 4),
      (Finset.univ.filter fun t : Fin 3 ↦
        dominoCoordType (vecOfNat 3 x t) (vecOfNat 3 y t) = j).card =
      (if domTypeDigit (x % 3) (y % 3) = j.1 then 1 else 0) +
      (if domTypeDigit ((x / 3) % 3) ((y / 3) % 3) = j.1 then 1 else 0) +
      (if domTypeDigit ((x / 9) % 3) ((y / 9) % 3) = j.1 then 1 else 0) := by
    intro j
    rw [Finset.card_filter, Fin.sum_univ_three]
    simp only [vecOfNat_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      Nat.div_one, show (3 : ℕ) ^ 2 = 9 by decide]
    have h0 := domTypeDigit_eq x y
    have h1 := domTypeDigit_eq (x / 3) (y / 3)
    have h2 := domTypeDigit_eq (x / 9) (y / 9)
    have heq : ∀ (a : Fin 4), (a = j) ↔ (a.1 = j.1) := fun a ↦ ⟨congrArg Fin.val, Fin.ext⟩
    simp only [heq, ← h0, ← h1, ← h2]
  simp only [orbitTuple3, stepCounts_spec, hcnt, zero_add]
  rfl

private def orbitIdx3 : ℕ × ℕ × ℕ × ℕ → ℕ
  | (0, 0, 0, 3) => 0
  | (0, 0, 1, 2) => 1
  | (0, 1, 0, 2) => 2
  | (0, 1, 1, 1) => 3
  | (0, 2, 0, 1) => 4
  | (0, 3, 0, 0) => 5
  | (1, 0, 0, 2) => 6
  | (1, 0, 1, 1) => 7
  | (1, 1, 0, 1) => 8
  | (1, 2, 0, 0) => 9
  | (2, 0, 0, 1) => 10
  | (2, 1, 0, 0) => 11
  | (3, 0, 0, 0) => 12
  | _ => 13

private def orbitSize3 : ℕ → ℕ
  | 0 => 16
  | 1 => 48
  | 2 => 48
  | 3 => 48
  | 4 => 48
  | 5 => 8
  | 6 => 24
  | 7 => 24
  | 8 => 48
  | 9 => 12
  | 10 => 12
  | 11 => 6
  | 12 => 1
  | _ => 0

private def orbitRep3 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 3)
  | 1 => (0, 0, 1, 2)
  | 2 => (0, 1, 0, 2)
  | 3 => (0, 1, 1, 1)
  | 4 => (0, 2, 0, 1)
  | 5 => (0, 3, 0, 0)
  | 6 => (1, 0, 0, 2)
  | 7 => (1, 0, 1, 1)
  | 8 => (1, 1, 0, 1)
  | 9 => (1, 2, 0, 0)
  | 10 => (2, 0, 0, 1)
  | 11 => (2, 1, 0, 0)
  | 12 => (3, 0, 0, 0)
  | _ => (0, 0, 0, 0)

private def idx3 (x y : ℕ) : ℕ := orbitIdx3 (orbitTuple3 x y)

private theorem orbitIdx3_spec_fin :
    ∀ (c0 c1 a b : Fin 4), c0.1 + c1.1 + a.1 + b.1 = 3 → a.1 ≤ b.1 →
      orbitIdx3 (c0.1, c1.1, a.1, b.1) < 13 ∧
      orbitRep3 (orbitIdx3 (c0.1, c1.1, a.1, b.1)) = (c0.1, c1.1, a.1, b.1) ∧
      orbitSize3 (orbitIdx3 (c0.1, c1.1, a.1, b.1)) =
        Nat.choose 3 c0.1 * Nat.choose (3 - c0.1) c1.1 * Nat.choose (3 - c0.1 - c1.1) a.1 *
          2 ^ (c1.1 + a.1 + b.1) * (if a.1 < b.1 then 2 else 1) := by
  decide

private theorem orbitIdx3_spec (c0 c1 a b : ℕ) (hsum : c0 + c1 + a + b = 3) (hab : a ≤ b) :
    orbitIdx3 (c0, c1, a, b) < 13 ∧
      orbitRep3 (orbitIdx3 (c0, c1, a, b)) = (c0, c1, a, b) ∧
      orbitSize3 (orbitIdx3 (c0, c1, a, b)) = dominoOrbitSize 3 c0 c1 a b := by
  rw [dominoOrbitSize_eq]
  exact orbitIdx3_spec_fin ⟨c0, by omega⟩ ⟨c1, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hsum hab

private theorem orbitIdx3_eq_iff (c0 c1 a b c0' c1' a' b' : ℕ)
    (h1 : c0 + c1 + a + b = 3) (hab1 : a ≤ b)
    (h2 : c0' + c1' + a' + b' = 3) (hab2 : a' ≤ b') :
    orbitIdx3 (c0, c1, a, b) = orbitIdx3 (c0', c1', a', b') ↔
      (c0, c1, a, b) = (c0', c1', a', b') := by
  constructor
  · intro heq
    have hrep1 := (orbitIdx3_spec c0 c1 a b h1 hab1).2.1
    have hrep2 := (orbitIdx3_spec c0' c1' a' b' h2 hab2).2.1
    rw [← hrep1, ← hrep2, heq]
  · intro h; exact congrArg orbitIdx3 h

private structure CertEntry3 where
  rs : List ℕ
  cs : List ℕ
  weight : ℕ
  pack : ℕ

private def checkEntry3 (e : CertEntry3) : Bool :=
  !e.rs.isEmpty && !e.cs.isEmpty &&
  nodupNat e.rs && nodupNat e.cs &&
  e.rs.all (· < 27) && e.cs.all (· < 27) &&
  e.rs.length * e.cs.length < 64 &&
  e.rs.all (fun x ↦ e.cs.all (fun y ↦ isEdge3 x y)) &&
  ((e.rs.map fun x ↦ (e.cs.map fun y ↦ 64 ^ idx3 x y).sum).sum == e.pack)

private def cert3 : List CertEntry3 :=
  [
    ⟨[0, 1, 4, 9, 10], [0, 3, 4, 9, 12], 297, 73806129788535718144⟩,
    ⟨[1, 3, 4, 9, 10, 12, 13], [0], 82, 50343937⟩,
    ⟨[0, 3, 4, 9, 12, 13], [0, 1, 4, 9, 10, 13], 45, 4800784298951486226690⟩,
    ⟨[9, 10, 12, 13], [0, 4, 18, 22], 45, 2305860601433309314⟩,
    ⟨[9, 10, 12, 13], [0, 1, 3, 18, 19, 21], 330, 1126174819369218⟩,
    ⟨[9, 12, 13], [0, 1, 4, 18, 19, 22], 153, 2305851942779756802⟩,
    ⟨[9, 10, 12, 13], [0, 1, 3, 4, 18, 19, 21, 22], 243, 2306986776219107714⟩,
    ⟨[13], [0, 2, 6, 8, 13, 18, 20, 24, 26], 14, 4722366482869645213704⟩,
    ⟨[0, 9, 10, 12, 13], [0, 1, 3, 4, 13], 90, 4725825819336795238594⟩,
    ⟨[0, 1, 3, 9], [0, 1, 3, 4, 9, 10, 12], 286, 55732046564700352⟩,
    ⟨[0, 9, 10, 12], [0, 1, 3, 4, 10, 12, 13], 228, 149880939160827089089⟩,
    ⟨[0, 1, 3], [0, 1, 3, 9, 10, 12, 13], 150, 36591885570023553⟩,
    ⟨[0, 1, 3, 4, 9], [0, 1, 3, 4, 9], 96, 73842145391449481344⟩ ]

private theorem cert3_all_valid : cert3.all checkEntry3 = true := by decide

private theorem cert3_orbits_match :
    (List.range 13).all (fun j ↦
      (cert3.map fun e ↦ e.weight * (e.pack / 64 ^ j % 64)).sum == 149 * orbitSize3 j) = true := by
  decide

private theorem cert3_weight_sum : (cert3.map CertEntry3.weight).sum = 2059 := by decide

/-- **Exact rational upper bound for `D^{\otimes 3}`** (`main.tex:788, 800`):
`bp_f(D^{\otimes 3}) ≤ 2059 / 149 = 13.8187919463...`. -/
theorem domino_kroneckerPow_three_le :
    fracBicliquePartitionNum (kroneckerPow dominoMatrix 3) ≤ 2059 / 149 := by
  have hvalid : ∀ e ∈ cert3,
      e.rs ≠ [] ∧ e.cs ≠ [] ∧ e.rs.Nodup ∧ e.cs.Nodup ∧
      (∀ x ∈ e.rs, x < 3 ^ 3) ∧ (∀ y ∈ e.cs, y < 3 ^ 3) ∧
      e.rs.length * e.cs.length < 64 ∧
      (∀ x ∈ e.rs, ∀ y ∈ e.cs,
        kroneckerPow dominoMatrix 3 (vecOfNat 3 x) (vecOfNat 3 y) = 1) ∧
      pairPackSum 64 idx3 e.rs e.cs = e.pack := by
    intro e he
    have h := List.all_eq_true.mp cert3_all_valid e he
    simp only [checkEntry3, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      nodupNat_eq_true_iff, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨h1, h2, h3, h4, fun x hx ↦ h5 x hx, fun y hy ↦ h6 y hy, h7,
      fun x hx y hy ↦ (isEdge3_iff x y).mp (h8 x hx y hy), ?_⟩
    rw [pairPackSum_eq]
    exact h9
  let toPair : (e : CertEntry3) → e ∈ cert3 →
      Biclique (kroneckerPow dominoMatrix 3) × ℕ := fun e he ↦
    let hv := hvalid e he
    (mkBicliqueFromCodes 3 e.rs e.cs hv.1 hv.2.1 hv.2.2.2.2.2.2.2.1, e.weight)
  let L : List (Biclique (kroneckerPow dominoMatrix 3) × ℕ) :=
    cert3.attach.map fun e ↦ toPair e.1 e.2
  have hL_wt : (L.map Prod.snd).sum = 2059 := by
    have hmap : L.map Prod.snd = cert3.map CertEntry3.weight := by
      refine List.ext_getElem (by simp [L]) fun i hi _ ↦ ?_
      simp [L, toPair]
    rw [hmap, cert3_weight_sum]
  have hcert : ∀ c0 c1 a b : ℕ, c0 + c1 + a + b = 3 → a ≤ b →
      (L.map fun p ↦ p.2 *
        (p.1.rows.sum fun u ↦ (p.1.cols.filter fun v ↦
          dominoEdgeOrbit 3 u v = (c0, c1, a, b)).card)).sum =
      149 * dominoOrbitSize 3 c0 c1 a b := by
    intro c0 c1 a b hsum hab
    obtain ⟨hj, _, hsz⟩ := orbitIdx3_spec c0 c1 a b hsum hab
    set j := orbitIdx3 (c0, c1, a, b)
    have hmatch_j := List.all_eq_true.mp cert3_orbits_match j (List.mem_range.mpr hj)
    simp only [beq_iff_eq] at hmatch_j
    rw [← hsz, ← hmatch_j]
    apply congrArg List.sum
    refine List.ext_getElem (by simp only [L, List.length_map, List.length_attach]) fun i hi _ ↦ ?_
    simp only [L, List.getElem_map]
    set x := cert3.attach[i]'(by simpa only [L, List.length_map] using hi)
    have hx : x.1 = cert3[i]'(by simpa only [L, List.length_map, List.length_attach] using hi) := by
      simp [x]
    rw [← hx]
    dsimp only [toPair]
    apply congrArg (x.1.weight * ·)
    have hv := hvalid x.1 x.2
    have hpack := hv.2.2.2.2.2.2.2.2
    refine (biclique_orbit_card_eq_pairPackSum_div_mod 3 64 13 (by decide) x.1.rs x.1.cs
      hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 _ rfl rfl idx3
      (fun u _ v _ ↦ by
        have hvo := dominoEdgeOrbit_valid (vecOfNat 3 u) (vecOfNat 3 v)
        rw [← orbitTuple3_eq] at hvo
        dsimp only [idx3]
        exact (orbitIdx3_spec _ _ _ _ hvo.1 hvo.2).1)
      (c0, c1, a, b) j hj
      (fun u _ v _ ↦ by
        have hvo := dominoEdgeOrbit_valid (vecOfNat 3 u) (vecOfNat 3 v)
        rw [← orbitTuple3_eq] at hvo ⊢
        dsimp only [idx3, j]
        exact orbitIdx3_eq_iff _ _ _ _ c0 c1 a b hvo.1 hvo.2 hsum hab)).trans ?_
    exact congrArg (fun p ↦ p / 64 ^ j % 64) hpack
  have hbound := fracBicliquePartitionNum_kroneckerPow_domino_le_of_orbit_cert 3 149 (by decide)
    L hcert
  rw [hL_wt] at hbound
  norm_num at hbound ⊢
  exact hbound

end DominoCube

/-! ### 3. Exact Certificate for `bp_f(D^{\otimes 5})` and `bp_f^\infty(D) ≤ 2.372713` -/

section DominoFifthPower

private def isEdge5 (x y : ℕ) : Bool :=
  domEdgeDigit (x % 3) (y % 3) &&
  domEdgeDigit ((x / 3) % 3) ((y / 3) % 3) &&
  domEdgeDigit ((x / 9) % 3) ((y / 9) % 3) &&
  domEdgeDigit ((x / 27) % 3) ((y / 27) % 3) &&
  domEdgeDigit ((x / 81) % 3) ((y / 81) % 3)

private theorem isEdge5_iff (x y : ℕ) :
    isEdge5 x y = true ↔ kroneckerPow dominoMatrix 5 (vecOfNat 5 x) (vecOfNat 5 y) = 1 := by
  rw [kroneckerPow_eq_one_iff dominoMatrix_isZeroOne 5]
  simp only [isEdge5, Bool.and_eq_true, domEdgeDigit_iff, Fin.forall_fin_succ,
    vecOfNat_apply, Fin.val_zero, Fin.val_succ, pow_zero, Nat.div_one]
  norm_num
  tauto

private def orbitTuple5 (x y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c0 := stepCounts x y (0, 0, 0, 0)
  let c1 := stepCounts (x / 3) (y / 3) c0
  let c2 := stepCounts (x / 9) (y / 9) c1
  let c3 := stepCounts (x / 27) (y / 27) c2
  let c4 := stepCounts (x / 81) (y / 81) c3
  (c4.1, c4.2.1, min c4.2.2.1 c4.2.2.2, max c4.2.2.1 c4.2.2.2)

private theorem orbitTuple5_eq (x y : ℕ) :
    orbitTuple5 x y = dominoEdgeOrbit 5 (vecOfNat 5 x) (vecOfNat 5 y) := by
  rw [dominoEdgeOrbit_eq]
  have hcnt : ∀ (j : Fin 4),
      (Finset.univ.filter fun t : Fin 5 ↦
        dominoCoordType (vecOfNat 5 x t) (vecOfNat 5 y t) = j).card =
      (if domTypeDigit (x % 3) (y % 3) = j.1 then 1 else 0) +
      (if domTypeDigit ((x / 3) % 3) ((y / 3) % 3) = j.1 then 1 else 0) +
      (if domTypeDigit ((x / 9) % 3) ((y / 9) % 3) = j.1 then 1 else 0) +
      (if domTypeDigit ((x / 27) % 3) ((y / 27) % 3) = j.1 then 1 else 0) +
      (if domTypeDigit ((x / 81) % 3) ((y / 81) % 3) = j.1 then 1 else 0) := by
    intro j
    rw [Finset.card_filter, Fin.sum_univ_five]
    simp only [vecOfNat_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      Nat.div_one, show (3 : ℕ) ^ 2 = 9 by decide,
      show (3 : ℕ) ^ (3 : Fin 5).1 = 27 by decide,
      show (3 : ℕ) ^ (4 : Fin 5).1 = 81 by decide]
    have h0 := domTypeDigit_eq x y
    have h1 := domTypeDigit_eq (x / 3) (y / 3)
    have h2 := domTypeDigit_eq (x / 9) (y / 9)
    have h3 := domTypeDigit_eq (x / 27) (y / 27)
    have h4 := domTypeDigit_eq (x / 81) (y / 81)
    have heq : ∀ (a : Fin 4), (a = j) ↔ (a.1 = j.1) := fun a ↦ ⟨congrArg Fin.val, Fin.ext⟩
    simp only [heq, ← h0, ← h1, ← h2, ← h3, ← h4]
  simp only [orbitTuple5, stepCounts_spec, hcnt, zero_add]
  rfl

private def orbitIdx5 : ℕ × ℕ × ℕ × ℕ → ℕ
  | (0, 0, 0, 5) => 0
  | (0, 0, 1, 4) => 1
  | (0, 0, 2, 3) => 2
  | (0, 1, 0, 4) => 3
  | (0, 1, 1, 3) => 4
  | (0, 1, 2, 2) => 5
  | (0, 2, 0, 3) => 6
  | (0, 2, 1, 2) => 7
  | (0, 3, 0, 2) => 8
  | (0, 3, 1, 1) => 9
  | (0, 4, 0, 1) => 10
  | (0, 5, 0, 0) => 11
  | (1, 0, 0, 4) => 12
  | (1, 0, 1, 3) => 13
  | (1, 0, 2, 2) => 14
  | (1, 1, 0, 3) => 15
  | (1, 1, 1, 2) => 16
  | (1, 2, 0, 2) => 17
  | (1, 2, 1, 1) => 18
  | (1, 3, 0, 1) => 19
  | (1, 4, 0, 0) => 20
  | (2, 0, 0, 3) => 21
  | (2, 0, 1, 2) => 22
  | (2, 1, 0, 2) => 23
  | (2, 1, 1, 1) => 24
  | (2, 2, 0, 1) => 25
  | (2, 3, 0, 0) => 26
  | (3, 0, 0, 2) => 27
  | (3, 0, 1, 1) => 28
  | (3, 1, 0, 1) => 29
  | (3, 2, 0, 0) => 30
  | (4, 0, 0, 1) => 31
  | (4, 1, 0, 0) => 32
  | (5, 0, 0, 0) => 33
  | _ => 34

private def orbitSize5 : ℕ → ℕ
  | 0 => 64
  | 1 => 320
  | 2 => 640
  | 3 => 320
  | 4 => 1280
  | 5 => 960
  | 6 => 640
  | 7 => 1920
  | 8 => 640
  | 9 => 640
  | 10 => 320
  | 11 => 32
  | 12 => 160
  | 13 => 640
  | 14 => 480
  | 15 => 640
  | 16 => 1920
  | 17 => 960
  | 18 => 960
  | 19 => 640
  | 20 => 80
  | 21 => 160
  | 22 => 480
  | 23 => 480
  | 24 => 480
  | 25 => 480
  | 26 => 80
  | 27 => 80
  | 28 => 80
  | 29 => 160
  | 30 => 40
  | 31 => 20
  | 32 => 10
  | 33 => 1
  | _ => 0

private def orbitRep5 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 5)
  | 1 => (0, 0, 1, 4)
  | 2 => (0, 0, 2, 3)
  | 3 => (0, 1, 0, 4)
  | 4 => (0, 1, 1, 3)
  | 5 => (0, 1, 2, 2)
  | 6 => (0, 2, 0, 3)
  | 7 => (0, 2, 1, 2)
  | 8 => (0, 3, 0, 2)
  | 9 => (0, 3, 1, 1)
  | 10 => (0, 4, 0, 1)
  | 11 => (0, 5, 0, 0)
  | 12 => (1, 0, 0, 4)
  | 13 => (1, 0, 1, 3)
  | 14 => (1, 0, 2, 2)
  | 15 => (1, 1, 0, 3)
  | 16 => (1, 1, 1, 2)
  | 17 => (1, 2, 0, 2)
  | 18 => (1, 2, 1, 1)
  | 19 => (1, 3, 0, 1)
  | 20 => (1, 4, 0, 0)
  | 21 => (2, 0, 0, 3)
  | 22 => (2, 0, 1, 2)
  | 23 => (2, 1, 0, 2)
  | 24 => (2, 1, 1, 1)
  | 25 => (2, 2, 0, 1)
  | 26 => (2, 3, 0, 0)
  | 27 => (3, 0, 0, 2)
  | 28 => (3, 0, 1, 1)
  | 29 => (3, 1, 0, 1)
  | 30 => (3, 2, 0, 0)
  | 31 => (4, 0, 0, 1)
  | 32 => (4, 1, 0, 0)
  | 33 => (5, 0, 0, 0)
  | _ => (0, 0, 0, 0)

private def idx5Lo (x y : ℕ) : ℕ :=
  let i := orbitIdx5 (orbitTuple5 x y)
  if i < 17 then i else 17

private def idx5Hi (x y : ℕ) : ℕ :=
  let i := orbitIdx5 (orbitTuple5 x y)
  if 17 ≤ i then i - 17 else 17

private theorem orbitIdx5_spec_fin :
    ∀ (c0 c1 a b : Fin 6), c0.1 + c1.1 + a.1 + b.1 = 5 → a.1 ≤ b.1 →
      orbitIdx5 (c0.1, c1.1, a.1, b.1) < 34 ∧
      orbitRep5 (orbitIdx5 (c0.1, c1.1, a.1, b.1)) = (c0.1, c1.1, a.1, b.1) ∧
      orbitSize5 (orbitIdx5 (c0.1, c1.1, a.1, b.1)) =
        Nat.choose 5 c0.1 * Nat.choose (5 - c0.1) c1.1 * Nat.choose (5 - c0.1 - c1.1) a.1 *
          2 ^ (c1.1 + a.1 + b.1) * (if a.1 < b.1 then 2 else 1) := by
  decide

private theorem orbitIdx5_spec (c0 c1 a b : ℕ) (hsum : c0 + c1 + a + b = 5) (hab : a ≤ b) :
    orbitIdx5 (c0, c1, a, b) < 34 ∧
      orbitRep5 (orbitIdx5 (c0, c1, a, b)) = (c0, c1, a, b) ∧
      orbitSize5 (orbitIdx5 (c0, c1, a, b)) = dominoOrbitSize 5 c0 c1 a b := by
  rw [dominoOrbitSize_eq]
  exact orbitIdx5_spec_fin ⟨c0, by omega⟩ ⟨c1, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hsum hab

private theorem orbitIdx5_eq_iff (c0 c1 a b c0' c1' a' b' : ℕ)
    (h1 : c0 + c1 + a + b = 5) (hab1 : a ≤ b)
    (h2 : c0' + c1' + a' + b' = 5) (hab2 : a' ≤ b') :
    orbitIdx5 (c0, c1, a, b) = orbitIdx5 (c0', c1', a', b') ↔
      (c0, c1, a, b) = (c0', c1', a', b') := by
  constructor
  · intro heq
    have hrep1 := (orbitIdx5_spec c0 c1 a b h1 hab1).2.1
    have hrep2 := (orbitIdx5_spec c0' c1' a' b' h2 hab2).2.1
    rw [← hrep1, ← hrep2, heq]
  · intro h; exact congrArg orbitIdx5 h

private structure CertEntry5 where
  rs : List ℕ
  cs : List ℕ
  weight : ℕ
  packLo : ℕ
  packHi : ℕ

private def checkEntry5 (e : CertEntry5) : Bool :=
  !e.rs.isEmpty && !e.cs.isEmpty &&
  nodupNat e.rs && nodupNat e.cs &&
  e.rs.all (· < 243) && e.cs.all (· < 243) &&
  e.rs.length * e.cs.length < 512 &&
  e.rs.all (fun x ↦ e.cs.all (fun y ↦ isEdge5 x y)) &&
  ((e.rs.map fun x ↦ (e.cs.map fun y ↦ 512 ^ idx5Lo x y).sum).sum == e.packLo) &&
  ((e.rs.map fun x ↦ (e.cs.map fun y ↦ 512 ^ idx5Hi x y).sum).sum == e.packHi)

private def c5_0 : CertEntry5 where
  rs :=
    [120, 121]
  cs :=
    [0, 1, 6, 7, 18, 19, 24, 25, 54, 55, 60, 61, 72, 73, 78, 79, 162, 163, 168, 169, 180, 181,
     186, 187, 216, 217, 222, 223, 234, 235, 240, 241]
  weight := 4018134028942039
  packLo := 5192296858534827628530498476711952
  packHi := 730750818665451459101842416358141509827966271488

private def c5_1 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 94, 108, 109, 112, 117, 118]
  cs :=
    [0, 3, 4, 9, 12, 27, 30, 36, 162, 165, 166, 171, 174, 189, 192, 198]
  weight := 174393270801444240
  packLo := 525673688495805588248873858851136206086623726592
  packHi := 1667025305080561141076078031206656394758725312522

private def c5_2 : CertEntry5 where
  rs :=
    [0, 1, 3, 4, 12, 13, 30, 31, 39, 81, 84, 93, 111]
  cs :=
    [0, 1, 9, 10, 12, 27, 28, 30, 36, 37, 39, 40, 81, 90, 108, 117, 118, 120]
  weight := 307384807192478016
  packLo := 1005407058208691697554028523944541180409614435840
  packHi := 1667025305080729241686877974547868853355017674765

private def c5_3 : CertEntry5 where
  rs :=
    [0, 3, 9, 12, 36, 39, 81, 82, 84, 90, 91, 93, 117, 118, 120]
  cs :=
    [0, 1, 3, 4, 27, 28, 30, 31, 36, 37, 39, 40, 82, 109, 112, 118]
  weight := 242295989332233312
  packLo := 1005318029708844288267728542794524231982171294208
  packHi := 1735533237886758285026925501333796978800325564426

private def c5_4 : CertEntry5 where
  rs :=
    [0, 3, 4, 9, 12, 13, 81, 84, 85, 90, 93, 94, 108, 111, 117, 120, 121]
  cs :=
    [0, 1, 4, 10, 13, 27, 28, 31, 36, 37, 40, 108, 109, 112, 117, 118]
  weight := 49728193697030016
  packLo := 1279438702917345945619515064208761612602222053889
  packHi := 1826877046919174680864724461385142031334512269323

private def c5_5 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 93, 108, 109, 111, 117]
  cs :=
    [0, 1, 3, 4, 9, 10, 12, 27, 28, 30, 36, 40, 162, 163, 165, 166, 171, 172, 174, 189, 190,
     192, 198, 202]
  weight := 30183811460753820
  packLo := 914508959102673021786376911800542685454366934016
  packHi := 2100908603663172944917797003698055057403612770328

private def c5_6 : CertEntry5 where
  rs :=
    [117, 118, 120, 121]
  cs :=
    [0, 1, 3, 4, 18, 19, 21, 22, 54, 55, 57, 58, 72, 73, 75, 76, 117, 121, 162, 163, 165, 166,
     180, 181, 183, 184, 216, 217, 219, 220, 234, 235, 237, 238]
  weight := 81676504073707584
  packLo := 182688401567313967145862143654311658624915611656
  packHi := 1370180085913228002438621609537612586298957103104

private def c5_7 : CertEntry5 where
  rs :=
    [0, 3, 9, 12, 27, 30, 36, 81, 84, 90, 108]
  cs :=
    [0, 1, 3, 4, 9, 10, 13, 27, 28, 31, 37, 81, 82, 85, 91, 109]
  weight := 192369347134975008
  packLo := 571434294967148688023716738612726905815529160704
  packHi := 1438665674247607560106752285539289994692220950540

private def c5_8 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120]
  cs :=
    [0, 1, 3, 4, 9, 10, 12, 27, 28, 30, 36, 162, 163, 165, 166, 171, 172, 174, 189, 190, 192,
     198]
  weight := 168108878063011816
  packLo := 1051525782952534807482501956100295863060690636800
  packHi := 2717479606912147613534976542500668879672721813528

private def c5_9 : CertEntry5 where
  rs :=
    [0, 1, 4, 9, 10, 13, 36, 37, 40, 81, 82, 90, 91, 94, 118, 121]
  cs :=
    [0, 3, 4, 27, 30, 31, 36, 39, 40, 81, 84, 108, 111, 112, 120]
  weight := 426912344674648608
  packLo := 1016646895212342027177486421301725046625330007041
  packHi := 1724115256600155580537772331372042283672882124806

private def c5_10 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 91, 93, 94, 108, 109, 111, 112, 121]
  cs :=
    [0, 9, 10, 12, 13, 27, 36, 37, 39, 162, 171, 172, 174, 175, 189, 198, 199, 201]
  weight := 569610587673698136
  packLo := 708628655015540938222171260479863804516587538434
  packHi := 1758369157413743222508343290469609405829603658760

private def c5_11 : CertEntry5 where
  rs :=
    [0, 1, 3, 4, 9, 10, 12, 27, 28, 30, 81, 90, 108]
  cs :=
    [0, 1, 3, 4, 9, 10, 12, 27, 28, 30, 81, 90, 108]
  weight := 308774307884834256
  packLo := 753586781748746817845028115909599469347308306432
  packHi := 1176052098789710941992044563787858597188507546624

private def c5_12 : CertEntry5 where
  rs :=
    [0, 1, 3, 4, 9, 12, 13, 27, 36, 81, 82, 108, 117]
  cs :=
    [0, 1, 3, 4, 9, 12, 13, 27, 36, 81, 82, 108, 117]
  weight := 113504952648955440
  packLo := 708093261713885530096764463365009566707716456448
  packHi := 1221724024956633965184851145854121797758286304268

private def c5_13 : CertEntry5 where
  rs :=
    [81, 82, 84, 90, 91, 93, 108, 109, 111]
  cs :=
    [0, 1, 3, 9, 10, 12, 13, 27, 28, 30, 31, 37, 39, 40, 162, 163, 165, 171, 172, 174, 175,
     189, 190, 192, 193, 199, 201, 202]
  weight := 412264399865224092
  packLo := 822986702169032812097268177826126412344463459328
  packHi := 2055236677496582228723931833933779093412972077072

private def c5_14 : CertEntry5 where
  rs :=
    [108, 109, 111, 112, 117, 118, 120, 121]
  cs :=
    [0, 1, 3, 4, 9, 10, 12, 13, 54, 55, 57, 58, 63, 64, 66, 67, 108, 162, 163, 165, 166, 171,
     172, 174, 175, 216, 217, 219, 220, 225, 226, 228, 229]
  weight := 122153003628490992
  packLo := 685615156755895337959147940191014890446499354628
  packHi := 2329268234496126525892076894317726900626984534028

private def c5_15 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 91, 94, 108, 109, 111, 112, 117, 118, 120, 121]
  cs :=
    [0, 3, 9, 10, 12, 13, 36, 39, 162, 165, 171, 172, 174, 175, 198, 201]
  weight := 207222744308516784
  packLo := 754211726310863506041410849597832361526929393666
  packHi := 1804041083580334587736839878211680009291785833480

private def c5_16 : CertEntry5 where
  rs :=
    [0, 1, 4, 27, 28, 31, 81, 82, 85, 90, 91, 94, 108, 109, 112, 117, 118]
  cs :=
    [0, 3, 4, 9, 12, 13, 27, 30, 31, 36, 39, 40, 90, 93, 94, 117, 120]
  weight := 147556706730193920
  packLo := 1325110803308840183296955196363950802524558593024
  packHi := 1975310850261526349482773894807618536050253633550

private def c5_17 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121]
  cs :=
    [0, 1, 3, 9, 27, 162, 163, 165, 171, 189]
  weight := 303106796470531960
  packLo := 365376454680159506824805495971872611444818186242
  packHi := 1461501637330902918203684832716283019655934640152

private def c5_18 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 91, 93, 94, 108, 109, 111, 112, 120, 121]
  cs :=
    [0, 9, 10, 12, 27, 36, 39, 162, 171, 172, 174, 189, 198, 201]
  weight := 28002722708944344
  packLo := 525762717761788081678671734201735678143911430146
  packHi := 1552845489664084999630998350619578711210149284872

private def c5_19 : CertEntry5 where
  rs :=
    [0, 1, 3, 27, 28, 30, 31, 36, 37, 39, 81, 82, 108, 109, 111]
  cs :=
    [0, 1, 3, 9, 10, 12, 13, 36, 37, 39, 81, 82, 90, 91, 93]
  weight := 328475233791384720
  packLo := 857062240320634826521607183294665814214940033024
  packHi := 1712697231247484164268894275354467239117034887700

private def c5_20 : CertEntry5 where
  rs :=
    [121]
  cs :=
    [0, 2, 6, 8, 18, 20, 24, 26, 40, 54, 56, 60, 62, 72, 74, 78, 80, 94, 112, 118, 120, 122,
     124, 130, 148, 162, 164, 168, 170, 180, 182, 186, 188, 202, 216, 218, 222, 224, 234, 236,
     240, 242]
  weight := 3969240127828344
  packLo := 114179815416476790484662877555959610910619729952
  packHi := 365375410183431646853267366837507273493403664384

private def c5_21 : CertEntry5 where
  rs :=
    [117, 118, 120, 121]
  cs :=
    [0, 1, 3, 4, 18, 19, 21, 22, 54, 55, 57, 58, 72, 73, 75, 76, 117, 162, 163, 165, 166, 180,
     181, 183, 184, 216, 217, 219, 220, 234, 235, 237, 238]
  weight := 49654295098569840
  packLo := 137016475400723250951996992631927814260667719688
  packHi := 1370157784997888288353772902048367253946667892736

private def c5_22 : CertEntry5 where
  rs :=
    [0, 3, 9, 10, 12, 13, 27, 36, 90, 117]
  cs :=
    [0, 1, 3, 4, 10, 13, 27, 28, 81, 82, 84, 85, 90, 91, 94, 108, 109, 112, 117, 118]
  weight := 110625176041510320
  packLo := 788287002955797550648036770842018718114001192448
  packHi := 1495755581956178911385142124768695423495616077835

private def c5_23 : CertEntry5 where
  rs :=
    [0, 1, 3, 4, 9, 10, 12, 13, 30, 31, 39, 40, 82, 85, 91, 94]
  cs :=
    [0, 9, 27, 30, 36, 39, 81, 82, 90, 91, 108, 109, 111, 112, 117, 118, 120]
  weight := 71232115324614240
  packLo := 1199512919238097475004633155460269776225010452992
  packHi := 1906802917455496659007094927880355901680161658894

private def c5_24 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 93, 108, 109, 111, 117, 120]
  cs :=
    [0, 1, 3, 4, 9, 10, 12, 27, 28, 30, 36, 39, 162, 163, 165, 166, 171, 172, 174, 189, 190,
     192, 198, 201]
  weight := 33115460890365552
  packLo := 937478988504108602285360107719904964923803304960
  packHi := 2352104197579422533021162651230067664118737809432

private def c5_25 : CertEntry5 where
  rs :=
    [81, 82, 85, 90, 91, 94, 108, 109, 112, 117, 118]
  cs :=
    [0, 3, 4, 9, 12, 13, 27, 30, 31, 39, 162, 165, 166, 171, 174, 175, 189, 192, 193, 201]
  weight := 237585872540543688
  packLo := 662867874147489652040993752349754810266874285056
  packHi := 1849713009746925303925753259650564123253246266378

private def c5_26 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 94, 108, 109, 112, 117, 118, 121]
  cs :=
    [0, 3, 4, 9, 12, 27, 30, 36, 162, 165, 166, 171, 174, 189, 192, 198]
  weight := 402009048965994456
  packLo := 617017540828988967747926111456264593751242968066
  packHi := 1758369157413742573463808333251424084036976910346

private def c5_27 : CertEntry5 where
  rs :=
    [0, 1, 3, 4, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 108, 109, 111, 117, 118, 120]
  cs :=
    [0, 1, 3, 9, 10, 12, 36, 37, 39, 81, 90, 117]
  weight := 164011968891992736
  packLo := 1096728740379534444731578494510594164135254558208
  packHi := 1781205120497538339170484658516549280065853595154

private def c5_28 : CertEntry5 where
  rs :=
    [0, 1, 9, 10, 13, 27, 28, 31, 36, 37, 39, 40, 91, 109, 117, 118, 121]
  cs :=
    [0, 3, 4, 12, 30, 81, 82, 84, 85, 90, 93, 94, 108, 111, 112, 120]
  weight := 187685644472400
  packLo := 1211109219458906932853380391708126402936979327489
  packHi := 1895384936168728448154095243168606668758481115145

private def c5_29 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 93, 108, 109, 111, 117]
  cs :=
    [0, 1, 3, 4, 9, 10, 12, 27, 28, 30, 36, 162, 163, 165, 166, 171, 172, 174, 189, 190, 192,
     198]
  weight := 382489232615365112
  packLo := 777493180601571645208996542860487345301342912512
  packHi := 1986728788246696154433134126142095024280527974424

private def c5_30 : CertEntry5 where
  rs :=
    [81, 82, 84, 90, 91, 93, 94, 108, 117, 118, 120]
  cs :=
    [0, 1, 3, 4, 10, 12, 27, 28, 30, 31, 36, 162, 163, 165, 166, 172, 174, 189, 190, 192, 193,
     198]
  weight := 55891561175325480
  packLo := 754256327291832639828915124314153467026092329984
  packHi := 2009564751329991512530066673319412519524183322630

private def c5_31 : CertEntry5 where
  rs :=
    [81, 84, 85, 90, 93, 94, 108, 111, 112, 117, 120]
  cs :=
    [0, 1, 4, 9, 10, 13, 27, 28, 31, 36, 37, 162, 163, 166, 171, 172, 175, 189, 190, 193, 198,
     199]
  weight := 185738322542597928
  packLo := 754300929462129820919182655222511810413988416512
  packHi := 2009564751329992810604281297673676573064423281674

private def c5_32 : CertEntry5 where
  rs :=
    [81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120]
  cs :=
    [0, 1, 3, 9, 27, 162, 163, 165, 171, 189]
  weight := 77337452865985952
  packLo := 365376454680156910676376228558058346196653576192
  packHi := 1347321821914426127719021955160323408745314910232

private def c5_33 : CertEntry5 where
  rs :=
    [0, 1, 3, 4, 12, 13, 27, 30, 39, 81, 84, 93]
  cs :=
    [0, 1, 9, 10, 12, 13, 27, 28, 36, 37, 39, 40, 81, 82, 90, 91, 93, 94, 108, 117, 118, 120]
  weight := 150589301369319696
  packLo := 1130982815673570993515239785649683204737708066816
  packHi := 1883966954372367450606681248316913035438527618578

private theorem c5_0_ok : checkEntry5 c5_0 = true := by decide
private theorem c5_1_ok : checkEntry5 c5_1 = true := by decide
private theorem c5_2_ok : checkEntry5 c5_2 = true := by decide
private theorem c5_3_ok : checkEntry5 c5_3 = true := by decide
private theorem c5_4_ok : checkEntry5 c5_4 = true := by decide
private theorem c5_5_ok : checkEntry5 c5_5 = true := by decide
private theorem c5_6_ok : checkEntry5 c5_6 = true := by decide
private theorem c5_7_ok : checkEntry5 c5_7 = true := by decide
private theorem c5_8_ok : checkEntry5 c5_8 = true := by decide
private theorem c5_9_ok : checkEntry5 c5_9 = true := by decide
private theorem c5_10_ok : checkEntry5 c5_10 = true := by decide
private theorem c5_11_ok : checkEntry5 c5_11 = true := by decide
private theorem c5_12_ok : checkEntry5 c5_12 = true := by decide
private theorem c5_13_ok : checkEntry5 c5_13 = true := by decide
private theorem c5_14_ok : checkEntry5 c5_14 = true := by decide
private theorem c5_15_ok : checkEntry5 c5_15 = true := by decide
private theorem c5_16_ok : checkEntry5 c5_16 = true := by decide
private theorem c5_17_ok : checkEntry5 c5_17 = true := by decide
private theorem c5_18_ok : checkEntry5 c5_18 = true := by decide
private theorem c5_19_ok : checkEntry5 c5_19 = true := by decide
private theorem c5_20_ok : checkEntry5 c5_20 = true := by decide
private theorem c5_21_ok : checkEntry5 c5_21 = true := by decide
private theorem c5_22_ok : checkEntry5 c5_22 = true := by decide
private theorem c5_23_ok : checkEntry5 c5_23 = true := by decide
private theorem c5_24_ok : checkEntry5 c5_24 = true := by decide
private theorem c5_25_ok : checkEntry5 c5_25 = true := by decide
private theorem c5_26_ok : checkEntry5 c5_26 = true := by decide
private theorem c5_27_ok : checkEntry5 c5_27 = true := by decide
private theorem c5_28_ok : checkEntry5 c5_28 = true := by decide
private theorem c5_29_ok : checkEntry5 c5_29 = true := by decide
private theorem c5_30_ok : checkEntry5 c5_30 = true := by decide
private theorem c5_31_ok : checkEntry5 c5_31 = true := by decide
private theorem c5_32_ok : checkEntry5 c5_32 = true := by decide
private theorem c5_33_ok : checkEntry5 c5_33 = true := by decide

private def cert5 : List CertEntry5 :=
  [c5_0, c5_1, c5_2, c5_3, c5_4, c5_5, c5_6, c5_7, c5_8, c5_9, c5_10, c5_11, c5_12, c5_13,
   c5_14, c5_15, c5_16, c5_17, c5_18, c5_19, c5_20, c5_21, c5_22, c5_23, c5_24, c5_25, c5_26,
   c5_27, c5_28, c5_29, c5_30, c5_31, c5_32, c5_33]

private theorem cert5_all_valid : ∀ e ∈ cert5, checkEntry5 e = true := by
  intro e he
  simp only [cert5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact c5_0_ok
  · exact c5_1_ok
  · exact c5_2_ok
  · exact c5_3_ok
  · exact c5_4_ok
  · exact c5_5_ok
  · exact c5_6_ok
  · exact c5_7_ok
  · exact c5_8_ok
  · exact c5_9_ok
  · exact c5_10_ok
  · exact c5_11_ok
  · exact c5_12_ok
  · exact c5_13_ok
  · exact c5_14_ok
  · exact c5_15_ok
  · exact c5_16_ok
  · exact c5_17_ok
  · exact c5_18_ok
  · exact c5_19_ok
  · exact c5_20_ok
  · exact c5_21_ok
  · exact c5_22_ok
  · exact c5_23_ok
  · exact c5_24_ok
  · exact c5_25_ok
  · exact c5_26_ok
  · exact c5_27_ok
  · exact c5_28_ok
  · exact c5_29_ok
  · exact c5_30_ok
  · exact c5_31_ok
  · exact c5_32_ok
  · exact c5_33_ok

private def denom5 : ℕ := 81676504073707584

private def entryCount5 (e : CertEntry5) (j : ℕ) : ℕ :=
  if j < 17 then e.packLo / 512 ^ j % 512 else e.packHi / 512 ^ (j - 17) % 512

private theorem cert5_orbits_match :
    (List.range 34).all (fun j ↦
      (cert5.map fun e ↦ e.weight * entryCount5 e j).sum == denom5 * orbitSize5 j) = true := by
  decide

private theorem cert5_weight_sum :
    (cert5.map CertEntry5.weight).sum = 6142179470264484847 := by
  decide

/-- **Exact rational upper bound for `D^{\otimes 5}`** (`main.tex:790`, Table 1):
`bp_f(D^{\otimes 5}) ≤ 6142179470264484847 / 81676504073707584 = 75.2013022585...`. -/
theorem domino_kroneckerPow_five_le :
    fracBicliquePartitionNum (kroneckerPow dominoMatrix 5) ≤
      6142179470264484847 / 81676504073707584 := by
  have hvalid : ∀ e ∈ cert5,
      e.rs ≠ [] ∧ e.cs ≠ [] ∧ e.rs.Nodup ∧ e.cs.Nodup ∧
      (∀ x ∈ e.rs, x < 3 ^ 5) ∧ (∀ y ∈ e.cs, y < 3 ^ 5) ∧
      e.rs.length * e.cs.length < 512 ∧
      (∀ x ∈ e.rs, ∀ y ∈ e.cs,
        kroneckerPow dominoMatrix 5 (vecOfNat 5 x) (vecOfNat 5 y) = 1) ∧
      pairPackSum 512 idx5Lo e.rs e.cs = e.packLo ∧
      pairPackSum 512 idx5Hi e.rs e.cs = e.packHi := by
    intro e he
    have h := cert5_all_valid e he
    simp only [checkEntry5, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      nodupNat_eq_true_iff, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    refine ⟨h1, h2, h3, h4, fun x hx ↦ h5 x hx, fun y hy ↦ h6 y hy, h7,
      fun x hx y hy ↦ (isEdge5_iff x y).mp (h8 x hx y hy), ?_, ?_⟩
    · rw [pairPackSum_eq]; exact h9
    · rw [pairPackSum_eq]; exact h10
  let toPair : (e : CertEntry5) → e ∈ cert5 →
      Biclique (kroneckerPow dominoMatrix 5) × ℕ := fun e he ↦
    let hv := hvalid e he
    (mkBicliqueFromCodes 5 e.rs e.cs hv.1 hv.2.1 hv.2.2.2.2.2.2.2.1, e.weight)
  let L : List (Biclique (kroneckerPow dominoMatrix 5) × ℕ) :=
    cert5.attach.map fun e ↦ toPair e.1 e.2
  have hL_wt : (L.map Prod.snd).sum = 6142179470264484847 := by
    have hmap : L.map Prod.snd = cert5.map CertEntry5.weight := by
      refine List.ext_getElem
        (by simp only [L, List.length_map, List.length_attach]) fun i hi _ ↦ ?_
      simp only [L, toPair, List.getElem_map, List.getElem_attach]
    rw [hmap, cert5_weight_sum]
  have hcert : ∀ c0 c1 a b : ℕ, c0 + c1 + a + b = 5 → a ≤ b →
      (L.map fun p ↦ p.2 *
        (p.1.rows.sum fun u ↦ (p.1.cols.filter fun v ↦
          dominoEdgeOrbit 5 u v = (c0, c1, a, b)).card)).sum =
      denom5 * dominoOrbitSize 5 c0 c1 a b := by
    intro c0 c1 a b hsum hab
    obtain ⟨hj, _, hsz⟩ := orbitIdx5_spec c0 c1 a b hsum hab
    set j := orbitIdx5 (c0, c1, a, b)
    have hmatch_j := List.all_eq_true.mp cert5_orbits_match j (List.mem_range.mpr hj)
    simp only [beq_iff_eq] at hmatch_j
    rw [← hsz, ← hmatch_j]
    apply congrArg List.sum
    refine List.ext_getElem (by simp only [L, List.length_map, List.length_attach]) fun i hi _ ↦ ?_
    simp only [L, List.getElem_map]
    set x := cert5.attach[i]'(by simpa only [L, List.length_map] using hi)
    have hx : x.1 = cert5[i]'(by simpa only [L, List.length_map, List.length_attach] using hi) := by
      simp [x]
    rw [← hx]
    dsimp only [toPair]
    apply congrArg (x.1.weight * ·)
    have hv := hvalid x.1 x.2
    dsimp only [entryCount5]
    by_cases hlt17 : j < 17
    · simp only [hlt17, ↓reduceIte]
      refine (biclique_orbit_card_eq_pairPackSum_div_mod 5 512 18 (by decide) x.1.rs x.1.cs
        hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 _ rfl rfl idx5Lo
        (fun u _ v _ ↦ by dsimp only [idx5Lo]; split_ifs <;> omega)
        (c0, c1, a, b) j (by omega)
        (fun u _ v _ ↦ by
          have hvo := dominoEdgeOrbit_valid (vecOfNat 5 u) (vecOfNat 5 v)
          rw [← orbitTuple5_eq] at hvo ⊢
          dsimp only [idx5Lo]
          have hiff := orbitIdx5_eq_iff _ _ _ _ c0 c1 a b hvo.1 hvo.2 hsum hab
          split_ifs with h17
          · exact hiff
          · constructor
            · intro h; omega
            · intro h; rw [hiff.mpr h] at h17; exact absurd hlt17 h17)).trans ?_
      exact congrArg (fun p ↦ p / 512 ^ j % 512) hv.2.2.2.2.2.2.2.2.1
    · simp only [hlt17, ↓reduceIte]
      refine (biclique_orbit_card_eq_pairPackSum_div_mod 5 512 18 (by decide) x.1.rs x.1.cs
        hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 _ rfl rfl idx5Hi
        (fun u _ v _ ↦ by
          have hvo := dominoEdgeOrbit_valid (vecOfNat 5 u) (vecOfNat 5 v)
          rw [← orbitTuple5_eq] at hvo
          dsimp only [idx5Hi]
          rcases htp : orbitTuple5 u v with ⟨t0, t1, t2, t3⟩
          rw [htp] at hvo
          have hlt34 := (orbitIdx5_spec t0 t1 t2 t3 hvo.1 hvo.2).1
          split_ifs <;> omega)
        (c0, c1, a, b) (j - 17) (by omega)
        (fun u _ v _ ↦ by
          have hvo := dominoEdgeOrbit_valid (vecOfNat 5 u) (vecOfNat 5 v)
          rw [← orbitTuple5_eq] at hvo ⊢
          dsimp only [idx5Hi]
          rcases htp : orbitTuple5 u v with ⟨t0, t1, t2, t3⟩
          rw [htp] at hvo
          have hiff := orbitIdx5_eq_iff t0 t1 t2 t3 c0 c1 a b hvo.1 hvo.2 hsum hab
          have hj_eq : j = orbitIdx5 (c0, c1, a, b) := rfl
          split_ifs with h17
          · constructor
            · intro h; exact hiff.mp (by omega)
            · intro h; rw [hiff.mpr h, hj_eq]
          · constructor
            · intro h; omega
            · intro h; rw [hiff.mpr h, ← hj_eq] at h17; omega)).trans ?_
      exact congrArg (fun p ↦ p / 512 ^ (j - 17) % 512) hv.2.2.2.2.2.2.2.2.2
  have hbound := fracBicliquePartitionNum_kroneckerPow_domino_le_of_orbit_cert 5 denom5
    (by decide) L hcert
  rw [hL_wt] at hbound
  dsimp only [denom5] at hbound
  norm_num at hbound ⊢
  exact hbound

/-- **Upper bound half of Theorem `thm:main` for the Domino** (`main.tex:605`):
`bp_f^\infty(D) ≤ 2.372713`. -/
theorem domino_asympFracBicliquePartitionNum_le :
    asympFracBicliquePartitionNum dominoMatrix ≤ 2.372713 := by
  have h5 := asympFracBicliquePartitionNum_le_rpow dominoMatrix_isZeroOne (k := 5) (by decide)
  have hle : fracBicliquePartitionNum (kroneckerPow dominoMatrix 5) ≤ (2.372713 : ℝ) ^ (5 : ℕ) :=
    domino_kroneckerPow_five_le.trans (by norm_num)
  have hrpow := Real.rpow_le_rpow (fracBicliquePartitionNum_nonneg _) hle
    (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ)⁻¹ by positivity)
  have hrhs : ((2.372713 : ℝ) ^ (5 : ℕ)) ^ ((5 : ℕ) : ℝ)⁻¹ = (2.372713 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact h5.trans (hrpow.trans_eq hrhs)

/-- **Domino bounds of Theorem `thm:main`** (`main.tex:605`):
`2 ≤ bp_f^\infty(D) ≤ 2.372713`. -/
theorem domino_asympFracBicliquePartitionNum_bounds :
    (2 : ℝ) ≤ asympFracBicliquePartitionNum dominoMatrix ∧
      asympFracBicliquePartitionNum dominoMatrix ≤ 2.372713 :=
  ⟨domino_asympFracBicliquePartitionNum_ge, domino_asympFracBicliquePartitionNum_le⟩

end DominoFifthPower

/-! ### 4. Main Theorem (`thm:main`) and Joint Non-Vacuity Witness -/

section MainTheorem

variable {m n R : Type*}

/-- **Main Theorem (`thm:main`, `main.tex:602-608`)**:
(1) For the `3 × 3` Domino matrix `D`, `2 ≤ bp_f^\infty(D) ≤ 2.372713`.
(2) For every finite `{0, 1}`-matrix `A`, the chain
`i(A) ≤ bc_f(A) ≤ bp_f^\infty(A) ≤ bp_f(A) ≤ bp(A)` holds.
(3) Strictness of the first inequality is witnessed by the `5 × 5` Crown graph `\overline{I}_5`
(`3 < 10/3`), and strictness of the last two inequalities is witnessed by `D`
(`bp_f^\infty(D) < 5/2 < 3`). -/
theorem main_theorem [Finite m] [Finite n] [CommMonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} (hA : IsZeroOne A) :
    ((2 : ℝ) ≤ asympFracBicliquePartitionNum dominoMatrix ∧
      asympFracBicliquePartitionNum dominoMatrix ≤ 2.372713) ∧
    ((isolationNum A : ℝ) ≤ fracBicliqueCoverNum A ∧
      fracBicliqueCoverNum A ≤ asympFracBicliquePartitionNum A ∧
      asympFracBicliquePartitionNum A ≤ fracBicliquePartitionNum A ∧
      fracBicliquePartitionNum A ≤ (bicliquePartitionNum A : ℝ)) ∧
    ((isolationNum crownMatrix : ℝ) < fracBicliqueCoverNum crownMatrix ∧
      asympFracBicliquePartitionNum dominoMatrix < fracBicliquePartitionNum dominoMatrix ∧
      fracBicliquePartitionNum dominoMatrix < (bicliquePartitionNum dominoMatrix : ℝ)) :=
  ⟨domino_asympFracBicliquePartitionNum_bounds, general_rank_chain hA,
    crown_isolation_lt_fracBicliqueCoverNum, domino_strict_separation⟩

/-- **Joint non-vacuity witness**: explicitly instantiates `main_theorem`, `lemma_lower_bound`,
`fracBicliqueCoverNum_kronecker`, and strong LP duality on the non-degenerate Domino and Crown
matrices (`3 × 3` and `5 × 5`). -/
theorem main_theorem_nonvacuity :
    IsZeroOne dominoMatrix ∧
    IsZeroOne crownMatrix ∧
    (2 : ℝ) ≤ asympFracBicliquePartitionNum dominoMatrix ∧
    asympFracBicliquePartitionNum dominoMatrix ≤ 2.372713 ∧
    fracBicliqueCoverNum dominoMatrix * fracBicliquePartitionNum dominoMatrix ≤
      fracBicliquePartitionNum (dominoMatrix ⊗ₖ dominoMatrix) ∧
    fracBicliqueCoverNum (dominoMatrix ⊗ₖ crownMatrix) =
      fracBicliqueCoverNum dominoMatrix * fracBicliqueCoverNum crownMatrix ∧
    (isolationNum crownMatrix : ℝ) < fracBicliqueCoverNum crownMatrix :=
  ⟨dominoMatrix_isZeroOne, crownMatrix_isZeroOne,
    domino_asympFracBicliquePartitionNum_ge, domino_asympFracBicliquePartitionNum_le,
    (le_max_left _ _).trans (lemma_lower_bound dominoMatrix_isZeroOne dominoMatrix_isZeroOne),
    fracBicliqueCoverNum_kronecker dominoMatrix_isZeroOne crownMatrix_isZeroOne,
    crown_isolation_lt_fracBicliqueCoverNum⟩

end MainTheorem

end Papers.arxiv_2502_06730
